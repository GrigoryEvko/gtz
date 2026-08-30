#!/usr/bin/env python3
"""Scan the correctly normalized physical-null KKT cost over the (5,3) family.

For each classified primitive (5,3) tie and inserted direction d, the mixed
triple refusals give an upper radius r^2 <= ceiling and the five inserted/base
strict pairs give r^2 > pair_floor.  The worst physical cost is at the ceiling.

For the eight active triples, solve the exact chart balance LP

    min_mu  5 r^2 sum_T mu_T (d . uRaw_T)^2
    subject to A mu = b, mu >= 0.

The factor 5 and the raw-null norms are the kernel normalization in
FiveThreePhysicalNullMultiplier.lean.  A value below one means some balanced
multiplier has positive averaged erased-weight slope; since the cone has a
strictly positive interior point, a boundary minimizer can be shifted slightly
inside without losing strictness.

This is Float64 reconnaissance.  Near-one values must be rerun at high
precision or certified exactly before they decide the route.
"""
from __future__ import annotations

import argparse
import numpy as np
from scipy.optimize import linprog, minimize

import finite_family_class_scan as scan


def active_null_data(atoms: np.ndarray, weights: np.ndarray):
    dominators, _, _ = scan.tie_data(atoms, tolerance=2e-5)
    rt = np.sqrt(weights)
    projection = (rt[:, None] * (atoms @ atoms.T)) * rt[None, :]
    tight_rows, raw_nulls = [], []
    for triple in dominators:
        gap = sum(np.outer(atoms[i], atoms[i]) for i in triple) - np.eye(3)
        values, vectors = np.linalg.eigh(gap)
        if abs(values[0]) > 3e-5:
            raise ValueError((triple, values))
        unit_null = vectors[:, 0]
        unnormalized_chart = np.zeros(5)
        for i in triple:
            unnormalized_chart[i] = float(atoms[i] @ unit_null) / rt[i]
        chart_norm = np.linalg.norm(unnormalized_chart)
        if chart_norm < 1e-10:
            raise ValueError("zero chart null")
        tight_rows.append(unnormalized_chart / chart_norm)
        raw_nulls.append(unit_null / chart_norm)
    return dominators, projection, np.asarray(tight_rows), np.asarray(raw_nulls)


def balance_system(projection: np.ndarray, tight_rows: np.ndarray):
    assemblies = np.einsum("ti,tj->tij", tight_rows, tight_rows)
    rows, rhs = [np.ones(8)], [1.0]
    for i in range(5):
        rows.append(assemblies[:, i, i])
        rhs.append(0.2)
    commutators = (
        np.einsum("ij,tjk->tik", projection, assemblies)
        - np.einsum("tij,jk->tik", assemblies, projection)
    )
    for i in range(5):
        for j in range(i + 1, 5):
            rows.append(commutators[:, i, j])
            rhs.append(0.0)
    return np.asarray(rows), np.asarray(rhs)


def min_cost(balance_a, balance_b, raw_nulls, direction, radius_sq):
    coefficients = 5.0 * radius_sq * (raw_nulls @ direction) ** 2
    result = linprog(
        coefficients,
        A_eq=balance_a,
        b_eq=balance_b,
        bounds=[(0, None)] * 8,
        method="highs",
    )
    if not result.success:
        return None
    residual = np.max(np.abs(balance_a @ result.x - balance_b))
    return float(result.fun), result.x, coefficients, float(residual)


def cost_at_parameters(parameters: np.ndarray, max_t: float, lightest: bool = False,
                       return_data: bool = False):
    totals, alpha, beta, t, direction = scan.unpack(parameters)
    if t > max_t or min(*totals, alpha, 1-alpha, beta, 1-beta, t) < 1e-11:
        return (-20.0, None) if return_data else -20.0
    try:
        atoms, weights, _ = scan.family_member(totals, alpha, beta)
        if lightest and t > weights.min() / (1 + weights.min()):
            return (-20.0, None) if return_data else -20.0
        _, gaps, _ = scan.tie_data(atoms, tolerance=3e-5)
        dominators, projection, tight, raw_nulls = active_null_data(atoms, weights)
        balance_a, balance_b = balance_system(projection, tight)
        _, ceiling = scan.floor_ceiling(atoms, gaps, t, direction[None, :])
        leverage = np.einsum("ij,ij->i", atoms, atoms)
        reading_sq = (atoms @ direction) ** 2
        pair_denom = leverage - (1-t) - reading_sq
        pair_floor = np.where(
            pair_denom > 0,
            (leverage - (1-t)) / np.where(pair_denom > 0, pair_denom, 1),
            np.inf,
        )
        lower = max(1.0, float(np.max(pair_floor)))
        upper = float(ceiling[0])
        if not np.isfinite(upper) or lower >= upper:
            value = -5.0 - min(10.0, max(0.0, lower-upper))
            return (value, None) if return_data else value
        result = min_cost(balance_a, balance_b, raw_nulls, direction, upper)
        if result is None:
            return (-20.0, None) if return_data else -20.0
        value, mu, coefficients, residual = result
    except (AssertionError, ValueError, np.linalg.LinAlgError, FloatingPointError):
        return (-20.0, None) if return_data else -20.0
    data = dict(totals=totals, alpha=alpha, beta=beta, weights=weights,
                t=t, direction=direction, lower=lower, ceiling=upper,
                mu=mu, coefficients=coefficients, residual=residual,
                dominators=dominators)
    return (value, data) if return_data else value


def run(seed: int, members: int, directions_count: int, max_t: float,
        lightest: bool):
    rng = np.random.default_rng(seed)
    directions = scan.fibonacci_sphere(directions_count)
    base_grid = np.array([0.0005, 0.001, 0.003, 0.01, 0.03, 0.07,
                          0.12, 1/6, 0.24, 0.36, 0.5])
    t_grid = base_grid[base_grid <= max_t + 1e-12]
    best = (-np.inf, None)
    feasible_count = 0

    for member_index in range(members):
        totals = rng.dirichlet(np.ones(3) * rng.choice([0.35, 0.7, 1.0, 2.5]))
        alpha, beta = rng.uniform(0.002, 0.998, 2)
        try:
            atoms, weights, _ = scan.family_member(totals, alpha, beta)
            _, gaps, _ = scan.tie_data(atoms, tolerance=2e-5)
            dominators, projection, tight, raw_nulls = active_null_data(atoms, weights)
            balance_a, balance_b = balance_system(projection, tight)
        except (AssertionError, ValueError, np.linalg.LinAlgError):
            continue

        for t in t_grid:
            if lightest and t > weights.min() / (1 + weights.min()):
                continue
            _, ceiling = scan.floor_ceiling(atoms, gaps, t, directions)
            # Recompute only the strict-pair lower radius, excluding rho floors.
            leverage = np.einsum("ij,ij->i", atoms, atoms)
            reading_sq = (directions @ atoms.T) ** 2
            pair_denom = leverage[None, :] - (1-t) - reading_sq
            pair_floor = np.where(
                pair_denom > 0,
                (leverage[None, :] - (1-t)) /
                    np.where(pair_denom > 0, pair_denom, 1),
                np.inf,
            )
            lower = np.maximum(1.0, np.max(pair_floor, axis=1))
            feasible = np.flatnonzero(lower < ceiling)
            feasible_count += len(feasible)
            for direction_index in feasible:
                result = min_cost(
                    balance_a, balance_b, raw_nulls,
                    directions[direction_index], float(ceiling[direction_index]),
                )
                if result is None:
                    raise RuntimeError("balanced cone LP infeasible")
                value, mu, coefficients, residual = result
                if value > best[0]:
                    best = (value, dict(
                        member=member_index,
                        totals=totals,
                        alpha=alpha,
                        beta=beta,
                        weights=weights,
                        t=t,
                        direction=directions[direction_index],
                        lower=float(lower[direction_index]),
                        ceiling=float(ceiling[direction_index]),
                        mu=mu,
                        coefficients=coefficients,
                        residual=residual,
                        dominators=dominators,
                    ))

    print("seed", seed, "members", members, "directions", directions_count,
          "max_t", max_t, "lightest", lightest)
    print("feasible direction/t points", feasible_count)
    if best[1] is None:
        print("NO pair/cap-feasible point found")
        return 0
    print("worst min physical cost", best[0], "slope margin", 1-best[0])
    for key, value in best[1].items():
        print(key, value)
    return 1 if best[0] >= 1 + 1e-7 else 0


def optimize_cost(seed: int, starts: int, max_t: float, lightest: bool):
    rng = np.random.default_rng(seed)
    initial = []
    # The two near-one scan basins.
    for totals, alpha, beta, t, direction in [
        (np.array([1.54550933e-4, 8.23273557e-2, 9.17518093e-1]),
         0.8627769875, 0.9500336637, 0.03,
         np.array([0.52541889, -0.82388029, 0.2125])),
        (np.array([0.52998779, 0.09581515, 0.37419706]),
         0.6909377840, 0.9948489274, 0.0005,
         np.array([0.61404257, -0.78723606, 0.05666667])),
    ]:
        initial.append(np.array([
            *np.log(totals),
            np.log(alpha/(1-alpha)), np.log(beta/(1-beta)),
            np.log(t/(1-t)), np.arctan2(direction[1], direction[0]),
            np.arccos(direction[2]),
        ]))
    for _ in range(starts):
        initial.append(np.r_[
            rng.normal(0, 2.5, 3), rng.normal(0, 2.5, 2),
            rng.uniform(-8, np.log(max_t/(1-max_t))),
            rng.uniform(-np.pi, np.pi), rng.uniform(0.02, np.pi-0.02),
        ])
    best = (-np.inf, None)
    for index, point in enumerate(initial):
        result = minimize(
            lambda x: -cost_at_parameters(x, max_t, lightest), point,
            method="Nelder-Mead",
            options={"maxiter": 5000, "xatol": 2e-10,
                     "fatol": 2e-11, "adaptive": True},
        )
        value, data = cost_at_parameters(result.x, max_t, lightest, return_data=True)
        print(f"start {index}: cost {value:+.12f}", flush=True)
        if data is not None and value > best[0]:
            best = (value, data)
    print("OPTIMUM", best[0], "margin", 1-best[0])
    if best[1] is not None:
        for key, value in best[1].items():
            print(key, value)
    return 1 if best[0] >= 1 + 1e-7 else 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=17)
    parser.add_argument("--mode", choices=["scan", "opt"], default="scan")
    parser.add_argument("--members", type=int, default=250)
    parser.add_argument("--directions", type=int, default=1200)
    parser.add_argument("--max-t", type=float, default=0.5)
    parser.add_argument("--starts", type=int, default=6)
    parser.add_argument("--lightest", action="store_true")
    args = parser.parse_args()
    if args.mode == "scan":
        raise SystemExit(run(args.seed, args.members, args.directions,
                             args.max_t, args.lightest))
    raise SystemExit(optimize_cost(args.seed, args.starts, args.max_t,
                                   args.lightest))


if __name__ == "__main__":
    main()
