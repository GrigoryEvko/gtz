#!/usr/bin/env python3
"""Global falsification search for the first three-triple spike jaw.

Incidence stratum:
  class A = {0}      (singleton)
  class B = {1,2}
  class C = {3,4}
  W = {0,1,2} = A+B+B.

Cross Parseval is parametrized exactly by the one-dimensional kernel of the
three class representatives.  The free reading variables are the kernel
amplitude and the two within-class contrasts.  We maximize

    J = amplitude - (sigma - 1/2)

under W weak, the low-sigma window, strict ordinary pair minors, and only the
three proposed jaw refusals

    d_013 <= 0, d_023 <= 0, d_034 <= 0.

A positive feasible optimum refutes the cluster.  A robustly nonpositive
supremum makes this the first exact stratum target for SpikeJawSelection.
"""

from __future__ import annotations

import itertools
from pathlib import Path

import numpy as np
from scipy.optimize import NonlinearConstraint, differential_evolution, minimize


PAIRS = list(itertools.combinations(range(5), 2))
TRIPLES = list(itertools.combinations(range(5), 3))
W = (0, 1, 2)
JAW = [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4)]
CLASS = [0, 1, 1, 2, 2]
PAIR_FLOOR = 1e-5
TOTAL_FLOOR = 2e-3
SPLIT_FLOOR = 2e-3


def unpack(z: np.ndarray):
    ta, tb, p, q, scale, delta_b, delta_c = z
    tc = 1.0 - ta - tb
    if min(ta, tb, tc) <= 0.0:
        return None
    totals = np.array([ta, tb, tc])
    excess = (1.0 / totals - 1.0) / 2.0
    leverage = excess + 1.0
    c01 = np.sqrt(excess[0] * excess[1])
    c02 = -np.sqrt(excess[0] * excess[2])
    c12 = np.sqrt(excess[1] * excess[2])
    gram = np.array([[leverage[0], c01, c02],
                     [c01, leverage[1], c12],
                     [c02, c12, leverage[2]]])
    x0 = np.array([np.sqrt(leverage[0]), 0.0])
    x1 = np.array([c01 / x0[0], 0.0])
    x1[1] = np.sqrt(max(0.0, leverage[1] - x1[0] ** 2))
    x2 = np.array([c02 / x0[0], 0.0])
    x2[1] = (c12 - x1[0] * x2[0]) / x1[1]
    plane = np.array([x0, x1, x1, x2, x2])
    wedge = lambda left, right: left[0] * right[1] - left[1] * right[0]
    kernel = np.array([wedge(x1, x2), wedge(x2, x0), wedge(x0, x1)])
    moments = scale * kernel
    mean = moments / totals
    readings = np.array([
        mean[0],
        mean[1] + (1.0 - p) * delta_b,
        mean[1] - p * delta_b,
        mean[2] + (1.0 - q) * delta_c,
        mean[2] - q * delta_c,
    ])
    weights = np.array([ta, p * tb, (1.0 - p) * tb,
                        q * tc, (1.0 - q) * tc])
    return totals, excess, gram, plane, kernel, moments, readings, weights


def determinant(data, triple):
    _, _, gram, _, _, _, readings, _ = data
    gap = np.array([
        [gram[CLASS[i], CLASS[j]] + readings[i] * readings[j]
         - (1.0 if i == j else 0.0) for j in triple]
        for i in triple
    ])
    return float(np.linalg.det(gap))


def pair_minors(data):
    _, _, gram, _, _, _, readings, _ = data
    diagonal = np.array([gram[CLASS[i], CLASS[i]] + readings[i] ** 2 - 1.0
                         for i in range(5)])
    return np.array([
        diagonal[i] * diagonal[j]
        - (gram[CLASS[i], CLASS[j]] + readings[i] * readings[j]) ** 2
        for i, j in PAIRS
    ])


def quantities(z: np.ndarray):
    data = unpack(z)
    if data is None:
        return None
    totals, _, _, _, _, moments, readings, weights = data
    energy = float(weights @ (readings ** 2))
    sigma = 1.0 - energy
    amplitude = float(moments[0] ** 2 / (totals[0] * (1.0 - totals[0])))
    defect = amplitude - (sigma - 0.5)
    return data, energy, sigma, amplitude, defect


def equality(z: np.ndarray) -> np.ndarray:
    q = quantities(z)
    if q is None:
        return np.array([1e3])
    return np.array([determinant(q[0], W)])


def inequalities(z: np.ndarray) -> np.ndarray:
    q = quantities(z)
    if q is None:
        return np.full(19 + len(JAW), -1e3)
    data, energy, _, _, _ = q
    ta, tb, p, split_q = z[:4]
    tc = 1.0 - ta - tb
    return np.r_[
        ta - TOTAL_FLOOR,
        tb - TOTAL_FLOOR,
        tc - TOTAL_FLOOR,
        p - SPLIT_FLOOR,
        1.0 - SPLIT_FLOOR - p,
        split_q - SPLIT_FLOOR,
        1.0 - SPLIT_FLOOR - split_q,
        energy - 1.0 / 3.0,
        0.5 - 1e-7 - energy,
        pair_minors(data) - PAIR_FLOOR,
        *[-determinant(data, triple) for triple in JAW],
    ]


def penalty(z: np.ndarray) -> float:
    q = quantities(z)
    if q is None:
        return 1e8
    eq = equality(z)
    ine = inequalities(z)
    negative = np.minimum(ine, 0.0)
    return -q[4] + 5e5 * float(eq @ eq) + 2e5 * float(negative @ negative) \
        - 2e3 * float(negative.sum())


def main() -> None:
    bounds = [
        (TOTAL_FLOOR, 0.996),
        (TOTAL_FLOOR, 0.996),
        (SPLIT_FLOOR, 1.0 - SPLIT_FLOOR),
        (SPLIT_FLOOR, 1.0 - SPLIT_FLOOR),
        (-4.0, 4.0),
        (-8.0, 8.0),
        (-8.0, 8.0),
    ]
    best = None
    known_starts = []
    for filename in ("variance_window_spike_best_11.npz",
                     "variance_window_spike_best_7.npz"):
        path = Path(__file__).with_name(filename)
        if not path.exists():
            continue
        saved = np.load(path, allow_pickle=True)
        weights = np.asarray(saved["weights"], dtype=float)
        readings = np.asarray(saved["readings"], dtype=float)
        ta = weights[0]
        tb = weights[1] + weights[2]
        p = weights[1] / tb
        tc = 1.0 - ta - tb
        split_q = weights[3] / tc
        probe = unpack(np.array([ta, tb, p, split_q, 1.0,
                                 readings[1] - readings[2],
                                 readings[3] - readings[4]]))
        kernel = probe[4]
        scale = ta * readings[0] / kernel[0]
        known_starts.append(np.array([ta, tb, p, split_q, scale,
                                      readings[1] - readings[2],
                                      readings[3] - readings[4]]))
    for seed in range(4):
        rough = differential_evolution(
            penalty,
            bounds,
            seed=seed,
            popsize=15,
            maxiter=700,
            tol=1e-9,
            polish=False,
            workers=1,
            updating="immediate",
        )
        constraints = [
            NonlinearConstraint(equality, 0.0, 0.0),
            NonlinearConstraint(inequalities, 0.0, np.inf),
        ]
        polished = minimize(
            lambda z: -quantities(z)[4] if quantities(z) is not None else 1e8,
            rough.x,
            method="SLSQP",
            bounds=bounds,
            constraints=constraints,
            options={"maxiter": 4000, "ftol": 1e-13},
        )
        if not polished.success:
            print(seed, "polish failed", polished.message, flush=True)
            continue
        eq_residual = float(np.max(np.abs(equality(polished.x))))
        min_constraint = float(np.min(inequalities(polished.x)))
        value = quantities(polished.x)[4]
        print(seed, "J", f"{value:+.9f}", "eq", f"{eq_residual:.2e}",
              "minc", f"{min_constraint:+.2e}", flush=True)
        if eq_residual < 1e-7 and min_constraint > -1e-7 \
                and (best is None or value > best[0]):
            best = (value, polished.x.copy())
    rng = np.random.default_rng(829)
    local_starts = list(known_starts)
    local_starts.append(np.array([
        0.64831226442558, 0.01549791349384, 0.998, 0.01214401235741,
        -0.04068164846552, 8.0, 1.41423059090472,
    ]))
    for base in known_starts:
        for _ in range(60):
            perturb = rng.normal(size=7) * np.array([0.03, 0.03, 0.04, 0.04,
                                                     0.08, 0.25, 0.25])
            trial = np.clip(base + perturb,
                            np.array([bound[0] for bound in bounds]),
                            np.array([bound[1] for bound in bounds]))
            local_starts.append(trial)
    constraints = [
        NonlinearConstraint(equality, 0.0, 0.0),
        NonlinearConstraint(inequalities, 0.0, np.inf),
    ]
    for start_index, start in enumerate(local_starts):
        polished = minimize(
            lambda z: -quantities(z)[4] if quantities(z) is not None else 1e8,
            start,
            method="SLSQP",
            bounds=bounds,
            constraints=constraints,
            options={"maxiter": 4000, "ftol": 1e-13},
        )
        if not polished.success:
            continue
        eq_residual = float(np.max(np.abs(equality(polished.x))))
        min_constraint = float(np.min(inequalities(polished.x)))
        value = quantities(polished.x)[4]
        if eq_residual < 1e-7 and min_constraint > -1e-7 \
                and (best is None or value > best[0]):
            best = (value, polished.x.copy())
            print("local", start_index, "J", f"{value:+.9f}",
                  "eq", f"{eq_residual:.2e}", "minc", f"{min_constraint:+.2e}",
                  flush=True)
    if best is None:
        print("NO FEASIBLE RECORD")
        return
    value, z = best
    data, energy, sigma, amplitude, _ = quantities(z)
    dets = {triple: determinant(data, triple) for triple in TRIPLES}
    print("BEST")
    print("J", f"{value:+.12f}", "sigma", f"{sigma:.12f}",
          "A", f"{amplitude:.12f}", "energy", f"{energy:.12f}")
    print("z", np.array2string(z, precision=14))
    print("min pair", pair_minors(data).min(), "jaw", {t: dets[t] for t in JAW})
    print("largest omitted", max((value, triple) for triple, value in dets.items()
                                 if triple != W and triple not in JAW))


if __name__ == "__main__":
    main()
