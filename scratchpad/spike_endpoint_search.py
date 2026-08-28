#!/usr/bin/env python3
"""Falsification search for the alpha-free spike endpoint inequality.

The 9-variable chart enforces the moment equations by construction:

  sum p_d k_d = 0,  B = sum p_d k_d k_d^T,  A = I - B,
  sum_i s_i s_i^T = A.

For every valid chart point the script checks the outside pair minors, the
outside no-strict determinant, all nine refusal cones, all three limiting
four-set forms, and inside pair independence.  It then solves the FULL
outside-dependent alpha-uniform minimax LP

  min u,  sum_i lambda_id = p_d,  sum lambda_id gamma^(i,d) = 0,
          sum lambda_id gamma^(i,d)_j^2 <= u  (j=0,1,2).

No alpha grid and no constant-in-d relaxation is used.  Float64 is only a
search stage.  A value at or above one must be exported and independently
rechecked at high precision before it is a decision.
"""

from __future__ import annotations

import argparse
import itertools
import math
from dataclasses import dataclass

import numpy as np
from scipy.optimize import differential_evolution, linprog, minimize
from scipy.spatial.transform import Rotation


PAIRS = ((0, 1), (0, 2), (1, 2))


def softmax2(logits: np.ndarray) -> np.ndarray:
    values = np.r_[logits, 0.0]
    values -= np.max(values)
    expo = np.exp(values)
    return expo / np.sum(expo)


def sym_sqrt(matrix: np.ndarray, inverse: bool = False) -> np.ndarray:
    values, vectors = np.linalg.eigh(matrix)
    if np.min(values) <= 0:
        raise np.linalg.LinAlgError("matrix is not positive definite")
    diagonal = 1.0 / np.sqrt(values) if inverse else np.sqrt(values)
    return (vectors * diagonal) @ vectors.T


def det2(left: np.ndarray, right: np.ndarray) -> float:
    return float(left[0] * right[1] - left[1] * right[0])


def chart_from_frames(p: np.ndarray, k: np.ndarray, a: np.ndarray,
                      s: np.ndarray) -> np.ndarray:
    """Recover the 9 chart parameters from coherent moment data."""
    u = sym_sqrt(a, inverse=True) @ s.T
    _, _, right = np.linalg.svd(u)
    normal = right[-1]
    rotation = np.vstack((u, normal))
    if np.linalg.det(rotation) < 0:
        rotation[2] *= -1
    return np.r_[np.log(p[:2] / p[2]), k[:2].ravel(),
                 Rotation.from_matrix(rotation).as_rotvec()]


@dataclass
class Point:
    p: np.ndarray
    k: np.ndarray
    a: np.ndarray
    b: np.ndarray
    s: np.ndarray
    delta: np.ndarray
    constraints: np.ndarray
    sign_class: str
    psi: float | None = None
    coupling: np.ndarray | None = None
    costs: np.ndarray | None = None


def classify_signs(delta: np.ndarray, tolerance: float = 1e-10) -> str:
    lone = []
    for row in delta:
        if np.min(np.abs(row)) <= tolerance:
            return "zero"
        signs = np.sign(row)
        if np.sum(signs > 0) == 1:
            lone.append(int(np.argmax(signs)))
        elif np.sum(signs < 0) == 1:
            lone.append(int(np.argmin(signs)))
        else:
            return "invalid"
    count = sorted([lone.count(index) for index in set(lone)], reverse=True)
    if count == [1, 1, 1]:
        return "bijective"
    if count == [2, 1]:
        return "2+1"
    if count == [3]:
        return "3-to-1"
    return "invalid"


def build_point(parameters: np.ndarray, compute_psi: bool = True) -> Point | None:
    p = softmax2(parameters[:2])
    k = np.empty((3, 2))
    k[:2] = parameters[2:6].reshape(2, 2)
    k[2] = -(p[0] * k[0] + p[1] * k[1]) / p[2]

    b = sum(p[d] * np.outer(k[d], k[d]) for d in range(3))
    a = np.eye(2) - b
    eig_b = np.linalg.eigvalsh(b)
    eig_a = np.linalg.eigvalsh(a)
    if min(eig_a[0], eig_b[0]) <= 1e-12:
        return None

    try:
        a_half = sym_sqrt(a)
    except np.linalg.LinAlgError:
        return None
    coisometry = Rotation.from_rotvec(parameters[6:9]).as_matrix()[:2, :]
    s = (a_half @ coisometry).T

    outside = np.c_[k, np.ones(3)]
    outside_gap = outside.T @ outside - np.eye(3)
    outside_det = float(np.linalg.det(outside_gap))
    if abs(outside_det) <= 1e-14:
        return None
    outside_adj = outside_det * np.linalg.inv(outside_gap)
    plane_adj = outside_adj[:2, :2]

    pair_minors = []
    for left, right in PAIRS:
        dot = float(k[left] @ k[right])
        pair_minors.append(det2(k[left], k[right]) ** 2 - 1 - 2 * dot)

    refusals = []
    for inside in s:
        norm_sq = float(inside @ inside)
        for left, right in PAIRS:
            dot = float(k[left] @ k[right])
            value = ((1 + 2 * dot) * norm_sq
                     - 2 * float(inside @ k[left]) * float(inside @ k[right]))
            refusals.append(value / norm_sq)

    plane_norm = max(float(np.linalg.norm(plane_adj, 2)), 1e-15)
    four_set = [float(inside @ plane_adj @ inside)
                / (float(inside @ inside) * plane_norm) for inside in s]

    delta = np.array([[det2(s[i], k[d]) for d in range(3)]
                      for i in range(3)])
    inside_independence = []
    for left, right in PAIRS:
        denom = float(s[left] @ s[left]) * float(s[right] @ s[right])
        inside_independence.append(det2(s[left], s[right]) ** 2 / denom)

    constraints = np.r_[p, eig_a[0], eig_b[0], -outside_det,
                        pair_minors, refusals, four_set, inside_independence]
    point = Point(p, k, a, b, s, delta, constraints, classify_signs(delta))
    if compute_psi:
        solve_minimax(point)
    return point


def solve_minimax(point: Point) -> bool:
    lifts = []
    metadata = []
    for outside_label in range(3):
        for omitted in range(3):
            pair = [index for index in range(3) if index != omitted]
            try:
                coordinates = np.linalg.solve(
                    np.column_stack((point.s[pair[0]], point.s[pair[1]])),
                    point.k[outside_label])
            except np.linalg.LinAlgError:
                return False
            lift = np.zeros(3)
            lift[pair] = coordinates
            lifts.append(lift)
            metadata.append((omitted, outside_label))
    lifts = np.asarray(lifts)

    equalities = []
    targets = []
    for outside_label in range(3):
        equalities.append([int(label == outside_label)
                           for _, label in metadata] + [0.0])
        targets.append(point.p[outside_label])
    for coordinate in range(3):
        equalities.append([lift[coordinate] for lift in lifts] + [0.0])
        targets.append(0.0)

    inequalities = []
    for coordinate in range(3):
        inequalities.append([lift[coordinate] ** 2 for lift in lifts] + [-1.0])

    solution = linprog(np.r_[np.zeros(9), 1.0], A_ub=inequalities,
                       b_ub=np.zeros(3), A_eq=equalities, b_eq=targets,
                       bounds=[(0.0, None)] * 9 + [(None, None)], method="highs")
    if not solution.success:
        return False
    point.psi = float(solution.fun)
    point.coupling = solution.x[:9].reshape(3, 3).T  # omitted x outside
    point.costs = np.array([
        sum(solution.x[index] * lifts[index, coordinate] ** 2
            for index in range(9)) for coordinate in range(3)
    ])
    return True


def feasibility_loss(parameters: np.ndarray, floor: float) -> float:
    point = build_point(parameters, compute_psi=False)
    if point is None:
        return 1e6
    deficit = np.minimum(point.constraints - floor, 0.0)
    return float(np.sum(deficit * deficit))


def target_loss(parameters: np.ndarray, floor: float) -> float:
    point = build_point(parameters, compute_psi=True)
    if point is None or point.psi is None:
        return 1e6
    deficit = np.minimum(point.constraints - floor, 0.0)
    return -point.psi + 1e6 * float(np.sum(deficit * deficit))


def known_seeds() -> list[np.ndarray]:
    # Moment-corrected strict PFL counterexample (bijective class).
    p = np.array([0.309, 0.175, 0.516])
    a = np.diag([0.50019, 0.66385])
    b = np.eye(2) - a
    k_raw = np.array([[-1.0563, -0.0047], [0.4811, -1.1967], [0.4705, 0.4081]])
    k_centered = k_raw - p @ k_raw
    b_raw = sum(p[d] * np.outer(k_centered[d], k_centered[d]) for d in range(3))
    k = (sym_sqrt(b) @ sym_sqrt(b_raw, inverse=True) @ k_centered.T).T
    alpha = np.array([0.184, 0.661, 0.155])
    r_raw = np.array([[-0.0108, 1.6257], [0.7597, 0.2576], [0.8743, -0.9323]])
    s_raw = (np.sqrt(alpha)[:, None] * r_raw).T
    u_raw = sym_sqrt(a, inverse=True) @ s_raw
    u = sym_sqrt(u_raw @ u_raw.T, inverse=True) @ u_raw
    s = (sym_sqrt(a) @ u).T
    first = chart_from_frames(p, k, a, s)

    # High-Phi 2+1 point from the endpoint continuation.
    p2 = np.array([0.01299175, 0.08508164, 0.90192660])
    k2 = np.array([[4.01881755, 2.30454096],
                   [1.19013662, -1.99547322],
                   [-0.17015827, 0.15504378]])
    b2 = sum(p2[d] * np.outer(k2[d], k2[d]) for d in range(3))
    a2 = np.eye(2) - b2
    alpha2 = np.array([0.05642557, 0.00158774, 0.94198669])
    r2 = np.array([[-1.04291063, -1.33317705],
                   [-16.98881810, -8.71945229],
                   [0.36270093, -0.60914433]])
    s2_raw = (np.sqrt(alpha2)[:, None] * r2).T
    u2_raw = sym_sqrt(a2, inverse=True) @ s2_raw
    u2 = sym_sqrt(u2_raw @ u2_raw.T, inverse=True) @ u2_raw
    s2 = (sym_sqrt(a2) @ u2).T
    second = chart_from_frames(p2, k2, a2, s2)
    return [first, second]


def print_point(prefix: str, point: Point, parameters: np.ndarray) -> None:
    print(prefix)
    print("  psi        =", point.psi)
    print("  min constraint =", float(np.min(point.constraints)))
    print("  sign class =", point.sign_class)
    print("  p          =", repr(point.p))
    print("  eig B/A    =", np.linalg.eigvalsh(point.b), np.linalg.eigvalsh(point.a))
    print("  parameters =", repr(parameters))
    print("  delta      =\n", point.delta)
    print("  costs      =", point.costs)
    print("  coupling   =\n", point.coupling)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--floor", type=float, default=1e-5)
    parser.add_argument("--random-starts", type=int, default=24)
    parser.add_argument("--phase1-iters", type=int, default=2500)
    parser.add_argument("--phase2-iters", type=int, default=4500)
    parser.add_argument("--seed", type=int, default=20260828)
    args = parser.parse_args()

    rng = np.random.default_rng(args.seed)
    seeds = known_seeds()
    starts = list(seeds)
    for base in seeds:
        starts.extend(base + 0.15 * rng.normal(size=9) for _ in range(6))
    starts.extend(1.4 * rng.normal(size=9) for _ in range(args.random_starts))

    best_by_class: dict[str, tuple[float, np.ndarray, Point]] = {}
    feasible = 0
    for number, start in enumerate(starts):
        phase1 = minimize(feasibility_loss, start, args=(args.floor,),
                          method="Nelder-Mead",
                          options={"maxiter": args.phase1_iters,
                                   "xatol": 1e-8, "fatol": 1e-14})
        point = build_point(phase1.x, compute_psi=True)
        if point is None or np.min(point.constraints) < args.floor:
            continue
        feasible += 1
        phase2 = minimize(target_loss, phase1.x, args=(args.floor,),
                          method="Nelder-Mead",
                          options={"maxiter": args.phase2_iters,
                                   "xatol": 1e-8, "fatol": 1e-11})
        candidate = build_point(phase2.x, compute_psi=True)
        if candidate is None or np.min(candidate.constraints) < args.floor:
            candidate, final_parameters = point, phase1.x
        else:
            final_parameters = phase2.x
        old = best_by_class.get(candidate.sign_class)
        if old is None or candidate.psi > old[0]:
            best_by_class[candidate.sign_class] = (
                float(candidate.psi), final_parameters.copy(), candidate)
            print_point(f"record start={number}", candidate, final_parameters)
            print(flush=True)

    print("feasible starts:", feasible, "/", len(starts))
    for sign_class, (_, parameters, point) in sorted(best_by_class.items()):
        print_point("FINAL " + sign_class, point, parameters)


if __name__ == "__main__":
    main()
