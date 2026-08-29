#!/usr/bin/env python3
"""100-digit verification of the variance-floor counterexample.

The Float64 optimizer found a classified (2,2,1) spike boundary where the
universal same-class variance floors do not imply V > 2-3*sigma.  Rebuild the
rank-two class frame from the class weights, then solve exactly (to working
precision) the two cross-Parseval equations and the three active triple
determinants W, (0,2,3), and (0,3,4).  All remaining signs are checked from
principal minors rather than floating eigenvalues.
"""

from __future__ import annotations

import mpmath as mp


mp.mp.dps = 110


def det3(matrix: list[list[mp.mpf]]) -> mp.mpf:
    a, b, c = matrix[0]
    d, e, f = matrix[1]
    g, h, i = matrix[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def main() -> None:
    # Exact decimal inputs from the Float64 search.  The final weight is
    # reconstructed from the simplex equation rather than trusted from the
    # rounded search record.
    weight_text = [
        "0.18437981380420626",
        "0.1042790592944603",
        "0.03412843916006678",
        "0.5666268639319915",
    ]
    weights = [mp.mpf(value) for value in weight_text]
    weights.append(1 - sum(weights))
    initial = [mp.mpf(value) for value in [
        "0.16417794921559603",
        "0.4183966806973476",
        "-2.068251309382841",
        "0.3313299008345356",
        "-1.3676632554080417",
    ]]

    classes = [[0], [1, 2], [3, 4]]
    class_of = [0, 1, 1, 2, 2]
    totals = [sum(weights[index] for index in group) for group in classes]
    excess = [(1 / total - 1) / 2 for total in totals]
    leverage = [value + 1 for value in excess]

    # Orientation read from the saved plane frame: c01>0, c02<0, c12>0.
    c01 = mp.sqrt(excess[0] * excess[1])
    c02 = -mp.sqrt(excess[0] * excess[2])
    c12 = mp.sqrt(excess[1] * excess[2])
    pair = [[leverage[0], c01, c02],
            [c01, leverage[1], c12],
            [c02, c12, leverage[2]]]

    x0 = [mp.sqrt(leverage[0]), mp.mpf("0")]
    x1_first = c01 / x0[0]
    x1 = [x1_first, mp.sqrt(leverage[1] - x1_first**2)]
    x2_first = c02 / x0[0]
    x2 = [x2_first, (c12 - x1[0] * x2_first) / x1[1]]
    plane = [x0, x1, x1, x2, x2]

    def dot(left: list[mp.mpf], right: list[mp.mpf]) -> mp.mpf:
        return sum(a * b for a, b in zip(left, right))

    def triple_det(reading: list[mp.mpf], triple: tuple[int, int, int]) -> mp.mpf:
        gap = []
        for i in triple:
            row = []
            for j in triple:
                value = dot(plane[i], plane[j]) + reading[i] * reading[j]
                if i == j:
                    value -= 1
                row.append(value)
            gap.append(row)
        return det3(gap)

    def equations(s0: mp.mpf, s1: mp.mpf, s2: mp.mpf, s3: mp.mpf, s4: mp.mpf):
        reading = [s0, s1, s2, s3, s4]
        cross0 = sum(weights[i] * reading[i] * plane[i][0] for i in range(5))
        cross1 = sum(weights[i] * reading[i] * plane[i][1] for i in range(5))
        return (
            cross0,
            cross1,
            triple_det(reading, (0, 1, 2)),
            triple_det(reading, (0, 2, 3)),
            triple_det(reading, (0, 3, 4)),
        )

    solved = list(mp.findroot(equations, tuple(initial), tol=mp.mpf("1e-95"),
                              maxsteps=100, solver="mdnewton"))
    residual = max(abs(value) for value in equations(*solved))

    pair_minors = {}
    for i in range(5):
        for j in range(i + 1, 5):
            diagonal_i = leverage[class_of[i]] + solved[i] ** 2 - 1
            diagonal_j = leverage[class_of[j]] + solved[j] ** 2 - 1
            off = pair[class_of[i]][class_of[j]] + solved[i] * solved[j]
            pair_minors[(i, j)] = diagonal_i * diagonal_j - off**2

    triples = [(i, j, k) for i in range(5) for j in range(i + 1, 5)
               for k in range(j + 1, 5)]
    determinants = {triple: triple_det(solved, triple) for triple in triples}
    energy = sum(weights[i] * solved[i] ** 2 for i in range(5))
    sigma = 1 - energy
    variance_floor = sum(
        2 * weights[group[0]] * weights[group[1]]
        / sum(weights[index] for index in group)
        for group in classes if len(group) == 2
    )
    floor_violation = 2 - 3 * sigma - variance_floor
    actual_variance = sum(
        sum(weights[index] * solved[index] ** 2 for index in group)
        - sum(weights[index] * solved[index] for index in group) ** 2
          / sum(weights[index] for index in group)
        for group in classes
    )
    amplitude = (energy - actual_variance) / 2
    amplitude_slack = sigma - mp.mpf("0.5") - amplitude

    # The plane Parseval law follows from the reconstructed class frame.
    plane_parseval = [[sum(totals[c] * [x0, x1, x2][c][a]
                                      * [x0, x1, x2][c][b]
                                      for c in range(3))
                       for b in range(2)] for a in range(2)]
    plane_error = max(abs(plane_parseval[a][b] - (1 if a == b else 0))
                      for a in range(2) for b in range(2))

    print("equation residual", mp.nstr(residual, 18))
    print("plane Parseval error", mp.nstr(plane_error, 18))
    print("minimum pair minor", mp.nstr(min(pair_minors.values()), 18))
    print("largest nonactive triple determinant",
          mp.nstr(max(value for triple, value in determinants.items()
                      if triple not in {(0, 1, 2), (0, 2, 3), (0, 3, 4)}), 18))
    print("enemy determinant", mp.nstr(determinants[(0, 1, 4)], 18))
    print("sigma", mp.nstr(sigma, 18))
    print("variance floor", mp.nstr(variance_floor, 18))
    print("floor violation", mp.nstr(floor_violation, 18))
    print("actual variance", mp.nstr(actual_variance, 18))
    print("amplitude margin", mp.nstr(amplitude_slack, 18))
    print("readings", [mp.nstr(value, 20) for value in solved])
    print("triple determinants")
    for triple in triples:
        print(" ", triple, mp.nstr(determinants[triple], 15))

    # A second witness refutes the stronger claim that strict pair minors plus
    # W-weakness already imply the amplitude window.  Keep s2,s3 fixed and
    # polish s0,s1,s4 against cross Parseval and det(W)=0.
    pair_initial = [mp.mpf(value) for value in [
        "0.567252915666254",
        "-1.2127833640617538",
        "0.9766443070711371",
        "0.43294677637183776",
        "-1.0780829380123107",
    ]]

    def pair_equations(s0: mp.mpf, s1: mp.mpf, s4: mp.mpf):
        candidate = [s0, s1, pair_initial[2], pair_initial[3], s4]
        return (
            sum(weights[i] * candidate[i] * plane[i][0] for i in range(5)),
            sum(weights[i] * candidate[i] * plane[i][1] for i in range(5)),
            triple_det(candidate, (0, 1, 2)),
        )

    polished_three = mp.findroot(
        pair_equations,
        (pair_initial[0], pair_initial[1], pair_initial[4]),
        tol=mp.mpf("1e-95"),
        maxsteps=100,
        solver="mdnewton",
    )
    pair_solved = [polished_three[0], polished_three[1], pair_initial[2],
                   pair_initial[3], polished_three[2]]
    pair_residual = max(abs(value) for value in pair_equations(*polished_three))
    strict_pair_minors = {}
    for i in range(5):
        for j in range(i + 1, 5):
            diagonal_i = leverage[class_of[i]] + pair_solved[i] ** 2 - 1
            diagonal_j = leverage[class_of[j]] + pair_solved[j] ** 2 - 1
            off = pair[class_of[i]][class_of[j]] + pair_solved[i] * pair_solved[j]
            strict_pair_minors[(i, j)] = diagonal_i * diagonal_j - off**2
    pair_determinants = {triple: triple_det(pair_solved, triple) for triple in triples}
    pair_energy = sum(weights[i] * pair_solved[i] ** 2 for i in range(5))
    pair_sigma = 1 - pair_energy
    pair_variance = sum(
        sum(weights[index] * pair_solved[index] ** 2 for index in group)
        - sum(weights[index] * pair_solved[index] for index in group) ** 2
          / sum(weights[index] for index in group)
        for group in classes
    )
    pair_amplitude = (pair_energy - pair_variance) / 2
    pair_violation = pair_amplitude - (pair_sigma - mp.mpf("0.5"))
    print("\nstrict pair + W witness")
    print("equation residual", mp.nstr(pair_residual, 18))
    print("minimum pair minor", mp.nstr(min(strict_pair_minors.values()), 18))
    print("sigma", mp.nstr(pair_sigma, 18))
    print("amplitude violation", mp.nstr(pair_violation, 18))
    print("largest omitted triple determinant",
          mp.nstr(max(value for triple, value in pair_determinants.items()
                      if triple != (0, 1, 2)), 18))
    print("readings", [mp.nstr(value, 20) for value in pair_solved])


if __name__ == "__main__":
    main()
