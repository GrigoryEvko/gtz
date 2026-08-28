#!/usr/bin/env python3
"""Reconstruct and audit the proposed sqrt(85) uniform-slice projector.

The input is only the diagonal and the fifteen squared magnitudes reported for
the three two-atom classes L,H,M.  Vertex switching fixes the five signs in row
zero, leaving ten signs.  We enumerate all 2^10 patterns at 100 decimal digits,
keep the idempotents, and print their triple least-eigenvalue census and pair
minor floor.

This is a measurement/audit script, not a global optimality proof.
"""

from __future__ import annotations

import itertools

import mpmath as mp


mp.mp.dps = 100
ROOT85 = mp.sqrt(85)
FSTAR = mp.mpf("0.5") - 3 / ROOT85
CLASSES = "LLHHMM"
DIAGONAL = (
    [mp.mpf("0.5") - 6 / (5 * ROOT85)] * 2
    + [mp.mpf("0.5") + 6 / (5 * ROOT85)] * 2
    + [mp.mpf("0.5")] * 2
)


def magnitude(left: int, right: int) -> mp.mpf:
    first, second = CLASSES[left], CLASSES[right]
    if first == second and first in "LH":
        return 7 / (10 * ROOT85)
    if first == second == "M":
        return 1 / (2 * ROOT85)
    if {first, second} == {"L", "H"}:
        return 21 / (10 * ROOT85)
    return mp.sqrt(mp.mpf(21) / 340)


FREE_EDGES = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]


def candidate(bits: int) -> mp.matrix:
    projector = mp.matrix(6)
    for index in range(6):
        projector[index, index] = DIAGONAL[index]
    for index in range(1, 6):
        projector[0, index] = projector[index, 0] = magnitude(0, index)
    for bit, (left, right) in enumerate(FREE_EDGES):
        sign = 1 if (bits >> bit) & 1 else -1
        projector[left, right] = projector[right, left] = sign * magnitude(left, right)
    return projector


def max_entry(matrix: mp.matrix) -> mp.mpf:
    return max(abs(matrix[i, j]) for i in range(matrix.rows) for j in range(matrix.cols))


def kkt_projector() -> mp.matrix:
    """The signed projector in the label order of Claude's KKT file.

    The class order is L,H,M,H,M,L.  Every entry is the exact radical reported
    in ``uni_exact.txt``; the decimal file is used only as an independent
    referee for this reconstruction.
    """
    a = mp.mpf("0.5") - 6 / (5 * ROOT85)
    b = mp.mpf("0.5") + 6 / (5 * ROOT85)
    x = 7 / (10 * ROOT85)
    y = 21 / (10 * ROOT85)
    z = mp.sqrt(mp.mpf(21) / 340)
    w = 1 / (2 * ROOT85)
    return mp.matrix([
        [a,  y, -z, -y,  z,  x],
        [y,  b, -z, -x, -z, -y],
        [-z, -z, mp.mpf("0.5"), -z, -w, -z],
        [-y, -x, -z,  b, -z,  y],
        [z, -z, -w, -z, mp.mpf("0.5"), z],
        [x, -y, -z,  y,  z,  a],
    ])


def audit_rational_kkt() -> None:
    """Verify the rational ten-active KKT certificate numerically at 100 dps.

    For a rank-three projector, the tangent stationarity of a symmetric
    ambient subgradient ``G`` is ``(I-P) G P = 0`` (equivalently ``[P,G]=0``).
    The active eigenvectors are recomputed from the exact radical projector;
    no decimal eigenvector from the source file is trusted.
    """
    projector = kkt_projector()
    active_weights = {
        (0, 1, 2): mp.mpf(213) / 3570,
        (0, 1, 3): mp.mpf(335) / 3570,
        (0, 3, 4): mp.mpf(213) / 3570,
        (1, 2, 3): mp.mpf(689) / 3570,
        (1, 2, 4): mp.mpf(335) / 3570,
        (1, 3, 4): mp.mpf(689) / 3570,
        (1, 3, 5): mp.mpf(335) / 3570,
        (1, 4, 5): mp.mpf(213) / 3570,
        (2, 3, 4): mp.mpf(335) / 3570,
        (2, 3, 5): mp.mpf(213) / 3570,
    }
    multiplier_sum = sum(active_weights.values())
    assert abs(multiplier_sum - 1) < mp.mpf("1e-95")
    gradient = mp.matrix(6)
    active_error = mp.mpf("0")
    for triple, multiplier in active_weights.items():
        block = mp.matrix([[projector[i, j] for j in triple] for i in triple])
        values, vectors = mp.eigsy(block)
        active_error = max(active_error, abs(values[0] - FSTAR))
        lifted = mp.matrix(6, 1)
        for local, label in enumerate(triple):
            lifted[label] = vectors[local, 0]
        gradient += multiplier * (lifted * lifted.T)
    tangent = (mp.eye(6) - projector) * gradient * projector
    commutator = projector * gradient - gradient * projector
    print("\nrational KKT audit")
    print("KKT projector idempotence:",
          mp.nstr(max_entry(projector * projector - projector), 30))
    print("KKT multiplier sum:", mp.nstr(multiplier_sum, 30))
    print("KKT active eigenvalue error:", mp.nstr(active_error, 30))
    print("KKT tangent residual:", mp.nstr(max_entry(tangent), 30))
    print("KKT commutator residual:", mp.nstr(max_entry(commutator), 30))
    assert max_entry(projector * projector - projector) < mp.mpf("1e-90")
    assert active_error < mp.mpf("1e-90")
    assert max_entry(tangent) < mp.mpf("1e-90")
    assert max_entry(commutator) < mp.mpf("1e-90")


def audit_pair_minor_matrix(projector: mp.matrix) -> None:
    """Audit the squared-Gram/rank-one pair-minor decomposition."""
    gram = 6 * projector
    leverage = mp.matrix([gram[i, i] for i in range(6)])
    excess = leverage - mp.matrix([1] * 6)
    squared = mp.matrix([[gram[i, j] ** 2 for j in range(6)] for i in range(6)])
    pair_grid = excess * excess.T - squared
    inverse_norm = (excess.T * (squared ** -1) * excess)[0]
    row_errors = []
    for i in range(6):
        off_sum = sum(pair_grid[i, j] for j in range(6) if j != i)
        row_errors.append(abs(off_sum - (8 * excess[i] - 5)))
    print("\npair-minor matrix audit")
    print("inverse excess norm:", mp.nstr(inverse_norm, 30))
    print("four-thirds slack:", mp.nstr(inverse_norm - mp.mpf(4) / 3, 30))
    print("det(-pair grid):", mp.nstr(mp.det(-pair_grid), 30))
    print("uniform row-law error:", mp.nstr(max(row_errors), 30))
    assert inverse_norm >= mp.mpf(4) / 3
    assert mp.det(-pair_grid) < 0
    assert max(row_errors) < mp.mpf("1e-90")


def main() -> None:
    survivors: list[tuple[int, mp.matrix]] = []
    records: list[tuple[mp.mpf, int]] = []
    for bits in range(1 << len(FREE_EDGES)):
        projector = candidate(bits)
        error = max_entry(projector * projector - projector)
        records.append((error, bits))
        if error < mp.mpf("1e-80"):
            survivors.append((bits, projector))
    records.sort()
    print("best switching classes:")
    for error, bits in records[:6]:
        print(f"  bits={bits:4d}  error={mp.nstr(error, 24)}")
    assert [bits for bits, _ in survivors] == [732, 828]

    bits, projector = survivors[0]
    print(f"\nusing gauge representative {bits}")
    print("idempotence error:", mp.nstr(max_entry(projector * projector - projector), 30))
    print("trace:", mp.nstr(sum(projector[i, i] for i in range(6)), 30))

    pair_minimum = mp.inf
    for left, right in itertools.combinations(range(6), 2):
        minor = ((6 * projector[left, left] - 1) * (6 * projector[right, right] - 1)
                 - 36 * projector[left, right] ** 2)
        pair_minimum = min(pair_minimum, minor)
    print("pair-minor floor:", mp.nstr(pair_minimum, 30))

    census: dict[str, list[mp.mpf]] = {}
    active: list[tuple[int, int, int]] = []
    for triple in itertools.combinations(range(6), 3):
        block = mp.matrix([[projector[i, j] for j in triple] for i in triple])
        eigenvalues = sorted(mp.eigsy(block, eigvals_only=True))
        least = eigenvalues[0]
        key = "".join(CLASSES[i] for i in triple)
        census.setdefault(key, []).append(least)
        if abs(least - FSTAR) < mp.mpf("1e-70"):
            active.append(tuple(index + 1 for index in triple))
    print("F*:", mp.nstr(FSTAR, 30))
    print("active triples:", active)
    print("active count:", len(active))
    print("inactive least-eigenvalue census:")
    for key, values in sorted(census.items()):
        rendered = sorted({mp.nstr(value, 28) for value in values})
        print(f"  {key}: {rendered}")
    claimed_inactive = FSTAR - 1 / mp.sqrt(340)
    all_inactive = [
        least
        for values in census.values()
        for least in values
        if abs(least - FSTAR) >= mp.mpf("1e-70")
    ]
    matches = sum(abs(value - claimed_inactive) < mp.mpf("1e-70") for value in all_inactive)
    print("inactive values equal to F* - 1/sqrt(340):", matches, "of", len(all_inactive))
    audit_pair_minor_matrix(projector)
    audit_rational_kkt()


if __name__ == "__main__":
    main()
