#!/usr/bin/env python3
"""High-precision counterexample to structural-only paired endpoint positivity.

The complement-basis chart enforces Parseval and a corank-one complementary
dominator.  This point also has positive weights, positive moment, all atoms
heavy, all pair minors positive, and an independent strictly failing enemy.

For each of the three natural paired multiplier marginals

  alpha = (1 - t_inside) * t_outside,
  beta  = t_inside * (1 - t_outside),
  tt    = t_inside * t_outside,

we maximize the paired determinant value over the complete `3 x 3`
transportation polytope.  Every vertex is enumerated by its five-edge basic
support and solved at 90 decimal digits.  All three maxima are negative.

The point is not a tie: some mixed determinants are positive.  Thus this is a
counterexample only to the cheap claim that structural disjoint-chart data
alone makes one of the three natural endpoint values positive.  A successful
endpoint sign proof must use the eighteen refusal inequalities.
"""

from __future__ import annotations

import itertools

import mpmath as mp


mp.mp.dps = 90  # comfortably above 256 bits

Z = [
    "3.274061287891896", "-3.5509500723889085",
    "1.5053852251870832", "-0.1130520418523718", "2.3476551325928314",
    "-1.9062221602551608", "-1.4770949641178812", "-2.7478513732930567",
    "0.10059828937661663", "-1.0007849308763235",
    "1.2362332574216983", "0.8756340945997682", "0.4846251056422804",
]
z = [mp.mpf(value) for value in Z]


def diag(values):
    out = mp.zeros(len(values))
    for i, value in enumerate(values):
        out[i, i] = value
    return out


def sigmoid(value):
    return 1 / (1 + mp.exp(-value))


def softmax5(values):
    full = list(values) + [mp.mpf("0")]
    shift = max(full)
    exponentials = [mp.exp(value - shift) for value in full]
    total = sum(exponentials)
    return [value / total for value in exponentials]


def rotation(rotvec):
    theta = mp.sqrt(sum(value * value for value in rotvec))
    axis = [value / theta for value in rotvec]
    x, y, zz = axis
    skew = mp.matrix([[0, -zz, y], [zz, 0, -x], [-y, x, 0]])
    return mp.eye(3) + mp.sin(theta) * skew + (1 - mp.cos(theta)) * (skew * skew)


def sym_function(matrix, function):
    values, vectors = mp.eigsy(matrix)
    return vectors * diag([function(values[i]) for i in range(3)]) * vectors.T, values


def col(matrix, index):
    return mp.matrix([matrix[row, index] for row in range(matrix.rows)])


def outer(vector):
    return vector * vector.T


def dot(left, right):
    return (left.T * right)[0]


ell = [sigmoid(z[0]), sigmoid(z[1])]
frame = rotation(z[2:5])
lmat = frame * diag([ell[0], ell[1], 0]) * frame.T
kmat = mp.eye(3) - lmat
weights = softmax5(z[5:10])
inside_weight = weights[:3]
outside_weight = weights[3:]
moment = kmat - diag(inside_weight)
moment_sqrt, moment_eigenvalues = sym_function(moment, mp.sqrt)
outside_rotation = rotation(z[10:13])
rmat = moment_sqrt * outside_rotation * diag(
    [1 / mp.sqrt(value) for value in outside_weight]
)
hmat, _ = sym_function(kmat, lambda value: 1 / mp.sqrt(value))
atoms = mp.matrix(3, 6)
for index in range(3):
    atoms[:, index] = col(hmat, index)
    atoms[:, 3 + index] = hmat * col(rmat, index)


def gap(labels):
    result = -mp.eye(3)
    for label in labels:
        result += outer(col(atoms, label))
    return result


def pair_minor(first, second):
    left, right = col(atoms, first), col(atoms, second)
    return (dot(left, left) - 1) * (dot(right, right) - 1) - dot(left, right) ** 2


inside = {0, 1, 2}
outside = {3, 4, 5}
inside_gap = gap((0, 1, 2))
enemy_gap = gap((3, 4, 5))
paired_value = mp.matrix(3, 3)
mixed_determinants = []
for row in range(3):
    for column in range(3):
        outside_label = 3 + column
        first = tuple(sorted((inside - {row}) | {outside_label}))
        second = tuple(sorted((outside - {outside_label}) | {row}))
        first_det = mp.det(gap(first))
        second_det = mp.det(gap(second))
        paired_value[row, column] = first_det + second_det
        mixed_determinants.extend([first_det, second_det])


def transportation_max(row_mass, column_mass, value_grid=paired_value):
    """Enumerate every five-edge basic feasible solution at high precision."""
    constraint = mp.matrix(5, 9)
    for row in range(3):
        for column in range(3):
            edge = 3 * row + column
            constraint[row, edge] = 1
            if column < 2:
                constraint[3 + column, edge] = 1
    rhs = mp.matrix(list(row_mass) + list(column_mass[:2]))
    best = None
    best_support = None
    tolerance = mp.mpf("1e-70")
    for support in itertools.combinations(range(9), 5):
        basis = mp.matrix([[constraint[row, edge] for edge in support] for row in range(5)])
        try:
            basis_inverse = basis ** -1
        except (ZeroDivisionError, TypeError):
            continue
        basic = basis_inverse * rhs
        if min(basic) < -tolerance:
            continue
        full = [mp.mpf("0")] * 9
        for local, edge in enumerate(support):
            full[edge] = max(mp.mpf("0"), basic[local])
        # Check the omitted third-column marginal too.
        third_column = sum(full[3 * row + 2] for row in range(3))
        if abs(third_column - column_mass[2]) > tolerance:
            continue
        objective = sum(full[edge] * value_grid[edge // 3, edge % 3] for edge in range(9))
        if best is None or best < objective:
            best = objective
            best_support = tuple(edge for edge, value in enumerate(full) if value > tolerance)
    assert best is not None
    return best, best_support


tau_inside = sum(inside_weight)
tau_outside = sum(outside_weight)
families = {
    "alpha": (
        [(1 - value) * tau_outside for value in inside_weight],
        [value * sum(1 - item for item in inside_weight) for value in outside_weight],
    ),
    "beta": (
        [value * sum(1 - item for item in outside_weight) for value in inside_weight],
        [(1 - value) * tau_inside for value in outside_weight],
    ),
    "tt": (
        [value * tau_outside for value in inside_weight],
        [value * tau_inside for value in outside_weight],
    ),
}

parseval = atoms * diag(weights) * atoms.T
parseval_error = max(
    abs(parseval[row, column] - (1 if row == column else 0))
    for row in range(3) for column in range(3)
)
leverages = [dot(col(atoms, label), col(atoms, label)) for label in range(6)]
pair_minors = [pair_minor(first, second) for first, second in itertools.combinations(range(6), 2)]

print("precision_dps", mp.mp.dps)
print("parseval_error", mp.nstr(parseval_error, 30))
print("weight_min", mp.nstr(min(weights), 30))
print("moment_eigenvalue_min", mp.nstr(min(moment_eigenvalues), 30))
print("leverage_excess_min", mp.nstr(min(leverages) - 1, 30))
print("pair_minor_min", mp.nstr(min(pair_minors), 30))
print("enemy_det", mp.nstr(mp.det(enemy_gap), 30))
print("detR", mp.nstr(mp.det(rmat), 30))
print("mixed_det_max", mp.nstr(max(mixed_determinants), 30))
for name, (rows, columns) in families.items():
    value, support = transportation_max(rows, columns)
    print(name + "_endpoint_max", mp.nstr(value, 30), "support", support)
    assert value < 0

assert parseval_error < mp.mpf("1e-80")
assert min(weights) > mp.mpf("1e-3")
assert min(moment_eigenvalues) > mp.mpf("1e-3")
assert min(leverages) - 1 > mp.mpf("1e-3")
assert min(pair_minors) > mp.mpf("1e-3")
assert abs(mp.det(rmat)) > mp.mpf("1e-3")
assert mp.det(enemy_gap) < -mp.mpf("1e-3")
assert max(mixed_determinants) > 0  # explicitly not a tie

# A second point satisfies the entire first directed refusal family with room,
# yet all three natural paired endpoint maxima remain negative.  Thus even one
# full directed family does not make the cheap paired endpoint sign automatic.
FIRST_FAMILY_Z = [
    "-4.218763196465218", "3.0992272172882873",
    "-0.4197277647956262", "-0.5117372899737429", "0.6152315125116",
    "-1.8542400303076902", "-4.056070811364935", "-2.4310607680039906",
    "-1.3080040488043383", "-1.611160818150403",
    "-1.539726152326148", "0.17434598884212074", "2.908366566541004",
]
first_z = [mp.mpf(value) for value in FIRST_FAMILY_Z]
first_ell = [sigmoid(first_z[0]), sigmoid(first_z[1])]
first_frame = rotation(first_z[2:5])
first_lmat = first_frame * diag([first_ell[0], first_ell[1], 0]) * first_frame.T
first_kmat = mp.eye(3) - first_lmat
first_weights = softmax5(first_z[5:10])
first_inside_weight = first_weights[:3]
first_outside_weight = first_weights[3:]
first_moment = first_kmat - diag(first_inside_weight)
first_moment_sqrt, first_moment_eigenvalues = sym_function(first_moment, mp.sqrt)
first_rotation = rotation(first_z[10:13])
first_rmat = first_moment_sqrt * first_rotation * diag(
    [1 / mp.sqrt(value) for value in first_outside_weight]
)
first_hmat, _ = sym_function(first_kmat, lambda value: 1 / mp.sqrt(value))
first_atoms = mp.matrix(3, 6)
for index in range(3):
    first_atoms[:, index] = col(first_hmat, index)
    first_atoms[:, 3 + index] = first_hmat * col(first_rmat, index)


def first_gap(labels):
    result = -mp.eye(3)
    for label in labels:
        result += outer(col(first_atoms, label))
    return result


first_paired_value = mp.matrix(3, 3)
first_directed = []
first_other = []
for row in range(3):
    for column in range(3):
        outside_label = 3 + column
        first_labels = tuple(sorted((inside - {row}) | {outside_label}))
        second_labels = tuple(sorted((outside - {outside_label}) | {row}))
        first_det = mp.det(first_gap(first_labels))
        second_det = mp.det(first_gap(second_labels))
        first_paired_value[row, column] = first_det + second_det
        first_directed.append(first_det)
        first_other.append(second_det)

first_tau_inside = sum(first_inside_weight)
first_tau_outside = sum(first_outside_weight)
first_families = {
    "alpha": (
        [(1 - value) * first_tau_outside for value in first_inside_weight],
        [value * sum(1 - item for item in first_inside_weight)
         for value in first_outside_weight],
    ),
    "beta": (
        [value * sum(1 - item for item in first_outside_weight)
         for value in first_inside_weight],
        [(1 - value) * first_tau_inside for value in first_outside_weight],
    ),
    "tt": (
        [value * first_tau_outside for value in first_inside_weight],
        [value * first_tau_inside for value in first_outside_weight],
    ),
}
first_parseval = first_atoms * diag(first_weights) * first_atoms.T
first_parseval_error = max(
    abs(first_parseval[row, column] - (1 if row == column else 0))
    for row in range(3) for column in range(3)
)
first_leverages = [dot(col(first_atoms, label), col(first_atoms, label)) for label in range(6)]
first_pair_minors = []
for left, right in itertools.combinations(range(6), 2):
    a, b = col(first_atoms, left), col(first_atoms, right)
    first_pair_minors.append((dot(a, a) - 1) * (dot(b, b) - 1) - dot(a, b) ** 2)

print("first_family_parseval_error", mp.nstr(first_parseval_error, 30))
print("first_family_weight_min", mp.nstr(min(first_weights), 30))
print("first_family_moment_min", mp.nstr(min(first_moment_eigenvalues), 30))
print("first_family_leverage_excess_min", mp.nstr(min(first_leverages) - 1, 30))
print("first_family_pair_minor_min", mp.nstr(min(first_pair_minors), 30))
print("first_family_enemy_det", mp.nstr(mp.det(first_gap((3, 4, 5))), 30))
print("first_directed_det_max", mp.nstr(max(first_directed), 30))
print("other_directed_det_max", mp.nstr(max(first_other), 30))
for name, (rows, columns) in first_families.items():
    value, support = transportation_max(rows, columns, first_paired_value)
    print("first_family_" + name + "_endpoint_max", mp.nstr(value, 30), "support", support)
    assert value < 0
assert first_parseval_error < mp.mpf("1e-80")
assert min(first_weights) > mp.mpf("1e-3")
assert min(first_moment_eigenvalues) > mp.mpf("1e-3")
assert min(first_leverages) - 1 > mp.mpf("1e-3")
assert min(first_pair_minors) > mp.mpf("1e-3")
assert abs(mp.det(first_rmat)) > mp.mpf("1e-3")
assert mp.det(first_gap((3, 4, 5))) < -mp.mpf("1e-3")
assert max(first_directed) < -mp.mpf("1e-3")
assert max(first_other) > 0  # not a tie; the second family fails
print("VERIFIED")
