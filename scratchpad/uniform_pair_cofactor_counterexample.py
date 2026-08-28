#!/usr/bin/env python3
"""Exact rational counterexample to the cheap five-cofactor sign route.

The conjectured implication was:

  rank-three projector + strict uniform pair minors + all five-set gaps PD
    ==> every 5 x 5 principal cofactor of ``-pairGapMinorGrid`` is negative.

The projector below is the graph projector of a rational 3 x 3 matrix.  Hence
all decisions are exact rational arithmetic.  It satisfies the antecedent, but
the cofactor obtained by deleting label 4 is positive.  This does *not* refute
GTZ: the point has strictly dominating triples.  It only shows that five-set
positivity and the pair family do not determine the cofactor signs; mixed
triple-refusal information is essential.
"""

from __future__ import annotations

import sympy as sp


def main() -> None:
    z = sp.Matrix(
        [
            [sp.Rational(404507377453, 250000000000),
             sp.Rational(809016173641, 500000000000),
             sp.Rational(-99999600237, 100000000000)],
            [sp.Rational(57863323659, 31250000000),
             sp.Rational(2996000702619, 1000000000000),
             sp.Rational(-187249577441, 62500000000)],
            [sp.Rational(-809016350563, 500000000000),
             sp.Rational(-999998960227, 1000000000000),
             sp.Rational(1618030707951, 1000000000000)],
        ]
    )
    chart = sp.eye(3).col_join(z)
    projector = chart * (chart.T * chart).inv() * chart.T
    assert projector * projector == projector
    assert sp.trace(projector) == 3

    gram = 6 * projector
    leverage = [gram[i, i] for i in range(6)]
    excess = sp.Matrix([value - 1 for value in leverage])
    squared_gram = gram.applyfunc(lambda value: value**2)
    pair_grid = excess * excess.T - squared_gram
    off_diagonal = [pair_grid[i, j] for i in range(6) for j in range(i + 1, 6)]

    # For a uniform design, deleting i gives gap 5 I - g_i g_i^T, so the
    # smallest five-set eigenvalue is exactly 5 - leverage_i.
    five_set_floor = 5 - max(leverage)
    deleted = [0, 1, 2, 3, 5]
    positive_cofactor = (-pair_grid).extract(deleted, deleted).det()
    negative_direction = squared_gram.inv() * excess
    positive_direction = negative_direction.applyfunc(abs)
    canonical_form = (negative_direction.T * (-pair_grid) * negative_direction)[0]
    positive_cone_form = (positive_direction.T * (-pair_grid) * positive_direction)[0]
    negative_rows = [
        i for i in range(6)
        if positive_direction[i] > 0 and ((-pair_grid) * positive_direction)[i] < 0
    ]

    assert min(off_diagonal) > 0
    assert five_set_floor > 0
    assert squared_gram.det() > 0
    assert positive_cofactor > 0
    assert canonical_form < 0
    assert positive_cone_form < 0
    assert negative_rows

    print("minimum pair minor:", sp.N(min(off_diagonal), 40))
    print("minimum five-set eigenvalue:", sp.N(five_set_floor, 40))
    print("det(squared Gram):", sp.N(squared_gram.det(), 40))
    print("cofactor deleting label 4:", sp.N(positive_cofactor, 40))
    print("canonical negative form:", sp.N(canonical_form, 40))
    print("absolute-direction form:", sp.N(positive_cone_form, 40))
    print("positive coordinates with negative image:", negative_rows)
    print("exact cofactor numerator digits:", len(str(sp.numer(positive_cofactor))))
    print("exact cofactor denominator digits:", len(str(sp.denom(positive_cofactor))))


if __name__ == "__main__":
    main()
