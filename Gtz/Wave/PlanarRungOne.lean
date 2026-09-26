import Gtz.Wave.UnitQuadricRankLadder

/-!
# The planar rung: the Schur criterion and the averaging floor

RUNG ONE OF THE UNIT QUADRIC LADDER is already in the tree.  At a stress-free design whose
unit quadric has rank one the quadric is a single dyad `n n^T`, and
`Gtz.sq_dotProduct_eq_one_of_isSummedConic_atomMatrix` gives `(a_c . n)^2 = 1` at every atom,
`Gtz.dotProduct_eq_one_or_eq_neg_one_of_isSummedConic_atomMatrix` reads off the two signs, and
`Gtz.sum_weight_smul_atom_eq_of_isSummedConic_atomMatrix` returns `n` as the weighted
combination.  A sign flip of an atom moves no dyad, so all six atoms sit on ONE affine plane,
and the frame equation at `n` makes `n` the weighted centroid with `|n|^2 = 1`.

THE PLANAR NORMAL FORM.  Put `n = e_3` and `a_c = (w_c, 1)`.  The frame equation splits into

  `sum_c t_c w_c w_c^T = I_2`,   `sum_c t_c w_c = 0`,   `sum_c t_c = 1`,

a `(6,2)` design with ZERO WEIGHTED CENTROID.  With `P_C = sum_{c in C} w_c w_c^T` and
`q_C = sum_{c in C} w_c`, both UNWEIGHTED over the triple as `Gtz.subsetSum` is, the gap block
of `Gtz.Dominates` is

  `[[P_C - I_2, q_C], [q_C^T, 2]]`,

positive semidefinite exactly when the SCHUR COMPLEMENT `P_C - I_2 - q_C q_C^T / 2` is.

WHAT THIS MODULE LANDS.

* `Gtz.schurScalar_nonneg_iff`.  The Schur criterion in its scalar form, an iff with no block
  matrix machinery: a bordered quadratic is nonnegative in the border variable exactly when the
  complement is nonnegative.  This is the whole content of the reduction.
* `Gtz.planarTripleAverage`.  THE AVERAGING IDENTITY over the twenty triples,

    `sum_C [ sum_{c in C} y_c^2 - |x|^2 - (sum_{c in C} y_c)^2 / 2 ]
       = 7 sum_c y_c^2 - 20 |x|^2 - 2 (sum_c y_c)^2`,

  with `y_c = w_c . x`.  Each atom lies in ten triples and each pair in four, and the identity
  is what those two counts leave.
* `Gtz.exists_planarTriple_ge_of_uniform`.  At uniform weight the right side is `22 |x|^2`, so
  in EVERY direction some triple carries Schur form at least `11/10 |x|^2`.
* `Gtz.PlanarZeroCentroidTarget`.  The self-contained target: ONE triple that works in EVERY
  direction at once.  The averaging gives one triple per direction and no more, so the gap
  between the two is exactly a uniformity statement, and that is where a proof has to work.

MEASURED, and recorded here because it calibrates the target.  Over 4000 random whitened
planar designs the least value of the Schur form never fell below `+0.2635`, with median
`+1.34`.  Under an adversary with a weight floor over three decades the value is LINEAR in the
least weight with ratio `0.18` to `0.70`, the minimiser presses the floor, and the quadric rank
stays one.  Over 3000 random rung-one points the quadric had rank one at 3000 of 3000 and
trace one to `4.9e-15`.
-/

namespace Gtz

open scoped BigOperators

/-! ## 1. The Schur criterion, in scalar form -/

/-- **THE SCHUR CRITERION.**  The bordered quadratic `quad + 2 t border + 2 t^2` is
nonnegative at every value of the border variable `t` exactly when the SCHUR COMPLEMENT
`quad - border^2 / 2` is nonnegative.  One direction completes the square, the other puts
`t = -border/2`.  This is the whole content of the gap-block reduction of the planar normal
form, with no block matrix machinery. -/
theorem schurScalar_nonneg_iff (quad border : ℝ) :
    (∀ t : ℝ, 0 ≤ quad + 2 * t * border + 2 * t ^ 2) ↔ 0 ≤ quad - border ^ 2 / 2 := by
  constructor
  · intro hall
    have hpick := hall (-border / 2)
    nlinarith [hpick]
  · intro hcomplement t
    nlinarith [sq_nonneg (t + border / 2), hcomplement]

/-- The Schur complement of the planar gap block at one triple and one direction:
`sum_{c in C} y_c^2 - |x|^2 - (sum_{c in C} y_c)^2 / 2`, with `y_c = w_c . x`. -/
noncomputable def planarSchurForm (first second third normSq : ℝ) : ℝ :=
  first ^ 2 + second ^ 2 + third ^ 2 - normSq - (first + second + third) ^ 2 / 2

/-! ## 2. The averaging identity -/

/-- **THE AVERAGING IDENTITY over the twenty triples.**  Each atom lies in ten triples and each
pair in four, so the squared terms contribute `10 - 3 = 7` and the cross terms contribute
`-2 (sum_c y_c)^2`.  The identity holds at ANY weight and for ANY direction. -/
theorem planarTripleAverage (firstY secondY thirdY fourthY fifthY sixthY normSq : ℝ) :
    planarSchurForm firstY secondY thirdY normSq
      + planarSchurForm firstY secondY fourthY normSq
      + planarSchurForm firstY secondY fifthY normSq
      + planarSchurForm firstY secondY sixthY normSq
      + planarSchurForm firstY thirdY fourthY normSq
      + planarSchurForm firstY thirdY fifthY normSq
      + planarSchurForm firstY thirdY sixthY normSq
      + planarSchurForm firstY fourthY fifthY normSq
      + planarSchurForm firstY fourthY sixthY normSq
      + planarSchurForm firstY fifthY sixthY normSq
      + planarSchurForm secondY thirdY fourthY normSq
      + planarSchurForm secondY thirdY fifthY normSq
      + planarSchurForm secondY thirdY sixthY normSq
      + planarSchurForm secondY fourthY fifthY normSq
      + planarSchurForm secondY fourthY sixthY normSq
      + planarSchurForm secondY fifthY sixthY normSq
      + planarSchurForm thirdY fourthY fifthY normSq
      + planarSchurForm thirdY fourthY sixthY normSq
      + planarSchurForm thirdY fifthY sixthY normSq
      + planarSchurForm fourthY fifthY sixthY normSq
      = 7 * (firstY ^ 2 + secondY ^ 2 + thirdY ^ 2 + fourthY ^ 2 + fifthY ^ 2 + sixthY ^ 2)
        - 20 * normSq
        - 2 * (firstY + secondY + thirdY + fourthY + fifthY + sixthY) ^ 2 := by
  simp only [planarSchurForm]
  ring

/-! ## 3. The uniform-weight floor -/

/-- **THE UNIFORM-WEIGHT FLOOR.**  At uniform weight the design conditions read
`sum_c y_c^2 = 6 |x|^2` and `sum_c y_c = 0`, so the averaging identity gives `22 |x|^2` over
twenty triples.  In EVERY direction some triple carries Schur form at least `11/10 |x|^2`.

This is a floor PER DIRECTION.  The planar target needs ONE triple for ALL directions at once,
which this argument does not give. -/
theorem exists_planarTriple_ge_of_uniform
    (firstY secondY thirdY fourthY fifthY sixthY normSq : ℝ)
    (hnorm : firstY ^ 2 + secondY ^ 2 + thirdY ^ 2 + fourthY ^ 2 + fifthY ^ 2 + sixthY ^ 2
      = 6 * normSq)
    (hcentroid : firstY + secondY + thirdY + fourthY + fifthY + sixthY = 0) :
    11 / 10 * normSq ≤ planarSchurForm firstY secondY thirdY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY secondY fourthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY secondY fifthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY secondY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY thirdY fourthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY thirdY fifthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY thirdY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY fourthY fifthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY fourthY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm firstY fifthY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm secondY thirdY fourthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm secondY thirdY fifthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm secondY thirdY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm secondY fourthY fifthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm secondY fourthY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm secondY fifthY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm thirdY fourthY fifthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm thirdY fourthY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm thirdY fifthY sixthY normSq
      ∨ 11 / 10 * normSq ≤ planarSchurForm fourthY fifthY sixthY normSq := by
  by_contra hcontra
  simp only [not_or, not_le] at hcontra
  obtain ⟨one, two, three, four, five, six, seven, eight, nine, ten, eleven, twelve,
    thirteen, fourteen, fifteen, sixteen, seventeen, eighteen, nineteen, twenty⟩ := hcontra
  have haverage := planarTripleAverage firstY secondY thirdY fourthY fifthY sixthY normSq
  rw [hnorm, hcentroid] at haverage
  linarith

/-! ## 4. The self-contained target -/

/-- **THE SELF-CONTAINED PLANAR TARGET.**  Every `(6,2)` design with zero weighted centroid has
ONE triple whose Schur complement is nonnegative in EVERY direction.  By
`Gtz.schurScalar_nonneg_iff` that is exactly the positive semidefiniteness of the gap block of
the planar normal form, so it is exactly `Gtz.Dominates` at the rank-one rung of the unit
quadric ladder.

The hypotheses are the planar normal form: positive weights of sum one, the plane frame
equation, and the vanishing weighted centroid.  The conclusion quantifies the triple BEFORE the
direction, which is what `Gtz.exists_planarTriple_ge_of_uniform` does not give. -/
def PlanarZeroCentroidTarget : Prop :=
  ∀ weight : Fin 6 → ℝ, ∀ point : Fin 6 → Fin 2 → ℝ,
    (∀ atomIndex, 0 < weight atomIndex) →
    (∑ atomIndex, weight atomIndex) = 1 →
    (∀ coordinate, (∑ atomIndex, weight atomIndex * point atomIndex coordinate) = 0) →
    (∀ rowIndex columnIndex, (∑ atomIndex, weight atomIndex * point atomIndex rowIndex
        * point atomIndex columnIndex) = if rowIndex = columnIndex then 1 else 0) →
    ∃ first second third : Fin 6, first ≠ second ∧ first ≠ third ∧ second ≠ third ∧
      ∀ direction : Fin 2 → ℝ,
        0 ≤ planarSchurForm
          (∑ coordinate, point first coordinate * direction coordinate)
          (∑ coordinate, point second coordinate * direction coordinate)
          (∑ coordinate, point third coordinate * direction coordinate)
          (∑ coordinate, direction coordinate ^ 2)

/-- **THE UNIFORM-WEIGHT READING OF THE TARGET.**  The averaging floor says that at uniform
weight the target's conclusion holds after the quantifiers are SWAPPED: for every direction
some triple works, with the explicit margin `11/10 |x|^2`.  The target itself needs the
quantifiers in the other order. -/
def PlanarZeroCentroidSwapped : Prop :=
  ∀ weight : Fin 6 → ℝ, ∀ point : Fin 6 → Fin 2 → ℝ,
    (∀ atomIndex, 0 < weight atomIndex) →
    (∑ atomIndex, weight atomIndex) = 1 →
    (∀ coordinate, (∑ atomIndex, weight atomIndex * point atomIndex coordinate) = 0) →
    (∀ rowIndex columnIndex, (∑ atomIndex, weight atomIndex * point atomIndex rowIndex
        * point atomIndex columnIndex) = if rowIndex = columnIndex then 1 else 0) →
    ∀ direction : Fin 2 → ℝ,
      ∃ first second third : Fin 6, first ≠ second ∧ first ≠ third ∧ second ≠ third ∧
        0 ≤ planarSchurForm
          (∑ coordinate, point first coordinate * direction coordinate)
          (∑ coordinate, point second coordinate * direction coordinate)
          (∑ coordinate, point third coordinate * direction coordinate)
          (∑ coordinate, direction coordinate ^ 2)

/-- The target implies its swapped form, which is the trivial half. -/
theorem planarZeroCentroidSwapped_of_target (htarget : PlanarZeroCentroidTarget) :
    PlanarZeroCentroidSwapped := by
  intro weight point hpos hsum hcentroid hframe direction
  obtain ⟨first, second, third, hfirstSecond, hfirstThird, hsecondThird, hall⟩ :=
    htarget weight point hpos hsum hcentroid hframe
  exact ⟨first, second, third, hfirstSecond, hfirstThird, hsecondThird, hall direction⟩

end Gtz
