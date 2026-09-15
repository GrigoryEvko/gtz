/-
# The collinear tie family and the margin law of `V`

At the uniform weight `1/6` the one-parameter family

    `a_0 = (2, 0, z)`, `a_1 = (1, √3, -z)`, `a_2 = (-1, √3, z)`,
    `a_3 = (0, 0, -l)`, `a_4 = (0, 0, l)`, `a_5 = (0, 0, l)`,
    `z^2 = 2 - 2σ`, `l^2 = 2σ`,

is a weighted `(6,3)` design for every `σ` in `[0, 1]`.  Three atoms lie on one line, and the
three heavy atoms carry a Mercedes figure in the plane orthogonal to it.  The family runs from
the split tie of type C at `σ = 5/6` to the Mercedes-line design at `σ = 1`.

## What the family gives

Every one of the twenty triple determinants is RATIONAL in `σ`, with no surd:

| triple type | count | `det K[T]` |
|---|---|---|
| the light triple `{3,4,5}` | 1 | `(6σ - 1)/216` |
| a candidate, one light atom | 9 | `5(6σ - 5)/216` |
| a two-light triple | 9 | `-(14σ - 5)/216` |
| the heavy triple `{0,1,2}` | 1 | `-25(6σ - 5)/216` |

The four families add to `-7/27`, the landed total.  The light block `P[{3,4,5}]` is
`(σ/3) v vᵀ` with `v = (-1, 1, 1)`, so its spectrum is `(0, 0, σ)` and `μ_3 = σ`.  The light
triple is the strict argmax of the determinant exactly on `σ > 21/26`, which is the floor
`Gtz.exists_eigenvalue_ge_of_det_pos_of_det_compl_le` at equality.  The heavy triple dominates
exactly on `σ ≤ 5/6`, and the nine candidates dominate exactly on `σ ≥ 5/6`.

## The margin law

`Gtz.UniformSecondDeterminantMargin` sharpens `Gtz.UniformSecondDeterminantPositive` (V) from
`0 < D` to the linear floor

    `(5/36) (λ - 2/3) ≤ D_T` at some `T ≠ C1`, for every eigenvalue `λ` of `K[C1]`.

In projection units the floor is `(5/36)(μ_3 - 5/6)`.  The family attains it with equality at
every `σ` in `(5/6, 1]`, so the constant `5/36` is sharp
(`Gtz.collinear_margin_not_improvable`).  The margin law implies V
(`Gtz.uniformSecondDeterminantPositive_of_margin`), because a failing complement supplies an
eigenvalue above `2/3`.

## The candidate cubic on the region of V

Section 7 reads the landed cubic `Gtz.twoOneSum_compl_eq_cubic` in the spectrum `(-a, -b, c)`
of `K[C1]`:

    `Q(a, b, c) = ab(3c - 4/3) + (a + b)((4/3)c - 13/18) + (13/18)c - 5/9`.

On the region of V both bracket coefficients are positive, so `Q` grows in `a` and in `b`.
Two consequences, both proved here.

* `Q ≥ 0` whenever `c ≥ 10/13`, that is `μ_3 ≥ 73/78`.  With
  `Gtz.exists_ne_of_candidate_cubic_pos` this PROVES V above that threshold
  (`Gtz.uniformSecondDeterminant_of_large_eigenvalue`).
* At the lower end `c = 2/3` of the region, `Q ≤ 0` with equality only at `a = b = 1/6`, which
  is the collinear family itself (`Gtz.candidate_cubic_nonpos_at_boundary`).  So the cubic
  route to V is exactly tight at this family and fails immediately off it.

The exact threshold is `Gtz.cubicThreshold`, a ratio that runs over `[2/3, 10/13]`.
-/
import Mathlib
import Gtz.Reduction.UniformTopTwoChain
import Gtz.Reduction.PrincipalMinorsThree

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The atoms, the frame and the design -/

/-- The height of the three heavy atoms above the common line: `z` with `z^2 = 2 - 2σ`. -/
noncomputable def collinearHeight (level : ℝ) : ℝ := Real.sqrt (2 - 2 * level)

/-- The common length of the three light atoms: `l` with `l^2 = 2σ`. -/
noncomputable def collinearDepth (level : ℝ) : ℝ := Real.sqrt (2 * level)

theorem collinearHeight_sq {level : ℝ} (hle : level ≤ 1) :
    collinearHeight level ^ 2 = 2 - 2 * level := by
  rw [collinearHeight, Real.sq_sqrt]
  linarith

theorem collinearDepth_sq {level : ℝ} (hnonneg : 0 ≤ level) :
    collinearDepth level ^ 2 = 2 * level := by
  rw [collinearDepth, Real.sq_sqrt]
  linarith

theorem collinearHeight_nonneg (level : ℝ) : 0 ≤ collinearHeight level :=
  Real.sqrt_nonneg _

theorem collinearDepth_nonneg (level : ℝ) : 0 ≤ collinearDepth level :=
  Real.sqrt_nonneg _

/-- **The atoms of the collinear family.**  Three heavy atoms in a Mercedes figure with a
common height `z`, and three light atoms on the third axis with lengths `±l`. -/
noncomputable def collinearAtom (level : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![2, 0, collinearHeight level],
    ![1, Real.sqrt 3, -collinearHeight level],
    ![-1, Real.sqrt 3, collinearHeight level],
    ![0, 0, -collinearDepth level],
    ![0, 0, collinearDepth level],
    ![0, 0, collinearDepth level]]

theorem collinear_sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := by
  rw [Real.sq_sqrt]; norm_num

/-- **Parseval.**  The six atoms with weight `1/6` each carry the identity, for every `σ` in
`[0, 1]`.  The first two coordinates come from the Mercedes figure, and the third balances the
heavy height against the light depth through `3 z^2 + 3 l^2 = 6`. -/
theorem collinear_isParseval {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    ∑ index : Fin 6, ((1 : ℝ) / 6) • atomMatrix (collinearAtom level index)
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hz := collinearHeight_sq hle
  have hl := collinearDepth_sq hnonneg
  have h3 := collinear_sqrt_three_sq
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul]
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [collinearAtom] <;> nlinarith [hz, hl, h3]

/-- **The collinear family** at level `σ`, a weighted `(6,3)` design at the uniform weight. -/
noncomputable def collinearFamily {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    WeightedDesign 6 3 where
  atom := collinearAtom level
  weight := fun _ => (1 : ℝ) / 6
  weight_pos := fun _ => by norm_num
  weight_sum_one := by rw [Fin.sum_univ_six]; norm_num
  isParseval := collinear_isParseval hnonneg hle

@[simp] theorem collinearFamily_atom {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    (collinearFamily hnonneg hle).atom = collinearAtom level := rfl

@[simp] theorem collinearFamily_weight {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1)
    (index : Fin 6) : (collinearFamily hnonneg hle).weight index = 1 / 6 := rfl

/-- The design is at the uniform weight, in the form the chain consumes. -/
theorem collinearFamily_uniform {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    ∀ index : Fin 6, (collinearFamily hnonneg hle).weight index = 1 / 6 :=
  fun index => collinearFamily_weight hnonneg hle index

/-! ## 2. The chart and the gap in closed form -/

/-- **The heavy-light pairing** `w = z l / 6`.  It is the only entry of the chart that is not
rational in `σ`, and only its square enters a triple determinant. -/
noncomputable def collinearPairing (level : ℝ) : ℝ :=
  collinearHeight level * collinearDepth level / 6

/-- **The square of the pairing is rational**: `w^2 = σ(1 - σ)/9`.  Every triple determinant of
the family is rational in `σ` for this reason. -/
theorem collinearPairing_sq {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    collinearPairing level ^ 2 = level * (1 - level) / 9 := by
  have hz := collinearHeight_sq hle
  have hl := collinearDepth_sq hnonneg
  rw [collinearPairing, div_pow, mul_pow, hz, hl]
  ring

/-- **The gap matrix of the family** in closed form, with the pairing kept symbolic. -/
noncomputable def collinearGapMatrix (level pairing : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![5 / 6 - level / 3, level / 3, -(level / 3), -pairing, pairing, pairing;
     level / 3, 5 / 6 - level / 3, level / 3, pairing, -pairing, -pairing;
     -(level / 3), level / 3, 5 / 6 - level / 3, -pairing, pairing, pairing;
     -pairing, pairing, -pairing, level / 3 - 1 / 6, -(level / 3), -(level / 3);
     pairing, -pairing, pairing, -(level / 3), level / 3 - 1 / 6, level / 3;
     pairing, -pairing, pairing, -(level / 3), level / 3, level / 3 - 1 / 6]

/-- **The gap of the family is the closed form.**  The three heavy diagonals are `5/6 - σ/3`,
the three light diagonals are `σ/3 - 1/6`, the heavy pairings are `±σ/3` in the Mercedes
pattern, the light pairings are `±σ/3`, and every heavy-light pairing is `±w`. -/
theorem collinear_uniformGap {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    uniformGap (collinearFamily hnonneg hle)
      = collinearGapMatrix level (collinearPairing level) := by
  have hz := collinearHeight_sq hle
  have hl := collinearDepth_sq hnonneg
  have h3 := collinear_sqrt_three_sq
  have hsix : Real.sqrt ((1 : ℝ) / 6) * Real.sqrt ((1 : ℝ) / 6) = 1 / 6 :=
    Real.mul_self_sqrt (by norm_num)
  ext rowIndex colIndex
  rw [uniformGap, Matrix.sub_apply, projectionOfDesign_apply, collinearFamily_weight,
    collinearFamily_weight, hsix]
  simp only [collinearFamily_atom, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    dotProduct, Fin.sum_univ_three]
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [collinearAtom, collinearGapMatrix, collinearPairing] <;>
    first
      | ring1
      | linear_combination (1 / 6 : ℝ) * hz
      | linear_combination (-1 / 6 : ℝ) * hz
      | linear_combination (1 / 6 : ℝ) * hl
      | linear_combination (-1 / 6 : ℝ) * hl
      | linear_combination (1 / 6 : ℝ) * h3 + (1 / 6 : ℝ) * hz
      | linear_combination (1 / 6 : ℝ) * h3 - (1 / 6 : ℝ) * hz

/-! ## 3. The twenty triple determinants, rational in the level -/

/-! ### The twenty determinants, one lemma each

The value depends only on the number of light atoms: `0` gives the heavy triple, `3` the light
triple, and `1` and `2` the two mixed families of nine.  Every surd cancels through
`Gtz.collinearPairing_sq`. -/

theorem collinear_det_012 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 1, 2}
      = 125 - 150 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> ring1

theorem collinear_det_013 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 1, 3}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_014 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 1, 4}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_015 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 1, 5}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_023 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 2, 3}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_024 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 2, 4}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_025 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 2, 5}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_034 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 3, 4}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_035 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 3, 5}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_045 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {0, 4, 5}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_123 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {1, 2, 3}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_124 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {1, 2, 4}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_125 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {1, 2, 5}
      = 30 * level - 25 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (-360 : ℝ) * hw

theorem collinear_det_134 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {1, 3, 4}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_135 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {1, 3, 5}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_145 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {1, 4, 5}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_234 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {2, 3, 4}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_235 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {2, 3, 5}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_245 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {2, 4, 5}
      = 5 - 14 * level := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> linear_combination (72 : ℝ) * hw

theorem collinear_det_345 {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) {3, 4, 5}
      = 6 * level - 1 := by
  have hw := collinearPairing_sq hnonneg hle
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons _ (by decide) (by decide) (by decide),
    gapBlock, collinear_uniformGap, Matrix.det_fin_three]
  simp [collinearGapMatrix] <;> ring1

/-! ### The table as one statement -/

/-- The twenty triples, listed. -/
theorem uniformTriples_eq_explicit : uniformTriples =
    ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4},
      {0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5},
      {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by decide

/-- **THE DETERMINANT TABLE.**  Every triple determinant of the family takes one of exactly four
rational values, keyed by the number of light atoms in the triple:

| light atoms | count | `216 · det K[T]` |
|---|---|---|
| `0`, the heavy triple `{0,1,2}` | 1 | `125 - 150σ` |
| `1`, a candidate | 9 | `30σ - 25` |
| `2` | 9 | `5 - 14σ` |
| `3`, the light triple `{3,4,5}` | 1 | `6σ - 1` |

The four families add to `-7/27`, the landed total `Gtz.sum_uniformTripleDet`. -/
theorem collinear_tripleDet_values {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1)
    {T : Finset (Fin 6)} (hT : T.card = 3) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) T = 125 - 150 * level
      ∨ 216 * uniformTripleDet (collinearFamily hnonneg hle) T = 30 * level - 25
      ∨ 216 * uniformTripleDet (collinearFamily hnonneg hle) T = 5 - 14 * level
      ∨ 216 * uniformTripleDet (collinearFamily hnonneg hle) T = 6 * level - 1 := by
  have hmem : T ∈ uniformTriples := mem_uniformTriples.mpr hT
  rw [uniformTriples_eq_explicit] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (collinear_det_012 hnonneg hle)
  · exact Or.inr (Or.inl (collinear_det_013 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_014 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_015 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_023 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_024 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_025 hnonneg hle))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_034 hnonneg hle)))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_035 hnonneg hle)))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_045 hnonneg hle)))
  · exact Or.inr (Or.inl (collinear_det_123 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_124 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_125 hnonneg hle))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_134 hnonneg hle)))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_135 hnonneg hle)))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_145 hnonneg hle)))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_234 hnonneg hle)))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_235 hnonneg hle)))
  · exact Or.inr (Or.inr (Or.inl (collinear_det_245 hnonneg hle)))
  · exact Or.inr (Or.inr (Or.inr (collinear_det_345 hnonneg hle)))

/-! ## 4. Domination, the light eigenvector and the argmax -/

/-- The gap block of the heavy triple, in closed form. -/
theorem collinear_heavyBlock {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    gapBlock (collinearFamily hnonneg hle) ![0, 1, 2]
      = !![5 / 6 - level / 3, level / 3, -(level / 3);
           level / 3, 5 / 6 - level / 3, level / 3;
           -(level / 3), level / 3, 5 / 6 - level / 3] := by
  rw [gapBlock, collinear_uniformGap]
  funext row col
  fin_cases row <;> fin_cases col <;> simp [collinearGapMatrix]

/-- The gap block of the light triple, in closed form. -/
theorem collinear_lightBlock {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    gapBlock (collinearFamily hnonneg hle) ![3, 4, 5]
      = !![level / 3 - 1 / 6, -(level / 3), -(level / 3);
           -(level / 3), level / 3 - 1 / 6, level / 3;
           -(level / 3), level / 3, level / 3 - 1 / 6] := by
  rw [gapBlock, collinear_uniformGap]
  funext row col
  fin_cases row <;> fin_cases col <;> simp [collinearGapMatrix]

/-- The gap block of the candidate `{0,1,3}`, in closed form. -/
theorem collinear_candidateBlock {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    gapBlock (collinearFamily hnonneg hle) ![0, 1, 3]
      = !![5 / 6 - level / 3, level / 3, -collinearPairing level;
           level / 3, 5 / 6 - level / 3, collinearPairing level;
           -collinearPairing level, collinearPairing level, level / 3 - 1 / 6] := by
  rw [gapBlock, collinear_uniformGap]
  funext row col
  fin_cases row <;> fin_cases col <;> simp [collinearGapMatrix]

/-- **The light block is a rank-one dyad.**  `K[{3,4,5}]` sends `(-1, 1, 1)` to
`(σ - 1/6) · (-1, 1, 1)`, so `P[{3,4,5}]` has the largest eigenvalue `σ` and `μ_3 = σ` on the
whole family. -/
theorem collinear_light_eigenvector {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    (gapBlock (collinearFamily hnonneg hle) ![3, 4, 5]) *ᵥ ![-1, 1, 1]
      = (level - 1 / 6) • ![(-1 : ℝ), 1, 1] := by
  rw [collinear_lightBlock]
  funext slot
  fin_cases slot <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The light triple never dominates.**  The probe `(1, 1, 0)` reads `-1/3` on its gap block
at every level, because the two light pairings cancel the two light diagonals. -/
theorem collinear_light_not_dominates {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    ¬ Dominates (collinearFamily hnonneg hle) {3, 4, 5} := by
  rw [dominates_triple_iff_posSemidef_gapBlock_vecCons _ (collinearFamily_uniform hnonneg hle)
    (by decide) (by decide) (by decide), collinear_lightBlock]
  intro hpsd
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
  have hprobe := hpsd.2 ![1, 1, 0]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hprobe
  linarith

/-- **The heavy triple dominates below the tie.**  Its gap block is the Mercedes block
`!![h, e, -e; e, h, e; -e, e, h]` with `h = 5/6 - σ/3` and `e = σ/3`, and its determinant is
`(125 - 150σ)/216`. -/
theorem collinear_heavy_dominates {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1)
    (hfive : level ≤ 5 / 6) : Dominates (collinearFamily hnonneg hle) {0, 1, 2} := by
  rw [dominates_triple_iff_posSemidef_gapBlock_vecCons _ (collinearFamily_uniform hnonneg hle)
    (by decide) (by decide) (by decide), collinear_heavyBlock]
  apply posSemidef_three_of_principalMinors
  · funext row col; fin_cases row <;> fin_cases col <;> norm_num
  all_goals (try simp [Matrix.det_fin_three])
  all_goals nlinarith [hnonneg, hle, hfive]

/-- **A candidate dominates above the tie.**  The block of `{0,1,3}` is
`!![h, e, -w; e, h, w; -w, w, d]`, and its three mixed minors are `5(5 - 4σ)/36`, `(8σ - 5)/36`
twice, and `(30σ - 25)/216`. -/
theorem collinear_candidate_dominates {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1)
    (hfive : 5 / 6 ≤ level) : Dominates (collinearFamily hnonneg hle) {0, 1, 3} := by
  have hw := collinearPairing_sq hnonneg hle
  rw [dominates_triple_iff_posSemidef_gapBlock_vecCons _ (collinearFamily_uniform hnonneg hle)
    (by decide) (by decide) (by decide), collinear_candidateBlock]
  apply posSemidef_three_of_principalMinors
  · funext row col; fin_cases row <;> fin_cases col <;> norm_num
  all_goals (try simp [Matrix.det_fin_three])
  all_goals nlinarith [hw, hnonneg, hle, hfive]

/-- **The heavy triple fails above the tie**, because its determinant turns negative there. -/
theorem collinear_heavy_not_dominates {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1)
    (hfive : 5 / 6 < level) : ¬ Dominates (collinearFamily hnonneg hle) {0, 1, 2} := by
  intro hdom
  have hnn := uniformTripleDet_nonneg_of_dominates _ (collinearFamily_uniform hnonneg hle)
    (by decide) hdom
  have hval := collinear_det_012 hnonneg hle
  linarith

/-- **The complement of the light triple is the heavy triple.** -/
theorem collinear_light_compl : ({3, 4, 5} : Finset (Fin 6))ᶜ = {0, 1, 2} := by decide

/-- **THE LIGHT TRIPLE IS THE ARGMAX** exactly on `σ ≥ 21/26`.  The three competing values are
`125 - 150σ` (the heavy triple, below at `σ ≥ 21/26`), `30σ - 25` (a candidate, below at
`σ ≤ 1`) and `5 - 14σ` (two light atoms, below at `σ ≥ 3/10`).  The threshold `21/26` is the
floor of `Gtz.exists_eigenvalue_ge_of_det_pos_of_det_compl_le` at equality, because `μ_3 = σ`
on the family. -/
theorem collinear_argmax {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1)
    (htwentyone : 21 / 26 ≤ level) :
    ∀ T ∈ uniformTriples, uniformTripleDet (collinearFamily hnonneg hle) T
      ≤ uniformTripleDet (collinearFamily hnonneg hle) {3, 4, 5} := by
  intro T hT
  have hlight := collinear_det_345 hnonneg hle
  rcases collinear_tripleDet_values hnonneg hle (mem_uniformTriples.mp hT) with h | h | h | h <;>
    linarith

/-! ### The values away from the light triple -/

/-- Away from the light triple only three of the four values occur.  This is the form the
sharpness of the margin law consumes. -/
theorem collinear_tripleDet_values_ne_light {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hne : T ≠ {3, 4, 5}) :
    216 * uniformTripleDet (collinearFamily hnonneg hle) T = 125 - 150 * level
      ∨ 216 * uniformTripleDet (collinearFamily hnonneg hle) T = 30 * level - 25
      ∨ 216 * uniformTripleDet (collinearFamily hnonneg hle) T = 5 - 14 * level := by
  have hmem : T ∈ uniformTriples := mem_uniformTriples.mpr hT
  rw [uniformTriples_eq_explicit] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (collinear_det_012 hnonneg hle)
  · exact Or.inr (Or.inl (collinear_det_013 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_014 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_015 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_023 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_024 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_025 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_034 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_035 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_045 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_123 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_124 hnonneg hle))
  · exact Or.inr (Or.inl (collinear_det_125 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_134 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_135 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_145 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_234 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_235 hnonneg hle))
  · exact Or.inr (Or.inr (collinear_det_245 hnonneg hle))
  · exact absurd rfl hne

/-! ## 5. The tie at level `5/6`

At `σ = 5/6` the family is an exact tie, read through the chart: the heavy triple has a positive
semidefinite gap block, and no triple has a positive definite one.  Nineteen triples have a
nonpositive determinant there, and the twentieth, the light triple, is not even positive
semidefinite.

This is `Gtz.IsTie` divided by the chart.  The weak half is landed in the atom space, because
`Gtz.Dominates` is already the atom-space predicate.  The strict half of `Gtz.IsTie` asks for
`¬ (subsetSum D C - 1).PosDef`, and the passage from the chart block to the atom block at the
uniform weight is Sylvester's identity `det (S_C - 1) = 216 det K[C]`, which the tree does not
carry.  The chart form below is the same statement divided by that identity. -/

/-- **The weak half of the tie at `σ = 5/6`**, in the atom space: the heavy triple dominates. -/
theorem collinear_five_sixths_exists_dominating :
    ∃ C : Finset (Fin 6), C.card = 3 ∧
      Dominates (collinearFamily (by norm_num : (0:ℝ) ≤ 5 / 6)
        (by norm_num : (5:ℝ) / 6 ≤ 1)) C :=
  ⟨{0, 1, 2}, by decide, collinear_heavy_dominates _ _ le_rfl⟩

/-- **The strict half of the tie at `σ = 5/6`**, in the chart: no gap block is positive
definite.  Nineteen triples carry a nonpositive determinant and the light triple does not
dominate. -/
theorem collinear_five_sixths_no_posDef (T : Finset (Fin 6)) (hT : T.card = 3) :
    ¬ (gapBlock (collinearFamily (by norm_num : (0:ℝ) ≤ 5 / 6) (by norm_num : (5:ℝ) / 6 ≤ 1))
        (T.orderEmbOfFin hT)).PosDef := by
  intro hpd
  have hdet : 0 < uniformTripleDet
      (collinearFamily (by norm_num : (0:ℝ) ≤ 5 / 6) (by norm_num : (5:ℝ) / 6 ≤ 1)) T := by
    rw [uniformTripleDet_eq_det_gapBlock _ hT]
    exact hpd.det_pos
  have hdom : Dominates
      (collinearFamily (by norm_num : (0:ℝ) ≤ 5 / 6) (by norm_num : (5:ℝ) / 6 ≤ 1)) T :=
    (dominates_iff_posSemidef_gapBlock _
      (collinearFamily_uniform (by norm_num : (0:ℝ) ≤ 5 / 6)
        (by norm_num : (5:ℝ) / 6 ≤ 1)) hT).mpr hpd.posSemidef
  have hmem : T ∈ uniformTriples := mem_uniformTriples.mpr hT
  rw [uniformTriples_eq_explicit] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := collinear_det_012 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_013 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_014 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_015 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_023 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_024 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_025 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_034 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_035 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_045 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_123 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_124 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_125 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_134 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_135 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_145 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_234 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_235 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · have := collinear_det_245 (by norm_num : (0:ℝ) ≤ 5 / 6)
      (by norm_num : (5:ℝ) / 6 ≤ 1)
    linarith
  · exact collinear_light_not_dominates _ _ hdom

/-! ## 6. The margin law of `V` -/

/-- **THE MARGIN LAW.**  A sharpening of `Gtz.UniformSecondDeterminantPositive` from
`0 < D` to a linear floor keyed on the complement of the argmax: at a `TOP1` failure whose
complement also fails, some triple other than `C1` has

    `D_T ≥ -(1/5) · D_{C1^c}`.

In the region of `V` the complement determinant is negative
(`Gtz.uniformTripleDet_compl_neg_of_det_pos_of_not_dominates`), so the floor is positive and
the law implies `V`.

MEASURED, NOT PROVED.  On the region `{TOP1 failure, μ_3 > 5/6}` the SE2 run finds the law with
constant `5/36` in the eigenvalue form `D_{C2} ≥ (5/36)(μ_3 - 5/6)`, exponent one, over 735
endpoints of an adversary and at four depth levels.  The determinant form here is the weaker of
the two, because `-D_{C1^c} = (μ_3 - 5/6) · ∏_{other}(2/3 - λ) ≤ (25/36)(μ_3 - 5/6)`, and it is
the form that needs no eigenvalue.  Both are attained with equality on the collinear family, so
the constant `1/5` cannot be raised (`Gtz.collinear_margin_not_improvable`). -/
def UniformSecondDeterminantMargin : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∀ C1 ∈ uniformTriples,
      (∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1) →
        ¬ Dominates D C1 → ¬ Dominates D C1ᶜ → 0 < uniformTripleDet D C1 →
          ∃ T ∈ uniformTriples, T ≠ C1 ∧
            -(1 / 5) * uniformTripleDet D C1ᶜ ≤ uniformTripleDet D T

/-- **THE MARGIN LAW IMPLIES V.**  In the region of `V` the complement determinant is strictly
negative, so the floor of the margin law is strictly positive. -/
theorem uniformSecondDeterminantPositive_of_margin
    (hmargin : UniformSecondDeterminantMargin) : UniformSecondDeterminantPositive := by
  intro D huniform C1 hC1mem hmax hnot hnotc hpos
  obtain ⟨T, hTmem, hTne, hTle⟩ := hmargin D huniform C1 hC1mem hmax hnot hnotc hpos
  refine ⟨T, hTmem, hTne, ?_⟩
  have hneg := uniformTripleDet_compl_neg_of_det_pos_of_not_dominates D huniform
    (mem_uniformTriples.mp hC1mem) hpos hnot hnotc
  linarith

/-- **THE FAMILY ATTAINS THE FLOOR.**  At every level the candidate `{0,1,3}` sits exactly at
`-(1/5) D_{C1^c}`, because `216 D_{cand} = 30σ - 25` and `216 D_{C1^c} = 125 - 150σ`. -/
theorem collinear_margin_attained {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    uniformTripleDet (collinearFamily hnonneg hle) {0, 1, 3}
      = -(1 / 5) * uniformTripleDet (collinearFamily hnonneg hle)
          (({3, 4, 5} : Finset (Fin 6))ᶜ) := by
  rw [collinear_light_compl]
  have h013 := collinear_det_013 hnonneg hle
  have h012 := collinear_det_012 hnonneg hle
  linarith

/-- **THE FLOOR IS THE MAXIMUM.**  Above the tie no triple other than the light one beats the
floor, so the margin law holds at the family with equality and not with slack. -/
theorem collinear_margin_is_max {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1)
    (hfive : 5 / 6 ≤ level) :
    ∀ T ∈ uniformTriples, T ≠ {3, 4, 5} →
      uniformTripleDet (collinearFamily hnonneg hle) T
        ≤ -(1 / 5) * uniformTripleDet (collinearFamily hnonneg hle)
            (({3, 4, 5} : Finset (Fin 6))ᶜ) := by
  intro T hT hne
  rw [collinear_light_compl]
  have h012 := collinear_det_012 hnonneg hle
  rcases collinear_tripleDet_values_ne_light hnonneg hle (mem_uniformTriples.mp hT) hne with
    h | h | h <;> linarith

/-- **THE CONSTANT `1/5` IS SHARP.**  No constant above `1/5` survives: above the tie every
triple other than the light one sits at or below the floor, and the candidates sit exactly on
it. -/
theorem collinear_margin_not_improvable {factor : ℝ} (hfactor : 1 / 5 < factor) {level : ℝ}
    (hnonneg : 0 ≤ level) (hle : level ≤ 1) (hfive : 5 / 6 < level) :
    ¬ ∀ T ∈ uniformTriples, T ≠ {3, 4, 5} →
        -factor * uniformTripleDet (collinearFamily hnonneg hle)
            (({3, 4, 5} : Finset (Fin 6))ᶜ)
          ≤ uniformTripleDet (collinearFamily hnonneg hle) T := by
  intro hall
  have hone := hall {0, 1, 3} (mem_uniformTriples.mpr (by decide)) (by decide)
  rw [collinear_light_compl] at hone
  have h013 := collinear_det_013 hnonneg hle
  have h012 := collinear_det_012 hnonneg hle
  nlinarith [hone, h013, h012, hfive, hfactor]

/-- **The family satisfies the margin law**, with the candidate `{0,1,3}` as the witness. -/
theorem collinear_margin_holds {level : ℝ} (hnonneg : 0 ≤ level) (hle : level ≤ 1) :
    ∃ T ∈ uniformTriples, T ≠ {3, 4, 5} ∧
      -(1 / 5) * uniformTripleDet (collinearFamily hnonneg hle)
          (({3, 4, 5} : Finset (Fin 6))ᶜ)
        ≤ uniformTripleDet (collinearFamily hnonneg hle) T :=
  ⟨{0, 1, 3}, mem_uniformTriples.mpr (by decide), by decide,
    le_of_eq (collinear_margin_attained hnonneg hle).symm⟩

/-! ## 7. The candidate cubic on the region of `V`

The landed identity `Gtz.twoOneSum_compl_eq_cubic` says that the sum of the nine determinants
of the triples that meet `C1` in one atom is

    `Q = 3 det K[C1] - (4/3) e_2(K[C1]) + (13/18) tr K[C1] - 5/9`,

and `Gtz.exists_ne_of_candidate_cubic_pos` turns `Q > 0` into `V` with no order hypothesis.  In
the spectrum `(-a, -b, c)` of `K[C1]`, with `a, b ≥ 0` at a failure with a positive determinant,

    `Q = ab(3c - 4/3) + (a + b)((4/3)c - 13/18) + (13/18)c - 5/9`.

On the region of `V` the complement `C1^c` fails, so `c > 2/3` and both bracket coefficients are
positive.  `Q` therefore grows in `a` and in `b`, and the two ends of the region are these.

* `c ≥ 10/13`, that is `μ_3 ≥ 73/78`: the constant term is already nonnegative, so `Q ≥ 0` and
  `V` follows.  This is a genuine partial proof of `V`.
* `c = 2/3`, the lower end: `Q = (2/3)ab + (1/6)(a + b) - 2/27 ≤ 0` for `a, b ≤ 1/6`, with
  equality only at `a = b = 1/6`.  That is exactly the collinear family, where `P[C1]` has two
  zero eigenvalues.  So the cubic route is tight at this family and fails off it. -/

/-- A product of two nonpositive reals is nonnegative. -/
theorem mul_nonneg_of_nonpos_of_nonpos {left right : ℝ} (hleft : left ≤ 0) (hright : right ≤ 0) :
    0 ≤ left * right := by
  nlinarith [mul_nonneg (neg_nonneg.mpr hleft) (neg_nonneg.mpr hright)]

/-- **THE CUBIC IS NONNEGATIVE ABOVE `10/13`.**  With two eigenvalues at most zero and one at
least `10/13`, every one of the three brackets of `Q` is nonnegative. -/
theorem candidate_cubic_nonneg_of_eigenvalues {first second third : ℝ} (hfirst : first ≤ 0)
    (hsecond : second ≤ 0) (hthird : 10 / 13 ≤ third) :
    0 ≤ 3 * (first * second * third)
      - 4 / 3 * (first * second + first * third + second * third)
      + 13 / 18 * (first + second + third) - 5 / 9 := by
  have hprod : 0 ≤ first * second := mul_nonneg_of_nonpos_of_nonpos hfirst hsecond
  have hsum : 0 ≤ -(first + second) := by linarith
  nlinarith [mul_nonneg hprod (by linarith : (0:ℝ) ≤ 3 * third - 4 / 3),
    mul_nonneg hsum (by linarith : (0:ℝ) ≤ 4 / 3 * third - 13 / 18)]

/-- The strict form, which the consumer of `Gtz.exists_ne_of_candidate_cubic_pos` needs. -/
theorem candidate_cubic_pos_of_eigenvalues {first second third : ℝ} (hfirst : first ≤ 0)
    (hsecond : second ≤ 0) (hthird : 10 / 13 < third) :
    0 < 3 * (first * second * third)
      - 4 / 3 * (first * second + first * third + second * third)
      + 13 / 18 * (first + second + third) - 5 / 9 := by
  have hprod : 0 ≤ first * second := mul_nonneg_of_nonpos_of_nonpos hfirst hsecond
  have hsum : 0 ≤ -(first + second) := by linarith
  nlinarith [mul_nonneg hprod (by linarith : (0:ℝ) ≤ 3 * third - 4 / 3),
    mul_nonneg hsum (by linarith : (0:ℝ) ≤ 4 / 3 * third - 13 / 18)]

/-- **THE CUBIC IS NONPOSITIVE AT THE LOWER END OF THE REGION.**  At `c = 2/3`, the boundary
where the complement stops dominating, `Q = (2/3)ab + (1/6)(a + b) - 2/27`, whose maximum over
`0 ≤ a, b ≤ 1/6` is zero. -/
theorem candidate_cubic_nonpos_at_boundary {first second : ℝ} (hfirst : -(1 / 6) ≤ first)
    (hfirstle : first ≤ 0) (hsecond : -(1 / 6) ≤ second) (hsecondle : second ≤ 0) :
    3 * (first * second * (2 / 3))
      - 4 / 3 * (first * second + first * (2 / 3) + second * (2 / 3))
      + 13 / 18 * (first + second + 2 / 3) - 5 / 9 ≤ 0 := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 6 + first)
    (by linarith : (0:ℝ) ≤ 1 / 6 + second)]

/-- **THE EQUALITY CASE AT THE LOWER END IS THE COLLINEAR FAMILY.**  At `c = 2/3` the cubic
vanishes exactly at `a = b = 1/6`, that is when `P[C1]` has two zero eigenvalues, which is the
light block of the collinear family. -/
theorem candidate_cubic_eq_zero_at_boundary {first second : ℝ} (hfirst : -(1 / 6) ≤ first)
    (hfirstle : first ≤ 0) (hsecond : -(1 / 6) ≤ second) (hsecondle : second ≤ 0)
    (hzero : 3 * (first * second * (2 / 3))
      - 4 / 3 * (first * second + first * (2 / 3) + second * (2 / 3))
      + 13 / 18 * (first + second + 2 / 3) - 5 / 9 = 0) :
    first = -(1 / 6) ∧ second = -(1 / 6) := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 6 + first)
      (by linarith : (0:ℝ) ≤ 1 / 6 + second)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 6 + first)
      (by linarith : (0:ℝ) ≤ 1 / 6 + second)]

/-- **THE EXACT THRESHOLD.**  The cubic is affine in the largest eigenvalue with a positive
slope, so `Q ≥ 0` holds exactly above one ratio.  The ratio runs over `[2/3, 10/13]` as the two
small eigenvalues run over `[-1/6, 0]`. -/
noncomputable def cubicThreshold (first second : ℝ) : ℝ :=
  (4 / 3 * (first * second) - 13 / 18 * (first + second) + 5 / 9)
    / (3 * (first * second) - 4 / 3 * (first + second) + 13 / 18)

/-- The denominator of the threshold is positive whenever the two small eigenvalues are
nonpositive. -/
theorem cubicThreshold_denom_pos {first second : ℝ} (hfirst : first ≤ 0) (hsecond : second ≤ 0) :
    0 < 3 * (first * second) - 4 / 3 * (first + second) + 13 / 18 := by
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hfirst hsecond]

/-- **THE THRESHOLD DECIDES THE CUBIC.** -/
theorem candidate_cubic_nonneg_iff {first second third : ℝ} (hfirst : first ≤ 0)
    (hsecond : second ≤ 0) :
    0 ≤ 3 * (first * second * third)
        - 4 / 3 * (first * second + first * third + second * third)
        + 13 / 18 * (first + second + third) - 5 / 9
      ↔ cubicThreshold first second ≤ third := by
  have hden := cubicThreshold_denom_pos hfirst hsecond
  rw [cubicThreshold, div_le_iff₀ hden]
  constructor <;> intro h <;> nlinarith [h]

/-- The threshold at the two ends: `2/3` when both small eigenvalues sit at `-1/6`, and `10/13`
when both vanish. -/
theorem cubicThreshold_endpoints :
    cubicThreshold (-(1 / 6)) (-(1 / 6)) = 2 / 3 ∧ cubicThreshold 0 0 = 10 / 13 := by
  constructor <;> rw [cubicThreshold] <;> norm_num

/-- The threshold never leaves `[2/3, 10/13]` on the box of admissible small eigenvalues. -/
theorem cubicThreshold_mem {first second : ℝ} (hfirst : -(1 / 6) ≤ first) (hfirstle : first ≤ 0)
    (hsecond : -(1 / 6) ≤ second) (hsecondle : second ≤ 0) :
    2 / 3 ≤ cubicThreshold first second ∧ cubicThreshold first second ≤ 10 / 13 := by
  have hden := cubicThreshold_denom_pos hfirstle hsecondle
  constructor
  · rw [cubicThreshold, le_div_iff₀ hden]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 6 + first)
      (by linarith : (0:ℝ) ≤ 1 / 6 + second)]
  · rw [cubicThreshold, div_le_iff₀ hden]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hfirstle hsecondle]

/-! ### The design-level consequence: `V` above `μ_3 = 73/78` -/

/-- The three elementary symmetric functions of a function on `Fin 3` do not see the order of
three distinct indices. -/
theorem symmetric_of_three {f : Fin 3 → ℝ} {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    f 0 + f 1 + f 2 = f i + f j + f l
      ∧ f 0 * f 1 * f 2 = f i * f j * f l
      ∧ f 0 * f 1 + f 0 * f 2 + f 1 * f 2 = f i * f j + f i * f l + f j * f l := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
        | exact absurd rfl hij
        | exact absurd rfl hil
        | exact absurd rfl hjl
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring1))

/-- **THE CUBIC OF A BLOCK WITH A LARGE EIGENVALUE IS POSITIVE.**  Two nonpositive eigenvalues
and one above `10/13` give a strictly positive candidate cubic. -/
theorem candidate_cubic_pos_of_spectrum (D : WeightedDesign 6 3) {C : Finset (Fin 6)}
    (hC : C.card = 3) {small another large : Fin 3} (hsa : small ≠ another)
    (hsl : small ≠ large) (hal : another ≠ large)
    (hsmall : (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues small ≤ 0)
    (hanother : (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues another ≤ 0)
    (hlarge : 10 / 13 < (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues large) :
    0 < 3 * (gapBlock D (C.orderEmbOfFin hC)).det
      - 4 / 3 * secondInvariantOfThree (gapBlock D (C.orderEmbOfFin hC))
      + 13 / 18 * (gapBlock D (C.orderEmbOfFin hC)).trace - 5 / 9 := by
  have hdet := det_gapBlock_eq_prod D (C.orderEmbOfFin hC)
  have he2 := secondInvariantOfThree_eq_eigenvalues (gapBlock_isHermitian D (C.orderEmbOfFin hC))
  have htrace : (gapBlock D (C.orderEmbOfFin hC)).trace
      = (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues 0
        + (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues 1
        + (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues 2 := by
    simpa [Fin.sum_univ_three] using
      (gapBlock_isHermitian D (C.orderEmbOfFin hC)).trace_eq_sum_eigenvalues
  obtain ⟨hsum, hprod, hpair⟩ :=
    symmetric_of_three (f := (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues) hsa hsl hal
  rw [hdet, he2, htrace, hsum, hprod, hpair]
  exact candidate_cubic_pos_of_eigenvalues hsmall hanother hlarge

/-- **`V` HOLDS ABOVE `μ_3 = 73/78`.**  At a failing triple with a positive determinant whose
gap block has an eigenvalue above `10/13`, some other triple has a positive determinant.  In
projection units the threshold is `μ_3 > 73/78 = 10/13 + 1/6`.  No hypothesis on the order of
the determinants is necessary, so this is a partial proof of
`Gtz.UniformSecondDeterminantPositive` on the top of its region. -/
theorem uniformSecondDeterminant_of_large_eigenvalue (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hdet : 0 < uniformTripleDet D C) (hnot : ¬ Dominates D C)
    {large : Fin 3}
    (hlarge : 10 / 13 < (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues large) :
    ∃ T ∈ uniformTriples, T ≠ C ∧ 0 < uniformTripleDet D T := by
  obtain ⟨first, second, third, hfs, hft, hst, hfneg, hsneg, -⟩ :=
    (uniformTripleDet_pos_iff_of_not_dominates D huniform hC hnot).mp hdet
  have hlargefirst : large ≠ first := fun hcontra => by rw [hcontra] at hlarge; linarith
  have hlargesecond : large ≠ second := fun hcontra => by rw [hcontra] at hlarge; linarith
  refine exists_ne_of_candidate_cubic_pos D hC ?_
  exact candidate_cubic_pos_of_spectrum D hC hfs (Ne.symm hlargefirst) (Ne.symm hlargesecond)
    hfneg.le hsneg.le hlarge

end Gtz
