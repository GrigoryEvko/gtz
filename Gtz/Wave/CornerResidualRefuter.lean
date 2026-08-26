/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerResidualRestated

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The explicit refuter of the unconditional corner normalizer residual

`Gtz.CornerNormalizerAxisBelowOne` carries no boundary hypothesis and no
primitivity hypothesis.  The landed law
`Gtz.not_cornerNormalizerAxisBelowOne_of_corner_gapScale_le_two` turns one unit
corner of gap scale at most two into a refutation of that predicate.  This file
supplies the design.

## The design

Six atoms in three dimensions, with rational entries and rational weights:

- The corner triple, labels 0, 1 and 2, holds the columns of `1 + (1/2) u uᵀ`
- The three outside atoms are `(6,-6,0)`, `(2,4,-2)` and `(6,0,0)`
- The axis is `u = (1/3, 2/3, 2/3)`, a unit vector
- The gap scale is `5/4`, which is under the wall value two.

The unweighted atom sum of the corner triple is `1 + (5/4) u uᵀ`, because the
three inside atoms are the columns of a square root of that matrix.  The six
weights solve Parseval, they are strictly positive, and they sum to one.

## The normalizer form

The six rank-one atoms of this design span the symmetric three-by-three
matrices, so the normalizer form exists and is unique.
`Gtz.cornerRefuterNormalizer` is that form.  Its axis reading is `8/5`.  The
landed product law `Gtz.corner_gapScale_mul_normalizerAxisReading` gives
`lam * (u . W u) = 2`, and `2 / (5/4) = 8/5`.  The residual asks for a reading
under one, so the residual fails at this design.

## What this does NOT refute

The design is not a boundary system.  The triple `{3,4,5}` dominates STRICTLY
(`Gtz.cornerRefuter_posDef_outside`), so `Gtz.IsTie` fails
(`Gtz.not_isTie_cornerRefuterDesign`).  The conditional residual
`Gtz.CornerNormalizerAxisBelowOneAtBoundary` is untouched by this file, and it
stays the correct target of the corner lane.
-/

namespace Gtz

open Matrix

/-! ## 1. The six atoms, the six weights, the axis and the normalizer -/

/-- The six atoms of the refuter.  Labels 0, 1 and 2 carry the corner triple. -/
noncomputable def cornerRefuterAtom : Fin 6 → (Fin 3 → ℝ) :=
  ![![19 / 18, 1 / 9, 1 / 9],
    ![1 / 9, 11 / 9, 2 / 9],
    ![1 / 9, 2 / 9, 11 / 9],
    ![6, -6, 0],
    ![2, 4, -2],
    ![6, 0, 0]]

/-- The six weights of the refuter.  All six are strictly positive. -/
noncomputable def cornerRefuterWeight : Fin 6 → ℝ :=
  ![2 / 11, 2 / 11, 13 / 22, 1 / 132, 7 / 264, 1 / 88]

/-- The corner axis of the refuter, a unit vector. -/
noncomputable def cornerRefuterAxis : Fin 3 → ℝ := ![1 / 3, 2 / 3, 2 / 3]

/-- The normalizer form of the refuter: the unique symmetric matrix whose
quadratic form reads one at each of the six atoms. -/
noncomputable def cornerRefuterNormalizer : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 36, 539 / 1440, 5453 / 1440;
     539 / 1440, 539 / 720, -(1109 / 1440);
     5453 / 1440, -(1109 / 1440), 161 / 720]

/-! ## 2. The design -/

/-- **THE REFUTER AS A DESIGN.**  Strictly positive weights, weight sum one, and
Parseval. -/
noncomputable def cornerRefuterDesign : WeightedDesign 6 3 where
  atom := cornerRefuterAtom
  weight := cornerRefuterWeight
  weight_pos := by
    intro atomIndex
    fin_cases atomIndex <;> · simp only [cornerRefuterWeight]; norm_num
  weight_sum_one := by
    rw [Fin.sum_univ_six]
    simp only [cornerRefuterWeight, Matrix.cons_val]
    norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
      Fin.sum_univ_six, smul_eq_mul, cornerRefuterAtom, cornerRefuterWeight, Matrix.cons_val]
    fin_cases rowIndex <;> fin_cases colIndex <;> · simp only [Matrix.one_apply]; norm_num

@[simp] theorem cornerRefuterDesign_atom :
    cornerRefuterDesign.atom = cornerRefuterAtom := rfl

@[simp] theorem cornerRefuterDesign_weight :
    cornerRefuterDesign.weight = cornerRefuterWeight := rfl

/-! ## 3. The corner -/

/-- The corner axis is a unit vector. -/
theorem cornerRefuterAxis_unit : cornerRefuterAxis ⬝ᵥ cornerRefuterAxis = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, cornerRefuterAxis, Matrix.cons_val]
  norm_num

/-- **THE TRIPLE `{0,1,2}` IS A CORNER OF GAP SCALE `5/4`.**  The unweighted atom
sum of the three inside atoms is the identity plus a rank-one term along the
axis. -/
theorem cornerRefuter_gap :
    subsetSum cornerRefuterDesign {0, 1, 2} - 1
      = (5 / 4 : ℝ) • atomMatrix cornerRefuterAxis := by
  rw [subsetSum, show ({0, 1, 2} : Finset (Fin 6)) = insert 0 (insert 1 {2}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ext rowIndex colIndex
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, atomMatrix,
    Matrix.vecMulVec_apply, smul_eq_mul, cornerRefuterDesign_atom, cornerRefuterAtom,
    cornerRefuterAxis, Matrix.cons_val]
  fin_cases rowIndex <;> fin_cases colIndex <;> · simp only [Matrix.one_apply]; norm_num

/-! ## 4. The normalizer form -/

/-- **THE NORMALIZER FORM OF THE REFUTER.**  It is symmetric, and its quadratic
form reads one at each of the six atoms. -/
theorem cornerRefuter_isNormalizerForm :
    IsNormalizerForm cornerRefuterDesign cornerRefuterNormalizer := by
  constructor
  · ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;> simp [cornerRefuterNormalizer]
  · intro atomIndex
    simp only [cornerRefuterDesign_atom, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      cornerRefuterNormalizer, cornerRefuterAtom, Matrix.cons_val', Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.of_apply]
    fin_cases atomIndex <;> norm_num

/-- **THE AXIS READING IS `8/5`.**  The landed product law
`Gtz.corner_gapScale_mul_normalizerAxisReading` gives `lam * (u . W u) = 2` at
every corner, and the gap scale here is `5/4`.  The residual asks for a reading
under one. -/
theorem cornerRefuter_axisReading :
    cornerRefuterAxis ⬝ᵥ (cornerRefuterNormalizer *ᵥ cornerRefuterAxis) = 8 / 5 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, cornerRefuterNormalizer,
    cornerRefuterAxis, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.of_apply]
  norm_num

/-! ## 5. The refutation -/

/-- **THE UNCONDITIONAL CORNER NORMALIZER RESIDUAL IS FALSE.**  The design
carries a normalizer form and a unit corner of gap scale `5/4`, which is under
the wall value two. -/
theorem not_cornerNormalizerAxisBelowOne_cornerRefuterDesign :
    ¬ CornerNormalizerAxisBelowOne cornerRefuterDesign :=
  not_cornerNormalizerAxisBelowOne_of_corner_gapScale_le_two cornerRefuterDesign
    cornerRefuter_isNormalizerForm {0, 1, 2} (by decide) cornerRefuterAxis_unit
    cornerRefuter_gap (by norm_num) (by norm_num)

/-- **NO LANE MAY TAKE THE UNCONDITIONAL RESIDUAL AS A `(6,3)` TARGET.**  The
predicate fails at one explicit point of the `(6,3)` cell. -/
theorem not_forall_cornerNormalizerAxisBelowOne_sixThree :
    ¬ ∀ D : WeightedDesign 6 3, CornerNormalizerAxisBelowOne D :=
  fun hall => not_cornerNormalizerAxisBelowOne_cornerRefuterDesign
    (hall cornerRefuterDesign)

/-! ## 6. The refuter is not a boundary system -/

/-- The gap form of the outside triple, as a sum of three squares. -/
theorem cornerRefuter_outside_gap_form (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((subsetSum cornerRefuterDesign {3, 4, 5} - 1) *ᵥ probe)
      = 75 * (probe 0 - (28 / 75) * probe 1 - (4 / 75) * probe 2) ^ 2
        + (3041 / 75) * (probe 1 - (712 / 3041) * probe 2) ^ 2
        + (1715 / 3041) * probe 2 ^ 2 := by
  rw [dominationGap_form,
    show ({3, 4, 5} : Finset (Fin 6)) = insert 3 (insert 4 {5}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cornerRefuterDesign_atom, cornerRefuterAtom, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val]
  ring

/-- **THE OUTSIDE TRIPLE DOMINATES STRICTLY.**  Its gap is positive definite: the
three squares of the form above vanish together only at the zero probe. -/
theorem cornerRefuter_posDef_outside :
    (subsetSum cornerRefuterDesign {3, 4, 5} - 1).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe hne => ?_⟩
  · exact ((Matrix.posSemidef_sum ({3, 4, 5} : Finset (Fin 6)) fun atomIndex _ =>
      posSemidef_atomMatrix (cornerRefuterDesign.atom atomIndex)).1).sub
      Matrix.isHermitian_one
  · rw [star_trivial, cornerRefuter_outside_gap_form]
    by_contra hcon
    rw [not_lt] at hcon
    have hfirst := sq_nonneg (probe 0 - (28 / 75) * probe 1 - (4 / 75) * probe 2)
    have hsecond := sq_nonneg (probe 1 - (712 / 3041) * probe 2)
    have hthird := sq_nonneg (probe 2)
    have hlast : probe 2 = 0 := by
      have hzero : probe 2 ^ 2 = 0 := le_antisymm (by nlinarith) hthird
      exact sq_eq_zero_iff.mp hzero
    have hmid : probe 1 = 0 := by
      have hzero : (probe 1 - (712 / 3041) * probe 2) ^ 2 = 0 :=
        le_antisymm (by nlinarith) hsecond
      have := sq_eq_zero_iff.mp hzero
      rw [hlast] at this
      linarith
    have hhead : probe 0 = 0 := by
      have hzero : (probe 0 - (28 / 75) * probe 1 - (4 / 75) * probe 2) ^ 2 = 0 :=
        le_antisymm (by nlinarith) hfirst
      have := sq_eq_zero_iff.mp hzero
      rw [hlast, hmid] at this
      linarith
    refine hne (funext fun slot => ?_)
    fin_cases slot <;> simpa using ‹_›

/-- **THE REFUTER IS NOT A BOUNDARY SYSTEM.**  A tie has no strictly dominating
triple, and this design has one.  So the refutation above does not reach the
conditional residual `Gtz.CornerNormalizerAxisBelowOneAtBoundary`. -/
theorem not_isTie_cornerRefuterDesign : ¬ IsTie cornerRefuterDesign := fun htie =>
  htie.2 {3, 4, 5} (by decide) cornerRefuter_posDef_outside

end Gtz

