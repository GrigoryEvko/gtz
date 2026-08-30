/-
# The two outside readings, and the exact one-atom no-go

The centered balance of `FourTotalBlockInverseBalance` does more than give a
nonpositive product.  Positive weights make the two outside readings cross the
unit shell together:

```
  q_x < 1  iff  1 < q_y,
  q_x = 1  iff  q_y = 1.
```

Both outside atoms are therefore load-bearing.  This module also closes the
tempting one-atom shortcut by an exact rational witness.  For the regular
tetrahedral block `B = 3I`, the heavy atom `x=(3/2,0,0)` is nonparallel to all
four tetrahedral atoms and has `q_x=3/4<1`, but every one of the six exchange
triple gaps has negative determinant.  Thus no theorem using only one outside
atom and `q<1` can produce a strict exchange triple.
-/
import Gtz.Wave.FourTotalBlockInverseBalance

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. The exact two-atom dichotomy -/

/-- The first outside reading is below one exactly when the second is above
one.  This is the strict form of the weighted seesaw. -/
theorem two_compl_fourBlock_invReading_lt_one_iff_one_lt_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    D.atom outsideFirst
          ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideFirst) < 1
      ↔ 1 < D.atom outsideSecond
          ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideSecond) := by
  have hunit : IsUnit (subsetSum D F - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos)
  have heraseZero := fourBlock_erase_gapDet_eq_zero_of_isTie
    D htie F hcard hall
  have hbalance := two_compl_fourBlock_invReading_balance
    D F hcard hunit heraseZero houtside hdistinct
  constructor <;> intro hstrict <;>
    nlinarith [D.weight_pos outsideFirst, D.weight_pos outsideSecond]

/-- The two outside readings hit the inverse unit shell simultaneously. -/
theorem two_compl_fourBlock_invReading_eq_one_iff_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    D.atom outsideFirst
          ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideFirst) = 1
      ↔ D.atom outsideSecond
          ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideSecond) = 1 := by
  have hunit : IsUnit (subsetSum D F - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos)
  have heraseZero := fourBlock_erase_gapDet_eq_zero_of_isTie
    D htie F hcard hall
  have hbalance := two_compl_fourBlock_invReading_balance
    D F hcard hunit heraseZero houtside hdistinct
  constructor <;> intro hone <;>
    nlinarith [D.weight_pos outsideFirst, D.weight_pos outsideSecond]

/-! ## 2. Exact rational refutation of the one-atom jaw -/

/-- The heavy rational atom used against the one-atom shortcut. -/
noncomputable def tetraJawOutsideAtom : Fin 3 → ℝ := ![3 / 2, 0, 0]

/-- Its leverage is `9/4`, hence it is strictly heavy. -/
theorem tetraJawOutsideAtom_leverage :
    leverageOf tetraJawOutsideAtom = 9 / 4 := by
  norm_num [leverageOf, tetraJawOutsideAtom, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]

/-- The tetrahedral four-block gap is exactly `3I`. -/
theorem tetraJaw_blockGap_eq_three_smul_one :
    subsetSum tetraDesign Finset.univ - 1
      = (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [subsetSum, tetraDesign, tetraAtom, atomMatrix, Fin.sum_univ_four,
      Matrix.smul_apply] <;> norm_num

/-- The rational outside atom has inverse block reading `3/4`, strictly below
one. -/
theorem tetraJawOutsideAtom_invReading :
    tetraJawOutsideAtom
        ⬝ᵥ ((subsetSum tetraDesign Finset.univ - 1)⁻¹ *ᵥ tetraJawOutsideAtom)
      = 3 / 4 := by
  have hinv : (((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹)
      = (3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  rw [tetraJaw_blockGap_eq_three_smul_one, hinv]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← leverageOf_eq_dotProduct, tetraJawOutsideAtom_leverage]
  norm_num

/-- The outside atom is not parallel to any of the four tetrahedral atoms. -/
theorem tetraJawOutsideAtom_not_parallel (index : Fin 4) (ratio : ℝ) :
    tetraJawOutsideAtom ≠ ratio • tetraAtom index := by
  intro heq
  have hzero := congrFun heq 0
  have hone := congrFun heq 1
  fin_cases index <;>
    simp [tetraJawOutsideAtom, tetraAtom, Pi.smul_apply] at hzero hone <;>
    nlinarith

/-- **THE ONE-ATOM JAW IS FALSE.**  Every exchange triple made from the heavy
outside atom and two distinct tetrahedral atoms has negative gap determinant,
so none is positive definite. -/
theorem tetraJawOutsideAtom_exchange_gapDet_neg
    {first second : Fin 4} (hdistinct : first ≠ second) :
    ((atomMatrix tetraJawOutsideAtom + atomMatrix (tetraAtom first)
        + atomMatrix (tetraAtom second) - 1) : Matrix (Fin 3) (Fin 3) ℝ).det < 0 := by
  fin_cases first <;> fin_cases second <;>
    simp_all [tetraJawOutsideAtom, tetraAtom, atomMatrix, Matrix.det_fin_three,
      Matrix.sub_apply] <;> norm_num

/-- The same exact refutation in positive-definiteness vocabulary. -/
theorem tetraJawOutsideAtom_no_posDef_exchange
    {first second : Fin 4} (hdistinct : first ≠ second) :
    ¬ ((atomMatrix tetraJawOutsideAtom + atomMatrix (tetraAtom first)
      + atomMatrix (tetraAtom second) - 1) : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  intro hpos
  linarith [tetraJawOutsideAtom_exchange_gapDet_neg hdistinct, hpos.det_pos]

end Gtz
