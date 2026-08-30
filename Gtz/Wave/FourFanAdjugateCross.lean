/-
# The adjugate-cross law of a four-fan

Let `P = S_{ab} - I` be the gap of a pair.  If two completions `P+cc^T` and
`P+dd^T` are singular, the two-update determinant lemma collapses to

```
  m_ab * det(P + cc^T + dd^T) = (c^T adj(P) d)^2,
```

because `det P = -m_ab`.  This is the exact algebra of a pair-budget fan.

At a tie, weak domination makes each completion singular.  Hence every
four-set through a positive fan pair has nonnegative determinant, and it is
singular exactly when the corresponding adjugate cross-reading vanishes.
The statement is division-free and is the bridge from the primitive fan to
the sharp complementary pair-minor vocabulary.
-/
import Gtz.Wave.QuantitativePairTieFan
import Gtz.Design.LivePairRefusalStrata

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. The cleared two-update determinant lemma -/

/-- **THE CLEARED TWO-UPDATE MATRIX DETERMINANT LEMMA.**  Polynomial form,
valid without symmetry or invertibility. -/
theorem det_mul_det_add_two_atomMatrix_cleared
    (form : Matrix (Fin 3) (Fin 3) ℝ) (first second : Fin 3 → ℝ) :
    form.det * (form + atomMatrix first + atomMatrix second).det
      = (form.det + first ⬝ᵥ (form.adjugate *ᵥ first))
          * (form.det + second ⬝ᵥ (form.adjugate *ᵥ second))
        - (first ⬝ᵥ (form.adjugate *ᵥ second))
          * (second ⬝ᵥ (form.adjugate *ᵥ first)) := by
  simp only [Matrix.det_fin_three, Matrix.adjugate_fin_three, atomMatrix,
    Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  ring

/-- At a symmetric form, two individually singular updates leave only the
negative square of their adjugate cross-reading. -/
theorem det_mul_det_add_two_atomMatrix_eq_neg_sq_of_single_updates_singular
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : formᵀ = form)
    (first second : Fin 3 → ℝ)
    (hfirst : (form + atomMatrix first).det = 0)
    (hsecond : (form + atomMatrix second).det = 0) :
    form.det * (form + atomMatrix first + atomMatrix second).det
      = -(first ⬝ᵥ (form.adjugate *ᵥ second)) ^ 2 := by
  have hfirstReading : form.det
      + first ⬝ᵥ (form.adjugate *ᵥ first) = 0 := by
    rw [← det_add_atomMatrix_fin_three]
    exact hfirst
  have hsecondReading : form.det
      + second ⬝ᵥ (form.adjugate *ᵥ second) = 0 := by
    rw [← det_add_atomMatrix_fin_three]
    exact hsecond
  have hcross := adjugateReading_comm_of_transpose_eq
    form hsymm first second
  rw [det_mul_det_add_two_atomMatrix_cleared,
    hfirstReading, hsecondReading, hcross]
  ring

/-! ## 2. The design-level fan law -/

/-- The four-set through two completions is the pair gap with their two
rank-one atoms restored. -/
theorem pairGap_add_two_atoms_eq_fourSetGap
    (D : WeightedDesign 6 3) {first second third fourth : Fin 6}
    (_hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third) (hsecondThird : second ≠ third)
    (hfirstFourth : first ≠ fourth) (hsecondFourth : second ≠ fourth)
    (hthirdFourth : third ≠ fourth) :
    (subsetSum D {first, second} - 1)
        + atomMatrix (D.atom third) + atomMatrix (D.atom fourth)
      = subsetSum D {first, second, third, fourth} - 1 := by
  have hthirdNot : third ∉ ({first, second} : Finset (Fin 6)) := by
    simp [Ne.symm hfirstThird, Ne.symm hsecondThird]
  have hfourthNot : fourth ∉ insert third ({first, second} : Finset (Fin 6)) := by
    simp [Ne.symm hfirstFourth, Ne.symm hsecondFourth, Ne.symm hthirdFourth]
  calc
    (subsetSum D {first, second} - 1)
          + atomMatrix (D.atom third) + atomMatrix (D.atom fourth)
        = (subsetSum D (insert third {first, second}) - 1)
            + atomMatrix (D.atom fourth) := by
              rw [subsetSum_insert_sub_one D hthirdNot]
    _ = subsetSum D (insert fourth (insert third {first, second})) - 1 := by
          rw [subsetSum_insert_sub_one D hfourthNot]
    _ = subsetSum D {first, second, third, fourth} - 1 := by
          congr 2
          ext label
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto

/-- **THE FOUR-FAN ADJUGATE-CROSS IDENTITY.**  Two weak completions of a pair
at a tie give the exact square formula for their four-set. -/
theorem pairGapMinor_mul_fourSetGapDet_eq_sq_adjugateCross_of_two_dominates
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second third fourth : Fin 6}
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third) (hsecondThird : second ≠ third)
    (hfirstFourth : first ≠ fourth) (hsecondFourth : second ≠ fourth)
    (hthirdFourth : third ≠ fourth)
    (hdomThird : Dominates D {first, second, third})
    (hdomFourth : Dominates D {first, second, fourth}) :
    pairGapMinor (D.atom first) (D.atom second)
        * (subsetSum D {first, second, third, fourth} - 1).det
      = (D.atom third ⬝ᵥ
          ((subsetSum D {first, second} - 1).adjugate *ᵥ D.atom fourth)) ^ 2 := by
  let pairForm : Matrix (Fin 3) (Fin 3) ℝ :=
    subsetSum D {first, second} - 1
  have hpairSymm : pairFormᵀ = pairForm :=
    transpose_subsetSum_sub_one D {first, second}
  have hthirdSet : ({first, second, third} : Finset (Fin 6)).card = 3 :=
    card_triple_eq hfirstSecond hfirstThird hsecondThird
  have hfourthSet : ({first, second, fourth} : Finset (Fin 6)).card = 3 :=
    card_triple_eq hfirstSecond hfirstFourth hsecondFourth
  have hthirdZero := gapDet_eq_zero_of_dominates_of_isTie
    D htie hthirdSet hdomThird
  have hfourthZero := gapDet_eq_zero_of_dominates_of_isTie
    D htie hfourthSet hdomFourth
  have hpairThird : pairForm + atomMatrix (D.atom third)
      = subsetSum D {first, second, third} - 1 := by
    dsimp only [pairForm]
    rw [← subsetSum_insert_sub_one D
      (by simp [Ne.symm hfirstThird, Ne.symm hsecondThird])]
    congr 2
    ext label
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpairFourth : pairForm + atomMatrix (D.atom fourth)
      = subsetSum D {first, second, fourth} - 1 := by
    dsimp only [pairForm]
    rw [← subsetSum_insert_sub_one D
      (by simp [Ne.symm hfirstFourth, Ne.symm hsecondFourth])]
    congr 2
    ext label
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsingleThird : (pairForm + atomMatrix (D.atom third)).det = 0 := by
    rw [hpairThird]
    exact hthirdZero
  have hsingleFourth : (pairForm + atomMatrix (D.atom fourth)).det = 0 := by
    rw [hpairFourth]
    exact hfourthZero
  have hmaster :=
    det_mul_det_add_two_atomMatrix_eq_neg_sq_of_single_updates_singular
      hpairSymm (D.atom third) (D.atom fourth) hsingleThird hsingleFourth
  have hpairDet : pairForm.det
      = -pairGapMinor (D.atom first) (D.atom second) := by
    dsimp only [pairForm]
    rw [subsetSum, Finset.sum_pair hfirstSecond,
      det_pairGap_eq_neg_pairGapMinor]
  have hfourSet := pairGap_add_two_atoms_eq_fourSetGap D hfirstSecond
    hfirstThird hsecondThird hfirstFourth hsecondFourth hthirdFourth
  rw [hpairDet, hfourSet] at hmaster
  nlinarith

/-- A positive fan pair makes every four-set through it determinant
nonnegative. -/
theorem fourSetGapDet_nonneg_of_fourFanPair
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second third fourth : Fin 6}
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third) (hsecondThird : second ≠ third)
    (hfirstFourth : first ≠ fourth) (hsecondFourth : second ≠ fourth)
    (hthirdFourth : third ≠ fourth)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hdomThird : Dominates D {first, second, third})
    (hdomFourth : Dominates D {first, second, fourth}) :
    0 ≤ (subsetSum D {first, second, third, fourth} - 1).det := by
  have hidentity :=
    pairGapMinor_mul_fourSetGapDet_eq_sq_adjugateCross_of_two_dominates
      D htie hfirstSecond hfirstThird hsecondThird hfirstFourth
      hsecondFourth hthirdFourth hdomThird hdomFourth
  nlinarith [sq_nonneg (D.atom third ⬝ᵥ
    ((subsetSum D {first, second} - 1).adjugate *ᵥ D.atom fourth))]

/-- On a positive fan pair, four-set singularity is exactly vanishing of the
adjugate cross-reading. -/
theorem fourSetGapDet_eq_zero_iff_adjugateCross_eq_zero_of_fourFanPair
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second third fourth : Fin 6}
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third) (hsecondThird : second ≠ third)
    (hfirstFourth : first ≠ fourth) (hsecondFourth : second ≠ fourth)
    (hthirdFourth : third ≠ fourth)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hdomThird : Dominates D {first, second, third})
    (hdomFourth : Dominates D {first, second, fourth}) :
    (subsetSum D {first, second, third, fourth} - 1).det = 0
      ↔ D.atom third ⬝ᵥ
          ((subsetSum D {first, second} - 1).adjugate *ᵥ D.atom fourth) = 0 := by
  have hidentity :=
    pairGapMinor_mul_fourSetGapDet_eq_sq_adjugateCross_of_two_dominates
      D htie hfirstSecond hfirstThird hsecondThird hfirstFourth
      hsecondFourth hthirdFourth hdomThird hdomFourth
  constructor
  · intro hzero
    rw [hzero, mul_zero] at hidentity
    exact sq_eq_zero_iff.mp hidentity.symm
  · intro hcross
    rw [hcross] at hidentity
    norm_num at hidentity
    rcases hidentity with hbad | hzero
    · exact absurd hbad hminor.ne'
    · exact hzero

/-- **ALL SIX FOUR-SETS OF A POSITIVE FOUR-FAN HAVE NONNEGATIVE
DETERMINANT.**  The quantifier ranges over pairs of distinct outside atoms. -/
theorem forall_fourSetGapDet_nonneg_of_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second : Fin 6} (hfirstSecond : first ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hfan : ∀ third : Fin 6, third ≠ first → third ≠ second →
      Dominates D {first, second, third}) :
    ∀ third fourth : Fin 6,
      third ≠ first → third ≠ second → fourth ≠ first → fourth ≠ second →
      third ≠ fourth →
      0 ≤ (subsetSum D {first, second, third, fourth} - 1).det := by
  intro third fourth hthirdFirst hthirdSecond hfourthFirst hfourthSecond hthirdFourth
  exact fourSetGapDet_nonneg_of_fourFanPair D htie hfirstSecond
    (Ne.symm hthirdFirst) (Ne.symm hthirdSecond)
    (Ne.symm hfourthFirst) (Ne.symm hfourthSecond) hthirdFourth hminor
    (hfan third hthirdFirst hthirdSecond)
    (hfan fourth hfourthFirst hfourthSecond)

end Gtz
