/-
# The inverse balance of a total four-atom block

Let `F` be four labels and put `B = S_F - I`.  Suppose `B` is positive
definite and every erase-one triple is tight.  The determinant downdate lemma
then gives, for every `i in F`,

```
  g_i^T B^{-1} g_i = 1.
```

Contracting `B^{-1}` against `S_F = B + I` shows `tr(B^{-1}) = 1`.
Parseval contracted against the same inverse metric therefore leaves the
complement with the exact centered balance

```
  sum_{x in F^c} t_x (g_x^T B^{-1} g_x - 1) = 0.
```

At `(6,3)` the complement has two atoms, so their centered readings have
opposite signs (or both vanish).  This is a pointwise two-atom seesaw, not an
averaged certificate.

The final theorem supplies the positive-definite block from the primitive
four-fan hypotheses, using the quantitative floor of
`PrimitiveFourFanSharpClique`.
-/
import Gtz.Wave.PrimitiveFourFanSharpClique
import Gtz.Design.ConservationCalculus
import Gtz.Wave.CorankTwoNonplanarDescent
import Gtz.Wave.TieGraphTrichotomy

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {size : ℕ}

/-! ## 1. Every member lies on the inverse unit shell -/

/-- An atom whose removal makes an invertible block gap singular has inverse
reading exactly one. -/
theorem fourBlock_member_invReading_eq_one
    (D : WeightedDesign size 3) (F : Finset (Fin size))
    (hunit : IsUnit (subsetSum D F - 1).det)
    (heraseZero : ∀ label ∈ F,
      (subsetSum D (F.erase label) - 1).det = 0)
    {label : Fin size} (hlabel : label ∈ F) :
    D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label) = 1 := by
  have hshape := subsetSum_erase_sub_one D F hlabel
  have hzero : ((subsetSum D F - 1) - atomMatrix (D.atom label)).det = 0 := by
    have hz := heraseZero label hlabel
    rw [hshape] at hz
    simpa only [atomMatrix] using hz
  rw [det_sub_atomMatrix hunit] at hzero
  have hdetNe : (subsetSum D F - 1).det ≠ 0 := hunit.ne_zero
  rcases mul_eq_zero.mp hzero with hbad | hreading
  · exact absurd hbad hdetNe
  · linarith

/-! ## 2. Four unit-shell readings force inverse trace one -/

/-- **THE FOUR-BLOCK INVERSE TRACE.**  Four tight removals from an invertible
rank-three block force the inverse trace to equal one. -/
theorem trace_inv_fourBlock_eq_one
    (D : WeightedDesign size 3) (F : Finset (Fin size))
    (hcard : F.card = 4)
    (hunit : IsUnit (subsetSum D F - 1).det)
    (heraseZero : ∀ label ∈ F,
      (subsetSum D (F.erase label) - 1).det = 0) :
    Matrix.trace (subsetSum D F - 1)⁻¹ = 1 := by
  have hsum := sum_subset_quadForm_eq_trace D F (subsetSum D F - 1)⁻¹
  have hleft : ∑ label ∈ F,
      D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label) = 4 := by
    calc
      ∑ label ∈ F,
          D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label)
          = ∑ _label ∈ F, (1 : ℝ) :=
              Finset.sum_congr rfl fun label hlabel =>
                fourBlock_member_invReading_eq_one D F hunit heraseZero hlabel
      _ = 4 := by simp [hcard]
  have hsumShape : subsetSum D F = (subsetSum D F - 1) + 1 := by abel
  have hmul : (subsetSum D F - 1)⁻¹ * subsetSum D F
      = 1 + (subsetSum D F - 1)⁻¹ := by
    calc
      (subsetSum D F - 1)⁻¹ * subsetSum D F
          = (subsetSum D F - 1)⁻¹ * ((subsetSum D F - 1) + 1) :=
              congrArg (fun matrix => (subsetSum D F - 1)⁻¹ * matrix) hsumShape
      _ = 1 + (subsetSum D F - 1)⁻¹ := by
            rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  rw [hleft, hmul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin] at hsum
  norm_num at hsum ⊢
  linarith

/-! ## 3. Parseval leaves an exact centered balance outside -/

/-- **THE OUTSIDE CENTERED BALANCE.**  The complement of a tight invertible
four-block has zero weighted mean inverse-reading excess. -/
theorem sum_compl_weight_mul_fourBlock_invReading_sub_one_eq_zero
    (D : WeightedDesign size 3) (F : Finset (Fin size))
    (hcard : F.card = 4)
    (hunit : IsUnit (subsetSum D F - 1).det)
    (heraseZero : ∀ label ∈ F,
      (subsetSum D (F.erase label) - 1).det = 0) :
    ∑ label ∈ Fᶜ, D.weight label
        * (D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label) - 1) = 0 := by
  let reading : Fin size → ℝ := fun label =>
    D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label)
  have htrace := trace_inv_fourBlock_eq_one D F hcard hunit heraseZero
  have htotal := sum_weight_mul_quadForm_eq_trace D (subsetSum D F - 1)⁻¹
  change ∑ label, D.weight label * reading label
      = Matrix.trace (subsetSum D F - 1)⁻¹ at htotal
  rw [htrace] at htotal
  have hinside : ∑ label ∈ F, D.weight label * reading label
      = ∑ label ∈ F, D.weight label := by
    refine Finset.sum_congr rfl fun label hlabel => ?_
    change D.weight label
        * (D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label))
      = D.weight label
    rw [fourBlock_member_invReading_eq_one D F hunit heraseZero hlabel, mul_one]
  have hsplitReading := Finset.sum_add_sum_compl F
    (fun label => D.weight label * reading label)
  rw [htotal, hinside] at hsplitReading
  have hsplitWeight := Finset.sum_add_sum_compl F D.weight
  rw [D.weight_sum_one] at hsplitWeight
  calc
    ∑ label ∈ Fᶜ, D.weight label * (reading label - 1)
        = (∑ label ∈ Fᶜ, D.weight label * reading label)
          - ∑ label ∈ Fᶜ, D.weight label := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun label _ => by ring
    _ = 0 := by linarith

/-- At size six, naming the two complement labels turns the centered balance
into one exact two-term equation. -/
theorem two_compl_fourBlock_invReading_balance
    (D : WeightedDesign 6 3) (F : Finset (Fin 6))
    (hcard : F.card = 4)
    (hunit : IsUnit (subsetSum D F - 1).det)
    (heraseZero : ∀ label ∈ F,
      (subsetSum D (F.erase label) - 1).det = 0)
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    D.weight outsideFirst
          * (D.atom outsideFirst
              ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideFirst) - 1)
      + D.weight outsideSecond
          * (D.atom outsideSecond
              ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideSecond) - 1)
      = 0 := by
  have hbalance :=
    sum_compl_weight_mul_fourBlock_invReading_sub_one_eq_zero
      D F hcard hunit heraseZero
  rw [houtside, Finset.sum_pair hdistinct] at hbalance
  exact hbalance

/-- **THE TWO-ATOM SEESAW.**  The two centered inverse readings outside a total
four-block have nonpositive product. -/
theorem two_compl_fourBlock_invReading_product_nonpos
    (D : WeightedDesign 6 3) (F : Finset (Fin 6))
    (hcard : F.card = 4)
    (hunit : IsUnit (subsetSum D F - 1).det)
    (heraseZero : ∀ label ∈ F,
      (subsetSum D (F.erase label) - 1).det = 0)
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    (D.atom outsideFirst
          ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideFirst) - 1)
      * (D.atom outsideSecond
          ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideSecond) - 1)
      ≤ 0 := by
  let firstReading := D.atom outsideFirst
    ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideFirst) - 1
  let secondReading := D.atom outsideSecond
    ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideSecond) - 1
  have hbalance := two_compl_fourBlock_invReading_balance
    D F hcard hunit heraseZero houtside hdistinct
  change D.weight outsideFirst * firstReading
      + D.weight outsideSecond * secondReading = 0 at hbalance
  have hscaled : D.weight outsideFirst * firstReading ^ 2
      + D.weight outsideSecond * (firstReading * secondReading) = 0 := by
    linear_combination firstReading * hbalance
  have hfirstNonneg : 0 ≤ D.weight outsideFirst * firstReading ^ 2 :=
    mul_nonneg (D.weight_pos outsideFirst).le (sq_nonneg firstReading)
  have hweightedProduct :
      D.weight outsideSecond * (firstReading * secondReading) ≤ 0 := by
    linarith
  have hproduct : firstReading * secondReading ≤ 0 := by
    nlinarith [D.weight_pos outsideSecond]
  exact hproduct

/-! ## 4. The tie interface has no free singularity hypotheses -/

/-- Every erase-one determinant of a total four-block at a tie vanishes. -/
theorem fourBlock_erase_gapDet_eq_zero_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hall : ∀ label ∈ F, Dominates D (F.erase label)) :
    ∀ label ∈ F, (subsetSum D (F.erase label) - 1).det = 0 := by
  intro label hlabel
  have heraseCard : (F.erase label).card = 3 := by
    rw [Finset.card_erase_of_mem hlabel, hcard]
  exact gapDet_eq_zero_of_dominates_of_isTie
    D htie heraseCard (hall label hlabel)

/-- **THE TOTAL-BLOCK SEESAW AT A TIE.**  A positive-definite four-block whose
four triples dominate leaves its two complement atoms on opposite sides of the
inverse unit shell.  All singularity hypotheses are discharged by the tie. -/
theorem two_compl_fourBlock_invReading_product_nonpos_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    (D.atom outsideFirst
          ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideFirst) - 1)
      * (D.atom outsideSecond
          ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideSecond) - 1)
      ≤ 0 := by
  have hunit : IsUnit (subsetSum D F - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos)
  have heraseZero := fourBlock_erase_gapDet_eq_zero_of_isTie
    D htie F hcard hall
  exact two_compl_fourBlock_invReading_product_nonpos
    D F hcard hunit heraseZero houtside hdistinct

/-! ## 5. A primitive fan supplies the positive-definite four-block -/

/-- Two distinct completions of a positive pair at a primitive tie form a
positive-definite four-set gap. -/
theorem posDef_fourSetGap_of_primitive_fourFanPair
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second third fourth : Fin 6}
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third) (hsecondThird : second ≠ third)
    (hfirstFourth : first ≠ fourth) (hsecondFourth : second ≠ fourth)
    (hthirdFourth : third ≠ fourth)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hdomThird : Dominates D {first, second, third})
    (hdomFourth : Dominates D {first, second, fourth}) :
    (subsetSum D {first, second, third, fourth} - 1).PosDef := by
  have hfloor := pairGapMinor_lt_fourSetGapDet_of_primitive_fourFanPair
    D htie hprimitive hfirstSecond hfirstThird hsecondThird
    hfirstFourth hsecondFourth hthirdFourth hminor hdomThird hdomFourth
  have hdet : 0 < (subsetSum D {first, second, third, fourth} - 1).det :=
    lt_trans hminor hfloor
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    D hprimitive htie
  have hpsd : Dominates D {first, second, third, fourth} :=
    dominates_of_pairGapMinor_pos_of_gapDet_nonneg D hfirstSecond
      (by simp) (by simp) (hheavy first) (hheavy second) hminor hdet.le
  exact posDef_of_posSemidef_of_det_pos hpsd hdet

end Gtz
