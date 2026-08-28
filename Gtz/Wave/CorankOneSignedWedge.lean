/-
# The signed wedge balance at a corank-one gap

The landed signed-wedge law identifies the signed bracket total of the gap
coefficient family with twice the adjugate quadratic form.  The landed
unit-null law identifies that adjugate quadratic form with one squared normal
reading.  Combining them gives, for every subset gap killing a unit vector
`u`,

  `signedWedge = 2 * e₂(gap) * (probe · u)²`.

After splitting the gap coefficients into labels inside and outside the
subset, this becomes an exact direction-wise balance.  On the null plane
`uᗮ` the correction vanishes, so the like-pair wedge mass equals the mixed-pair
wedge mass.  Unlike the older corner balance, the gap may have rank two; only
the probe is required to lie in its null plane.
-/
import Gtz.Wave.SignedWedgeAdjugateLaw
import Gtz.Wave.NullProbeFourSetLaw
import Gtz.Wave.CoexistenceSharedPair
import Gtz.Wave.HeavyInsideCapGap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## The local swap currency -/

/-- **A SWAP THROUGH A UNIT-NULL GAP IS A READING TRANSFER MINUS ONE CROSS
ENERGY.**  Adding `p pᵀ` and removing `q qᵀ` from a symmetric form with unit
null vector gives

`det(M + ppᵀ - qqᵀ)
  = e₂(M) ((p·u)² - (q·u)²) - (p×q)ᵀ M (p×q)`.

This is the exact scalar form of every one-atom mixed refusal around a weak
dominator.  No positivity is required; positive semidefiniteness is used only
later to sign the cross energy. -/
theorem det_add_sub_atomMatrix_of_unitNull
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form)
    {unitNormal : Fin 3 → ℝ} (hnull : form *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (added removed : Fin 3 → ℝ) :
    (form + atomMatrix added - atomMatrix removed).det
      = secondInvariantOfThree form * (added ⬝ᵥ unitNormal) ^ 2
        - secondInvariantOfThree form * (removed ⬝ᵥ unitNormal) ^ 2
        - crossProduct added removed
            ⬝ᵥ (form *ᵥ crossProduct added removed) := by
  have hexchange := det_add_atomMatrix_sub_atomMatrix_cross form added removed
  rw [det_add_atomMatrix_of_unit_null hsym hnull hunit added,
    det_add_atomMatrix_of_unit_null hsym hnull hunit removed,
    det_eq_zero_of_unit_null hnull hunit] at hexchange
  linarith

/-- **A NONPOSITIVE SWAP MUST PAY ITS NORMAL-READING GAIN IN CROSS ENERGY.**
This is the inequality form consumed by the first mixed-refusal family. -/
theorem secondInvariant_mul_addedReading_sq_le_of_unitNull_swapDet_nonpos
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form)
    {unitNormal : Fin 3 → ℝ} (hnull : form *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (added removed : Fin 3 → ℝ)
    (hrefusal : (form + atomMatrix added - atomMatrix removed).det ≤ 0) :
    secondInvariantOfThree form * (added ⬝ᵥ unitNormal) ^ 2
      ≤ secondInvariantOfThree form * (removed ⬝ᵥ unitNormal) ^ 2
        + crossProduct added removed
            ⬝ᵥ (form *ᵥ crossProduct added removed) := by
  rw [det_add_sub_atomMatrix_of_unitNull hsym hnull hunit added removed] at hrefusal
  linarith

/-- **THE WEIGHTED ONE-SWAP FAMILY HAS ONE EXACT CROSS-ENERGY RESIDUE.**
Suppose the total inside coefficient exceeds the total outside coefficient by
two, and the two coefficient families carry the same squared null reading.
Then the coefficient-weighted sum of all one-atom swaps is exactly twice the
adjugate reading budget minus the mixed cross energy.

At a card-three subset of a weighted design, the hypotheses are precisely
Parseval plus the null-probe reproduction law with
`insideCoef = 1 - weight` and `outsideCoef = weight`. -/
theorem sum_mul_swapDet_eq_two_mul_secondInvariant_mul_reading_sub_cross
    {index : Type*} [Fintype index] [DecidableEq index]
    (inside outside : Finset index) (vec : index → Fin 3 → ℝ)
    (insideCoef outsideCoef : index → ℝ)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form)
    {unitNormal : Fin 3 → ℝ} (hnull : form *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1)
    (hcoef : (∑ c ∈ inside, insideCoef c) - ∑ d ∈ outside, outsideCoef d = 2)
    (hreading : (∑ c ∈ inside, insideCoef c * (vec c ⬝ᵥ unitNormal) ^ 2)
      = ∑ d ∈ outside, outsideCoef d * (vec d ⬝ᵥ unitNormal) ^ 2) :
    (∑ c ∈ inside, ∑ d ∈ outside, insideCoef c * outsideCoef d
        * (form + atomMatrix (vec d) - atomMatrix (vec c)).det)
      = 2 * secondInvariantOfThree form
          * (∑ d ∈ outside, outsideCoef d * (vec d ⬝ᵥ unitNormal) ^ 2)
        - ∑ c ∈ inside, ∑ d ∈ outside, insideCoef c * outsideCoef d
            * (crossProduct (vec d) (vec c)
              ⬝ᵥ (form *ᵥ crossProduct (vec d) (vec c))) := by
  have hstep : ∀ c ∈ inside, ∀ d ∈ outside,
      insideCoef c * outsideCoef d
          * (form + atomMatrix (vec d) - atomMatrix (vec c)).det
        = insideCoef c * outsideCoef d * secondInvariantOfThree form
              * (vec d ⬝ᵥ unitNormal) ^ 2
          - insideCoef c * outsideCoef d * secondInvariantOfThree form
              * (vec c ⬝ᵥ unitNormal) ^ 2
          - insideCoef c * outsideCoef d
              * (crossProduct (vec d) (vec c)
                ⬝ᵥ (form *ᵥ crossProduct (vec d) (vec c))) := by
    intro c _ d _
    rw [det_add_sub_atomMatrix_of_unitNull hsym hnull hunit]
    ring
  have hdecompose :
      (∑ c ∈ inside, ∑ d ∈ outside, insideCoef c * outsideCoef d
          * (form + atomMatrix (vec d) - atomMatrix (vec c)).det)
        = (∑ c ∈ inside, ∑ d ∈ outside,
              insideCoef c * outsideCoef d * secondInvariantOfThree form
                * (vec d ⬝ᵥ unitNormal) ^ 2)
          - (∑ c ∈ inside, ∑ d ∈ outside,
              insideCoef c * outsideCoef d * secondInvariantOfThree form
                * (vec c ⬝ᵥ unitNormal) ^ 2)
          - ∑ c ∈ inside, ∑ d ∈ outside, insideCoef c * outsideCoef d
              * (crossProduct (vec d) (vec c)
                ⬝ᵥ (form *ᵥ crossProduct (vec d) (vec c))) := by
    rw [Finset.sum_congr rfl fun c hc =>
      Finset.sum_congr rfl fun d hd => hstep c hc d hd]
    simp only [Finset.sum_sub_distrib]
  have hfactorOutside :
      (∑ d ∈ outside, secondInvariantOfThree form * outsideCoef d
          * (vec d ⬝ᵥ unitNormal) ^ 2)
        = secondInvariantOfThree form
            * (∑ d ∈ outside, outsideCoef d * (vec d ⬝ᵥ unitNormal) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hfactorInside :
      (∑ c ∈ inside, secondInvariantOfThree form * insideCoef c
          * (vec c ⬝ᵥ unitNormal) ^ 2)
        = secondInvariantOfThree form
            * (∑ c ∈ inside, insideCoef c * (vec c ⬝ᵥ unitNormal) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hadded :
      (∑ c ∈ inside, ∑ d ∈ outside,
          insideCoef c * outsideCoef d * secondInvariantOfThree form
            * (vec d ⬝ᵥ unitNormal) ^ 2)
        = (∑ c ∈ inside, insideCoef c) * secondInvariantOfThree form
            * (∑ d ∈ outside, outsideCoef d * (vec d ⬝ᵥ unitNormal) ^ 2) := by
    calc
      _ = (∑ c ∈ inside, insideCoef c)
          * (∑ d ∈ outside, secondInvariantOfThree form * outsideCoef d
              * (vec d ⬝ᵥ unitNormal) ^ 2) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun d _ => ?_
            ring
      _ = _ := by
        rw [hfactorOutside]
        ring
  have hremoved :
      (∑ c ∈ inside, ∑ d ∈ outside,
          insideCoef c * outsideCoef d * secondInvariantOfThree form
            * (vec c ⬝ᵥ unitNormal) ^ 2)
        = (∑ d ∈ outside, outsideCoef d) * secondInvariantOfThree form
            * (∑ c ∈ inside, insideCoef c * (vec c ⬝ᵥ unitNormal) ^ 2) := by
    calc
      _ = (∑ c ∈ inside, secondInvariantOfThree form * insideCoef c
              * (vec c ⬝ᵥ unitNormal) ^ 2)
          * (∑ d ∈ outside, outsideCoef d) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun d _ => ?_
            ring
      _ = _ := by
        rw [hfactorInside]
        ring
  rw [hdecompose, hadded, hremoved, ← hreading]
  linear_combination
    secondInvariantOfThree form
      * (∑ c ∈ inside, insideCoef c * (vec c ⬝ᵥ unitNormal) ^ 2) * hcoef

/-- **THE NINE ONE-ATOM MIXED REFUSALS AROUND A CARD-THREE UNIT-NULL GAP.**
For a card-three subset of a weighted design, Parseval supplies both scalar
hypotheses of the abstract aggregate above.  Consequently the natural
co-weight/weight sum of its nine swaps is exactly

`2 e₂ · outsideNormalMass - mixedCrossEnergy`.

This is the complete contribution of the first mixed-refusal family; no
averaging conclusion is drawn from it. -/
theorem sum_one_sub_weight_mul_weight_mul_swapGapDet_eq
    (D : WeightedDesign m 3) (C : Finset (Fin m)) (hcard : C.card = 3)
    {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) :
    (∑ c ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight c) * D.weight d
        * ((subsetSum D C - 1) + atomMatrix (D.atom d)
          - atomMatrix (D.atom c)).det)
      = 2 * secondInvariantOfThree (subsetSum D C - 1)
          * (∑ d ∈ Cᶜ, D.weight d * (D.atom d ⬝ᵥ unitNormal) ^ 2)
        - ∑ c ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight c) * D.weight d
            * (crossProduct (D.atom d) (D.atom c)
              ⬝ᵥ ((subsetSum D C - 1) *ᵥ
                crossProduct (D.atom d) (D.atom c))) := by
  have hcoef : (∑ c ∈ C, (1 - D.weight c)) - ∑ d ∈ Cᶜ, D.weight d = 2 := by
    have hsplit := Finset.sum_add_sum_compl C D.weight
    rw [D.weight_sum_one] at hsplit
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard]
    simp only [nsmul_eq_mul]
    norm_num
    linarith
  have hunweighted : (∑ c ∈ C, (D.atom c ⬝ᵥ unitNormal) ^ 2) = 1 := by
    have hquad : unitNormal ⬝ᵥ ((subsetSum D C - 1) *ᵥ unitNormal) = 0 := by
      rw [hnull, dotProduct_zero]
    rw [Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_subsetSum_mulVec_of_finset D C unitNormal,
      Matrix.one_mulVec, hunit] at hquad
    linarith
  have hweighted :
      (∑ c ∈ C, D.weight c * (D.atom c ⬝ᵥ unitNormal) ^ 2)
        + (∑ d ∈ Cᶜ, D.weight d * (D.atom d ⬝ᵥ unitNormal) ^ 2) = 1 := by
    have hsplit := Finset.sum_add_sum_compl C
      (fun label => D.weight label * (D.atom label ⬝ᵥ unitNormal) ^ 2)
    rw [sum_weight_mul_sq_dotProduct D unitNormal, hunit] at hsplit
    exact hsplit
  have hreading :
      (∑ c ∈ C, (1 - D.weight c) * (D.atom c ⬝ᵥ unitNormal) ^ 2)
        = ∑ d ∈ Cᶜ, D.weight d * (D.atom d ⬝ᵥ unitNormal) ^ 2 := by
    have hterm : ∀ c : Fin m,
        (1 - D.weight c) * (D.atom c ⬝ᵥ unitNormal) ^ 2
          = (D.atom c ⬝ᵥ unitNormal) ^ 2
            - D.weight c * (D.atom c ⬝ᵥ unitNormal) ^ 2 := by
      intro c
      ring
    rw [Finset.sum_congr rfl fun c _ => hterm c,
      Finset.sum_sub_distrib, hunweighted]
    linarith
  exact sum_mul_swapDet_eq_two_mul_secondInvariant_mul_reading_sub_cross
    C Cᶜ D.atom (fun c => 1 - D.weight c) D.weight
    (transpose_subsetSum_sub_one D C) hnull hunit hcoef hreading

/-- **THE FIRST MIXED-REFUSAL FAMILY FORCES A CROSS-ENERGY FLOOR.**
If all nine one-atom swaps around the card-three unit-null gap have
nonpositive determinant, their exact aggregate yields

`2 e₂ · outsideNormalMass ≤ mixedCrossEnergy`.

This is sharp and only records what the first family buys; the opposite
estimate must use the second mixed-refusal family. -/
theorem two_mul_secondInvariant_mul_outsideReading_le_mixedCross_of_swapDet_nonpos
    (D : WeightedDesign m 3) (C : Finset (Fin m)) (hcard : C.card = 3)
    {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1)
    (hrefusal : ∀ c ∈ C, ∀ d ∈ Cᶜ,
      ((subsetSum D C - 1) + atomMatrix (D.atom d)
        - atomMatrix (D.atom c)).det ≤ 0) :
    2 * secondInvariantOfThree (subsetSum D C - 1)
        * (∑ d ∈ Cᶜ, D.weight d * (D.atom d ⬝ᵥ unitNormal) ^ 2)
      ≤ ∑ c ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight c) * D.weight d
          * (crossProduct (D.atom d) (D.atom c)
            ⬝ᵥ ((subsetSum D C - 1) *ᵥ
              crossProduct (D.atom d) (D.atom c))) := by
  have hsize : 2 ≤ m := by
    have hle := Finset.card_le_univ C
    rw [hcard] at hle
    have hthree : 3 ≤ m := by simpa using hle
    omega
  have hsumNonpos :
      (∑ c ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight c) * D.weight d
          * ((subsetSum D C - 1) + atomMatrix (D.atom d)
            - atomMatrix (D.atom c)).det) ≤ 0 := by
    refine Finset.sum_nonpos fun c hc => Finset.sum_nonpos fun d hd => ?_
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith [design_weight_lt_one D hsize c])
        (D.weight_pos d).le)
      (hrefusal c hc d hd)
  have hidentity := sum_one_sub_weight_mul_weight_mul_swapGapDet_eq
    D C hcard hnull hunit
  linarith

/-- **THE FIRST MIXED-REFUSAL FLOOR AT A PRIMITIVE STRICT-MINOR TIE.**
The tie sign law supplies the nine nonpositive swap determinants automatically,
so the cross-energy floor above is available in exactly the disjoint
coexistence hypotheses. -/
theorem two_mul_secondInvariant_mul_outsideReading_le_mixedCross_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    (C : Finset (Fin 6)) (hcard : C.card = 3) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) :
    2 * secondInvariantOfThree (subsetSum D C - 1)
        * (∑ d ∈ Cᶜ, D.weight d * (D.atom d ⬝ᵥ unitNormal) ^ 2)
      ≤ ∑ c ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight c) * D.weight d
          * (crossProduct (D.atom d) (D.atom c)
            ⬝ᵥ ((subsetSum D C - 1) *ᵥ
              crossProduct (D.atom d) (D.atom c))) := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    D hprimitive htie
  have hall :=
    (isTie_iff_forall_gapDet_nonpos_and_exists_gapDet_zero D hheavy hstrict).mp htie |>.1
  apply two_mul_secondInvariant_mul_outsideReading_le_mixedCross_of_swapDet_nonpos
    D C hcard hnull hunit
  intro c hc d hd
  have hdNot : d ∉ C := Finset.mem_compl.mp hd
  have hdErase : d ∉ C.erase c := fun hmem => hdNot (Finset.mem_of_mem_erase hmem)
  have hcardSwap : (insert d (C.erase c)).card = 3 := by
    rw [Finset.card_insert_of_notMem hdErase, Finset.card_erase_of_mem hc, hcard]
  have hdet := hall (insert d (C.erase c)) hcardSwap
  rw [fourSet_removal_gap D C hdNot hc] at hdet
  exact hdet

/-- **THE SIGNED WEDGE OF A UNIT-NULL GAP IS ONE SQUARED READING.**
If a subset gap kills a unit vector, its entire signed wedge family is the
second invariant of the gap times the squared reading of the probe on that
null vector.  No positivity or rank hypothesis is needed. -/
theorem signedWedge_gapFamily_eq_secondInvariant_mul_sq_of_unitNull
    (D : WeightedDesign m 3) (C : Finset (Fin m)) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (probe : Fin 3 → ℝ) :
    (∑ leftLabel, ∑ rightLabel,
        cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
      = 2 * secondInvariantOfThree (subsetSum D C - 1)
          * (probe ⬝ᵥ unitNormal) ^ 2 := by
  rw [signedWedge_gapFamily_eq_adjugate D C probe,
    adjugate_reading_of_unit_null (transpose_subsetSum_sub_one D C) hnull hunit]
  ring

/-- **THE SIGNED WEDGE VANISHES ON THE NULL PLANE.**  This is the corank-one
analogue of the corner's identically vanishing wedge total. -/
theorem signedWedge_gapFamily_eq_zero_of_unitNull_of_perp
    (D : WeightedDesign m 3) (C : Finset (Fin m)) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (probe : Fin 3 → ℝ)
    (hperp : probe ⬝ᵥ unitNormal = 0) :
    (∑ leftLabel, ∑ rightLabel,
        cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2) = 0 := by
  rw [signedWedge_gapFamily_eq_secondInvariant_mul_sq_of_unitNull
    D C hnull hunit probe, hperp]
  ring

/-- **THE CORANK-ONE WEDGE BALANCE.**  For a gap with unit null vector, the
like-pair wedge mass equals the mixed-pair wedge mass plus the exact adjugate
correction.  The double sums count ordered pairs, hence the factor two on the
mixed term. -/
theorem wedgeBalance_of_unitNull
    (D : WeightedDesign m 3) (C : Finset (Fin m)) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (probe : Fin 3 → ℝ) :
    (∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
      + (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
          * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
      = 2 * ∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
          * tripleBracket (D.atom a) (D.atom d) probe ^ 2
        + 2 * secondInvariantOfThree (subsetSum D C - 1)
          * (probe ⬝ᵥ unitNormal) ^ 2 := by
  classical
  have htotal := signedWedge_gapFamily_eq_secondInvariant_mul_sq_of_unitNull
    D C hnull hunit probe
  have hrow : ∀ leftLabel : Fin m,
      (∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
        = (∑ b ∈ C, cornerCoef D C leftLabel * cornerCoef D C b
              * tripleBracket (D.atom leftLabel) (D.atom b) probe ^ 2)
          + ∑ e ∈ Cᶜ, cornerCoef D C leftLabel * cornerCoef D C e
              * tripleBracket (D.atom leftLabel) (D.atom e) probe ^ 2 := by
    intro leftLabel
    rw [← Finset.sum_add_sum_compl C]
  rw [Finset.sum_congr rfl fun leftLabel _ => hrow leftLabel,
    Finset.sum_add_distrib,
    ← Finset.sum_add_sum_compl C (fun leftLabel =>
      ∑ b ∈ C, cornerCoef D C leftLabel * cornerCoef D C b
        * tripleBracket (D.atom leftLabel) (D.atom b) probe ^ 2),
    ← Finset.sum_add_sum_compl C (fun leftLabel =>
      ∑ e ∈ Cᶜ, cornerCoef D C leftLabel * cornerCoef D C e
        * tripleBracket (D.atom leftLabel) (D.atom e) probe ^ 2)] at htotal
  have hinIn : (∑ a ∈ C, ∑ b ∈ C, cornerCoef D C a * cornerCoef D C b
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
      = ∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2 :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
      rw [cornerCoef, cornerCoef, if_pos ha, if_pos hb]
  have hinOut : (∑ a ∈ C, ∑ e ∈ Cᶜ, cornerCoef D C a * cornerCoef D C e
        * tripleBracket (D.atom a) (D.atom e) probe ^ 2)
      = -∑ a ∈ C, ∑ e ∈ Cᶜ, (1 - D.weight a) * D.weight e
        * tripleBracket (D.atom a) (D.atom e) probe ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [cornerCoef, cornerCoef, if_pos ha, if_neg (Finset.mem_compl.mp he)]
    ring
  have houtIn : (∑ d ∈ Cᶜ, ∑ b ∈ C, cornerCoef D C d * cornerCoef D C b
        * tripleBracket (D.atom d) (D.atom b) probe ^ 2)
      = -∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
        * tripleBracket (D.atom a) (D.atom d) probe ^ 2 := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [cornerCoef, cornerCoef, if_pos ha, if_neg (Finset.mem_compl.mp hd),
      tripleBracket_sq_swap]
    ring
  have houtOut : (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, cornerCoef D C d * cornerCoef D C e
        * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
      = ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
        * tripleBracket (D.atom d) (D.atom e) probe ^ 2 :=
    Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => by
      rw [cornerCoef, cornerCoef, if_neg (Finset.mem_compl.mp hd),
        if_neg (Finset.mem_compl.mp he)]
      ring
  rw [hinIn, hinOut, houtIn, houtOut] at htotal
  linarith

/-- **THE NULL-PLANE WEDGE BALANCE.**  On the null plane of a corank-one gap,
the correction in `Gtz.wedgeBalance_of_unitNull` vanishes exactly. -/
theorem wedgeBalance_of_unitNull_of_perp
    (D : WeightedDesign m 3) (C : Finset (Fin m)) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (probe : Fin 3 → ℝ)
    (hperp : probe ⬝ᵥ unitNormal = 0) :
    (∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
      + (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
          * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
      = 2 * ∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
          * tripleBracket (D.atom a) (D.atom d) probe ^ 2 := by
  rw [wedgeBalance_of_unitNull D C hnull hunit probe, hperp]
  ring

/-- **EVERY WEAK DOMINATOR AT A TIE CARRIES A NULL-PLANE WEDGE BALANCE.**
This packages the exact law in the hypothesis language of the disjoint
coexistence residual: the null probe is produced by the tie and normalized,
then every direction in its orthogonal plane satisfies the balance. -/
theorem exists_unitNull_wedgeBalance_of_dominates_of_isTie
    (D : WeightedDesign m 3) (htie : IsTie D) (C : Finset (Fin m))
    (hcard : C.card = 3) (hdom : Dominates D C) :
    ∃ unitNormal : Fin 3 → ℝ,
      unitNormal ⬝ᵥ unitNormal = 1
        ∧ (subsetSum D C - 1) *ᵥ unitNormal = 0
        ∧ ∀ probe : Fin 3 → ℝ, probe ⬝ᵥ unitNormal = 0 →
          (∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
              * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
            + (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
                * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
            = 2 * ∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
                * tripleBracket (D.atom a) (D.atom d) probe ^ 2 := by
  obtain ⟨normal, hnormalNe, hnull⟩ :=
    exists_nullProbe_of_dominates_of_isTie D htie hcard hdom
  obtain ⟨unitNormal, scale, hunit, hparallel⟩ :=
    exists_unitNormal_parallel_of_ne_zero hnormalNe
  have hunitNull : (subsetSum D C - 1) *ᵥ unitNormal = 0 := by
    rw [hparallel, Matrix.mulVec_smul, hnull, smul_zero]
  exact ⟨unitNormal, hunit, hunitNull,
    fun probe hperp => wedgeBalance_of_unitNull_of_perp
      D C hunitNull hunit probe hperp⟩

end Gtz
