/-
# The sharp pair block transported from a four-fan

The exchanged sharp bridge identifies a four-set determinant of `D` with the
pair minor of the complementary pair in `D*`, up to strictly positive factors.
Combined with the fan square law, this gives a local dictionary:

```
  m*_{yz} >= 0,
  m*_{yz} = 0  iff  g_c^T adj(S_ab-I) g_d = 0,
  m*_{yz} > 0  iff  g_c^T adj(S_ab-I) g_d != 0,
```

whenever `{y,z}^c = {a,b,c,d}` and `c,d` are two fan completions of the
positive pair `{a,b}`.

This is the promised transport of the primitive four-fan into a nonnegative
pair-minor block of the sharp design.  No global pair-family hypothesis is
used.
-/
import Gtz.Wave.FourFanAdjugateCross
import Gtz.Ties.FiveThreeRankTwoDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. Local exchanged sign bridges -/

/-- A nonnegative complementary gap determinant gives a nonnegative pair
minor in the sharp design, locally and without a family-level hypothesis. -/
theorem naimarkSharp_pairGapMinor_nonneg_of_complGapDet_nonneg
    {D : WeightedDesign 6 3} (N : NaimarkDual D 3) (F : SharpFrame N)
    (hm : 2 ≤ 6) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {first second : Fin 6} (hne : first ≠ second)
    (hdet : 0 ≤ (subsetSum D (({first, second} : Finset (Fin 6))ᶜ) - 1).det) :
    0 ≤ pairGapMinor ((naimarkSharpDesign F hm).atom first)
      ((naimarkSharpDesign F hm).atom second) := by
  have hbridge := naimarkSharp_exchanged_complPair_gap_det
    N F hm congruence hunit hcongr hne
  rw [pairGapForm_eq_pairGapMinor] at hbridge
  have hweightFirst : 0 < D.weight first := D.weight_pos first
  have hweightSecond : 0 < D.weight second := D.weight_pos second
  have hcoFirst : 0 < 1 - D.weight first := by
    linarith [weight_lt_one D hm first]
  have hcoSecond : 0 < 1 - D.weight second := by
    linarith [weight_lt_one D hm second]
  have hInvDet : (congruence⁻¹).det ≠ 0 :=
    (Matrix.isUnit_nonsing_inv_det congruence hunit).ne_zero
  have hleftFactor : 0 < (1 - D.weight first) * (1 - D.weight second) :=
    mul_pos hcoFirst hcoSecond
  have hrightFactor : 0 < (congruence⁻¹).det ^ 2
      * (D.weight first * D.weight second) :=
    mul_pos (sq_pos_of_ne_zero hInvDet) (mul_pos hweightFirst hweightSecond)
  have hleft : 0 ≤ (1 - D.weight first) * (1 - D.weight second)
      * (subsetSum D (({first, second} : Finset (Fin 6))ᶜ) - 1).det :=
    mul_nonneg hleftFactor.le hdet
  nlinarith

/-- The local exchanged bridge preserves the zero locus exactly. -/
theorem naimarkSharp_pairGapMinor_eq_zero_iff_complGapDet_eq_zero
    {D : WeightedDesign 6 3} (N : NaimarkDual D 3) (F : SharpFrame N)
    (hm : 2 ≤ 6) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {first second : Fin 6} (hne : first ≠ second) :
    pairGapMinor ((naimarkSharpDesign F hm).atom first)
        ((naimarkSharpDesign F hm).atom second) = 0
      ↔ (subsetSum D (({first, second} : Finset (Fin 6))ᶜ) - 1).det = 0 := by
  have hbridge := naimarkSharp_exchanged_complPair_gap_det
    N F hm congruence hunit hcongr hne
  rw [pairGapForm_eq_pairGapMinor] at hbridge
  have hleftFactor : (1 - D.weight first) * (1 - D.weight second) ≠ 0 := by
    exact mul_ne_zero
      (ne_of_gt (by linarith [weight_lt_one D hm first]))
      (ne_of_gt (by linarith [weight_lt_one D hm second]))
  have hInvDet : (congruence⁻¹).det ≠ 0 :=
    (Matrix.isUnit_nonsing_inv_det congruence hunit).ne_zero
  have hrightFactor : (congruence⁻¹).det ^ 2
      * (D.weight first * D.weight second) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hInvDet)
      (mul_ne_zero (D.weight_pos first).ne' (D.weight_pos second).ne')
  constructor
  · intro hzero
    rw [hzero, mul_zero] at hbridge
    exact (mul_eq_zero.mp hbridge).resolve_left hleftFactor
  · intro hzero
    rw [hzero, mul_zero] at hbridge
    have hproduct : (congruence⁻¹).det ^ 2 *
        (D.weight first * D.weight second) *
          pairGapMinor ((naimarkSharpDesign F hm).atom first)
            ((naimarkSharpDesign F hm).atom second) = 0 := hbridge.symm
    exact (mul_eq_zero.mp hproduct).resolve_left hrightFactor

/-- A strictly positive complementary determinant gives a strictly positive
sharp pair minor. -/
theorem naimarkSharp_pairGapMinor_pos_of_complGapDet_pos
    {D : WeightedDesign 6 3} (N : NaimarkDual D 3) (F : SharpFrame N)
    (hm : 2 ≤ 6) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {first second : Fin 6} (hne : first ≠ second)
    (hdet : 0 < (subsetSum D (({first, second} : Finset (Fin 6))ᶜ) - 1).det) :
    0 < pairGapMinor ((naimarkSharpDesign F hm).atom first)
      ((naimarkSharpDesign F hm).atom second) := by
  have hnonneg := naimarkSharp_pairGapMinor_nonneg_of_complGapDet_nonneg
    N F hm congruence hunit hcongr hne hdet.le
  have hzero := naimarkSharp_pairGapMinor_eq_zero_iff_complGapDet_eq_zero
    N F hm congruence hunit hcongr hne
  have hminorNe : pairGapMinor ((naimarkSharpDesign F hm).atom first)
      ((naimarkSharpDesign F hm).atom second) ≠ 0 := by
    intro hminorZero
    exact (ne_of_gt hdet) (hzero.mp hminorZero)
  exact lt_of_le_of_ne hnonneg (Ne.symm hminorNe)

/-! ## 2. One sharp pair supplied by two fan completions -/

/-- **A FAN FOUR-SET GIVES A NONNEGATIVE COMPLEMENTARY SHARP PAIR.** -/
theorem naimarkSharp_pairGapMinor_nonneg_of_fourFan_compl
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {fanFirst fanSecond completionFirst completionSecond sharpFirst sharpSecond : Fin 6}
    (hfanPair : fanFirst ≠ fanSecond)
    (hfanFirstCompletionFirst : fanFirst ≠ completionFirst)
    (hfanSecondCompletionFirst : fanSecond ≠ completionFirst)
    (hfanFirstCompletionSecond : fanFirst ≠ completionSecond)
    (hfanSecondCompletionSecond : fanSecond ≠ completionSecond)
    (hcompletion : completionFirst ≠ completionSecond)
    (hsharp : sharpFirst ≠ sharpSecond)
    (hcompl : (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ)
      = {fanFirst, fanSecond, completionFirst, completionSecond})
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (hdomFirst : Dominates D {fanFirst, fanSecond, completionFirst})
    (hdomSecond : Dominates D {fanFirst, fanSecond, completionSecond}) :
    0 ≤ pairGapMinor ((naimarkSharpDesign F hm).atom sharpFirst)
      ((naimarkSharpDesign F hm).atom sharpSecond) := by
  have hfour := fourSetGapDet_nonneg_of_fourFanPair D htie hfanPair
    hfanFirstCompletionFirst hfanSecondCompletionFirst
    hfanFirstCompletionSecond hfanSecondCompletionSecond hcompletion
    hminor hdomFirst hdomSecond
  have hdet : 0 ≤
      (subsetSum D (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ) - 1).det := by
    rw [hcompl]
    exact hfour
  exact naimarkSharp_pairGapMinor_nonneg_of_complGapDet_nonneg
    N F hm congruence hunit hcongr hsharp hdet

/-- **THE FAN EQUALITY LOCUS IS THE SHARP ZERO-PAIR LOCUS.** -/
theorem naimarkSharp_pairGapMinor_eq_zero_iff_adjugateCross_eq_zero_of_fourFan_compl
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {fanFirst fanSecond completionFirst completionSecond sharpFirst sharpSecond : Fin 6}
    (hfanPair : fanFirst ≠ fanSecond)
    (hfanFirstCompletionFirst : fanFirst ≠ completionFirst)
    (hfanSecondCompletionFirst : fanSecond ≠ completionFirst)
    (hfanFirstCompletionSecond : fanFirst ≠ completionSecond)
    (hfanSecondCompletionSecond : fanSecond ≠ completionSecond)
    (hcompletion : completionFirst ≠ completionSecond)
    (hsharp : sharpFirst ≠ sharpSecond)
    (hcompl : (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ)
      = {fanFirst, fanSecond, completionFirst, completionSecond})
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (hdomFirst : Dominates D {fanFirst, fanSecond, completionFirst})
    (hdomSecond : Dominates D {fanFirst, fanSecond, completionSecond}) :
    pairGapMinor ((naimarkSharpDesign F hm).atom sharpFirst)
        ((naimarkSharpDesign F hm).atom sharpSecond) = 0
      ↔ D.atom completionFirst ⬝ᵥ
          ((subsetSum D {fanFirst, fanSecond} - 1).adjugate
            *ᵥ D.atom completionSecond) = 0 := by
  have hsharpZero := naimarkSharp_pairGapMinor_eq_zero_iff_complGapDet_eq_zero
    N F hm congruence hunit hcongr hsharp
  have hfanZero :=
    fourSetGapDet_eq_zero_iff_adjugateCross_eq_zero_of_fourFanPair
      D htie hfanPair hfanFirstCompletionFirst hfanSecondCompletionFirst
      hfanFirstCompletionSecond hfanSecondCompletionSecond hcompletion
      hminor hdomFirst hdomSecond
  rw [hcompl] at hsharpZero
  exact hsharpZero.trans hfanZero

/-- The strict sharp-pair branch is exactly a nonzero fan adjugate cross-reading. -/
theorem naimarkSharp_pairGapMinor_pos_iff_adjugateCross_ne_zero_of_fourFan_compl
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {fanFirst fanSecond completionFirst completionSecond sharpFirst sharpSecond : Fin 6}
    (hfanPair : fanFirst ≠ fanSecond)
    (hfanFirstCompletionFirst : fanFirst ≠ completionFirst)
    (hfanSecondCompletionFirst : fanSecond ≠ completionFirst)
    (hfanFirstCompletionSecond : fanFirst ≠ completionSecond)
    (hfanSecondCompletionSecond : fanSecond ≠ completionSecond)
    (hcompletion : completionFirst ≠ completionSecond)
    (hsharp : sharpFirst ≠ sharpSecond)
    (hcompl : (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ)
      = {fanFirst, fanSecond, completionFirst, completionSecond})
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (hdomFirst : Dominates D {fanFirst, fanSecond, completionFirst})
    (hdomSecond : Dominates D {fanFirst, fanSecond, completionSecond}) :
    0 < pairGapMinor ((naimarkSharpDesign F hm).atom sharpFirst)
        ((naimarkSharpDesign F hm).atom sharpSecond)
      ↔ D.atom completionFirst ⬝ᵥ
          ((subsetSum D {fanFirst, fanSecond} - 1).adjugate
            *ᵥ D.atom completionSecond) ≠ 0 := by
  have hnonneg := naimarkSharp_pairGapMinor_nonneg_of_fourFan_compl
    D htie N F hm congruence hunit hcongr hfanPair
    hfanFirstCompletionFirst hfanSecondCompletionFirst
    hfanFirstCompletionSecond hfanSecondCompletionSecond hcompletion
    hsharp hcompl hminor hdomFirst hdomSecond
  have hzero :=
    naimarkSharp_pairGapMinor_eq_zero_iff_adjugateCross_eq_zero_of_fourFan_compl
      D htie N F hm congruence hunit hcongr hfanPair
      hfanFirstCompletionFirst hfanSecondCompletionFirst
      hfanFirstCompletionSecond hfanSecondCompletionSecond hcompletion
      hsharp hcompl hminor hdomFirst hdomSecond
  constructor
  · intro hpos hcrossZero
    exact (ne_of_gt hpos) (hzero.mpr hcrossZero)
  · intro hcrossNe
    have hminorNe : pairGapMinor ((naimarkSharpDesign F hm).atom sharpFirst)
        ((naimarkSharpDesign F hm).atom sharpSecond) ≠ 0 := by
      intro hminorZero
      exact hcrossNe (hzero.mp hminorZero)
    exact lt_of_le_of_ne hnonneg (Ne.symm hminorNe)

/-! ## 3. The whole complementary sharp block -/

/-- **A POSITIVE FOUR-FAN TRANSPORTS TO A NONNEGATIVE SIX-EDGE BLOCK IN THE
SHARP DESIGN.**  Every pair of labels outside the fan pair is nonnegative
after sharp transport. -/
theorem naimarkSharp_pairGapMinor_nonneg_on_outside_of_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {fanFirst fanSecond : Fin 6} (hfanPair : fanFirst ≠ fanSecond)
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (hfan : ∀ completion : Fin 6,
      completion ≠ fanFirst → completion ≠ fanSecond →
        Dominates D {fanFirst, fanSecond, completion}) :
    ∀ sharpFirst sharpSecond : Fin 6,
      sharpFirst ≠ fanFirst → sharpFirst ≠ fanSecond →
      sharpSecond ≠ fanFirst → sharpSecond ≠ fanSecond →
      sharpFirst ≠ sharpSecond →
      0 ≤ pairGapMinor ((naimarkSharpDesign F hm).atom sharpFirst)
        ((naimarkSharpDesign F hm).atom sharpSecond) := by
  classical
  intro sharpFirst sharpSecond hsharpFirstFanFirst hsharpFirstFanSecond
    hsharpSecondFanFirst hsharpSecondFanSecond hsharpPair
  let fourSet : Finset (Fin 6) := ({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ
  let fanSet : Finset (Fin 6) := {fanFirst, fanSecond}
  let remaining : Finset (Fin 6) := fourSet \ fanSet
  have hsharpCard : ({sharpFirst, sharpSecond} : Finset (Fin 6)).card = 2 :=
    Finset.card_pair hsharpPair
  have hfourCard : fourSet.card = 4 := by
    dsimp only [fourSet]
    rw [Finset.card_compl, hsharpCard]
    norm_num
  have hfanCard : fanSet.card = 2 := by
    dsimp only [fanSet]
    exact Finset.card_pair hfanPair
  have hfanSubset : fanSet ⊆ fourSet := by
    intro label hlabel
    have hnotSharp : label ≠ sharpFirst ∧ label ≠ sharpSecond := by
      simp only [fanSet, Finset.mem_insert, Finset.mem_singleton] at hlabel
      rcases hlabel with rfl | rfl
      · exact ⟨Ne.symm hsharpFirstFanFirst, Ne.symm hsharpSecondFanFirst⟩
      · exact ⟨Ne.symm hsharpFirstFanSecond, Ne.symm hsharpSecondFanSecond⟩
    change label ∈ (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ)
    rw [Finset.mem_compl]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact hnotSharp
  have hremainingCard : remaining.card = 2 := by
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset hfanSubset, hfourCard, hfanCard]
  obtain ⟨completionFirst, completionSecond, hcompletion, hremaining⟩ :=
    Finset.card_eq_two.mp hremainingCard
  have hcompletionFirstMem : completionFirst ∈ remaining := by
    rw [hremaining]
    exact Finset.mem_insert_self _ _
  have hcompletionSecondMem : completionSecond ∈ remaining := by
    rw [hremaining]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcompletionFirstNot : completionFirst ∉ fanSet :=
    (Finset.mem_sdiff.mp hcompletionFirstMem).2
  have hcompletionSecondNot : completionSecond ∉ fanSet :=
    (Finset.mem_sdiff.mp hcompletionSecondMem).2
  have hcompletionFirstNe : completionFirst ≠ fanFirst ∧ completionFirst ≠ fanSecond := by
    simpa only [fanSet, Finset.mem_insert, Finset.mem_singleton, not_or]
      using hcompletionFirstNot
  have hcompletionSecondNe : completionSecond ≠ fanFirst ∧ completionSecond ≠ fanSecond := by
    simpa only [fanSet, Finset.mem_insert, Finset.mem_singleton, not_or]
      using hcompletionSecondNot
  have hcompl : (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ)
      = {fanFirst, fanSecond, completionFirst, completionSecond} := by
    change fourSet = {fanFirst, fanSecond, completionFirst, completionSecond}
    ext label
    have hdecomp : label ∈ fourSet ↔ label ∈ remaining ∨ label ∈ fanSet := by
      constructor
      · intro hlabel
        by_cases hfanLabel : label ∈ fanSet
        · exact Or.inr hfanLabel
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hlabel, hfanLabel⟩)
      · rintro (hlabel | hlabel)
        · exact (Finset.mem_sdiff.mp hlabel).1
        · exact hfanSubset hlabel
    rw [hdecomp, hremaining]
    simp only [fanSet, Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact naimarkSharp_pairGapMinor_nonneg_of_fourFan_compl
    D htie N F hm congruence hunit hcongr hfanPair
    (Ne.symm hcompletionFirstNe.1) (Ne.symm hcompletionFirstNe.2)
    (Ne.symm hcompletionSecondNe.1) (Ne.symm hcompletionSecondNe.2)
    hcompletion hsharpPair hcompl hminor
    (hfan completionFirst hcompletionFirstNe.1 hcompletionFirstNe.2)
    (hfan completionSecond hcompletionSecondNe.1 hcompletionSecondNe.2)

/-! ## 4. The block cannot vanish identically -/

/-- Four vectors with the same nonzero self-reading under a bilinear form
cannot have all six cross-readings zero in dimension three. -/
theorem exists_adjugateCross_ne_zero_of_four_equal_selfReadings
    (form : Matrix (Fin 3) (Fin 3) ℝ) (vec : Fin 4 → Fin 3 → ℝ)
    {level : ℝ} (hlevel : level ≠ 0)
    (hself : ∀ i, vec i ⬝ᵥ (form *ᵥ vec i) = level) :
    ∃ i j : Fin 4, i ≠ j ∧ vec i ⬝ᵥ (form *ᵥ vec j) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hcross : ∀ i j : Fin 4, i ≠ j → vec i ⬝ᵥ (form *ᵥ vec j) = 0 :=
    hnone
  have hindependent : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro coefficient hsum j
    have hdot := congrArg (fun value : Fin 3 → ℝ =>
      value ⬝ᵥ (form *ᵥ vec j)) hsum
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul,
      zero_dotProduct] at hdot
    have hisolate : coefficient j * level
        = ∑ i, coefficient i * (vec i ⬝ᵥ (form *ᵥ vec j)) := by
      rw [Finset.sum_eq_single j]
      · rw [hself]
      · intro i _ hij
        rw [hcross i j hij]
        ring
      · simp
    rw [← hisolate] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right hlevel
  have hcard := hindependent.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- **A POSITIVE FOUR-FAN HAS A STRICT FOUR-SET.**  Among any enumeration of
its four outside atoms, some pair has nonzero adjugate cross-reading and hence
strictly positive four-set determinant. -/
theorem exists_fourSetGapDet_pos_of_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {fanFirst fanSecond : Fin 6} (hfanPair : fanFirst ≠ fanSecond)
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (outside : Fin 4 → Fin 6) (houtsideInjective : Function.Injective outside)
    (houtside : ∀ i, outside i ≠ fanFirst ∧ outside i ≠ fanSecond)
    (hfan : ∀ i, Dominates D {fanFirst, fanSecond, outside i}) :
    ∃ i j : Fin 4, i ≠ j ∧
      0 < (subsetSum D {fanFirst, fanSecond, outside i, outside j} - 1).det := by
  let pairForm : Matrix (Fin 3) (Fin 3) ℝ :=
    subsetSum D {fanFirst, fanSecond} - 1
  have hpairDet : pairForm.det
      = -pairGapMinor (D.atom fanFirst) (D.atom fanSecond) := by
    dsimp only [pairForm]
    rw [subsetSum, Finset.sum_pair hfanPair, det_pairGap_eq_neg_pairGapMinor]
  have hself : ∀ i : Fin 4,
      D.atom (outside i) ⬝ᵥ (pairForm.adjugate *ᵥ D.atom (outside i))
        = pairGapMinor (D.atom fanFirst) (D.atom fanSecond) := by
    intro i
    have hcard : ({fanFirst, fanSecond, outside i} : Finset (Fin 6)).card = 3 :=
      card_triple_eq hfanPair (Ne.symm (houtside i).1) (Ne.symm (houtside i).2)
    have hzero := gapDet_eq_zero_of_dominates_of_isTie D htie hcard (hfan i)
    have hupdate : pairForm + atomMatrix (D.atom (outside i))
        = subsetSum D {fanFirst, fanSecond, outside i} - 1 := by
      dsimp only [pairForm]
      rw [← subsetSum_insert_sub_one D
        (by simp [houtside i |>.1, houtside i |>.2])]
      congr 2
      ext label
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hone := det_add_atomMatrix_fin_three pairForm (D.atom (outside i))
    rw [hupdate, hzero, hpairDet] at hone
    linarith
  obtain ⟨i, j, hij, hcross⟩ :=
    exists_adjugateCross_ne_zero_of_four_equal_selfReadings
      pairForm.adjugate (fun index => D.atom (outside index)) hminor.ne' hself
  have houtIJ : outside i ≠ outside j := houtsideInjective.ne hij
  have hidentity :=
    pairGapMinor_mul_fourSetGapDet_eq_sq_adjugateCross_of_two_dominates
      D htie hfanPair (Ne.symm (houtside i).1) (Ne.symm (houtside i).2)
      (Ne.symm (houtside j).1) (Ne.symm (houtside j).2) houtIJ
      (hfan i) (hfan j)
  refine ⟨i, j, hij, ?_⟩
  have hcrossSq : 0 < (D.atom (outside i) ⬝ᵥ
      ((subsetSum D {fanFirst, fanSecond} - 1).adjugate
        *ᵥ D.atom (outside j))) ^ 2 := sq_pos_of_ne_zero hcross
  nlinarith

/-- **A POSITIVE FOUR-FAN PRODUCES A STRICT PAIR IN THE COMPLEMENTARY SHARP
BLOCK.**  The four outside labels are supplied as an injective enumeration;
the resulting sharp pair avoids the original fan pair. -/
theorem exists_naimarkSharp_pairGapMinor_pos_on_outside_of_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {fanFirst fanSecond : Fin 6} (hfanPair : fanFirst ≠ fanSecond)
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (outside : Fin 4 → Fin 6) (houtsideInjective : Function.Injective outside)
    (houtside : ∀ i, outside i ≠ fanFirst ∧ outside i ≠ fanSecond)
    (hfan : ∀ i, Dominates D {fanFirst, fanSecond, outside i}) :
    ∃ sharpFirst sharpSecond : Fin 6,
      sharpFirst ≠ sharpSecond
        ∧ sharpFirst ≠ fanFirst ∧ sharpFirst ≠ fanSecond
        ∧ sharpSecond ≠ fanFirst ∧ sharpSecond ≠ fanSecond
        ∧ 0 < pairGapMinor ((naimarkSharpDesign F hm).atom sharpFirst)
          ((naimarkSharpDesign F hm).atom sharpSecond) := by
  classical
  obtain ⟨i, j, hij, hfourPos⟩ := exists_fourSetGapDet_pos_of_fourFan
    D htie hfanPair hminor outside houtsideInjective houtside hfan
  let fourSet : Finset (Fin 6) :=
    {fanFirst, fanSecond, outside i, outside j}
  have houtIJ : outside i ≠ outside j := houtsideInjective.ne hij
  have hfourCard : fourSet.card = 4 := by
    apply Finset.card_eq_four.mpr
    exact ⟨fanFirst, fanSecond, outside i, outside j,
      hfanPair, Ne.symm (houtside i).1, Ne.symm (houtside j).1,
      Ne.symm (houtside i).2, Ne.symm (houtside j).2, houtIJ, rfl⟩
  have hcomplCard : fourSetᶜ.card = 2 := by
    rw [Finset.card_compl, hfourCard]
    norm_num
  obtain ⟨sharpFirst, sharpSecond, hsharpPair, hpairSet⟩ :=
    Finset.card_eq_two.mp hcomplCard
  have hsharpFirstMem : sharpFirst ∈ fourSetᶜ := by
    rw [hpairSet]
    exact Finset.mem_insert_self _ _
  have hsharpSecondMem : sharpSecond ∈ fourSetᶜ := by
    rw [hpairSet]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsharpFirstNot := Finset.mem_compl.mp hsharpFirstMem
  have hsharpSecondNot := Finset.mem_compl.mp hsharpSecondMem
  have hsharpFirstOutside : sharpFirst ≠ fanFirst ∧ sharpFirst ≠ fanSecond := by
    simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hsharpFirstNot
    push Not at hsharpFirstNot
    exact ⟨hsharpFirstNot.1, hsharpFirstNot.2.1⟩
  have hsharpSecondOutside : sharpSecond ≠ fanFirst ∧ sharpSecond ≠ fanSecond := by
    simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hsharpSecondNot
    push Not at hsharpSecondNot
    exact ⟨hsharpSecondNot.1, hsharpSecondNot.2.1⟩
  have hcomplement : (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ) = fourSet := by
    rw [← hpairSet]
    simp
  have hdet : 0 <
      (subsetSum D (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ) - 1).det := by
    rw [hcomplement]
    exact hfourPos
  exact ⟨sharpFirst, sharpSecond, hsharpPair,
    hsharpFirstOutside.1, hsharpFirstOutside.2,
    hsharpSecondOutside.1, hsharpSecondOutside.2,
    naimarkSharp_pairGapMinor_pos_of_complGapDet_pos
      N F hm congruence hunit hcongr hsharpPair hdet⟩

end Gtz
