/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.NullProbeAdjugateLaw
import Gtz.Wave.CorankStratumCollapse
import Gtz.Wave.KOneBracketLedger
import Gtz.Wave.PairNormalWedgeLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The real `K1` stratum, named

`Gtz.ComplexHasKOneDominator` (Gtz/Wave/KOneComplexFeasibility.lean) names the
`K1` stratum over the complex numbers, and the complex `(6,3)` witness inhabits
it.  The real side had no such name, so the sentence "the real `K1` stratum is
empty" was not statable and ten modules of `K1` calculus had no subject.

This module supplies the name, in the PAIR MINOR vocabulary of the complex twin,
and connects it to the ANCHOR vocabulary the calculus speaks.

The predicate does not bundle the anchor data.  A bundled predicate would be
stronger than its complex mirror, and the field contrast of
`Gtz.not_complexKOneStratumEmpty_six_three` would be lost.  The bundle is not
necessary either, because the two vocabularies coincide.  The bridge is the
adjugate law of `Gtz.pairGapMinor_eq_pairMinorTotal_mul_reading_first` and its
two mirrors, which read every pair minor of a dominating triple as the second
invariant times the squared reading of the opposite atom.

## What this module settles

The gap of a `K1` dominator of a tie has corank EXACTLY one.  Corank at least
one is the tie.  Corank at most one is new, and the proof needs no dimension
theory: a second independent null direction combines with the first into a null
direction that the left live atom reads at zero, and the adjugate law then
vanishes a pair minor the stratum keeps strictly positive.

With the corank the stratum carries `Gtz.GapNullLine`, so the whole `K1` tower
applies to it directly and no theorem of that tower is restated here.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the predicate -/

/-- **THE REAL `K1` DOMINATOR.**  A dominating triple with exactly one vanishing
inside pair gap minor.  The erased atom is `erased` and the live pair is
`{liveLeft, liveRight}`.

This is the exact real mirror of `Gtz.ComplexHasKOneDominator`, substitution for
substitution, and it is the middle case of `Gtz.tripleStratum_trichotomy`. -/
def HasKOneDominator (D : WeightedDesign m 3) : Prop :=
  ∃ erased liveLeft liveRight : Fin m,
    erased ≠ liveLeft ∧ erased ≠ liveRight ∧ liveLeft ≠ liveRight
      ∧ Dominates D {erased, liveLeft, liveRight}
      ∧ pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0
      ∧ 0 < pairGapMinor (D.atom erased) (D.atom liveLeft)
      ∧ 0 < pairGapMinor (D.atom erased) (D.atom liveRight)

/-! ## Part 2 — the vocabulary bridge -/

/-- **THE THREE READINGS OF A `K1` DOMINATOR.**  At every unit null direction of
the gap, the erased atom reads zero and both live atoms read nonzero.

This is the anchor data `hax` that every theorem of the `K1` tower asks for, and
it comes from the pair minors alone.  The adjugate law reads each pair minor as
the second invariant times the squared reading of the opposite atom, so a
vanishing minor is a vanishing reading and a positive minor is a nonzero one. -/
theorem kOne_readings_of_unit_null (D : WeightedDesign m 3)
    {erased liveLeft liveRight : Fin m}
    (hel : erased ≠ liveLeft) (her : erased ≠ liveRight) (hlr : liveLeft ≠ liveRight)
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hnull : w ⬝ᵥ ((subsetSum D ({erased, liveLeft, liveRight} : Finset (Fin m)) - 1)
      *ᵥ w) = 0) :
    D.atom erased ⬝ᵥ w = 0 ∧ D.atom liveLeft ⬝ᵥ w ≠ 0 ∧ D.atom liveRight ⬝ᵥ w ≠ 0 := by
  classical
  have hres := dominator_resolves_nullDir D hdom hnull
  rw [sum_over_triple (fun c => (D.atom c ⬝ᵥ w) • D.atom c) hel her hlr] at hres
  have hfirst := pairGapMinor_eq_pairMinorTotal_mul_reading_first
    (D.atom erased) (D.atom liveLeft) (D.atom liveRight) w hres hunit
  have hsecond := pairGapMinor_eq_pairMinorTotal_mul_reading_second
    (D.atom erased) (D.atom liveLeft) (D.atom liveRight) w hres hunit
  have hthird := pairGapMinor_eq_pairMinorTotal_mul_reading_third
    (D.atom erased) (D.atom liveLeft) (D.atom liveRight) w hres hunit
  have hleft : D.atom liveLeft ⬝ᵥ w ≠ 0 := by
    intro hcontra
    rw [hcontra] at hsecond
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hsecond
    exact absurd hsecond (ne_of_gt hposRight)
  have hright : D.atom liveRight ⬝ᵥ w ≠ 0 := by
    intro hcontra
    rw [hcontra] at hthird
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hthird
    exact absurd hthird (ne_of_gt hposLeft)
  have htotal : pairMinorTotal (D.atom erased) (D.atom liveLeft) (D.atom liveRight) ≠ 0 := by
    intro hcontra
    rw [hcontra, zero_mul] at hsecond
    exact absurd hsecond (ne_of_gt hposRight)
  refine ⟨?_, hleft, hright⟩
  rw [hzero] at hfirst
  have hsq : (D.atom erased ⬝ᵥ w) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hfirst.symm with h | h
    · exact absurd h htotal
    · exact h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq

/-! ## Part 3 — the corank -/

/-- **THE `K1` GAP HAS CORANK EXACTLY ONE, AND CARRIES A NULL LINE.**

Corank at least one is the tie: no triple dominates strictly, so the gap is
positive semidefinite and singular.

Corank at most one is the content, and it needs no dimension theory.  Suppose a
probe `p` beyond the null line also kills the gap form.  The combination
`(g_L ⬝ᵥ p) • w − (g_L ⬝ᵥ w) • p` is again a null direction, and the left live
atom reads it at zero by construction.  A null direction that the left live atom
reads at zero vanishes the pair minor of the erased atom against the right live
atom, and the stratum keeps that minor strictly positive.  So the combination is
the zero vector, which pins `p` to a multiple of `w`. -/
theorem exists_gapNullLine_of_kOne (D : WeightedDesign m 3) (htie : IsTie D)
    {erased liveLeft liveRight : Fin m}
    (hel : erased ≠ liveLeft) (her : erased ≠ liveRight) (hlr : liveLeft ≠ liveRight)
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight)) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1
      ∧ GapNullLine D ({erased, liveLeft, liveRight} : Finset (Fin m)) w
      ∧ D.atom erased ⬝ᵥ w = 0
      ∧ D.atom liveLeft ⬝ᵥ w ≠ 0 ∧ D.atom liveRight ⬝ᵥ w ≠ 0 := by
  classical
  have hcard : ({erased, liveLeft, liveRight} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hel, her]),
      Finset.card_insert_of_notMem (by simp [hlr]), Finset.card_singleton]
  have hsym : (subsetSum D ({erased, liveLeft, liveRight} : Finset (Fin m)) - 1)ᵀ
      = subsetSum D ({erased, liveLeft, liveRight} : Finset (Fin m)) - 1 :=
    transpose_subsetSum_sub_one D _
  obtain ⟨seed, hseedNe, hseedNull⟩ :=
    exists_kernelVec_of_posSemidef_not_posDef hsym hdom (htie.2 _ hcard)
  obtain ⟨scale, _, hscaleNullRaw, hscaleUnitRaw⟩ :=
    exists_unit_null_of_mulVec_eq_zero hseedNull hseedNe
  obtain ⟨w, hscaleNull, hscaleUnit⟩ : ∃ w : Fin 3 → ℝ,
      (subsetSum D ({erased, liveLeft, liveRight} : Finset (Fin m)) - 1) *ᵥ w = 0
        ∧ w ⬝ᵥ w = 1 := ⟨scale • seed, hscaleNullRaw, hscaleUnitRaw⟩
  have hnull : w ⬝ᵥ ((subsetSum D ({erased, liveLeft, liveRight} : Finset (Fin m)) - 1)
      *ᵥ w) = 0 := by rw [hscaleNull, dotProduct_zero]
  obtain ⟨haxErased, haxLeft, haxRight⟩ :=
    kOne_readings_of_unit_null D hel her hlr hdom hzero hposLeft hposRight hscaleUnit hnull
  refine ⟨w, hscaleUnit, ⟨?_, hnull, ?_⟩, haxErased, haxLeft, haxRight⟩
  · intro hzeroW
    rw [hzeroW, dotProduct_zero] at hscaleUnit
    exact absurd hscaleUnit (by norm_num)
  · intro probe hprobe
    have hprobeNull : (subsetSum D ({erased, liveLeft, liveRight} : Finset (Fin m)) - 1)
        *ᵥ probe = 0 := mulVec_eq_zero_of_form_eq_zero hdom hsym hprobe
    have hblendNull : (subsetSum D ({erased, liveLeft, liveRight} : Finset (Fin m)) - 1)
        *ᵥ ((D.atom liveLeft ⬝ᵥ probe) • w - (D.atom liveLeft ⬝ᵥ w) • probe) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hscaleNull, hprobeNull, smul_zero, smul_zero, sub_zero]
    have hblendRead : D.atom liveLeft
        ⬝ᵥ ((D.atom liveLeft ⬝ᵥ probe) • w - (D.atom liveLeft ⬝ᵥ w) • probe) = 0 := by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have hblendZero :
        (D.atom liveLeft ⬝ᵥ probe) • w - (D.atom liveLeft ⬝ᵥ w) • probe = 0 := by
      by_contra hblendNe
      obtain ⟨unitScale, _, hunitNull, hunitUnit⟩ :=
        exists_unit_null_of_mulVec_eq_zero hblendNull hblendNe
      have hunitForm : (unitScale • ((D.atom liveLeft ⬝ᵥ probe) • w
            - (D.atom liveLeft ⬝ᵥ w) • probe))
          ⬝ᵥ ((subsetSum D ({erased, liveLeft, liveRight} : Finset (Fin m)) - 1)
            *ᵥ (unitScale • ((D.atom liveLeft ⬝ᵥ probe) • w
              - (D.atom liveLeft ⬝ᵥ w) • probe))) = 0 := by
        rw [hunitNull, dotProduct_zero]
      obtain ⟨_, hunitLeft, _⟩ :=
        kOne_readings_of_unit_null D hel her hlr hdom hzero hposLeft hposRight
          hunitUnit hunitForm
      refine hunitLeft ?_
      rw [dotProduct_smul, smul_eq_mul, hblendRead, mul_zero]
    refine ⟨(D.atom liveLeft ⬝ᵥ probe) / (D.atom liveLeft ⬝ᵥ w), ?_⟩
    have hpin : (D.atom liveLeft ⬝ᵥ probe) • w = (D.atom liveLeft ⬝ᵥ w) • probe :=
      sub_eq_zero.mp hblendZero
    have hsolve : ((D.atom liveLeft ⬝ᵥ probe) / (D.atom liveLeft ⬝ᵥ w)) • w = probe := by
      rw [div_eq_inv_mul, ← smul_smul, hpin, smul_smul, inv_mul_cancel₀ haxLeft, one_smul]
    exact hsolve.symm

/-! ## Part 4 — the tower applies -/

/-- **THE FREE REFUSALS OF THE REAL `K1` STRATUM.**  At a `K1` dominator of a
tie, the live pair together with any sixth atom fails to dominate strictly.
Four of the twenty triples of `(6,3)` are discharged before the fight starts. -/
theorem kOne_not_posDef_pairTriple_of_hasKOneDominator (D : WeightedDesign m 3)
    (htie : IsTie D) {erased liveLeft liveRight : Fin m}
    (hel : erased ≠ liveLeft) (her : erased ≠ liveRight) (hlr : liveLeft ≠ liveRight)
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight))
    (sixth : Fin m) (hsl : sixth ≠ liveLeft) (hsr : sixth ≠ liveRight) :
    ¬ (subsetSum D ({liveLeft, liveRight, sixth} : Finset (Fin m)) - 1).PosDef := by
  obtain ⟨w, hunit, hline, haxErased, _, _⟩ :=
    exists_gapNullLine_of_kOne D htie hel her hlr hdom hzero hposLeft hposRight
  exact kOne_not_posDef_pairTriple D hel her hlr hdom hline hunit haxErased sixth hsl hsr

/-- **THE REFUSAL BUDGET OF THE REAL `K1` STRATUM.**  A design with a `K1`
dominator is a tie exactly when the triples that MISS the live pair all refuse.
At `(6,3)` sixteen of the twenty conditions carry the whole stratum. -/
theorem kOne_isTie_iff_avoidingRefusals_of_hasKOneDominator (D : WeightedDesign m 3)
    (htie : IsTie D) {erased liveLeft liveRight : Fin m}
    (hel : erased ≠ liveLeft) (her : erased ≠ liveRight) (hlr : liveLeft ≠ liveRight)
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight)) :
    IsTie D ↔ ∀ T : Finset (Fin m), T.card = 3 → ¬ (liveLeft ∈ T ∧ liveRight ∈ T) →
      ¬ (subsetSum D T - 1).PosDef := by
  obtain ⟨w, hunit, hline, haxErased, _, _⟩ :=
    exists_gapNullLine_of_kOne D htie hel her hlr hdom hzero hposLeft hposRight
  exact kOne_isTie_iff_avoidingRefusals D hel her hlr hdom hline hunit haxErased

/-- **THE STRICT WEDGE FLOOR OF THE REAL `K1` STRATUM.**  The live pair of a
`K1` dominator of a `(6,3)` tie carries leverage total strictly above two.

This is the one theorem of the tower that consumes the corank, through the
uniqueness clause of `Gtz.GapNullLine`, and Part 3 supplies it. -/
theorem kOne_two_lt_leverageSum_of_hasKOneDominator (D : WeightedDesign 6 3)
    (htie : IsTie D) {erased liveLeft liveRight : Fin 6}
    (hel : erased ≠ liveLeft) (her : erased ≠ liveRight) (hlr : liveLeft ≠ liveRight)
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin 6)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight)) :
    2 < leverageOf (D.atom liveLeft) + leverageOf (D.atom liveRight) := by
  obtain ⟨w, hunit, hline, haxErased, _, haxRight⟩ :=
    exists_gapNullLine_of_kOne D htie hel her hlr hdom hzero hposLeft hposRight
  exact kOne_two_lt_leverageSum D hel her hlr hdom hline hunit haxErased haxRight

end Gtz
