/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.RefusalDirectionSelector
import Gtz.Wave.KOneRealPredicate
import Gtz.Wave.KOneNormalForm
import Gtz.LinAlg.PsdKit
import Gtz.Wave.FourSetCoweightCap
import Gtz.Wave.KOneTransverse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The refusal concentration family, and the `K1` outside-refusal weight law

Every refusal of a tie is a statement about atoms.  Parseval is a statement
about weights.  This module couples them, in one mechanism that both open
corank campaigns keep meeting.

**THE MECHANISM.**  A refused subset `T` has a refusal direction: some `xi`
reads the gap form of `T` at or below zero.  The unweighted readings of `T`
along `xi` then total at most `|xi|^2`.  Parseval says the weighted readings
of ALL atoms along `xi` total exactly `|xi|^2`.  When every weight on `T` is
at most `tbar`, the atoms OUTSIDE `T` must carry at least `(1 - tbar)|xi|^2`
of weighted reading.  A refusal therefore CONCENTRATES the complement's
weighted moment along its own refusal direction.

**THE FAMILY.**  At a `(6,3)` tie all twenty triples refuse, so the tie
carries twenty concentration witnesses at once.  Two corollaries need no
stratum: the complement of every refused subset carries weighted leverage at
least `1 - tbar`, and every triple of a tie carries weighted leverage at most
`2 + tbar`.

**THE `K1` LAW.**  At a `K1` dominator the anchored bracket law resolves the
live pair's readings, and the concentration witness of the outside triple
becomes a pure weight-and-leverage inequality:

  `1 - tbar <= t_x * l_x + max(t_y, t_z) * (l_y + l_z - 1)` .

The left side is the outside weight deficit, and the right side is what the
dominator can pay.  This is a necessary law of every real `K1` tie, and the
weights carry it.

The family is field-blind: the complex `(6,3)` witness satisfies every
member.  The instruments here are necessary laws for the kill, not the kill.
The kill must still route through a straddle.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 2 — the concentration law -/

/-- **REFUSAL CONCENTRATION.**  A refused subset whose weights are at most
`tbar` forces the complement to carry weighted reading at least
`(1 - tbar)|xi|^2` along some refusal direction `xi`.

The subset reads `xi` with square total at most `|xi|^2`, because the gap
form there is nonpositive.  Parseval fixes the full weighted total at
`|xi|^2`.  The subset's weighted share is at most `tbar` times its unweighted
share.  The complement carries the rest. -/
theorem refusal_concentration (D : WeightedDesign m 3) (T : Finset (Fin m))
    (hrefuse : ¬ (subsetSum D T - 1).PosDef)
    {tbar : ℝ} (h0 : 0 ≤ tbar) (htbar : ∀ c ∈ T, D.weight c ≤ tbar) :
    ∃ xi : Fin 3 → ℝ, xi ≠ 0 ∧
      (1 - tbar) * (xi ⬝ᵥ xi) ≤ ∑ c ∈ Tᶜ, D.weight c * (D.atom c ⬝ᵥ xi) ^ 2 := by
  classical
  obtain ⟨xi, hne, hle⟩ := exists_refusal_direction D T hrefuse
  refine ⟨xi, hne, ?_⟩
  rw [quadForm_subsetSum_sub_one] at hle
  have hread : ∑ c ∈ T, (D.atom c ⬝ᵥ xi) ^ 2 ≤ xi ⬝ᵥ xi := by linarith
  have hsplit := Finset.sum_add_sum_compl T
    (fun c => D.weight c * (D.atom c ⬝ᵥ xi) ^ 2)
  rw [parseval_probe_form D xi] at hsplit
  have hshare : ∑ c ∈ T, D.weight c * (D.atom c ⬝ᵥ xi) ^ 2
      ≤ tbar * (xi ⬝ᵥ xi) := by
    calc ∑ c ∈ T, D.weight c * (D.atom c ⬝ᵥ xi) ^ 2
        ≤ ∑ c ∈ T, tbar * (D.atom c ⬝ᵥ xi) ^ 2 :=
          Finset.sum_le_sum fun c hc =>
            mul_le_mul_of_nonneg_right (htbar c hc) (sq_nonneg _)
      _ = tbar * ∑ c ∈ T, (D.atom c ⬝ᵥ xi) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ tbar * (xi ⬝ᵥ xi) := mul_le_mul_of_nonneg_left hread h0
  linarith

/-- **THE COMPLEMENT LEVERAGE FLOOR.**  The complement of a refused subset
carries weighted leverage at least the weight deficit `1 - tbar`. -/
theorem refusal_complement_weighted_leverage_floor (D : WeightedDesign m 3)
    (T : Finset (Fin m)) (hrefuse : ¬ (subsetSum D T - 1).PosDef)
    {tbar : ℝ} (h0 : 0 ≤ tbar) (htbar : ∀ c ∈ T, D.weight c ≤ tbar) :
    1 - tbar ≤ ∑ c ∈ Tᶜ, D.weight c * leverageOf (D.atom c) := by
  classical
  obtain ⟨xi, hne, hconc⟩ := refusal_concentration D T hrefuse h0 htbar
  have hxi : 0 < xi ⬝ᵥ xi := dotProduct_self_pos hne
  have hbound : ∑ c ∈ Tᶜ, D.weight c * (D.atom c ⬝ᵥ xi) ^ 2
      ≤ (∑ c ∈ Tᶜ, D.weight c * leverageOf (D.atom c)) * (xi ⬝ᵥ xi) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    have hcs : (D.atom c ⬝ᵥ xi) ^ 2
        ≤ leverageOf (D.atom c) * (xi ⬝ᵥ xi) := by
      rw [leverageOf_eq_dotProduct]
      exact dotProduct_sq_le_mul (D.atom c) xi
    calc D.weight c * (D.atom c ⬝ᵥ xi) ^ 2
        ≤ D.weight c * (leverageOf (D.atom c) * (xi ⬝ᵥ xi)) :=
          mul_le_mul_of_nonneg_left hcs (D.weight_pos c).le
      _ = D.weight c * leverageOf (D.atom c) * (xi ⬝ᵥ xi) := by ring
  nlinarith [hconc, hbound, hxi]

/-- **THE TRIPLE WEIGHTED LEVERAGE CAP OF A TIE.**  Every triple of a tie
carries weighted leverage at most `2 + tbar`, where `tbar` bounds the
triple's own weights.  The refusal of the triple itself pays for it, through
the complement floor and the mass identity `sum t l = 3`. -/
theorem tie_triple_weighted_leverage_cap (D : WeightedDesign m 3)
    (htie : IsTie D) (T : Finset (Fin m)) (hcard : T.card = 3)
    {tbar : ℝ} (h0 : 0 ≤ tbar) (htbar : ∀ c ∈ T, D.weight c ≤ tbar) :
    ∑ c ∈ T, D.weight c * leverageOf (D.atom c) ≤ 2 + tbar := by
  classical
  have hfloor := refusal_complement_weighted_leverage_floor D T
    (htie.2 T hcard) h0 htbar
  have hsplit := Finset.sum_add_sum_compl T
    (fun c => D.weight c * leverageOf (D.atom c))
  have hmass := sum_weight_mul_leverage D
  rw [hmass] at hsplit
  have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [hthree] at hsplit
  linarith

/-! ## Part 3 — the `K1` outside-refusal weight law -/

/-- **THE `K1` OUTSIDE-REFUSAL WEIGHT LAW.**  At a `K1` dominator of a tie,
the refusal of the outside triple reads as a weight-and-leverage inequality:

  `1 - tbar <= t_x * l_x + max(t_y, t_z) * (l_y + l_z - 1)` .

The concentration witness of the outside triple lands on the dominator.  The
erased atom pays through Cauchy-Schwarz.  The live pair pays through the
anchored bracket law, whose bracket term and null term are both nonnegative
because the pair carries leverage two. -/
theorem kOne_outsideRefusal_weight_law (D : WeightedDesign 6 3)
    (htie : IsTie D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {w : Fin 3 → ℝ} (hline : GapNullLine D ({x, y, z} : Finset (Fin 6)) w)
    (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    {tbar : ℝ} (h0 : 0 ≤ tbar)
    (htbar : ∀ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), D.weight d ≤ tbar) :
    1 - tbar
      ≤ D.weight x * leverageOf (D.atom x)
        + max (D.weight y) (D.weight z)
          * (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) := by
  classical
  have hanchor := kOne_pairAnchor D hxy hxz hyz hdominates hline.2.1 hax
  have hA := kOne_two_le_leverageSum D hxy hxz hyz hdominates hline hunit hax
  have hcardC : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hcardOut : (({x, y, z} : Finset (Fin 6))ᶜ).card = 3 := by
    rw [Finset.card_compl, hcardC]
    simp
  obtain ⟨xi, hne, hconc⟩ := refusal_concentration D
    (({x, y, z} : Finset (Fin 6))ᶜ) (htie.2 _ hcardOut) h0 htbar
  rw [compl_compl] at hconc
  have hxi : 0 < xi ⬝ᵥ xi := dotProduct_self_pos hne
  rw [Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_insert (by simp [hyz]), Finset.sum_singleton] at hconc
  -- the erased atom pays through Cauchy-Schwarz
  have hxpay : D.weight x * (D.atom x ⬝ᵥ xi) ^ 2
      ≤ D.weight x * leverageOf (D.atom x) * (xi ⬝ᵥ xi) := by
    have hcs : (D.atom x ⬝ᵥ xi) ^ 2
        ≤ leverageOf (D.atom x) * (xi ⬝ᵥ xi) := by
      rw [leverageOf_eq_dotProduct]
      exact dotProduct_sq_le_mul (D.atom x) xi
    nlinarith [hcs, (D.weight_pos x).le]
  -- the live pair pays through the anchored bracket law
  have hbracket := pairAnchor_bracket_general (g := xi) hanchor hunit
  have hpairform : (xi ⬝ᵥ D.atom y) ^ 2 + (xi ⬝ᵥ D.atom z) ^ 2
      ≤ (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (xi ⬝ᵥ xi) := by
    have hb2 : 0 ≤ tripleBracket xi (D.atom y) (D.atom z) ^ 2 := sq_nonneg _
    have hw2 : 0 ≤ (leverageOf (D.atom y) + leverageOf (D.atom z) - 2)
        * (xi ⬝ᵥ w) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hlev : leverageOf xi = xi ⬝ᵥ xi := leverageOf_eq_dotProduct xi
    nlinarith [hbracket, hb2, hw2, hlev]
  have hymax : D.weight y ≤ max (D.weight y) (D.weight z) := le_max_left _ _
  have hzmax : D.weight z ≤ max (D.weight y) (D.weight z) := le_max_right _ _
  have hmax0 : 0 ≤ max (D.weight y) (D.weight z) :=
    le_trans (D.weight_pos y).le hymax
  have hpairpay : D.weight y * (D.atom y ⬝ᵥ xi) ^ 2
        + D.weight z * (D.atom z ⬝ᵥ xi) ^ 2
      ≤ max (D.weight y) (D.weight z)
          * (leverageOf (D.atom y) + leverageOf (D.atom z) - 1)
          * (xi ⬝ᵥ xi) := by
    have hy2 : (D.atom y ⬝ᵥ xi) ^ 2 = (xi ⬝ᵥ D.atom y) ^ 2 := by
      rw [dotProduct_comm]
    have hz2 : (D.atom z ⬝ᵥ xi) ^ 2 = (xi ⬝ᵥ D.atom z) ^ 2 := by
      rw [dotProduct_comm]
    rw [hy2, hz2]
    nlinarith [hpairform, hymax, hzmax, hmax0, sq_nonneg (xi ⬝ᵥ D.atom y),
      sq_nonneg (xi ⬝ᵥ D.atom z)]
  nlinarith [hconc, hxpay, hpairpay, hxi]

/-- **THE PREDICATE FORM.**  The outside-refusal weight law at a real `K1`
dominator, with the anchor data constructed from the pair minors. -/
theorem kOne_outsideRefusal_weight_law_of_hasKOneDominator
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {erased liveLeft liveRight : Fin 6}
    (hel : erased ≠ liveLeft) (her : erased ≠ liveRight)
    (hlr : liveLeft ≠ liveRight)
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin 6)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight))
    {tbar : ℝ} (h0 : 0 ≤ tbar)
    (htbar : ∀ d ∈ (({erased, liveLeft, liveRight} : Finset (Fin 6))ᶜ),
      D.weight d ≤ tbar) :
    1 - tbar
      ≤ D.weight erased * leverageOf (D.atom erased)
        + max (D.weight liveLeft) (D.weight liveRight)
          * (leverageOf (D.atom liveLeft)
              + leverageOf (D.atom liveRight) - 1) := by
  obtain ⟨w, hunit, hline, haxE, _, _⟩ :=
    exists_gapNullLine_of_kOne D htie hel her hlr hdom hzero hposLeft hposRight
  exact kOne_outsideRefusal_weight_law D htie hel her hlr hdom hline hunit
    haxE h0 htbar

/-! ## Part 4 — the two row ledgers of the `K1` Parseval block -/

/-- **THE TRANSVERSE ROW LEDGER.**  Parseval, read as a bilinear form at the
transverse axis and ANY probe.  The two live atoms are blind to the axis, so
only the erased atom and the outside carry the row.  The landed mixed ledger
is the member at the null probe. -/
theorem kOne_transverse_row_ledger (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : Fin 3 → ℝ) :
    D.weight x * ((D.atom x ⬝ᵥ crossProduct (D.atom y) (D.atom z))
        * (D.atom x ⬝ᵥ p))
      + ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
          D.weight d * ((D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z))
            * (D.atom d ⬝ᵥ p))
      = crossProduct (D.atom y) (D.atom z) ⬝ᵥ p := by
  classical
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  have hpar := sum_weighted_atomPairing D nu p
  have hsplit := Finset.sum_add_sum_compl ({x, y, z} : Finset (Fin m))
    (fun c => D.weight c * ((D.atom c ⬝ᵥ nu) * (D.atom c ⬝ᵥ p)))
  rw [hpar, Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_insert (by simp [hyz]), Finset.sum_singleton] at hsplit
  have hyn : D.atom y ⬝ᵥ nu = 0 := cross_dot_left _ _
  have hzn : D.atom z ⬝ᵥ nu = 0 := cross_dot_right _ _
  rw [hyn, hzn] at hsplit
  linear_combination hsplit

/-- **THE NULL ROW LEDGER.**  Parseval, read as a bilinear form at the null
direction and ANY probe.  The erased atom is blind to the null direction, so
only the live pair and the outside carry the row.  The landed outside null
mass is the member at the null probe itself. -/
theorem kOne_null_row_ledger (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hax : D.atom x ⬝ᵥ w = 0) (p : Fin 3 → ℝ) :
    D.weight y * ((D.atom y ⬝ᵥ w) * (D.atom y ⬝ᵥ p))
      + D.weight z * ((D.atom z ⬝ᵥ w) * (D.atom z ⬝ᵥ p))
      + ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
          D.weight d * ((D.atom d ⬝ᵥ w) * (D.atom d ⬝ᵥ p))
      = w ⬝ᵥ p := by
  classical
  have hpar := sum_weighted_atomPairing D w p
  have hsplit := Finset.sum_add_sum_compl ({x, y, z} : Finset (Fin m))
    (fun c => D.weight c * ((D.atom c ⬝ᵥ w) * (D.atom c ⬝ᵥ p)))
  rw [hpar, Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_insert (by simp [hyz]), Finset.sum_singleton] at hsplit
  have hxw : D.atom x ⬝ᵥ w = 0 := hax
  rw [hxw] at hsplit
  linear_combination hsplit

end Gtz
