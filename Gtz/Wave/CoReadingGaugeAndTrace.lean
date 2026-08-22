/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CoReadingDowndate
import Gtz.Quantitative.SwitchingTwoGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The co-reading chart under the gauge, and a two-sided trace bound

Two small bricks that the co-reading chart was missing.

The first is the gauge.  `Gtz.edgeSign` and `Gtz.tripleParity` are built on
`Gtz.atomPairing`, which is typed at rank three.  The co-reading pairing is typed
at every rank, and it carries the same gauge law, because
`Gtz.subsetSum_switchedDesign` already leaves the total gap fixed.  A switching
class census in the co-reading chart needs exactly this, and the reading itself
is gauge invariant.

The second is the lower trace bound.  `Gtz.trace_sq_le_sq_trace` caps the second
power sum by the square of the first.  The floor in the other direction is
Cauchy and Schwarz on three entries, and it holds at every symmetric matrix of
size three with no positivity at all.
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the co-reading chart under a switching -/

/-- **THE TOTAL GAP FORGETS THE GAUGE.**  A switching changes no atom matrix, so
the whole moment and the gap are fixed. -/
theorem totalGap_switchedDesign (D : WeightedDesign m k) {signs : Fin m → ℝ}
    (hsigns : IsSwitchingSign signs) :
    totalGap (switchedDesign D signs hsigns) = totalGap D := by
  rw [totalGap, totalGap, subsetSum_switchedDesign D hsigns]

/-- **THE CO-READING PAIRING IS GAUGE EQUIVARIANT.**  This is the co-reading twin
of `Gtz.atomPairing_switchedDesign`, and unlike that law it holds at every rank. -/
theorem coPairing_switchedDesign (D : WeightedDesign m k) {signs : Fin m → ℝ}
    (hsigns : IsSwitchingSign signs) (leftLabel rightLabel : Fin m) :
    coPairing (switchedDesign D signs hsigns) leftLabel rightLabel
      = signs leftLabel * signs rightLabel * coPairing D leftLabel rightLabel := by
  simp only [coPairing, totalGap_switchedDesign D hsigns, switchedDesign_atom,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The squared co-reading pairing forgets the gauge. -/
theorem sq_coPairing_switchedDesign (D : WeightedDesign m k) {signs : Fin m → ℝ}
    (hsigns : IsSwitchingSign signs) (leftLabel rightLabel : Fin m) :
    coPairing (switchedDesign D signs hsigns) leftLabel rightLabel ^ 2
      = coPairing D leftLabel rightLabel ^ 2 := by
  rw [coPairing_switchedDesign D hsigns]
  have hexpand : (signs leftLabel * signs rightLabel * coPairing D leftLabel rightLabel) ^ 2
      = signs leftLabel ^ 2 * signs rightLabel ^ 2
        * coPairing D leftLabel rightLabel ^ 2 := by ring
  rw [hexpand, hsigns leftLabel, hsigns rightLabel, one_mul, one_mul]

/-- **THE CO-READING IS GAUGE INVARIANT.**  So the equal-co-reading stratum is a
union of switching classes, which is what a census over those classes needs. -/
theorem totalGapReading_switchedDesign (D : WeightedDesign m k) {signs : Fin m → ℝ}
    (hsigns : IsSwitchingSign signs) (label : Fin m) :
    totalGapReading (switchedDesign D signs hsigns) label = totalGapReading D label := by
  have h := coPairing_switchedDesign D hsigns label label
  have hss : signs label * signs label = 1 := by
    rw [← pow_two]; exact hsigns label
  have hread : totalGapReading (switchedDesign D signs hsigns) label
      = coPairing (switchedDesign D signs hsigns) label label := rfl
  have hbase : totalGapReading D label = coPairing D label label := rfl
  rw [hread, hbase, h, hss, one_mul]

/-- The co-pair minor forgets the gauge, because both of its parts do. -/
theorem coPairMinor_switchedDesign (D : WeightedDesign m k) {signs : Fin m → ℝ}
    (hsigns : IsSwitchingSign signs) (leftLabel rightLabel : Fin m) :
    coPairMinor (switchedDesign D signs hsigns) leftLabel rightLabel
      = coPairMinor D leftLabel rightLabel := by
  rw [coPairMinor, coPairMinor, totalGapReading_switchedDesign D hsigns,
    totalGapReading_switchedDesign D hsigns, sq_coPairing_switchedDesign D hsigns]

/-! ## Part 2 — the second power sum, bounded below -/

/-- **THE SECOND POWER SUM IS AT LEAST A THIRD OF THE SQUARED TRACE.**  Cauchy and
Schwarz on the three diagonal entries, with the off-diagonal entries only helping.
No positivity is needed.

`Gtz.trace_sq_le_sq_trace` is the cap in the other direction. -/
theorem sq_trace_le_three_mul_trace_sq {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) :
    Matrix.trace form ^ 2 ≤ 3 * Matrix.trace (form * form) := by
  have hentry : ∀ leftSlot rightSlot : Fin 3,
      form rightSlot leftSlot = form leftSlot rightSlot := by
    intro leftSlot rightSlot
    have := congrFun (congrFun hsymm leftSlot) rightSlot
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hentry 0 1, hentry 0 2, hentry 1 2]
  nlinarith [sq_nonneg (form 0 0 - form 1 1), sq_nonneg (form 0 0 - form 2 2),
    sq_nonneg (form 1 1 - form 2 2), sq_nonneg (form 0 1), sq_nonneg (form 0 2),
    sq_nonneg (form 1 2)]

/-- The two-sided reading at a positive semidefinite form of size three. -/
theorem trace_sq_window {form : Matrix (Fin 3) (Fin 3) ℝ} (hform : form.PosSemidef) :
    Matrix.trace form ^ 2 ≤ 3 * Matrix.trace (form * form)
      ∧ Matrix.trace (form * form) ≤ Matrix.trace form ^ 2 := by
  refine ⟨sq_trace_le_three_mul_trace_sq ?_, trace_sq_le_sq_trace hform⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hform.1

/-- **THE TWO-SIDED WINDOW AT THE INVERSE TOTAL GAP.**  The two power sums of the
inverse gap are within a factor of three of each other, at every design of a cell
of rank three. -/
theorem trace_totalGap_inv_sq_window (D : WeightedDesign m 3) (hm : 2 ≤ m) :
    Matrix.trace (totalGap D)⁻¹ ^ 2
        ≤ 3 * Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹)
      ∧ Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹)
        ≤ Matrix.trace (totalGap D)⁻¹ ^ 2 :=
  trace_sq_window (posDef_totalGap_inv D hm).posSemidef

end Gtz
