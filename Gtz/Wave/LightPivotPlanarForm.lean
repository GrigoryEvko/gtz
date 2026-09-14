import Gtz.Wave.DeflatedPairGainIdentity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The light-pivot form of the exact pair cell

The exact pair cell at a pivot reads the product of the two deflated gaps minus the square
of the deflated cross entry.  The gain identity of `Gtz.DeflatedPairGainIdentity` writes it
at the INFLATED scales `t_c + 2 theta v_c^2`.  This module writes it at the ORIGINAL scales.

**The identity.**  With the planar gap block `G_cd = (P' - diag t)[{c, d}]` of a pair and the
twisted spike `z = (v_d, -v_c)`,

    A_c A_d - M_cd^2 = det G_cd - theta * (z^T G_cd z).

Here `A_c = M_cc - t_c` is the deflated gap, `M_cd = P'_cd - theta v_c v_d` the deflated
cross entry, `P'` the projected Gram, `v` the kernel spike and `theta` the spike weight.  The
square of the spike weight cancels exactly.  So the exact cell is the plane test at the
original scales minus a term of the first order in the spike weight.

**The light pivot.**  At a pivot of small scale the spike weight is small, and the plane
test at the original scales carries a total `W - t_p` below one.  The plane closure then
gives a pair with a positive planar gap determinant.  The margin of that determinant is
of the second order in the scale of the pivot.  Layer 2 states this margin in gap-block
form with a free inflation factor.

**The bridge.**  Take a pair with a positive first deflated gap.  When its planar gap
determinant exceeds the spike weight times the twisted-spike form, the pair is the pivot
pair of `Gtz.AtomPivotPairClosed`.  No sign hypothesis on the spike weight enters.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.planarGapForm` — the quadratic form of the planar gap block at the twisted spike.
* `Gtz.exactPairDet_eq_planar_sub_spikeForm` — **THE LIGHT-PIVOT IDENTITY**, pure reals.
* `Gtz.gapOne_mul_planarGapForm`, `Gtz.planarGapForm_nonneg_of_posSemidef` — the sign
  of the form at a positive semidefinite gap block.
* `Gtz.deflatedPairDet_eq_planar_sub_spikeForm` — the identity in chart form.
* `Gtz.deflatedPairDet_le_planarPairDet_of_posSemidef` — the spike never helps at a
  positive semidefinite planar pair.
* `Gtz.atomTripleDet_pos_of_planar_gt_spikeForm`,
  `Gtz.exists_pivot_pair_of_planar_gt_spikeForm` — **THE BRIDGE** to the pivot pair.
* `Gtz.exists_planar_pair_of_scaled_lt_one` — the plane closure at scaled original scales.
* `Gtz.exists_planar_pair_gap_margin`,
  `Gtz.exists_planar_pair_gap_margin_of_sum_le_one` — **THE PLANAR FLOOR IN GAP-BLOCK
  FORM**, with a margin of the second order in the scale of the pivot.

## What is NOT claimed

Nothing here says that the light pivot extends.  The identity isolates the first-order
competition at a light pivot, and the floor bounds one side of it.  The other side, the
twisted-spike form, is a measurement of the record.
-/

namespace Gtz

open Matrix

variable {slotCount rank : ℕ}

/-! ## Layer 0 — the identity and the sign of the form -/

/-- The PLANAR GAP FORM of a pair: the quadratic form of the planar gap block
`[[gapOne, cross], [cross, gapTwo]]` at the twisted spike `(spikeTwo, -spikeOne)`. -/
def planarGapForm (gapOne gapTwo cross spikeOne spikeTwo : ℝ) : ℝ :=
  spikeTwo ^ 2 * gapOne - 2 * spikeOne * spikeTwo * cross + spikeOne ^ 2 * gapTwo

/-- **THE LIGHT-PIVOT IDENTITY.**  The exact pair determinant at two deflated gaps is the
planar gap determinant minus the spike weight times the planar gap form.  The square of the
spike weight cancels. -/
theorem exactPairDet_eq_planar_sub_spikeForm (gapOne gapTwo cross spikeOne spikeTwo weight : ℝ) :
    (gapOne - weight * spikeOne ^ 2) * (gapTwo - weight * spikeTwo ^ 2)
        - (cross - weight * spikeOne * spikeTwo) ^ 2
      = (gapOne * gapTwo - cross ^ 2)
        - weight * planarGapForm gapOne gapTwo cross spikeOne spikeTwo := by
  simp only [planarGapForm]
  ring

/-- The first gap times the planar gap form is a sum of two squares weighted by the gap
determinant. -/
theorem gapOne_mul_planarGapForm (gapOne gapTwo cross spikeOne spikeTwo : ℝ) :
    gapOne * planarGapForm gapOne gapTwo cross spikeOne spikeTwo
      = (gapOne * spikeTwo - cross * spikeOne) ^ 2 + (gapOne * gapTwo - cross ^ 2) * spikeOne ^ 2 := by
  simp only [planarGapForm]
  ring

/-- **THE FORM OF A POSITIVE SEMIDEFINITE GAP BLOCK IS NONNEGATIVE.** -/
theorem planarGapForm_nonneg_of_posSemidef {gapOne gapTwo cross : ℝ} (hone : 0 ≤ gapOne)
    (htwo : 0 ≤ gapTwo) (hdet : cross ^ 2 ≤ gapOne * gapTwo) (spikeOne spikeTwo : ℝ) :
    0 ≤ planarGapForm gapOne gapTwo cross spikeOne spikeTwo := by
  rcases hone.lt_or_eq with hpos | hzero
  · have hprod := gapOne_mul_planarGapForm gapOne gapTwo cross spikeOne spikeTwo
    have hsum : 0 ≤ (gapOne * spikeTwo - cross * spikeOne) ^ 2
        + (gapOne * gapTwo - cross ^ 2) * spikeOne ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    rw [← hprod] at hsum
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hsum) hpos
  · have hcross : cross = 0 := by
      rw [← hzero, zero_mul] at hdet
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hdet (sq_nonneg cross))
    simp only [planarGapForm, ← hzero, hcross]
    nlinarith [sq_nonneg spikeOne]

/-- **THE LIGHT-PIVOT IDENTITY IN CHART FORM.**  The exact pair determinant of a pivot at
two slots has two parts.  The first part is the planar pair determinant at the original
scales.  The second part is the spike weight times the planar gap form of the pair at its
two kernel spikes, with a minus sign. -/
theorem deflatedPairDet_eq_planar_sub_spikeForm (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (slotOne slotTwo : Fin slotCount) :
    (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
        * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)
      - deflatedGram atom scale pivot slotOne slotTwo ^ 2
      = planarPairDet (projectedGram atom pivot slotOne slotOne)
          (projectedGram atom pivot slotTwo slotTwo) (projectedGram atom pivot slotOne slotTwo)
          (scale slotOne) (scale slotTwo)
        - pivotSpikeWeight atom scale pivot
          * planarGapForm (projectedGram atom pivot slotOne slotOne - scale slotOne)
              (projectedGram atom pivot slotTwo slotTwo - scale slotTwo)
              (projectedGram atom pivot slotOne slotTwo)
              (kernelSpike atom pivot slotOne) (kernelSpike atom pivot slotTwo) := by
  rw [deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slotOne slotOne,
    deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slotTwo slotTwo,
    deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slotOne slotTwo]
  simp only [planarPairDet, planarGapForm]
  ring

/-- **THE SPIKE NEVER HELPS AT A POSITIVE SEMIDEFINITE PLANAR PAIR.**  At a nonnegative
spike weight, a pair whose planar gap block is positive semidefinite has an exact pair
determinant at most its planar pair determinant. -/
theorem deflatedPairDet_le_planarPairDet_of_posSemidef (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot) {slotOne slotTwo : Fin slotCount}
    (hone : 0 ≤ projectedGram atom pivot slotOne slotOne - scale slotOne)
    (htwo : 0 ≤ projectedGram atom pivot slotTwo slotTwo - scale slotTwo)
    (hdet : projectedGram atom pivot slotOne slotTwo ^ 2
      ≤ (projectedGram atom pivot slotOne slotOne - scale slotOne)
        * (projectedGram atom pivot slotTwo slotTwo - scale slotTwo)) :
    (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
        * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)
      - deflatedGram atom scale pivot slotOne slotTwo ^ 2
      ≤ planarPairDet (projectedGram atom pivot slotOne slotOne)
          (projectedGram atom pivot slotTwo slotTwo) (projectedGram atom pivot slotOne slotTwo)
          (scale slotOne) (scale slotTwo) := by
  rw [deflatedPairDet_eq_planar_sub_spikeForm atom scale hdiag hpivot slotOne slotTwo]
  have hform := planarGapForm_nonneg_of_posSemidef hone htwo hdet
    (kernelSpike atom pivot slotOne) (kernelSpike atom pivot slotTwo)
  nlinarith [mul_nonneg hspike hform]

/-! ## Layer 1 — the bridge to the pivot pair -/

/-- **THE TRIPLE DETERMINANT IS POSITIVE WHEN THE PLANE TEST BEATS THE SPIKE FORM.** -/
theorem atomTripleDet_pos_of_planar_gt_spikeForm {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hbeat : pivotSpikeWeight atom scale pivot
          * planarGapForm (projectedGram atom pivot slotOne slotOne - scale slotOne)
              (projectedGram atom pivot slotTwo slotTwo - scale slotTwo)
              (projectedGram atom pivot slotOne slotTwo)
              (kernelSpike atom pivot slotOne) (kernelSpike atom pivot slotTwo)
        < planarPairDet (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) (projectedGram atom pivot slotOne slotTwo)
            (scale slotOne) (scale slotTwo)) :
    0 < atomTripleDet atom scale pivot slotOne slotTwo := by
  rw [atomTripleDet_eq_shiftedDiag_mul_deflatedPairDet atom scale (ne_of_gt hpivot) slotOne slotTwo,
    deflatedPairDet_eq_planar_sub_spikeForm atom scale hdiag (ne_of_gt hpivot) slotOne slotTwo]
  exact mul_pos hpivot (by linarith)

/-- **THE BRIDGE.**  Take a pivot of positive shifted diagonal and a pair with a positive
first deflated gap.  When the plane test at the original scales beats the spike weight
times the planar gap form, the pair is the pivot pair of `Gtz.AtomPivotPairClosed`. -/
theorem exists_pivot_pair_of_planar_gt_spikeForm {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot slotOne slotTwo : Fin slotCount}
    (hp1 : pivot ≠ slotOne) (hp2 : pivot ≠ slotTwo) (h12 : slotOne ≠ slotTwo)
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hone : 0 < projectedGram atom pivot slotOne slotOne - scale slotOne
      - pivotSpikeWeight atom scale pivot * kernelSpike atom pivot slotOne ^ 2)
    (hbeat : pivotSpikeWeight atom scale pivot
          * planarGapForm (projectedGram atom pivot slotOne slotOne - scale slotOne)
              (projectedGram atom pivot slotTwo slotTwo - scale slotTwo)
              (projectedGram atom pivot slotOne slotTwo)
              (kernelSpike atom pivot slotOne) (kernelSpike atom pivot slotTwo)
        < planarPairDet (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) (projectedGram atom pivot slotOne slotTwo)
            (scale slotOne) (scale slotTwo)) :
    ∃ carrier rowSlot colSlot : Fin slotCount,
      carrier ≠ rowSlot ∧ carrier ≠ colSlot ∧ rowSlot ≠ colSlot
        ∧ 0 < atomShiftedDiag atom scale carrier
        ∧ 0 < atomPairMinor atom scale carrier rowSlot
        ∧ atomPivotCross atom scale carrier rowSlot colSlot ^ 2
            < atomPairMinor atom scale carrier rowSlot
              * atomPairMinor atom scale carrier colSlot := by
  refine ⟨pivot, slotOne, slotTwo, hp1, hp2, h12, hpivot, ?_, ?_⟩
  · rw [atomPairMinor_eq_shiftedDiag_mul_deflatedDiag atom scale (ne_of_gt hpivot) slotOne,
      deflatedGram_eq_projectedGram_sub_spike atom scale hdiag (ne_of_gt hpivot) slotOne slotOne]
    refine mul_pos hpivot ?_
    have hsq : kernelSpike atom pivot slotOne * kernelSpike atom pivot slotOne
        = kernelSpike atom pivot slotOne ^ 2 := by ring
    rw [hsq]
    linarith
  · exact deflated_pair_of_tripleDet_pos hpivot
      (atomTripleDet_pos_of_planar_gt_spikeForm hdiag hpivot hbeat)

/-! ## Layer 2 — the planar floor at the original scales, in gap-block form -/

/-- **THE PLANE CLOSURE AT SCALED ORIGINAL SCALES.**  Take a pivot of positive shifted
diagonal and an inflation factor that keeps the off-pivot scale mass below one.  The plane
closure `Gtz.atomPairGramClosed_holds` then supplies a pair with a positive first gap.  The
pair also has a positive planar pair determinant at the scaled original scales. -/
theorem exists_planar_pair_of_scaled_lt_one {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 ≤ scale slot) {pivot : Fin 6}
    (hpivot : 0 < atomShiftedDiag atom scale pivot) {factor : ℝ} (hfactor : 0 ≤ factor)
    (hsum : factor * ((∑ slot, scale slot) - scale pivot) < 1) :
    ∃ slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < projectedGram atom pivot slotOne slotOne - factor * scale slotOne
        ∧ 0 < planarPairDet (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) (projectedGram atom pivot slotOne slotTwo)
            (factor * scale slotOne) (factor * scale slotTwo) := by
  classical
  have hdiagPos : 0 < atomGram atom pivot pivot := by
    have hp := hscale pivot
    have hR := hpivot
    simp only [atomShiftedDiag] at hR
    linarith
  have hdiagNe : atomGram atom pivot pivot ≠ 0 := ne_of_gt hdiagPos
  have haxisPos : 0 < atom pivot ⬝ᵥ atom pivot := hdiagPos
  have haxisNe : atom pivot ⬝ᵥ atom pivot ≠ 0 := ne_of_gt haxisPos
  have hshadowPivot : planeShadow (atom pivot) (atom pivot) = 0 :=
    planeShadow_self_eq_zero haxisNe
  have hperp : ∀ slot : Fin 6, planeShadow (atom pivot) (atom slot) ⬝ᵥ atom pivot = 0 :=
    fun slot => planeShadow_dot_axis (atom pivot) (atom slot) haxisNe
  have hshadowFrame : ∀ probe direction : Fin 3 → ℝ,
      probe ⬝ᵥ atom pivot = 0 → direction ⬝ᵥ atom pivot = 0 →
      (∑ slot, (planeShadow (atom pivot) (atom slot) ⬝ᵥ probe)
          * (planeShadow (atom pivot) (atom slot) ⬝ᵥ direction)) = probe ⬝ᵥ direction := by
    intro probe direction hprobe hdirection
    rw [← hframe probe direction]
    exact Finset.sum_congr rfl fun slot _ => by
      rw [planeShadow_dot_plane (atom pivot) (atom slot) probe hprobe,
        planeShadow_dot_plane (atom pivot) (atom slot) direction hdirection]
  have hscaledNonneg : ∀ slot : Fin 6,
      0 ≤ (if slot = pivot then (0 : ℝ) else factor * scale slot) := by
    intro slot
    by_cases hcase : slot = pivot
    · rw [ite_eq_left hcase]
    · rw [ite_eq_right hcase]
      exact mul_nonneg hfactor (hscale slot)
  have hscaledSum : (∑ slot, (if slot = pivot then (0 : ℝ) else factor * scale slot)) < 1 := by
    have hsplit : (∑ slot, (if slot = pivot then (0 : ℝ) else factor * scale slot))
        = ∑ slot ∈ Finset.univ.erase pivot, factor * scale slot := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ pivot), ite_eq_left rfl, add_zero]
      exact Finset.sum_congr rfl fun slot hslot => ite_eq_right (Finset.mem_erase.mp hslot).1
    rw [hsplit, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ pivot)]
    exact hsum
  obtain ⟨slotOne, slotTwo, hneOneTwo, hgapRaw, hdetRaw⟩ :=
    atomPairGramClosed_holds (fun slot => planeShadow (atom pivot) (atom slot))
      (fun slot => if slot = pivot then (0 : ℝ) else factor * scale slot)
      (atom pivot) haxisPos hperp hscaledNonneg hscaledSum hshadowFrame
  have hOneNe : slotOne ≠ pivot := by
    intro heq
    rw [heq, hshadowPivot, ite_eq_left rfl] at hgapRaw
    simp at hgapRaw
  have hTwoNe : slotTwo ≠ pivot := by
    intro heq
    rw [heq, hshadowPivot, ite_eq_left rfl] at hdetRaw
    simp at hdetRaw
  rw [ite_eq_right hOneNe] at hgapRaw hdetRaw
  rw [ite_eq_right hTwoNe] at hdetRaw
  have hgram : ∀ rowSlot colSlot : Fin 6,
      planeShadow (atom pivot) (atom rowSlot) ⬝ᵥ planeShadow (atom pivot) (atom colSlot)
        = projectedGram atom pivot rowSlot colSlot := by
    intro rowSlot colSlot
    rw [← projectedAtom_eq_planeShadow, ← projectedAtom_eq_planeShadow,
      projectedAtom_dotProduct atom hdiagNe]
  rw [hgram] at hgapRaw
  rw [hgram, hgram, hgram] at hdetRaw
  refine ⟨slotOne, slotTwo, fun heq => hOneNe heq.symm, fun heq => hTwoNe heq.symm,
    hneOneTwo, hgapRaw, ?_⟩
  simp only [planarPairDet]
  linarith

/-- **THE PLANAR FLOOR IN GAP-BLOCK FORM.**  Take a pivot of positive shifted diagonal and
an inflation factor at least one that keeps the off-pivot scale mass below one.  Some pair
then has both planar gaps above the inflated margins.  Its planar pair determinant at the
original scales is above the product of the two margins.  The margins are the excess of
the factor over one, times the scales. -/
theorem exists_planar_pair_gap_margin {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 ≤ scale slot) {pivot : Fin 6}
    (hpivot : 0 < atomShiftedDiag atom scale pivot) {factor : ℝ} (hfactor : 1 ≤ factor)
    (hsum : factor * ((∑ slot, scale slot) - scale pivot) < 1) :
    ∃ slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ (factor - 1) * scale slotOne < projectedGram atom pivot slotOne slotOne - scale slotOne
        ∧ (factor - 1) * scale slotTwo < projectedGram atom pivot slotTwo slotTwo - scale slotTwo
        ∧ (factor - 1) ^ 2 * (scale slotOne * scale slotTwo)
            < planarPairDet (projectedGram atom pivot slotOne slotOne)
                (projectedGram atom pivot slotTwo slotTwo)
                (projectedGram atom pivot slotOne slotTwo) (scale slotOne) (scale slotTwo) := by
  obtain ⟨slotOne, slotTwo, hp1, hp2, h12, hgap, hdet⟩ :=
    exists_planar_pair_of_scaled_lt_one hframe hscale hpivot (by linarith) hsum
  simp only [planarPairDet] at hdet ⊢
  have hexcess : 0 ≤ factor - 1 := by linarith
  have hmarginOne : 0 ≤ (factor - 1) * scale slotOne := mul_nonneg hexcess (hscale slotOne)
  have hmarginTwo : 0 ≤ (factor - 1) * scale slotTwo := mul_nonneg hexcess (hscale slotTwo)
  have hgapTwo : 0 < projectedGram atom pivot slotTwo slotTwo - factor * scale slotTwo := by
    by_contra hneg
    push Not at hneg
    have hprod : (projectedGram atom pivot slotOne slotOne - factor * scale slotOne)
        * (projectedGram atom pivot slotTwo slotTwo - factor * scale slotTwo) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hgap.le hneg
    nlinarith [sq_nonneg (projectedGram atom pivot slotOne slotTwo)]
  refine ⟨slotOne, slotTwo, hp1, hp2, h12, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos hgap hgapTwo, mul_nonneg hgap.le hmarginTwo, mul_nonneg hmarginOne hgapTwo.le,
    sq_nonneg (projectedGram atom pivot slotOne slotTwo)]

/-- **THE PLANAR FLOOR AT A PIVOT OF POSITIVE SCALE.**  Take a scale total at most one and
a pivot of positive scale and positive shifted diagonal.  Some pair then has planar gaps
with a margin of the first order in the scale of the pivot.  Its planar pair determinant
has a margin of the second order.  The factor is `2 / (2 - t_p)`, and the excess over one
is `t_p / (2 - t_p)`. -/
theorem exists_planar_pair_gap_margin_of_sum_le_one {atom : Fin 6 → (Fin 3 → ℝ)}
    {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 ≤ scale slot) (htotal : (∑ slot, scale slot) ≤ 1) {pivot : Fin 6}
    (hpos : 0 < scale pivot) (hpivot : 0 < atomShiftedDiag atom scale pivot) :
    ∃ slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ scale pivot / (2 - scale pivot) * scale slotOne
            < projectedGram atom pivot slotOne slotOne - scale slotOne
        ∧ scale pivot / (2 - scale pivot) * scale slotTwo
            < projectedGram atom pivot slotTwo slotTwo - scale slotTwo
        ∧ (scale pivot / (2 - scale pivot)) ^ 2 * (scale slotOne * scale slotTwo)
            < planarPairDet (projectedGram atom pivot slotOne slotOne)
                (projectedGram atom pivot slotTwo slotTwo)
                (projectedGram atom pivot slotOne slotTwo) (scale slotOne) (scale slotTwo) := by
  have hle : scale pivot ≤ ∑ slot, scale slot :=
    Finset.single_le_sum (fun slot _ => hscale slot) (Finset.mem_univ pivot)
  have hdenom : 0 < 2 - scale pivot := by linarith
  have hfactor : 1 ≤ 2 / (2 - scale pivot) := by
    rw [le_div_iff₀ hdenom]
    linarith
  have hrest : (∑ slot, scale slot) - scale pivot ≤ 1 - scale pivot := by linarith
  have hsum : 2 / (2 - scale pivot) * ((∑ slot, scale slot) - scale pivot) < 1 := by
    have hfactorPos : 0 < 2 / (2 - scale pivot) := div_pos (by norm_num) hdenom
    calc 2 / (2 - scale pivot) * ((∑ slot, scale slot) - scale pivot)
        ≤ 2 / (2 - scale pivot) * (1 - scale pivot) :=
          mul_le_mul_of_nonneg_left hrest hfactorPos.le
      _ < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one hdenom]
          linarith
  have hexcess : 2 / (2 - scale pivot) - 1 = scale pivot / (2 - scale pivot) := by
    field_simp
    ring
  obtain ⟨slotOne, slotTwo, hp1, hp2, h12, hone, htwo, hdet⟩ :=
    exists_planar_pair_gap_margin hframe hscale hpivot hfactor hsum
  rw [hexcess] at hone htwo hdet
  exact ⟨slotOne, slotTwo, hp1, hp2, h12, hone, htwo, hdet⟩

end Gtz
