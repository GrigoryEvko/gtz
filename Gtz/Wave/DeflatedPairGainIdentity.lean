import Gtz.Wave.SpikeBudgetBoundary
import Gtz.Wave.SpikedPlaneCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The gain identity of the sign-blind deflated pair test

The sign-blind deflated cell `Gtz.atomTripleDet_pos_of_deflatedModulus` reads one
quantity at a pair of a pivot.  That quantity is the product of the two deflated gaps
minus the square of the modulus bound on the deflated cross entry.  This module gives it a
closed form in three parts.

**The identity.**  The INFLATED SCALE of a slot is `tau'_c = t_c + 2 theta v_c^2`.  Then

    g_blind(c, d) = planar_{tau'}(c, d) + G_cd - L_cd.

Here `planar_tau` is the pair test of the plane law at the scales `tau`.  The SPIKE GAIN
is `G_cd = theta (P'_cc v_d^2 + P'_dd v_c^2 - 2 |P'_cd| v_c v_d)`.  The SPIKE LOSS is
`L_cd = theta (v_c^2 t_d + v_d^2 t_c) + 4 theta^2 v_c^2 v_d^2`.  The identity is a ring
identity, and the modulus enters it as a free variable.  The exact deflated pair
determinant has the same decomposition with the EXACT GAIN
`theta (P'_cc v_d^2 + P'_dd v_c^2 + 2 P'_cd v_c v_d)`.

**The signs.**  The gain is nonnegative at every pivot.  The cause is the Cauchy-Schwarz
law `P'_cd^2 <= P'_cc P'_dd` of the projected Gram, which this module lands.  The gain
vanishes only in three conditions: a vanished spike weight, a vanished spike, or a
parallel projected pair with proportional spikes.  The loss is nonnegative at nonnegative
scales.  As a result, the sign-blind test is the plane test at the inflated scales, plus a
nonnegative gain, minus a nonnegative loss.

**The obtuse pair.**  At a nonpositive projected cross entry the modulus bound is exact.
There the sign-blind determinant and the exact determinant agree.  At a positive cross
entry the sign-blind determinant is the smaller one.

**The constant two.**  The inflated scales of the other slots total `W' + 2 e`, with `e`
the spike trace.  The landed budget `W' K_pp + 2 t_p (1 - P_pp) < K_pp` is EXACTLY the
hypothesis `sum tau' < 1` of the plane law at the inflated scales.  The plane law then
supplies a pair with a positive planar test at those scales.  The engine
`Gtz.exists_deflated_pair_of_pivot_budget` does this step inside its proof.  This module
names it.

**The boundary family.**  At `Gtz.budgetBoundaryFrame` with `Gtz.budgetBoundaryScale` the
inflated scales total one exactly.  The sign-blind determinant is zero at each of the
eight cross pairs of the pivot.  There `planar_{tau'} = L - G`, and the gain pays the loss
with no slack.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.deflatedSlotGap`, `Gtz.blindPairDet`, `Gtz.exactPairDet`, `Gtz.inflatedScale`,
  `Gtz.planarPairDet`, `Gtz.spikeGain`, `Gtz.exactGain`, `Gtz.spikeLoss` — the scalar
  objects.
* `Gtz.blindPairDet_eq_planar_add_gain_sub_loss`,
  `Gtz.exactPairDet_eq_planar_add_gain_sub_loss` — **THE TWO IDENTITIES.**
* `Gtz.exactPairDet_eq_blindPairDet_add`, `Gtz.blindPairDet_eq_exactPairDet_of_nonpos`,
  `Gtz.sq_sub_eq_sq_abs_add_of_nonpos`, `Gtz.blindPairDet_le_exactPairDet` — **THE
  OBTUSE PAIR.**
* `Gtz.spikeGain_eq_sq_form`, `Gtz.spikeGain_nonneg_of_radius`,
  `Gtz.spikeGain_eq_zero_iff_of_radius`, `Gtz.spikeGain_nonneg`, `Gtz.spikeLoss_nonneg` —
  **THE SIGNS OF THE GAIN AND THE LOSS**, with the equality case of the gain.
* `Gtz.blindPairDet_pos_of_loss_lt`, `Gtz.planar_sub_loss_le_blindPairDet` — the two
  forms of the identity.
* `Gtz.projectedGram_diag_nonneg`, `Gtz.projectedGram_sq_le_diag_mul` — **THE
  CAUCHY-SCHWARZ LAW OF THE PROJECTED GRAM.**
* `Gtz.pivotInflatedScale`, `Gtz.deflatedGram_sub_scale_eq_deflatedGap`,
  `Gtz.blindPairDet_chart`, `Gtz.blindPairDet_chart_eq_planar_add_gain_sub_loss`,
  `Gtz.spikeGain_chart_nonneg`, `Gtz.planar_sub_loss_le_blindPairDet_chart` — the identity
  in chart form.
* `Gtz.sum_erase_pivotInflatedScale`, `Gtz.sum_erase_pivotInflatedScale_lt_one_iff` —
  **THE SUM LAW OF THE INFLATED SCALES AND THE BUDGET AS A PLANE HYPOTHESIS.**
* `Gtz.exists_planar_pair_of_inflated_lt_one`, `Gtz.exists_planar_pair_of_pivot_budget` —
  **THE PLANE LAW AT THE INFLATED SCALES.**
* `Gtz.atomTripleDet_pos_of_loss_lt_planar_add_gain`,
  `Gtz.exists_deflated_pair_of_loss_lt_planar_add_gain` — **THE GAIN CRITERION** in the
  form the residue consumes.
* `Gtz.budgetBoundaryFrame_pivotSpikeWeight`,
  `Gtz.budgetBoundaryFrame_sum_erase_pivotInflatedScale`,
  `Gtz.budgetBoundaryFrame_blindPairDet_zero`, `Gtz.budgetBoundaryFrame_planar_eq_loss_sub_gain`
  — **THE BOUNDARY FAMILY.**
-/

namespace Gtz

open Matrix

variable {slotCount rank : ℕ}

/-! ## Layer 0 — the scalar objects and the two identities -/

/-- The DEFLATED GAP of a slot at a pivot: the projected diagonal, minus the spike weight
times the square of the spike, minus the scale.  In chart form it is
`deflatedGram c c - scale c`. -/
def deflatedSlotGap (projDiag spike weight scale : ℝ) : ℝ :=
  projDiag - weight * spike ^ 2 - scale

/-- The SIGN-BLIND PAIR DETERMINANT: the product of the two deflated gaps minus the square
of the modulus bound on the deflated cross entry.  The bound is the modulus of the
projected cross entry plus the spike weight times the two spike moduli. -/
def blindPairDet (projOne projTwo modulus spikeOne spikeTwo weight scaleOne scaleTwo : ℝ) : ℝ :=
  deflatedSlotGap projOne spikeOne weight scaleOne * deflatedSlotGap projTwo spikeTwo weight scaleTwo
    - (modulus + weight * spikeOne * spikeTwo) ^ 2

/-- The EXACT PAIR DETERMINANT: the product of the two deflated gaps minus the square of
the deflated cross entry itself. -/
def exactPairDet (projOne projTwo cross spikeOne spikeTwo weight scaleOne scaleTwo : ℝ) : ℝ :=
  deflatedSlotGap projOne spikeOne weight scaleOne * deflatedSlotGap projTwo spikeTwo weight scaleTwo
    - (cross - weight * spikeOne * spikeTwo) ^ 2

/-- The INFLATED SCALE of a slot: the scale plus twice the spike weight times the square
of the spike. -/
def inflatedScale (scale spike weight : ℝ) : ℝ :=
  scale + 2 * weight * spike ^ 2

/-- The PLANAR PAIR DETERMINANT at two scales.  It is the pair test of the plane law at the
two projected diagonals, the projected cross entry and the two scales. -/
def planarPairDet (projOne projTwo cross scaleOne scaleTwo : ℝ) : ℝ :=
  (projOne - scaleOne) * (projTwo - scaleTwo) - cross ^ 2

/-- The SPIKE GAIN of a pair: the spike weight times the sign-blind adjugate form of the
two spikes against the projected pair block. -/
def spikeGain (projOne projTwo modulus spikeOne spikeTwo weight : ℝ) : ℝ :=
  weight * (projOne * spikeTwo ^ 2 + projTwo * spikeOne ^ 2 - 2 * modulus * spikeOne * spikeTwo)

/-- The EXACT GAIN of a pair.  It is the spike weight times the adjugate form of the two
spikes against the projected pair block.  The cross entry keeps its sign. -/
def exactGain (projOne projTwo cross spikeOne spikeTwo weight : ℝ) : ℝ :=
  weight * (projOne * spikeTwo ^ 2 + projTwo * spikeOne ^ 2 + 2 * cross * spikeOne * spikeTwo)

/-- The SPIKE LOSS of a pair.  It is the spike weight against the two scale-spike cross
terms, plus four times the square of the spike weight times the two spike squares. -/
def spikeLoss (spikeOne spikeTwo weight scaleOne scaleTwo : ℝ) : ℝ :=
  weight * (spikeOne ^ 2 * scaleTwo + spikeTwo ^ 2 * scaleOne)
    + 4 * weight ^ 2 * spikeOne ^ 2 * spikeTwo ^ 2

/-- **THE GAIN IDENTITY.**  The sign-blind pair determinant is the planar pair determinant
at the inflated scales, plus the spike gain, minus the spike loss.  The modulus is a free
variable, so the identity is a ring identity. -/
theorem blindPairDet_eq_planar_add_gain_sub_loss
    (projOne projTwo modulus spikeOne spikeTwo weight scaleOne scaleTwo : ℝ) :
    blindPairDet projOne projTwo modulus spikeOne spikeTwo weight scaleOne scaleTwo
      = planarPairDet projOne projTwo modulus (inflatedScale scaleOne spikeOne weight)
            (inflatedScale scaleTwo spikeTwo weight)
        + spikeGain projOne projTwo modulus spikeOne spikeTwo weight
        - spikeLoss spikeOne spikeTwo weight scaleOne scaleTwo := by
  simp only [blindPairDet, deflatedSlotGap, planarPairDet, inflatedScale, spikeGain, spikeLoss]
  ring

/-- **THE EXACT GAIN IDENTITY.**  The exact pair determinant is the planar pair determinant
at the inflated scales, plus the exact gain, minus the spike loss. -/
theorem exactPairDet_eq_planar_add_gain_sub_loss
    (projOne projTwo cross spikeOne spikeTwo weight scaleOne scaleTwo : ℝ) :
    exactPairDet projOne projTwo cross spikeOne spikeTwo weight scaleOne scaleTwo
      = planarPairDet projOne projTwo cross (inflatedScale scaleOne spikeOne weight)
            (inflatedScale scaleTwo spikeTwo weight)
        + exactGain projOne projTwo cross spikeOne spikeTwo weight
        - spikeLoss spikeOne spikeTwo weight scaleOne scaleTwo := by
  simp only [exactPairDet, deflatedSlotGap, planarPairDet, inflatedScale, exactGain, spikeLoss]
  ring

/-- The expanded form of the planar pair determinant, as the record writes it. -/
theorem planarPairDet_eq_expanded (projOne projTwo cross scaleOne scaleTwo : ℝ) :
    planarPairDet projOne projTwo cross scaleOne scaleTwo
      = projOne * projTwo - cross ^ 2 - projOne * scaleTwo - projTwo * scaleOne
        + scaleOne * scaleTwo := by
  simp only [planarPairDet]
  ring

/-- The exact gain is the spike gain read at the negated cross entry. -/
theorem exactGain_eq_spikeGain_neg (projOne projTwo cross spikeOne spikeTwo weight : ℝ) :
    exactGain projOne projTwo cross spikeOne spikeTwo weight
      = spikeGain projOne projTwo (-cross) spikeOne spikeTwo weight := by
  simp only [exactGain, spikeGain]
  ring

/-! ## Layer 1 — the obtuse pair -/

/-- **THE EXACT DETERMINANT AGAINST THE SIGN-BLIND ONE.**  The two differ by twice the
spike term times the sum of the cross entry and its modulus. -/
theorem exactPairDet_eq_blindPairDet_add
    (projOne projTwo cross spikeOne spikeTwo weight scaleOne scaleTwo : ℝ) :
    exactPairDet projOne projTwo cross spikeOne spikeTwo weight scaleOne scaleTwo
      = blindPairDet projOne projTwo |cross| spikeOne spikeTwo weight scaleOne scaleTwo
        + 2 * weight * spikeOne * spikeTwo * (|cross| + cross) := by
  simp only [exactPairDet, blindPairDet]
  linear_combination sq_abs cross

/-- **THE OBTUSE SQUARE.**  At a nonpositive cross entry the square of the deflated cross
entry is the square of the modulus bound. -/
theorem sq_sub_eq_sq_abs_add_of_nonpos {cross : ℝ} (hcross : cross ≤ 0) (term : ℝ) :
    (cross - term) ^ 2 = (|cross| + term) ^ 2 := by
  rw [abs_of_nonpos hcross]
  ring

/-- **THE OBTUSE PAIR.**  At a nonpositive cross entry the sign-blind pair determinant IS
the exact pair determinant.  The spikes and the spike weight have no hypothesis. -/
theorem blindPairDet_eq_exactPairDet_of_nonpos {cross : ℝ} (hcross : cross ≤ 0)
    (projOne projTwo spikeOne spikeTwo weight scaleOne scaleTwo : ℝ) :
    blindPairDet projOne projTwo |cross| spikeOne spikeTwo weight scaleOne scaleTwo
      = exactPairDet projOne projTwo cross spikeOne spikeTwo weight scaleOne scaleTwo := by
  rw [exactPairDet_eq_blindPairDet_add, abs_of_nonpos hcross]
  ring

/-- **THE SIGN-BLIND DETERMINANT IS THE SMALLER ONE.**  At a nonnegative spike term the
sign-blind pair determinant is not more than the exact one. -/
theorem blindPairDet_le_exactPairDet {spikeOne spikeTwo weight : ℝ}
    (hterm : 0 ≤ weight * spikeOne * spikeTwo)
    (projOne projTwo cross scaleOne scaleTwo : ℝ) :
    blindPairDet projOne projTwo |cross| spikeOne spikeTwo weight scaleOne scaleTwo
      ≤ exactPairDet projOne projTwo cross spikeOne spikeTwo weight scaleOne scaleTwo := by
  rw [exactPairDet_eq_blindPairDet_add]
  have hsum : 0 ≤ |cross| + cross := by linarith [neg_abs_le cross]
  nlinarith [mul_nonneg hterm hsum]

/-! ## Layer 2 — the signs of the gain and the loss -/

/-- **THE SQUARE FORM OF THE GAIN.**  The two projected diagonals are the squares of two
radii.  Then the gain is the spike weight times a square plus a product with the
Cauchy-Schwarz slack of the pair. -/
theorem spikeGain_eq_sq_form (radiusOne radiusTwo modulus spikeOne spikeTwo weight : ℝ) :
    spikeGain (radiusOne ^ 2) (radiusTwo ^ 2) modulus spikeOne spikeTwo weight
      = weight * ((radiusOne * spikeTwo - radiusTwo * spikeOne) ^ 2
          + 2 * spikeOne * spikeTwo * (radiusOne * radiusTwo - modulus)) := by
  simp only [spikeGain]
  ring

/-- **THE GAIN IS NONNEGATIVE**, in the radius form.  The modulus is at most the product
of the two radii, and the spikes and the weight are nonnegative. -/
theorem spikeGain_nonneg_of_radius {radiusOne radiusTwo modulus spikeOne spikeTwo weight : ℝ}
    (hmod : modulus ≤ radiusOne * radiusTwo) (hone : 0 ≤ spikeOne) (htwo : 0 ≤ spikeTwo)
    (hweight : 0 ≤ weight) :
    0 ≤ spikeGain (radiusOne ^ 2) (radiusTwo ^ 2) modulus spikeOne spikeTwo weight := by
  rw [spikeGain_eq_sq_form]
  have hprod : 0 ≤ 2 * spikeOne * spikeTwo * (radiusOne * radiusTwo - modulus) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hone) htwo) (sub_nonneg.mpr hmod)
  exact mul_nonneg hweight (add_nonneg (sq_nonneg _) hprod)

/-- **THE EQUALITY CASE OF THE GAIN.**  The gain vanishes exactly when one of two conditions
holds.  The first condition is a vanished spike weight.  The second condition is a parallel
projected pair with proportional spikes, together with a vanished Cauchy-Schwarz slack or a
vanished spike product.  The parallel projected pair with proportional spikes is the
boundary family of the budget law. -/
theorem spikeGain_eq_zero_iff_of_radius
    {radiusOne radiusTwo modulus spikeOne spikeTwo weight : ℝ}
    (hmod : modulus ≤ radiusOne * radiusTwo) (hone : 0 ≤ spikeOne) (htwo : 0 ≤ spikeTwo) :
    spikeGain (radiusOne ^ 2) (radiusTwo ^ 2) modulus spikeOne spikeTwo weight = 0
      ↔ weight = 0
        ∨ (radiusOne * spikeTwo = radiusTwo * spikeOne
            ∧ (modulus = radiusOne * radiusTwo ∨ spikeOne * spikeTwo = 0)) := by
  rw [spikeGain_eq_sq_form, mul_eq_zero]
  have hsq : 0 ≤ (radiusOne * spikeTwo - radiusTwo * spikeOne) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ 2 * spikeOne * spikeTwo * (radiusOne * radiusTwo - modulus) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hone) htwo) (sub_nonneg.mpr hmod)
  constructor
  · rintro (hweight | hsum)
    · exact Or.inl hweight
    · refine Or.inr ⟨?_, ?_⟩
      · have hzero : (radiusOne * spikeTwo - radiusTwo * spikeOne) ^ 2 = 0 := by linarith
        have hdiff := pow_eq_zero_iff (two_ne_zero) |>.mp hzero
        linarith
      · have hzero : 2 * spikeOne * spikeTwo * (radiusOne * radiusTwo - modulus) = 0 := by
          linarith
        rcases mul_eq_zero.mp hzero with hleft | hright
        · exact Or.inr (by linear_combination (1 / 2 : ℝ) * hleft)
        · exact Or.inl (by linarith)
  · rintro (hweight | ⟨hpar, hcase⟩)
    · exact Or.inl hweight
    · right
      have hdiff : radiusOne * spikeTwo - radiusTwo * spikeOne = 0 := by linarith
      rw [hdiff]
      rcases hcase with hmodEq | hspike
      · rw [hmodEq]
        ring
      · linear_combination (2 * (radiusOne * radiusTwo - modulus)) * hspike

/-- **THE GAIN IS NONNEGATIVE**, in the modulus form: nonnegative projected diagonals, a
modulus whose square is below the Cauchy-Schwarz bound, and a nonnegative weight.  The
spikes have no sign hypothesis, and no square root enters the proof. -/
theorem spikeGain_nonneg {projOne projTwo modulus spikeOne spikeTwo weight : ℝ}
    (hone : 0 ≤ projOne) (htwo : 0 ≤ projTwo)
    (hcauchy : modulus ^ 2 ≤ projOne * projTwo) (hweight : 0 ≤ weight) :
    0 ≤ spikeGain projOne projTwo modulus spikeOne spikeTwo weight := by
  have hX : 0 ≤ projOne * spikeTwo ^ 2 + projTwo * spikeOne ^ 2 := by positivity
  have hkey : (projOne * spikeTwo ^ 2 + projTwo * spikeOne ^ 2) ^ 2
        - (2 * modulus * spikeOne * spikeTwo) ^ 2
      = (projOne * spikeTwo ^ 2 - projTwo * spikeOne ^ 2) ^ 2
        + 4 * spikeOne ^ 2 * spikeTwo ^ 2 * (projOne * projTwo - modulus ^ 2) := by
    ring
  have hterm : 0 ≤ 4 * spikeOne ^ 2 * spikeTwo ^ 2 * (projOne * projTwo - modulus ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hcauchy)
  have hsq : (2 * modulus * spikeOne * spikeTwo) ^ 2
      ≤ (projOne * spikeTwo ^ 2 + projTwo * spikeOne ^ 2) ^ 2 := by
    nlinarith [hkey, hterm, sq_nonneg (projOne * spikeTwo ^ 2 - projTwo * spikeOne ^ 2)]
  have hle : 2 * modulus * spikeOne * spikeTwo
      ≤ projOne * spikeTwo ^ 2 + projTwo * spikeOne ^ 2 :=
    le_of_sq_le_sq hsq hX
  simp only [spikeGain]
  exact mul_nonneg hweight (by linarith)

/-- **THE LOSS IS NONNEGATIVE** at a nonnegative weight and nonnegative scales. -/
theorem spikeLoss_nonneg {spikeOne spikeTwo weight scaleOne scaleTwo : ℝ}
    (hweight : 0 ≤ weight) (hone : 0 ≤ scaleOne) (htwo : 0 ≤ scaleTwo) :
    0 ≤ spikeLoss spikeOne spikeTwo weight scaleOne scaleTwo := by
  simp only [spikeLoss]
  positivity

/-- **THE GAIN CRITERION, SCALAR FORM.**  When the planar test plus the gain is more than
the loss, the sign-blind pair determinant is positive. -/
theorem blindPairDet_pos_of_loss_lt
    {projOne projTwo modulus spikeOne spikeTwo weight scaleOne scaleTwo : ℝ}
    (hgain : spikeLoss spikeOne spikeTwo weight scaleOne scaleTwo
      < planarPairDet projOne projTwo modulus (inflatedScale scaleOne spikeOne weight)
            (inflatedScale scaleTwo spikeTwo weight)
        + spikeGain projOne projTwo modulus spikeOne spikeTwo weight) :
    0 < blindPairDet projOne projTwo modulus spikeOne spikeTwo weight scaleOne scaleTwo := by
  rw [blindPairDet_eq_planar_add_gain_sub_loss]
  linarith

/-- **THE LOWER BOUND.**  At a nonnegative gain the sign-blind pair determinant is at least
the planar test at the inflated scales minus the loss.  This is the slack that the budget
law does not read. -/
theorem planar_sub_loss_le_blindPairDet
    {projOne projTwo modulus spikeOne spikeTwo weight scaleOne scaleTwo : ℝ}
    (hgain : 0 ≤ spikeGain projOne projTwo modulus spikeOne spikeTwo weight) :
    planarPairDet projOne projTwo modulus (inflatedScale scaleOne spikeOne weight)
          (inflatedScale scaleTwo spikeTwo weight)
        - spikeLoss spikeOne spikeTwo weight scaleOne scaleTwo
      ≤ blindPairDet projOne projTwo modulus spikeOne spikeTwo weight scaleOne scaleTwo := by
  rw [blindPairDet_eq_planar_add_gain_sub_loss]
  linarith

/-! ## Layer 3 — the Cauchy-Schwarz law of the projected Gram -/

/-- The projected diagonal is nonnegative: the projected Gram is the Gram of the projected
atoms. -/
theorem projectedGram_diag_nonneg (atom : Fin slotCount → (Fin rank → ℝ)) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (slot : Fin slotCount) :
    0 ≤ projectedGram atom pivot slot slot := by
  rw [← projectedAtom_dotProduct atom hdiag slot slot]
  exact atomGram_diag_nonneg (projectedAtom atom pivot) slot

/-- **THE CAUCHY-SCHWARZ LAW OF THE PROJECTED GRAM.**  The square of a projected cross
entry is at most the product of the two projected diagonals. -/
theorem projectedGram_sq_le_diag_mul (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0)
    (rowSlot colSlot : Fin slotCount) :
    projectedGram atom pivot rowSlot colSlot ^ 2
      ≤ projectedGram atom pivot rowSlot rowSlot * projectedGram atom pivot colSlot colSlot := by
  rw [← projectedAtom_dotProduct atom hdiag rowSlot colSlot,
    ← projectedAtom_dotProduct atom hdiag rowSlot rowSlot,
    ← projectedAtom_dotProduct atom hdiag colSlot colSlot]
  exact atomGram_sq_le_diag_mul (projectedAtom atom pivot) rowSlot colSlot

/-! ## Layer 4 — the identity in chart form -/

/-- The INFLATED SCALE of a slot at a pivot, in chart form.  It is the scale plus twice the
spike weight times the square of the kernel spike.  The engine
`Gtz.exists_deflated_pair_of_pivot_budget` gives this scale to the plane law. -/
noncomputable def pivotInflatedScale (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) (pivot slot : Fin slotCount) : ℝ :=
  scale slot + 2 * pivotSpikeWeight atom scale pivot * kernelSpike atom pivot slot ^ 2

/-- The chart inflated scale is the scalar inflated scale of the slot. -/
theorem pivotInflatedScale_eq (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) (pivot slot : Fin slotCount) :
    pivotInflatedScale atom scale pivot slot
      = inflatedScale (scale slot) (kernelSpike atom pivot slot) (pivotSpikeWeight atom scale pivot) :=
  rfl

/-- The inflated scale of a slot is at least its scale when the spike weight is
nonnegative. -/
theorem scale_le_pivotInflatedScale (atom : Fin slotCount → (Fin rank → ℝ))
    {scale : Fin slotCount → ℝ} {pivot : Fin slotCount}
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot) (slot : Fin slotCount) :
    scale slot ≤ pivotInflatedScale atom scale pivot slot := by
  simp only [pivotInflatedScale]
  nlinarith [mul_nonneg hspike (sq_nonneg (kernelSpike atom pivot slot))]

/-- **THE DEFLATED GAP IN CHART FORM.**  The deflated diagonal minus the scale is the
deflated gap of four numbers.  The four numbers are the projected diagonal, the kernel
spike, the spike weight and the scale. -/
theorem deflatedGram_sub_scale_eq_deflatedGap (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (slot : Fin slotCount) :
    deflatedGram atom scale pivot slot slot - scale slot
      = deflatedSlotGap (projectedGram atom pivot slot slot) (kernelSpike atom pivot slot)
          (pivotSpikeWeight atom scale pivot) (scale slot) := by
  rw [deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slot slot]
  simp only [deflatedSlotGap]
  ring

/-- **THE SIGN-BLIND CELL IN SCALAR FORM.**  The quantity that
`Gtz.atomTripleDet_pos_of_deflatedModulus` reads is a sign-blind pair determinant.  Its
arguments are the projected entries, the spike moduli, the spike weight and the scales. -/
theorem blindPairDet_chart (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (slotOne slotTwo : Fin slotCount) :
    (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
        * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)
      - (|projectedGram atom pivot slotOne slotTwo|
          + pivotSpikeWeight atom scale pivot
            * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2
      = blindPairDet (projectedGram atom pivot slotOne slotOne)
          (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
          |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
          (pivotSpikeWeight atom scale pivot) (scale slotOne) (scale slotTwo) := by
  rw [deflatedGram_sub_scale_eq_deflatedGap atom scale hdiag hpivot slotOne,
    deflatedGram_sub_scale_eq_deflatedGap atom scale hdiag hpivot slotTwo]
  simp only [blindPairDet, deflatedSlotGap, sq_abs]
  ring

/-- **THE GAIN IDENTITY IN CHART FORM.**  The quantity of the sign-blind cell is the planar
pair determinant at the inflated scales, plus the spike gain, minus the spike loss. -/
theorem blindPairDet_chart_eq_planar_add_gain_sub_loss (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (slotOne slotTwo : Fin slotCount) :
    (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
        * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)
      - (|projectedGram atom pivot slotOne slotTwo|
          + pivotSpikeWeight atom scale pivot
            * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2
      = planarPairDet (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
            (pivotInflatedScale atom scale pivot slotOne)
            (pivotInflatedScale atom scale pivot slotTwo)
        + spikeGain (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
            |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
            (pivotSpikeWeight atom scale pivot)
        - spikeLoss |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
            (pivotSpikeWeight atom scale pivot) (scale slotOne) (scale slotTwo) := by
  rw [blindPairDet_chart atom scale hdiag hpivot slotOne slotTwo,
    blindPairDet_eq_planar_add_gain_sub_loss]
  simp only [pivotInflatedScale, inflatedScale, sq_abs]

/-- **THE GAIN IS NONNEGATIVE AT EVERY PIVOT.**  The Cauchy-Schwarz law of the projected
Gram supplies the modulus bound, and the spike moduli are nonnegative. -/
theorem spikeGain_chart_nonneg (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hspike : 0 ≤ pivotSpikeWeight atom scale pivot)
    (slotOne slotTwo : Fin slotCount) :
    0 ≤ spikeGain (projectedGram atom pivot slotOne slotOne)
        (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
        |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
        (pivotSpikeWeight atom scale pivot) :=
  spikeGain_nonneg (projectedGram_diag_nonneg atom hdiag slotOne)
    (projectedGram_diag_nonneg atom hdiag slotTwo)
    (by rw [sq_abs]; exact projectedGram_sq_le_diag_mul atom hdiag slotOne slotTwo) hspike

/-- **THE LOWER BOUND IN CHART FORM.**  At every pivot of nonnegative spike weight the
quantity of the sign-blind cell has a lower bound.  The bound is the planar pair
determinant at the inflated scales minus the spike loss. -/
theorem planar_sub_loss_le_blindPairDet_chart (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot) (slotOne slotTwo : Fin slotCount) :
    planarPairDet (projectedGram atom pivot slotOne slotOne)
          (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
          (pivotInflatedScale atom scale pivot slotOne)
          (pivotInflatedScale atom scale pivot slotTwo)
        - spikeLoss |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
            (pivotSpikeWeight atom scale pivot) (scale slotOne) (scale slotTwo)
      ≤ (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
          * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)
        - (|projectedGram atom pivot slotOne slotTwo|
            + pivotSpikeWeight atom scale pivot
              * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2 := by
  rw [blindPairDet_chart_eq_planar_add_gain_sub_loss atom scale hdiag hpivot slotOne slotTwo]
  linarith [spikeGain_chart_nonneg atom scale hdiag hspike slotOne slotTwo]

/-! ## Layer 5 — the sum law of the inflated scales and the budget as a plane hypothesis -/

/-- **THE SUM LAW OF THE INFLATED SCALES.**  Over the other slots the inflated scales total
the off-pivot scale mass plus twice the spike trace `t_p (1 - P_pp) / K_pp`.  This is the
constant two of the budget law. -/
theorem sum_erase_pivotInflatedScale {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0) :
    (∑ slot ∈ Finset.univ.erase pivot, pivotInflatedScale atom scale pivot slot)
      = (∑ slot ∈ Finset.univ.erase pivot, scale slot)
        + 2 * (scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot) := by
  simp only [pivotInflatedScale]
  rw [Finset.sum_add_distrib]
  congr 1
  have hfold : (∑ slot ∈ Finset.univ.erase pivot,
      2 * pivotSpikeWeight atom scale pivot * kernelSpike atom pivot slot ^ 2)
      = 2 * (pivotSpikeWeight atom scale pivot
          * ∑ slot ∈ Finset.univ.erase pivot, kernelSpike atom pivot slot ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun slot _ => by ring
  rw [hfold, pivotSpikeWeight_mul_sum_kernelSpike_sq hframe scale hdiag hpivot]

/-- **THE BUDGET IS THE PLANE LAW'S HYPOTHESIS AT THE INFLATED SCALES.**  At a pivot of
positive shifted diagonal the inflated scales total less than one exactly when the
division-free budget of `Gtz.exists_deflated_pair_of_pivot_budget` holds. -/
theorem sum_erase_pivotInflatedScale_lt_one_iff {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : 0 < atomShiftedDiag atom scale pivot) :
    (∑ slot ∈ Finset.univ.erase pivot, pivotInflatedScale atom scale pivot slot) < 1
      ↔ ((∑ slot, scale slot) - scale pivot) * atomShiftedDiag atom scale pivot
          + 2 * scale pivot * (1 - atomGram atom pivot pivot)
        < atomShiftedDiag atom scale pivot := by
  rw [sum_erase_pivotInflatedScale hframe scale hdiag (ne_of_gt hpivot),
    Finset.sum_erase_eq_sub (f := scale) (Finset.mem_univ pivot)]
  have hrew : (∑ slot, scale slot) - scale pivot
        + 2 * (scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot)
      = (((∑ slot, scale slot) - scale pivot) * atomShiftedDiag atom scale pivot
          + 2 * scale pivot * (1 - atomGram atom pivot pivot)) / atomShiftedDiag atom scale pivot := by
    field_simp
  rw [hrew, div_lt_one hpivot]

/-! ## Layer 6 — the plane law at the inflated scales -/

/-- **THE PLANE LAW AT THE INFLATED SCALES.**  The pivot has a positive shifted diagonal,
and its inflated scales total less than one.  Then the landed plane closure
`Gtz.atomPairGramClosed_holds` supplies two other slots.  The first slot has a positive
inflated gap, and the pair has a positive planar pair determinant at the inflated scales.
The engine `Gtz.exists_deflated_pair_of_pivot_budget` does this step inside its proof and
does not name it. -/
theorem exists_planar_pair_of_inflated_lt_one {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 ≤ scale slot) {pivot : Fin 6}
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hsum : (∑ slot ∈ Finset.univ.erase pivot, pivotInflatedScale atom scale pivot slot) < 1) :
    ∃ slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < projectedGram atom pivot slotOne slotOne - pivotInflatedScale atom scale pivot slotOne
        ∧ 0 < planarPairDet (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) (projectedGram atom pivot slotOne slotTwo)
            (pivotInflatedScale atom scale pivot slotOne)
            (pivotInflatedScale atom scale pivot slotTwo) := by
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
  have hspike : 0 ≤ pivotSpikeWeight atom scale pivot :=
    pivotSpikeWeight_nonneg (hscale pivot) (atomGram_diag_nonneg atom pivot) hpivot.le
  have hinflNonneg : ∀ slot : Fin 6, 0 ≤ (if slot = pivot then (0 : ℝ)
      else pivotInflatedScale atom scale pivot slot) := by
    intro slot
    by_cases hcase : slot = pivot
    · rw [ite_eq_left hcase]
    · rw [ite_eq_right hcase]
      exact (hscale slot).trans (scale_le_pivotInflatedScale atom hspike slot)
  have hinflSum : (∑ slot, (if slot = pivot then (0 : ℝ)
      else pivotInflatedScale atom scale pivot slot)) < 1 := by
    have hsplit : (∑ slot, (if slot = pivot then (0 : ℝ)
        else pivotInflatedScale atom scale pivot slot))
        = ∑ slot ∈ Finset.univ.erase pivot, pivotInflatedScale atom scale pivot slot := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ pivot), ite_eq_left rfl, add_zero]
      exact Finset.sum_congr rfl fun slot hslot => ite_eq_right (Finset.mem_erase.mp hslot).1
    rw [hsplit]
    exact hsum
  obtain ⟨slotOne, slotTwo, hneOneTwo, hgapRaw, hdetRaw⟩ :=
    atomPairGramClosed_holds (fun slot => planeShadow (atom pivot) (atom slot))
      (fun slot => if slot = pivot then (0 : ℝ) else pivotInflatedScale atom scale pivot slot)
      (atom pivot) haxisPos hperp hinflNonneg hinflSum hshadowFrame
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

/-- **THE PLANE LAW AT THE INFLATED SCALES, FROM THE BUDGET.**  The division-free budget of
the landed engine supplies the planar pair at the inflated scales. -/
theorem exists_planar_pair_of_pivot_budget {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 ≤ scale slot) {pivot : Fin 6}
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hbudget : ((∑ slot, scale slot) - scale pivot) * atomShiftedDiag atom scale pivot
        + 2 * scale pivot * (1 - atomGram atom pivot pivot)
      < atomShiftedDiag atom scale pivot) :
    ∃ slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < projectedGram atom pivot slotOne slotOne - pivotInflatedScale atom scale pivot slotOne
        ∧ 0 < planarPairDet (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) (projectedGram atom pivot slotOne slotTwo)
            (pivotInflatedScale atom scale pivot slotOne)
            (pivotInflatedScale atom scale pivot slotTwo) := by
  have hdiagNe : atomGram atom pivot pivot ≠ 0 := by
    have hp := hscale pivot
    have hR := hpivot
    simp only [atomShiftedDiag] at hR
    exact ne_of_gt (by linarith)
  exact exists_planar_pair_of_inflated_lt_one hframe hscale hpivot
    ((sum_erase_pivotInflatedScale_lt_one_iff hframe scale hdiagNe hpivot).mpr hbudget)

/-! ## Layer 7 — the gain criterion in the form the residue consumes -/

/-- **THE GAIN CRITERION.**  At a live pivot of nonnegative spike weight, the criterion
reads one pair.  When the planar test at the inflated scales plus the gain is more than
the loss, the triple determinant of that pair is positive.  The sign-blind cell does the
step from the identity to the determinant. -/
theorem atomTripleDet_pos_of_loss_lt_planar_add_gain {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot)
    (hgain : spikeLoss |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
          (pivotSpikeWeight atom scale pivot) (scale slotOne) (scale slotTwo)
        < planarPairDet (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
            (pivotInflatedScale atom scale pivot slotOne)
            (pivotInflatedScale atom scale pivot slotTwo)
          + spikeGain (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
            |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
            (pivotSpikeWeight atom scale pivot)) :
    0 < atomTripleDet atom scale pivot slotOne slotTwo := by
  refine atomTripleDet_pos_of_deflatedModulus hdiag hpivot hspike ?_
  have hid := blindPairDet_chart_eq_planar_add_gain_sub_loss atom scale hdiag (ne_of_gt hpivot)
    slotOne slotTwo
  linarith [hid, hgain]

/-- **THE GAIN CRITERION IN THE FORM THE RESIDUE CONSUMES.**  With a positive first
deflated gap the same hypotheses supply the pivot pair of `Gtz.AtomPivotPairClosed`. -/
theorem exists_deflated_pair_of_loss_lt_planar_add_gain {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot slotOne slotTwo : Fin slotCount}
    (hp1 : pivot ≠ slotOne) (hp2 : pivot ≠ slotTwo) (h12 : slotOne ≠ slotTwo)
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot)
    (hone : 0 < deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
    (hgain : spikeLoss |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
          (pivotSpikeWeight atom scale pivot) (scale slotOne) (scale slotTwo)
        < planarPairDet (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
            (pivotInflatedScale atom scale pivot slotOne)
            (pivotInflatedScale atom scale pivot slotTwo)
          + spikeGain (projectedGram atom pivot slotOne slotOne)
            (projectedGram atom pivot slotTwo slotTwo) |projectedGram atom pivot slotOne slotTwo|
            |kernelSpike atom pivot slotOne| |kernelSpike atom pivot slotTwo|
            (pivotSpikeWeight atom scale pivot)) :
    ∃ carrier rowSlot colSlot : Fin slotCount,
      carrier ≠ rowSlot ∧ carrier ≠ colSlot ∧ rowSlot ≠ colSlot
        ∧ 0 < atomShiftedDiag atom scale carrier
        ∧ 0 < atomPairMinor atom scale carrier rowSlot
        ∧ atomPivotCross atom scale carrier rowSlot colSlot ^ 2
            < atomPairMinor atom scale carrier rowSlot
              * atomPairMinor atom scale carrier colSlot := by
  refine ⟨pivot, slotOne, slotTwo, hp1, hp2, h12, hpivot, ?_, ?_⟩
  · rw [atomPairMinor_eq_shiftedDiag_mul_deflatedDiag atom scale (ne_of_gt hpivot) slotOne]
    exact mul_pos hpivot hone
  · exact deflated_pair_of_tripleDet_pos hpivot
      (atomTripleDet_pos_of_loss_lt_planar_add_gain hdiag hpivot hspike hgain)

/-! ## Layer 8 — the boundary family -/

/-- The spike weight of the boundary chart at its pivot is one. -/
theorem budgetBoundaryFrame_pivotSpikeWeight :
    pivotSpikeWeight budgetBoundaryFrame budgetBoundaryScale 0 = 1 := by
  simp only [pivotSpikeWeight, budgetBoundaryFrame_gram_pivot,
    budgetBoundaryFrame_shiftedDiag_pivot]
  norm_num [budgetBoundaryScale]

/-- **THE BOUNDARY CHART SITS ON THE BOUNDARY OF THE PLANE LAW.**  Its inflated scales
total one exactly, which is the sum law read at `W' = 1/2` and `e = 1/4`. -/
theorem budgetBoundaryFrame_sum_erase_pivotInflatedScale :
    (∑ slot ∈ Finset.univ.erase (0 : Fin 6),
        pivotInflatedScale budgetBoundaryFrame budgetBoundaryScale 0 slot) = 1 := by
  have hdiag : atomGram budgetBoundaryFrame 0 0 ≠ 0 := by
    rw [budgetBoundaryFrame_gram_pivot]; norm_num
  have hpivot : atomShiftedDiag budgetBoundaryFrame budgetBoundaryScale 0 ≠ 0 := by
    rw [budgetBoundaryFrame_shiftedDiag_pivot]; norm_num
  rw [sum_erase_pivotInflatedScale budgetBoundaryFrame_frame budgetBoundaryScale hdiag hpivot,
    Finset.sum_erase_eq_sub (f := budgetBoundaryScale) (Finset.mem_univ 0),
    budgetBoundaryScale_sum, budgetBoundaryFrame_gram_pivot,
    budgetBoundaryFrame_shiftedDiag_pivot]
  norm_num [budgetBoundaryScale]

/-- The square of a sum of two moduli, with the cross term read as one modulus. -/
theorem sq_abs_add_abs (first second : ℝ) :
    (|first| + |second|) ^ 2 = first ^ 2 + 2 * |first * second| + second ^ 2 := by
  rw [add_sq, sq_abs, sq_abs, abs_mul]
  ring

/-- A sign-blind pair determinant at spike weight one can vanish.  It vanishes when the
cross entry and the spike product have opposite signs and the gap product is the exact
square. -/
theorem blind_eq_zero_of_opposite {gapOne gapTwo cross prod : ℝ} (hsign : cross * prod ≤ 0)
    (hval : gapOne * gapTwo = cross ^ 2 - 2 * (cross * prod) + prod ^ 2) :
    gapOne * gapTwo - (|cross| + |prod|) ^ 2 = 0 := by
  rw [sq_abs_add_abs, abs_of_nonpos hsign, hval]
  ring

/-- **THE EIGHT CROSS PAIRS OF THE BOUNDARY CHART.**  At the pivot of the boundary chart the
sign-blind pair determinant is exactly zero at each pair of planar rows on two different
lines.  The two parallel pairs, slots `1, 2` and slots `3, 4`, are excluded. -/
theorem budgetBoundaryFrame_blindPairDet_zero (slotOne slotTwo : Fin 6)
    (hone : (0 : Fin 6) ≠ slotOne) (htwo : (0 : Fin 6) ≠ slotTwo) (hne : slotOne ≠ slotTwo)
    (hparOne : ¬ (({slotOne, slotTwo} : Finset (Fin 6)) = {1, 2}))
    (hparTwo : ¬ (({slotOne, slotTwo} : Finset (Fin 6)) = {3, 4})) :
    (deflatedGram budgetBoundaryFrame budgetBoundaryScale 0 slotOne slotOne
          - budgetBoundaryScale slotOne)
        * (deflatedGram budgetBoundaryFrame budgetBoundaryScale 0 slotTwo slotTwo
          - budgetBoundaryScale slotTwo)
      - (|projectedGram budgetBoundaryFrame 0 slotOne slotTwo|
          + pivotSpikeWeight budgetBoundaryFrame budgetBoundaryScale 0
            * (|kernelSpike budgetBoundaryFrame 0 slotOne|
              * |kernelSpike budgetBoundaryFrame 0 slotTwo|)) ^ 2 = 0 := by
  rw [budgetBoundaryFrame_pivotSpikeWeight, one_mul, ← abs_mul]
  have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have f2 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e2]; norm_num
  have f3 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e3]; norm_num
  have g2 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
      _ = 8 := by rw [e2]; norm_num
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hone
      | exact absurd rfl htwo
      | exact absurd rfl hne
      | exact absurd (by decide) hparOne
      | exact absurd (by decide) hparTwo
      | (refine blind_eq_zero_of_opposite ?_ ?_ <;>
          (simp only [deflatedGram, projectedGram, kernelSpike, budgetBoundaryFrame_gram_pivot,
             budgetBoundaryFrame_shiftedDiag_pivot]
           simp only [atomGram, budgetBoundaryFrame, budgetBoundaryScale, dotProduct,
             Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
             Matrix.cons_val_two, Matrix.tail_cons, Fin.isValue]
           norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
           try ring_nf
           try simp only [e2, e3, f2, f3, g2]
           try norm_num))

/-- **THE GAIN PAYS THE LOSS WITH NO SLACK.**  At each cross pair of the boundary chart the
planar pair determinant at the inflated scales is the loss minus the gain. -/
theorem budgetBoundaryFrame_planar_eq_loss_sub_gain (slotOne slotTwo : Fin 6)
    (hone : (0 : Fin 6) ≠ slotOne) (htwo : (0 : Fin 6) ≠ slotTwo) (hne : slotOne ≠ slotTwo)
    (hparOne : ¬ (({slotOne, slotTwo} : Finset (Fin 6)) = {1, 2}))
    (hparTwo : ¬ (({slotOne, slotTwo} : Finset (Fin 6)) = {3, 4})) :
    planarPairDet (projectedGram budgetBoundaryFrame 0 slotOne slotOne)
        (projectedGram budgetBoundaryFrame 0 slotTwo slotTwo)
        |projectedGram budgetBoundaryFrame 0 slotOne slotTwo|
        (pivotInflatedScale budgetBoundaryFrame budgetBoundaryScale 0 slotOne)
        (pivotInflatedScale budgetBoundaryFrame budgetBoundaryScale 0 slotTwo)
      = spikeLoss |kernelSpike budgetBoundaryFrame 0 slotOne|
          |kernelSpike budgetBoundaryFrame 0 slotTwo|
          (pivotSpikeWeight budgetBoundaryFrame budgetBoundaryScale 0)
          (budgetBoundaryScale slotOne) (budgetBoundaryScale slotTwo)
        - spikeGain (projectedGram budgetBoundaryFrame 0 slotOne slotOne)
          (projectedGram budgetBoundaryFrame 0 slotTwo slotTwo)
          |projectedGram budgetBoundaryFrame 0 slotOne slotTwo|
          |kernelSpike budgetBoundaryFrame 0 slotOne| |kernelSpike budgetBoundaryFrame 0 slotTwo|
          (pivotSpikeWeight budgetBoundaryFrame budgetBoundaryScale 0) := by
  have hdiag : atomGram budgetBoundaryFrame 0 0 ≠ 0 := by
    rw [budgetBoundaryFrame_gram_pivot]; norm_num
  have hpivot : atomShiftedDiag budgetBoundaryFrame budgetBoundaryScale 0 ≠ 0 := by
    rw [budgetBoundaryFrame_shiftedDiag_pivot]; norm_num
  have hid := blindPairDet_chart_eq_planar_add_gain_sub_loss budgetBoundaryFrame
    budgetBoundaryScale hdiag hpivot slotOne slotTwo
  have hzero := budgetBoundaryFrame_blindPairDet_zero slotOne slotTwo hone htwo hne hparOne hparTwo
  linarith [hid, hzero]

end Gtz
