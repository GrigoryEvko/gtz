/-
# The finite-weight wedge from positive balance and one-sided coercivity

This module is the analytic assembly behind the spike-face value function.
For finitely many active refusals, suppose:

* positive multipliers of mass one annihilate the linear normal rows;
* their averaged weight-resolution slope is strictly positive;
* one-sided coercivity forces the maximum row to grow linearly with normal
  displacement;
* every finite refusal has a common quadratic Taylor remainder.

Then no sufficiently small positive weight can satisfy all refusals.  The
proof first prices the normal displacement by the weight, then inserts that
price into the balanced sum and contradicts the positive slope.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Finset

/-- **THE POSITIVE-BALANCE FINITE-WEIGHT WEDGE.**

`normalSize` is the distance from the classified face and `smallWeight` is
the inserted spike weight.  `row` and `slope` are the active first-order
normal and weight derivatives.  The displayed hypotheses are exactly the
outputs of a Taylor estimate, a positive balanced multiplier, and the
one-sided coercivity theorem. -/
theorem false_of_positiveBalance_oneSidedRate_quadraticRefusals
    {index : Type*} [DecidableEq index]
    (active : Finset index) (hactive : active.Nonempty)
    (multiplier row slope : index → ℝ)
    (normalSize smallWeight rate slopeCap remainder slopeMargin rateRatio : ℝ)
    (hMultiplierNonneg : ∀ i ∈ active, 0 ≤ multiplier i)
    (hMultiplierSum : ∑ i ∈ active, multiplier i = 1)
    (hRowBalance : ∑ i ∈ active, multiplier i * row i = 0)
    (hSlopeAverage : slopeMargin ≤ ∑ i ∈ active, multiplier i * slope i)
    (hSlopeCap : ∀ i ∈ active, -slope i ≤ slopeCap)
    (hRefusalTaylor : ∀ i ∈ active,
      row i + smallWeight * slope i
        ≤ remainder * (normalSize + smallWeight) ^ 2)
    (hOneSidedRate : rate * normalSize
      ≤ active.sup' hactive row)
    (hNormalNonneg : 0 ≤ normalSize) (hWeightPos : 0 < smallWeight)
    (hRatePos : 0 < rate) (hRemainderNonneg : 0 ≤ remainder)
    (hRateRatioNonneg : 0 ≤ rateRatio)
    (hRateRatio : rate + 2 * slopeCap ≤ rate * rateRatio)
    (hTaylorSmall : 2 * remainder * (normalSize + smallWeight) ≤ rate)
    (hWeightSmall : remainder * (rateRatio + 1) ^ 2 * smallWeight < slopeMargin) :
    False := by
  let error : ℝ := remainder * (normalSize + smallWeight) ^ 2
  have herrorNonneg : 0 ≤ error := by
    dsimp only [error]
    positivity
  have hrowUpper : ∀ i ∈ active, row i ≤ slopeCap * smallWeight + error := by
    intro i hi
    have hrefusal := hRefusalTaylor i hi
    have hslope := hSlopeCap i hi
    nlinarith [mul_nonneg hWeightPos.le (sub_nonneg.mpr hslope)]
  have hsupUpper : active.sup' hactive row ≤ slopeCap * smallWeight + error :=
    Finset.sup'_le _ _ hrowUpper
  have herrorLinear : 2 * error ≤ rate * (normalSize + smallWeight) := by
    dsimp only [error]
    have hsumNonneg : 0 ≤ normalSize + smallWeight :=
      add_nonneg hNormalNonneg hWeightPos.le
    have hmul := mul_le_mul_of_nonneg_right hTaylorSmall hsumNonneg
    nlinarith
  have hnormalRate : rate * normalSize ≤ slopeCap * smallWeight + error :=
    hOneSidedRate.trans hsupUpper
  have hnormalBound : normalSize ≤ rateRatio * smallWeight := by
    have hscaledRatio := mul_le_mul_of_nonneg_right hRateRatio hWeightPos.le
    nlinarith
  have hsumTaylor :
      ∑ i ∈ active, multiplier i * (row i + smallWeight * slope i)
        ≤ ∑ i ∈ active, multiplier i * error := by
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hRefusalTaylor i hi)
        (hMultiplierNonneg i hi)
  have hsumLeft :
      ∑ i ∈ active, multiplier i * (row i + smallWeight * slope i)
        = smallWeight * ∑ i ∈ active, multiplier i * slope i := by
    calc
      _ = ∑ i ∈ active,
          (multiplier i * row i + smallWeight * (multiplier i * slope i)) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i ∈ active, multiplier i * row i)
          + smallWeight * (∑ i ∈ active, multiplier i * slope i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hRowBalance, zero_add]
  have hsumRight : ∑ i ∈ active, multiplier i * error = error := by
    rw [← Finset.sum_mul, hMultiplierSum, one_mul]
  have hmarginError : slopeMargin * smallWeight ≤ error := by
    rw [hsumLeft, hsumRight] at hsumTaylor
    have haverage := mul_le_mul_of_nonneg_left hSlopeAverage hWeightPos.le
    simpa [mul_comm] using haverage.trans hsumTaylor
  have hsumBound : normalSize + smallWeight
      ≤ (rateRatio + 1) * smallWeight := by
    nlinarith
  have hsquareBound : (normalSize + smallWeight) ^ 2
      ≤ ((rateRatio + 1) * smallWeight) ^ 2 := by
    exact (sq_le_sq₀ (add_nonneg hNormalNonneg hWeightPos.le)
      (mul_nonneg (by linarith) hWeightPos.le)).mpr hsumBound
  have herrorQuadratic : error
      ≤ remainder * (rateRatio + 1) ^ 2 * smallWeight ^ 2 := by
    dsimp only [error]
    have hmul := mul_le_mul_of_nonneg_left hsquareBound hRemainderNonneg
    nlinarith
  have hmarginQuadratic : slopeMargin * smallWeight
      ≤ remainder * (rateRatio + 1) ^ 2 * smallWeight ^ 2 :=
    hmarginError.trans herrorQuadratic
  have hsmallScaled := mul_lt_mul_of_pos_right hWeightSmall hWeightPos
  nlinarith

end Gtz
