/-
# The abstract recentered full-split contradiction

At the common scale, the two kept/dropped determinant inequalities contain
exactly two live components: a zero-weight projector tangent and the full
physical split.  The classified full-split null-span theorem kills the split.
Positive stationarity and the zero-weight Jacobian kill the projector tangent.
The common-scale normalization then contradicts `norm + ratio = 1`.
-/
import Gtz.Wave.FiveThreeRecenteredFullSplitExtraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- **THE RECENTERED FULL-SPLIT LIMIT SYSTEM IS EMPTY.** -/
theorem FiveThreeOrientedCheckerboardData.false_of_recenteredFullSplit_twoSidedNonpos
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base)
    (target : Fin 5)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (chartLimit : EuclideanSpace ℝ (Fin 5 × Fin 5))
    (hdirectionMatrix : directionMatrix =
      (fun row column => chartLimit.ofLp (row, column)))
    (htangent : IsChartTangent (projectionOfDesign base)
      directionMatrix 0)
    (velocity : Fin 3 → ℝ) (hvelocityUnit : velocity ⬝ᵥ velocity = 1)
    (splitRatio : ℝ) (hnormSum : ‖chartLimit‖ + splitRatio = 1)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    (hplus : ∀ active,
      fiveThreeActiveDeterminantScale base data.relabel active
        * (chartTangentSlope (data.tightRow active) directionMatrix 0
          + plusFactor * fiveThreeFullSplitDetProfile
              base data.relabel target (splitRatio • velocity) active) ≤ 0)
    (hminus : ∀ active,
      fiveThreeActiveDeterminantScale base data.relabel active
        * (chartTangentSlope (data.tightRow active) directionMatrix 0
          - minusFactor * fiveThreeFullSplitDetProfile
              base data.relabel target (splitRatio • velocity) active) ≤ 0) :
    False := by
  have hsplitZero : splitRatio • velocity = 0 :=
    data.velocity_eq_zero_of_twoSided_nonpos
      directionMatrix 0 htangent target (splitRatio • velocity)
      hplusFactor hminusFactor hplus hminus
  have hvelocityNe : velocity ≠ 0 := by
    intro hzero
    rw [hzero, dotProduct_zero] at hvelocityUnit
    norm_num at hvelocityUnit
  have hratioZero : splitRatio = 0 :=
    (smul_eq_zero.mp hsplitZero).resolve_right hvelocityNe
  have hlineZero : linePairForm (base.atom target) (0 : Fin 3 → ℝ) = 0 := by
    ext row column
    simp [linePairForm]
  have hscaledNonpos : ∀ active,
      fiveThreeActiveDeterminantScale base data.relabel active
        * chartTangentSlope (data.tightRow active) directionMatrix 0 ≤ 0 := by
    intro active
    have h := hplus active
    rw [hratioZero, zero_smul] at h
    simp only [fiveThreeFullSplitDetProfile, hlineZero, Matrix.mul_zero,
      Matrix.trace_zero, zero_div, mul_zero, ite_self, add_zero] at h
    exact h
  have hslopeZero := data.chartTangentSlope_eq_zero_of_nonpos
    directionMatrix 0 htangent hscaledNonpos
  have hdirectionZero :=
    data.directionMatrix_eq_zero_of_zeroWeight_of_allSlope_zero
      directionMatrix htangent hslopeZero
  have hchartZero : chartLimit = 0 := by
    apply WithLp.ofLp_injective
    funext coordinate
    have hentry := congrArg
      (fun matrix => matrix coordinate.1 coordinate.2) hdirectionZero
    rw [hdirectionMatrix] at hentry
    simpa only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.zero_apply]
      using hentry
  rw [hchartZero, norm_zero, hratioZero, add_zero] at hnormSum
  norm_num at hnormSum

end Gtz
