/-
# The abstract recentered two-split contradiction over a four-three tie

For every total triple, all four choices of the two split signs are refused.
Averaging only those four pointwise inequalities makes the recentered tangent
reading nonpositive; four-three tangent rigidity kills the residual.  With
the residual zero, the four sign choices force both explicit split profiles
to vanish separately.  Their null-span theorems kill both split ratios, and
the common-scale norm identity becomes `0=1`.
-/
import Gtz.Wave.FourThreeSplitProfileTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- **THE RECENTERED FOUR-THREE TWO-SPLIT LIMIT SYSTEM IS EMPTY.** -/
theorem false_of_fourThree_recenteredTwoSplit_nonpos
    (design : WeightedDesign 4 3) (htie : IsTie design)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection design left right = coVector left*coVector right)
    (directionMatrix : Matrix (Fin 4) (Fin 4) ℝ)
    (chartLimit : EuclideanSpace ℝ (Fin 4 × Fin 4))
    (hdirectionMatrix : directionMatrix =
      (fun row column => chartLimit.ofLp (row, column)))
    (htangent : IsChartTangent (projectionOfDesign design) directionMatrix 0)
    (firstTarget secondTarget : Fin 4)
    (firstVelocity secondVelocity : Fin 3 → ℝ)
    (hfirstUnit : firstVelocity ⬝ᵥ firstVelocity = 1)
    (hsecondUnit : secondVelocity ⬝ᵥ secondVelocity = 1)
    (firstRatio secondRatio : ℝ)
    (hnormSum : ‖chartLimit‖+firstRatio+secondRatio = 1)
    (hnonpos : ∀ excluded (firstSign secondSign : ℝ),
      firstSign^2 = 1 → secondSign^2 = 1 →
      chartTangentSlope (fourThreeUnitNullRow coVector excluded)
          directionMatrix 0
        + firstSign*fourThreeSplitProfile design coVector firstTarget
            (firstRatio • firstVelocity) excluded
        + secondSign*fourThreeSplitProfile design coVector secondTarget
            (secondRatio • secondVelocity) excluded ≤ 0) : False := by
  have hsq (label : Fin 4) :
      3*coVector label^2 = 1-design.weight label := by
    have hentry := hcoEntry label label
    have hleverage := leverage_of_isTie (by norm_num) design htie label
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe := (design.weight_pos label).ne'
    field_simp [hweightNe] at hentry
    norm_num at hentry ⊢
    nlinarith
  have hrawRead : ∀ excluded,
      fourThreeNullRow coVector excluded ⬝ᵥ
        (directionMatrix *ᵥ fourThreeNullRow coVector excluded) ≤ 0 := by
    intro excluded
    have hpp := hnonpos excluded 1 1 (by norm_num) (by norm_num)
    have hpm := hnonpos excluded 1 (-1) (by norm_num) (by norm_num)
    have hmp := hnonpos excluded (-1) 1 (by norm_num) (by norm_num)
    have hmm := hnonpos excluded (-1) (-1) (by norm_num) (by norm_num)
    have hslope : chartTangentSlope
        (fourThreeUnitNullRow coVector excluded) directionMatrix 0 ≤ 0 := by
      linarith
    rw [chartTangentSlope_eq_sub] at hslope
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hslope
    have hrawNe := fourThreeNullRow_ne_zero design.weight coVector
      design.weight_pos design.weight_sum_one hsq excluded
    have hscalePos : 0 < (Real.sqrt
        (fourThreeNullRow coVector excluded ⬝ᵥ
          fourThreeNullRow coVector excluded))⁻¹^2 := by
      have hrootPos := Real.sqrt_pos.mpr (dotProduct_self_pos hrawNe)
      positivity
    have hscaled := chartTangentSlope_smul
      (Real.sqrt (fourThreeNullRow coVector excluded ⬝ᵥ
        fourThreeNullRow coVector excluded))⁻¹
      (fourThreeNullRow coVector excluded) directionMatrix 0
    change chartTangentSlope (fourThreeUnitNullRow coVector excluded)
        directionMatrix 0 = _ at hscaled
    rw [chartTangentSlope_eq_sub] at hscaled
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hscaled
    rw [chartTangentSlope_eq_sub] at hscaled
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hscaled
    nlinarith
  have hdirectionZero := directionMatrix_eq_zero_of_fourThreeNullRows_nonpos
    design htie coVector hcoUnit hcoEntry directionMatrix htangent hrawRead
  have hprofileFirst : ∀ excluded,
      fourThreeSplitProfile design coVector firstTarget
        (firstRatio • firstVelocity) excluded = 0 := by
    intro excluded
    have hpp := hnonpos excluded 1 1 (by norm_num) (by norm_num)
    have hpm := hnonpos excluded 1 (-1) (by norm_num) (by norm_num)
    have hmp := hnonpos excluded (-1) 1 (by norm_num) (by norm_num)
    have hmm := hnonpos excluded (-1) (-1) (by norm_num) (by norm_num)
    rw [hdirectionZero, chartTangentSlope_zero_direction] at hpp hpm hmp hmm
    linarith
  have hprofileSecond : ∀ excluded,
      fourThreeSplitProfile design coVector secondTarget
        (secondRatio • secondVelocity) excluded = 0 := by
    intro excluded
    have hpp := hnonpos excluded 1 1 (by norm_num) (by norm_num)
    have hpm := hnonpos excluded 1 (-1) (by norm_num) (by norm_num)
    have hmp := hnonpos excluded (-1) 1 (by norm_num) (by norm_num)
    have hmm := hnonpos excluded (-1) (-1) (by norm_num) (by norm_num)
    rw [hdirectionZero, chartTangentSlope_zero_direction] at hpp hpm hmp hmm
    linarith
  have hfirstSplitZero : firstRatio • firstVelocity = 0 :=
    velocity_eq_zero_of_fourThreeSplitProfile design htie coVector
      hcoUnit hcoEntry firstTarget (firstRatio • firstVelocity) hprofileFirst
  have hsecondSplitZero : secondRatio • secondVelocity = 0 :=
    velocity_eq_zero_of_fourThreeSplitProfile design htie coVector
      hcoUnit hcoEntry secondTarget (secondRatio • secondVelocity) hprofileSecond
  have hfirstVelocityNe : firstVelocity ≠ 0 := by
    intro hzero
    rw [hzero, dotProduct_zero] at hfirstUnit
    norm_num at hfirstUnit
  have hsecondVelocityNe : secondVelocity ≠ 0 := by
    intro hzero
    rw [hzero, dotProduct_zero] at hsecondUnit
    norm_num at hsecondUnit
  have hfirstRatioZero : firstRatio = 0 :=
    (smul_eq_zero.mp hfirstSplitZero).resolve_right hfirstVelocityNe
  have hsecondRatioZero : secondRatio = 0 :=
    (smul_eq_zero.mp hsecondSplitZero).resolve_right hsecondVelocityNe
  have hchartZero : chartLimit = 0 := by
    apply WithLp.ofLp_injective
    funext coordinate
    have hentry := congrArg
      (fun matrix => matrix coordinate.1 coordinate.2) hdirectionZero
    rw [hdirectionMatrix] at hentry
    simpa only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.zero_apply] using hentry
  rw [hchartZero, norm_zero, hfirstRatioZero, hsecondRatioZero] at hnormSum
  norm_num at hnormSum

end Gtz
