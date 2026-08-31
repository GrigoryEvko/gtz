/-
# The asymmetric four-corner two-split contradiction

A weighted merge restores its two copies with unequal coefficients
`right/(left+right)` and `-left/(left+right)`.  Both magnitudes are positive,
but they need not agree.  The four copy choices still kill the common tangent
and both split profiles: a positive weighted average cancels the two profiles,
and opposite one-coordinate averages then force each profile to vanish.
-/
import Gtz.Wave.FourThreeRecenteredTwoSplitKill

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- Four asymmetric corners with positive side lengths force their common
center to be nonpositive. -/
theorem center_nonpos_of_asymmetric_four_corners
    (firstPlus firstMinus secondPlus secondMinus center first second : ℝ)
    (hfirstPlus : 0 < firstPlus) (hfirstMinus : 0 < firstMinus)
    (hsecondPlus : 0 < secondPlus) (hsecondMinus : 0 < secondMinus)
    (hpp : center+firstPlus*first+secondPlus*second ≤ 0)
    (hpm : center+firstPlus*first-secondMinus*second ≤ 0)
    (hmp : center-firstMinus*first+secondPlus*second ≤ 0)
    (hmm : center-firstMinus*first-secondMinus*second ≤ 0) :
    center ≤ 0 := by
  have hpp' := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hfirstMinus.le hsecondMinus.le) hpp
  have hpm' := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hfirstMinus.le hsecondPlus.le) hpm
  have hmp' := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hfirstPlus.le hsecondMinus.le) hmp
  have hmm' := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hfirstPlus.le hsecondPlus.le) hmm
  have hsum :
      firstMinus*secondMinus*(center+firstPlus*first+secondPlus*second)
        + firstMinus*secondPlus*(center+firstPlus*first-secondMinus*second)
        + firstPlus*secondMinus*(center-firstMinus*first+secondPlus*second)
        + firstPlus*secondPlus*(center-firstMinus*first-secondMinus*second) ≤ 0 := by
    linarith
  have hfactor : 0 < (firstPlus+firstMinus)*(secondPlus+secondMinus) :=
    mul_pos (add_pos hfirstPlus hfirstMinus) (add_pos hsecondPlus hsecondMinus)
  have hid :
      firstMinus*secondMinus*(center+firstPlus*first+secondPlus*second)
        + firstMinus*secondPlus*(center+firstPlus*first-secondMinus*second)
        + firstPlus*secondMinus*(center-firstMinus*first+secondPlus*second)
        + firstPlus*secondPlus*(center-firstMinus*first-secondMinus*second)
      = (firstPlus+firstMinus)*(secondPlus+secondMinus)*center := by ring
  rw [hid] at hsum
  exact nonpos_of_mul_nonpos_right hsum hfactor

/-- When the common center is zero, the same four asymmetric corners force
both signed coordinates to vanish. -/
theorem eq_zero_of_asymmetric_four_corners_of_center_zero
    (firstPlus firstMinus secondPlus secondMinus first second : ℝ)
    (hfirstPlus : 0 < firstPlus) (hfirstMinus : 0 < firstMinus)
    (hsecondPlus : 0 < secondPlus) (hsecondMinus : 0 < secondMinus)
    (hpp : firstPlus*first+secondPlus*second ≤ 0)
    (hpm : firstPlus*first-secondMinus*second ≤ 0)
    (hmp : -(firstMinus*first)+secondPlus*second ≤ 0)
    (hmm : -(firstMinus*first)-secondMinus*second ≤ 0) :
    first = 0 ∧ second = 0 := by
  have hppSecondMinus := mul_nonpos_of_nonneg_of_nonpos hsecondMinus.le hpp
  have hpmSecondPlus := mul_nonpos_of_nonneg_of_nonpos hsecondPlus.le hpm
  have hfirstUpperRaw :
      secondMinus*(firstPlus*first+secondPlus*second)
        + secondPlus*(firstPlus*first-secondMinus*second) ≤ 0 := by
    linarith
  have hfirstUpper : firstPlus*(secondPlus+secondMinus)*first ≤ 0 := by
    convert hfirstUpperRaw using 1 <;> ring
  have hfirstLe : first ≤ 0 :=
    nonpos_of_mul_nonpos_right hfirstUpper
      (mul_pos hfirstPlus (add_pos hsecondPlus hsecondMinus))
  have hmpSecondMinus := mul_nonpos_of_nonneg_of_nonpos hsecondMinus.le hmp
  have hmmSecondPlus := mul_nonpos_of_nonneg_of_nonpos hsecondPlus.le hmm
  have hfirstLowerRaw :
      secondMinus*(-(firstMinus*first)+secondPlus*second)
        + secondPlus*(-(firstMinus*first)-secondMinus*second) ≤ 0 := by
    linarith
  have hfirstLower : firstMinus*(secondPlus+secondMinus)*(-first) ≤ 0 := by
    convert hfirstLowerRaw using 1 <;> ring
  have hfirstGe : 0 ≤ first := by
    have := nonpos_of_mul_nonpos_right hfirstLower
      (mul_pos hfirstMinus (add_pos hsecondPlus hsecondMinus))
    linarith
  have hppFirstMinus := mul_nonpos_of_nonneg_of_nonpos hfirstMinus.le hpp
  have hmpFirstPlus := mul_nonpos_of_nonneg_of_nonpos hfirstPlus.le hmp
  have hsecondUpperRaw :
      firstMinus*(firstPlus*first+secondPlus*second)
        + firstPlus*(-(firstMinus*first)+secondPlus*second) ≤ 0 := by
    linarith
  have hsecondUpper : secondPlus*(firstPlus+firstMinus)*second ≤ 0 := by
    convert hsecondUpperRaw using 1 <;> ring
  have hsecondLe : second ≤ 0 :=
    nonpos_of_mul_nonpos_right hsecondUpper
      (mul_pos hsecondPlus (add_pos hfirstPlus hfirstMinus))
  have hpmFirstMinus := mul_nonpos_of_nonneg_of_nonpos hfirstMinus.le hpm
  have hmmFirstPlus := mul_nonpos_of_nonneg_of_nonpos hfirstPlus.le hmm
  have hsecondLowerRaw :
      firstMinus*(firstPlus*first-secondMinus*second)
        + firstPlus*(-(firstMinus*first)-secondMinus*second) ≤ 0 := by
    linarith
  have hsecondLower : secondMinus*(firstPlus+firstMinus)*(-second) ≤ 0 := by
    convert hsecondLowerRaw using 1 <;> ring
  have hsecondGe : 0 ≤ second := by
    have := nonpos_of_mul_nonpos_right hsecondLower
      (mul_pos hsecondMinus (add_pos hfirstPlus hfirstMinus))
    linarith
  exact ⟨le_antisymm hfirstLe hfirstGe, le_antisymm hsecondLe hsecondGe⟩

/-- **THE RECENTERED FOUR-THREE TWO-SPLIT SYSTEM IS EMPTY EVEN WITH UNEQUAL
COPY WEIGHTS.** -/
theorem false_of_fourThree_recenteredTwoSplit_asymmetric_nonpos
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
    (hfirstUnit : dotProduct firstVelocity firstVelocity = 1)
    (hsecondUnit : dotProduct secondVelocity secondVelocity = 1)
    (firstRatio secondRatio : ℝ)
    (hnormSum : ‖chartLimit‖+firstRatio+secondRatio = 1)
    (firstPlus firstMinus secondPlus secondMinus : ℝ)
    (hfirstPlus : 0 < firstPlus) (hfirstMinus : 0 < firstMinus)
    (hsecondPlus : 0 < secondPlus) (hsecondMinus : 0 < secondMinus)
    (hpp : ∀ excluded,
      chartTangentSlope (fourThreeUnitNullRow coVector excluded)
          directionMatrix 0
        + firstPlus*fourThreeSplitProfile design coVector firstTarget
            (firstRatio • firstVelocity) excluded
        + secondPlus*fourThreeSplitProfile design coVector secondTarget
            (secondRatio • secondVelocity) excluded ≤ 0)
    (hpm : ∀ excluded,
      chartTangentSlope (fourThreeUnitNullRow coVector excluded)
          directionMatrix 0
        + firstPlus*fourThreeSplitProfile design coVector firstTarget
            (firstRatio • firstVelocity) excluded
        - secondMinus*fourThreeSplitProfile design coVector secondTarget
            (secondRatio • secondVelocity) excluded ≤ 0)
    (hmp : ∀ excluded,
      chartTangentSlope (fourThreeUnitNullRow coVector excluded)
          directionMatrix 0
        - firstMinus*fourThreeSplitProfile design coVector firstTarget
            (firstRatio • firstVelocity) excluded
        + secondPlus*fourThreeSplitProfile design coVector secondTarget
            (secondRatio • secondVelocity) excluded ≤ 0)
    (hmm : ∀ excluded,
      chartTangentSlope (fourThreeUnitNullRow coVector excluded)
          directionMatrix 0
        - firstMinus*fourThreeSplitProfile design coVector firstTarget
            (firstRatio • firstVelocity) excluded
        - secondMinus*fourThreeSplitProfile design coVector secondTarget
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
      dotProduct (fourThreeNullRow coVector excluded)
        (directionMatrix *ᵥ fourThreeNullRow coVector excluded) ≤ 0 := by
    intro excluded
    have hslope : chartTangentSlope
        (fourThreeUnitNullRow coVector excluded) directionMatrix 0 ≤ 0 :=
      center_nonpos_of_asymmetric_four_corners
        firstPlus firstMinus secondPlus secondMinus
        (chartTangentSlope (fourThreeUnitNullRow coVector excluded)
          directionMatrix 0)
        (fourThreeSplitProfile design coVector firstTarget
          (firstRatio • firstVelocity) excluded)
        (fourThreeSplitProfile design coVector secondTarget
          (secondRatio • secondVelocity) excluded)
        hfirstPlus hfirstMinus hsecondPlus hsecondMinus
        (hpp excluded) (hpm excluded) (hmp excluded) (hmm excluded)
    rw [chartTangentSlope_eq_sub] at hslope
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hslope
    have hrawNe := fourThreeNullRow_ne_zero design.weight coVector
      design.weight_pos design.weight_sum_one hsq excluded
    have hscalePos : 0 < (Real.sqrt
        (dotProduct (fourThreeNullRow coVector excluded)
          (fourThreeNullRow coVector excluded)))⁻¹^2 := by
      have hrootPos := Real.sqrt_pos.mpr (dotProduct_self_pos hrawNe)
      positivity
    have hscaled := chartTangentSlope_smul
      (Real.sqrt (dotProduct (fourThreeNullRow coVector excluded)
        (fourThreeNullRow coVector excluded)))⁻¹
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
  have hprofiles : ∀ excluded,
      fourThreeSplitProfile design coVector firstTarget
          (firstRatio • firstVelocity) excluded = 0
      ∧ fourThreeSplitProfile design coVector secondTarget
          (secondRatio • secondVelocity) excluded = 0 := by
    intro excluded
    have hpp' := hpp excluded
    have hpm' := hpm excluded
    have hmp' := hmp excluded
    have hmm' := hmm excluded
    rw [hdirectionZero, chartTangentSlope_zero_direction] at hpp' hpm' hmp' hmm'
    simp only [zero_add, zero_sub] at hpp' hpm' hmp' hmm'
    exact eq_zero_of_asymmetric_four_corners_of_center_zero
      firstPlus firstMinus secondPlus secondMinus
      (fourThreeSplitProfile design coVector firstTarget
        (firstRatio • firstVelocity) excluded)
      (fourThreeSplitProfile design coVector secondTarget
        (secondRatio • secondVelocity) excluded)
      hfirstPlus hfirstMinus hsecondPlus hsecondMinus hpp' hpm' hmp' hmm'
  have hfirstSplitZero : firstRatio • firstVelocity = 0 :=
    velocity_eq_zero_of_fourThreeSplitProfile design htie coVector
      hcoUnit hcoEntry firstTarget (firstRatio • firstVelocity)
      (fun excluded => (hprofiles excluded).1)
  have hsecondSplitZero : secondRatio • secondVelocity = 0 :=
    velocity_eq_zero_of_fourThreeSplitProfile design htie coVector
      hcoUnit hcoEntry secondTarget (secondRatio • secondVelocity)
      (fun excluded => (hprofiles excluded).2)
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
