/-
# The asymmetric two-split kill in physical adjugate-trace units

The nested corrected-merge determinant limit naturally returns physical
adjugate line-pair traces.  The earlier abstract four-three kill was phrased
in explicit chart split profiles.  No sign-sensitive proportionality formula
between the two is needed.

For each excluded label, give the common chart slope an arbitrary positive
block scale.  The four asymmetric copy inequalities cancel both physical
traces and force the chart slope nonpositive.  Four-three tangent rigidity
kills the common tangent.  The same four inequalities then force both traces
to vanish.  The landed zero-trace transport turns them into zero explicit
profiles, whose null-span theorem kills both split velocities and contradicts
the common-scale normalization.
-/
import Gtz.Wave.NestedCorrectedMergeSlopeLimit
import Gtz.Wave.FourThreeRecenteredTwoSplitAsymmetricKill

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- Physical adjugate coefficient of a split at a total four-three triple.
It is zero when the triple excludes the split target. -/
noncomputable def fourThreeSplitTrace
    (design : WeightedDesign 4 3) (target : Fin 4)
    (velocity : Fin 3 → ℝ) (excluded : Fin 4) : ℝ :=
  if excluded = target then 0
  else Matrix.trace
    ((subsetSum design ((Finset.univ : Finset (Fin 4)).erase excluded)-1).adjugate
      * linePairForm (design.atom target) velocity)

/-- **THE PHYSICAL-TRACE FOUR-THREE TWO-SPLIT SYSTEM IS EMPTY.**  The common
chart slope may carry a different positive determinant scale at each of the
four total triples. -/
theorem false_of_fourThree_recenteredTwoSplit_asymmetric_trace_nonpos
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
    (blockScale : Fin 4 → ℝ) (hblockScale : ∀ excluded, 0 < blockScale excluded)
    (firstPlus firstMinus secondPlus secondMinus : ℝ)
    (hfirstPlus : 0 < firstPlus) (hfirstMinus : 0 < firstMinus)
    (hsecondPlus : 0 < secondPlus) (hsecondMinus : 0 < secondMinus)
    (hpp : ∀ excluded,
      blockScale excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              directionMatrix 0
        + firstPlus*fourThreeSplitTrace design firstTarget
            (firstRatio • firstVelocity) excluded
        + secondPlus*fourThreeSplitTrace design secondTarget
            (secondRatio • secondVelocity) excluded ≤ 0)
    (hpm : ∀ excluded,
      blockScale excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              directionMatrix 0
        + firstPlus*fourThreeSplitTrace design firstTarget
            (firstRatio • firstVelocity) excluded
        - secondMinus*fourThreeSplitTrace design secondTarget
            (secondRatio • secondVelocity) excluded ≤ 0)
    (hmp : ∀ excluded,
      blockScale excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              directionMatrix 0
        - firstMinus*fourThreeSplitTrace design firstTarget
            (firstRatio • firstVelocity) excluded
        + secondPlus*fourThreeSplitTrace design secondTarget
            (secondRatio • secondVelocity) excluded ≤ 0)
    (hmm : ∀ excluded,
      blockScale excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              directionMatrix 0
        - firstMinus*fourThreeSplitTrace design firstTarget
            (firstRatio • firstVelocity) excluded
        - secondMinus*fourThreeSplitTrace design secondTarget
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
    have hscaledSlope : blockScale excluded
        * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
            directionMatrix 0 ≤ 0 :=
      center_nonpos_of_asymmetric_four_corners
        firstPlus firstMinus secondPlus secondMinus
        (blockScale excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              directionMatrix 0)
        (fourThreeSplitTrace design firstTarget
          (firstRatio • firstVelocity) excluded)
        (fourThreeSplitTrace design secondTarget
          (secondRatio • secondVelocity) excluded)
        hfirstPlus hfirstMinus hsecondPlus hsecondMinus
        (hpp excluded) (hpm excluded) (hmp excluded) (hmm excluded)
    have hslope : chartTangentSlope
        (fourThreeUnitNullRow coVector excluded) directionMatrix 0 ≤ 0 :=
      nonpos_of_mul_nonpos_right hscaledSlope (hblockScale excluded)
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
  have htraces : ∀ excluded,
      fourThreeSplitTrace design firstTarget
          (firstRatio • firstVelocity) excluded = 0
      ∧ fourThreeSplitTrace design secondTarget
          (secondRatio • secondVelocity) excluded = 0 := by
    intro excluded
    have hpp' := hpp excluded
    have hpm' := hpm excluded
    have hmp' := hmp excluded
    have hmm' := hmm excluded
    rw [hdirectionZero, chartTangentSlope_zero_direction,
      mul_zero] at hpp' hpm' hmp' hmm'
    simp only [zero_add, zero_sub] at hpp' hpm' hmp' hmm'
    exact eq_zero_of_asymmetric_four_corners_of_center_zero
      firstPlus firstMinus secondPlus secondMinus
      (fourThreeSplitTrace design firstTarget
        (firstRatio • firstVelocity) excluded)
      (fourThreeSplitTrace design secondTarget
        (secondRatio • secondVelocity) excluded)
      hfirstPlus hfirstMinus hsecondPlus hsecondMinus hpp' hpm' hmp' hmm'
  have hfirstProfile : ∀ excluded,
      fourThreeSplitProfile design coVector firstTarget
          (firstRatio • firstVelocity) excluded = 0 := by
    intro excluded
    by_cases heq : excluded = firstTarget
    · rw [fourThreeSplitProfile, if_pos heq]
    · apply fourThreeSplitProfile_eq_zero_of_trace
        design htie coVector hcoUnit hcoEntry (Ne.symm heq)
      simpa only [fourThreeSplitTrace, if_neg heq] using (htraces excluded).1
  have hsecondProfile : ∀ excluded,
      fourThreeSplitProfile design coVector secondTarget
          (secondRatio • secondVelocity) excluded = 0 := by
    intro excluded
    by_cases heq : excluded = secondTarget
    · rw [fourThreeSplitProfile, if_pos heq]
    · apply fourThreeSplitProfile_eq_zero_of_trace
        design htie coVector hcoUnit hcoEntry (Ne.symm heq)
      simpa only [fourThreeSplitTrace, if_neg heq] using (htraces excluded).2
  have hfirstSplitZero : firstRatio • firstVelocity = 0 :=
    velocity_eq_zero_of_fourThreeSplitProfile design htie coVector
      hcoUnit hcoEntry firstTarget (firstRatio • firstVelocity) hfirstProfile
  have hsecondSplitZero : secondRatio • secondVelocity = 0 :=
    velocity_eq_zero_of_fourThreeSplitProfile design htie coVector
      hcoUnit hcoEntry secondTarget (secondRatio • secondVelocity) hsecondProfile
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
