/-
# All four nested copy choices close the four-three trace system

For a total four-three triple, a merge-choice perturbation has limiting matrix
zero when the triple omits the split target, and otherwise the true signed
weight fraction times the physical line-pair form.  Its adjugate reading is
therefore the corresponding signed `fourThreeSplitTrace`.

This module takes the four families of normalized perturbation limits and
eventual package refusals, invokes the one-choice trace inequality four times,
and feeds the resulting corners to the physical-trace asymmetric kill.
-/
import Gtz.Wave.FourThreeNestedTraceInequality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Filter Topology

/-- Limiting matrix contributed by one kept/dropped copy at one total triple. -/
noncomputable def fourThreeMergeChoiceLimit
    (design : WeightedDesign 4 3) (target excluded : Fin 4)
    (velocity : Fin 3 → ℝ) (chooseKept : Bool)
    (leftWeight rightWeight : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if excluded = target then 0
  else mergeChoiceSignedCoefficient chooseKept leftWeight rightWeight •
    linePairForm (design.atom target) velocity

theorem trace_fourThreeMergeChoiceLimit_true
    (design : WeightedDesign 4 3) (target excluded : Fin 4)
    (velocity : Fin 3 → ℝ) (leftWeight rightWeight : ℝ) :
    Matrix.trace
      ((subsetSum design (fourThreeTotalTriple excluded)-1).adjugate
        * fourThreeMergeChoiceLimit design target excluded velocity true
            leftWeight rightWeight)
      = mergeChoicePlusCoefficient leftWeight rightWeight
          * fourThreeSplitTrace design target velocity excluded := by
  by_cases heq : excluded = target
  · simp [fourThreeMergeChoiceLimit, fourThreeSplitTrace, heq]
  · simp only [fourThreeMergeChoiceLimit, fourThreeSplitTrace, heq,
      if_false, mergeChoiceSignedCoefficient_true, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, fourThreeTotalTriple]

theorem trace_fourThreeMergeChoiceLimit_false
    (design : WeightedDesign 4 3) (target excluded : Fin 4)
    (velocity : Fin 3 → ℝ) (leftWeight rightWeight : ℝ) :
    Matrix.trace
      ((subsetSum design (fourThreeTotalTriple excluded)-1).adjugate
        * fourThreeMergeChoiceLimit design target excluded velocity false
            leftWeight rightWeight)
      = -mergeChoiceMinusCoefficient leftWeight rightWeight
          * fourThreeSplitTrace design target velocity excluded := by
  by_cases heq : excluded = target
  · simp [fourThreeMergeChoiceLimit, fourThreeSplitTrace, heq]
  · simp only [fourThreeMergeChoiceLimit, fourThreeSplitTrace, heq,
      if_false, mergeChoiceSignedCoefficient_false, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, neg_mul, fourThreeTotalTriple]

/-- **THE FOUR NESTED COPY CHOICES ARE INCOMPATIBLE WITH A NONTRIVIAL
TWO-SPLIT LIMIT.** -/
theorem false_of_fourThree_fourChoice_nestedTracePackages
    (base : WeightedDesign 4 3) (hbaseTie : IsTie base)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection base left right = coVector left*coVector right)
    (moving tiePath : ℕ → WeightedDesign 4 3)
    (hatom : ∀ label, Tendsto (fun n => (moving n).atom label)
      atTop (nhds (base.atom label)))
    (hmovingProjection : Tendsto (fun n => projectionOfDesign (moving n))
      atTop (nhds (projectionOfDesign base)))
    (htieProjection : Tendsto (fun n => projectionOfDesign (tiePath n))
      atTop (nhds (projectionOfDesign base)))
    (htieWeight : Tendsto (fun n => (tiePath n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (moving n).weight = (tiePath n).weight)
    (chartLimit : EuclideanSpace ℝ (Fin 4 × Fin 4))
    (direction : Matrix (Fin 4) (Fin 4) ℝ)
    (hdirection : direction = fun row column => chartLimit.ofLp (row, column))
    (htangent : IsChartTangent (projectionOfDesign base) direction 0)
    {commonScale : ℕ → ℝ} (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (moving n)) (projectionOfDesign (tiePath n))
        (commonScale n)) atTop (nhds direction))
    (htieGap : ∀ n excluded,
      (subsetSum (tiePath n) (fourThreeTotalTriple excluded)-1).det = 0)
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1))
    (firstTarget secondTarget : Fin 4)
    (firstVelocity secondVelocity : Fin 3 → ℝ)
    (hfirstUnit : dotProduct firstVelocity firstVelocity = 1)
    (hsecondUnit : dotProduct secondVelocity secondVelocity = 1)
    (firstRatio secondRatio : ℝ)
    (hnormSum : ‖chartLimit‖+firstRatio+secondRatio = 1)
    (firstLeft firstRight secondLeft secondRight : ℝ)
    (hfirstLeft : 0 < firstLeft) (hfirstRight : 0 < firstRight)
    (hsecondLeft : 0 < secondLeft) (hsecondRight : 0 < secondRight)
    (firstPerturbation secondPerturbation :
      Bool → Bool → Fin 4 → ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (hfirstLimit : ∀ firstChoice secondChoice excluded,
      Tendsto (fun n => (commonScale n)⁻¹ •
          firstPerturbation firstChoice secondChoice excluded n)
        atTop (nhds (fourThreeMergeChoiceLimit base firstTarget excluded
          (firstRatio • firstVelocity) firstChoice firstLeft firstRight)))
    (hsecondLimit : ∀ firstChoice secondChoice excluded,
      Tendsto (fun n => (commonScale n)⁻¹ •
          secondPerturbation firstChoice secondChoice excluded n)
        atTop (nhds (fourThreeMergeChoiceLimit base secondTarget excluded
          (secondRatio • secondVelocity) secondChoice secondLeft secondRight)))
    (hnonpos : ∀ firstChoice secondChoice excluded,
      ∀ᶠ n in atTop,
        ((subsetSum (moving n) (fourThreeTotalTriple excluded)-1)
            + secondPerturbation firstChoice secondChoice excluded n
            + (frame n)ᵀ
                * firstPerturbation firstChoice secondChoice excluded n
                * frame n).det ≤ 0) : False := by
  have hcorner (firstChoice secondChoice : Bool) (excluded : Fin 4) :=
    fourThree_nestedTrace_nonpos_of_eventually_package
      base hbaseTie coVector hcoUnit hcoEntry excluded moving tiePath hatom
      hmovingProjection htieProjection htieWeight hsameWeight
      hscalePos hscale hsecant (fun n => htieGap n excluded)
      hframe (hfirstLimit firstChoice secondChoice excluded)
      (hsecondLimit firstChoice secondChoice excluded)
      (hnonpos firstChoice secondChoice excluded)
  obtain ⟨hfirstPlus, hfirstMinus⟩ :=
    mergeChoiceCoefficients_pos hfirstLeft hfirstRight
  obtain ⟨hsecondPlus, hsecondMinus⟩ :=
    mergeChoiceCoefficients_pos hsecondLeft hsecondRight
  have hpp : ∀ excluded,
      fourThreeDeterminantScale base excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              direction 0
        + mergeChoicePlusCoefficient firstLeft firstRight
            * fourThreeSplitTrace base firstTarget
                (firstRatio • firstVelocity) excluded
        + mergeChoicePlusCoefficient secondLeft secondRight
            * fourThreeSplitTrace base secondTarget
                (secondRatio • secondVelocity) excluded ≤ 0 := by
    intro excluded
    have h := hcorner true true excluded
    rw [trace_fourThreeMergeChoiceLimit_true,
      trace_fourThreeMergeChoiceLimit_true] at h
    linarith
  have hpm : ∀ excluded,
      fourThreeDeterminantScale base excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              direction 0
        + mergeChoicePlusCoefficient firstLeft firstRight
            * fourThreeSplitTrace base firstTarget
                (firstRatio • firstVelocity) excluded
        - mergeChoiceMinusCoefficient secondLeft secondRight
            * fourThreeSplitTrace base secondTarget
                (secondRatio • secondVelocity) excluded ≤ 0 := by
    intro excluded
    have h := hcorner true false excluded
    rw [trace_fourThreeMergeChoiceLimit_true,
      trace_fourThreeMergeChoiceLimit_false] at h
    linarith
  have hmp : ∀ excluded,
      fourThreeDeterminantScale base excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              direction 0
        - mergeChoiceMinusCoefficient firstLeft firstRight
            * fourThreeSplitTrace base firstTarget
                (firstRatio • firstVelocity) excluded
        + mergeChoicePlusCoefficient secondLeft secondRight
            * fourThreeSplitTrace base secondTarget
                (secondRatio • secondVelocity) excluded ≤ 0 := by
    intro excluded
    have h := hcorner false true excluded
    rw [trace_fourThreeMergeChoiceLimit_false,
      trace_fourThreeMergeChoiceLimit_true] at h
    linarith
  have hmm : ∀ excluded,
      fourThreeDeterminantScale base excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              direction 0
        - mergeChoiceMinusCoefficient firstLeft firstRight
            * fourThreeSplitTrace base firstTarget
                (firstRatio • firstVelocity) excluded
        - mergeChoiceMinusCoefficient secondLeft secondRight
            * fourThreeSplitTrace base secondTarget
                (secondRatio • secondVelocity) excluded ≤ 0 := by
    intro excluded
    have h := hcorner false false excluded
    rw [trace_fourThreeMergeChoiceLimit_false,
      trace_fourThreeMergeChoiceLimit_false] at h
    linarith
  exact false_of_fourThree_recenteredTwoSplit_asymmetric_trace_nonpos
    base hbaseTie coVector hcoUnit hcoEntry direction chartLimit hdirection
    htangent firstTarget secondTarget firstVelocity secondVelocity
    hfirstUnit hsecondUnit firstRatio secondRatio hnormSum
    (fourThreeDeterminantScale base)
    (fourThreeDeterminantScale_pos base hbaseTie)
    (mergeChoicePlusCoefficient firstLeft firstRight)
    (mergeChoiceMinusCoefficient firstLeft firstRight)
    (mergeChoicePlusCoefficient secondLeft secondRight)
    (mergeChoiceMinusCoefficient secondLeft secondRight)
    hfirstPlus hfirstMinus hsecondPlus hsecondMinus hpp hpm hmp hmm

end Gtz
