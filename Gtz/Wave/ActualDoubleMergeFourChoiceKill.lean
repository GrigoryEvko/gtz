/-
# The four-choice contradiction for literal corrected merges

The abstract four-choice capstone asks for a later frame, two perturbation
families, their normalized limits, and eventual determinant refusals.  All of
those objects are now literal consequences of two corrected merges.  This
module performs that composition once and for all.

What remains outside this theorem is only the recentering/common-scale
extraction: a moving double-corrected path, its same-weight four-three tie
section, and the two normalized physical pair differences.
-/
import Gtz.Wave.ActualDoubleMergePerturbationLimits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 9600000

namespace Gtz

open Matrix Filter Topology

/-- **AN ACTUAL DOUBLE CORRECTED MERGE CANNOT HAVE NONTRIVIAL RECENTERED
TWO-SPLIT DATA.**  The perturbation limits and all four determinant refusals
are derived internally from the literal merges. -/
theorem false_of_actualDoubleMerge_fourChoice_limit
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (boundary : WeightedDesign 6 3)
    (hatom : Tendsto (fun n => (design n).atom) atTop (nhds boundary.atom))
    (hweight : Tendsto (fun n => (design n).weight) atTop (nhds boundary.weight))
    {firstKept firstDrop : Fin 6} {firstKeptIndex : Fin 5}
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstEqual : boundary.atom firstKept = boundary.atom firstDrop)
    (hfirstUnsat : ∀ n, arbitraryMergeReducedMass (design n) firstKept firstDrop
      * leverageOf ((design n).atom firstKept-(design n).atom firstDrop) < 1)
    {secondKept secondDrop : Fin 5} {secondKeptIndex : Fin 4}
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondEqual :
      (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)).atom secondKept
      = (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)).atom secondDrop)
    (hsecondUnsat : ∀ n, arbitraryMergeReducedMass
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat n) secondKept secondDrop
      * leverageOf
        ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
            hfirstIndex hfirstUnsat n).atom secondKept
          -(actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
            hfirstIndex hfirstUnsat n).atom secondDrop) < 1)
    (base : WeightedDesign 4 3)
    (hbase : base = mergedParallelDesign
      (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm))
      secondKept secondDrop 1 secondKeptIndex hsecondIndex
        (by simpa only [one_smul] using hsecondEqual.symm))
    (hbaseTie : IsTie base)
    (firstTarget : Fin 4)
    (hfirstTarget : secondDrop.succAbove firstTarget = firstKeptIndex)
    (hfirstTargetNe : firstTarget ≠ secondKeptIndex)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection base left right = coVector left*coVector right)
    (tiePath : ℕ → WeightedDesign 4 3)
    (hmovingAtom : ∀ label, Tendsto (fun n =>
      (actualDoubleMergeMovingPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat secondKept secondDrop secondKeptIndex
        hsecondIndex hsecondUnsat n).atom label)
      atTop (nhds (base.atom label)))
    (hmovingProjection : Tendsto (fun n => projectionOfDesign
      (actualDoubleMergeMovingPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat secondKept secondDrop secondKeptIndex
        hsecondIndex hsecondUnsat n))
      atTop (nhds (projectionOfDesign base)))
    (htieProjection : Tendsto (fun n => projectionOfDesign (tiePath n))
      atTop (nhds (projectionOfDesign base)))
    (htieWeight : Tendsto (fun n => (tiePath n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n,
      (actualDoubleMergeMovingPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat secondKept secondDrop secondKeptIndex
        hsecondIndex hsecondUnsat n).weight = (tiePath n).weight)
    (htieGap : ∀ n excluded,
      (subsetSum (tiePath n) (fourThreeTotalTriple excluded)-1).det = 0)
    (chartLimit : EuclideanSpace ℝ (Fin 4 × Fin 4))
    (direction : Matrix (Fin 4) (Fin 4) ℝ)
    (hdirection : direction = fun row column => chartLimit.ofLp (row, column))
    (htangent : IsChartTangent (projectionOfDesign base) direction 0)
    {commonScale : ℕ → ℝ}
    (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    (hsecant : Tendsto (fun n => projectorPairSecant
      (projectionOfDesign
        (actualDoubleMergeMovingPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat secondKept secondDrop secondKeptIndex
          hsecondIndex hsecondUnsat n))
      (projectionOfDesign (tiePath n)) (commonScale n))
      atTop (nhds direction))
    (firstVelocity secondVelocity : Fin 3 → ℝ)
    (hfirstUnit : firstVelocity ⬝ᵥ firstVelocity = 1)
    (hsecondUnit : secondVelocity ⬝ᵥ secondVelocity = 1)
    (firstRatio secondRatio : ℝ)
    (hnormSum : ‖chartLimit‖+firstRatio+secondRatio = 1)
    (hfirstNormalized : Tendsto (fun n => (commonScale n)⁻¹ •
      ((design n).atom firstKept-(design n).atom firstDrop))
      atTop (nhds (firstRatio • firstVelocity)))
    (hsecondNormalized : Tendsto (fun n => (commonScale n)⁻¹ •
      ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).atom secondKept
        -(actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).atom secondDrop))
      atTop (nhds (secondRatio • secondVelocity))) : False := by
  subst base
  let firstLimit := mergedParallelDesign boundary firstKept firstDrop 1
    firstKeptIndex hfirstIndex
      (by simpa only [one_smul] using hfirstEqual.symm)
  let finalLimit := mergedParallelDesign firstLimit secondKept secondDrop 1
    secondKeptIndex hsecondIndex
      (by simpa only [one_smul] using hsecondEqual.symm)
  have hlimits := actualDoubleMerge_perturbation_limits design boundary
    hatom hweight hfirstIndex hfirstEqual hfirstUnsat hsecondIndex
    hsecondEqual hsecondUnsat firstTarget hfirstTarget hfirstTargetNe
    hfirstNormalized hsecondNormalized
  have hframe : Tendsto
      (actualDoubleMergeSecondWhitener design firstKept firstDrop
        firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop)
      atTop (nhds 1) := by
    simpa only [firstLimit, finalLimit] using hlimits.1
  have hfirstLimit : ∀ firstChoice secondChoice excluded,
      Tendsto (fun n => (commonScale n)⁻¹ •
        actualDoubleMergeFirstPerturbation design firstKept firstDrop
          firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop
          secondKeptIndex hsecondIndex firstChoice secondChoice excluded n)
      atTop (nhds (fourThreeMergeChoiceLimit finalLimit firstTarget excluded
        (firstRatio • firstVelocity) firstChoice
        (boundary.weight firstKept) (boundary.weight firstDrop))) := by
    intro firstChoice secondChoice excluded
    simpa only [firstLimit, finalLimit] using
      hlimits.2.1 firstChoice secondChoice excluded
  have hsecondLimit : ∀ firstChoice secondChoice excluded,
      Tendsto (fun n => (commonScale n)⁻¹ •
        actualDoubleMergeSecondPerturbation design firstKept firstDrop
          firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop
          secondKeptIndex firstChoice secondChoice excluded n)
      atTop (nhds (fourThreeMergeChoiceLimit finalLimit secondKeptIndex excluded
        (secondRatio • secondVelocity) secondChoice
        (firstLimit.weight secondKept) (firstLimit.weight secondDrop))) := by
    intro firstChoice secondChoice excluded
    simpa only [firstLimit, finalLimit] using
      hlimits.2.2 firstChoice secondChoice excluded
  exact false_of_fourThree_fourChoice_nestedTracePackages
    finalLimit hbaseTie coVector hcoUnit hcoEntry
    (actualDoubleMergeMovingPath design firstKept firstDrop firstKeptIndex
      hfirstIndex hfirstUnsat secondKept secondDrop secondKeptIndex
      hsecondIndex hsecondUnsat)
    tiePath hmovingAtom hmovingProjection htieProjection htieWeight hsameWeight
    chartLimit direction hdirection htangent hscalePos hscale hsecant htieGap
    hframe firstTarget secondKeptIndex firstVelocity secondVelocity
    hfirstUnit hsecondUnit firstRatio secondRatio hnormSum
    (boundary.weight firstKept) (boundary.weight firstDrop)
    (firstLimit.weight secondKept) (firstLimit.weight secondDrop)
    (boundary.weight_pos firstKept) (boundary.weight_pos firstDrop)
    (firstLimit.weight_pos secondKept) (firstLimit.weight_pos secondDrop)
    (actualDoubleMergeFirstPerturbation design firstKept firstDrop
      firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop
      secondKeptIndex hsecondIndex)
    (actualDoubleMergeSecondPerturbation design firstKept firstDrop
      firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop
      secondKeptIndex)
    hfirstLimit hsecondLimit
    (fun firstChoice secondChoice excluded =>
      eventually_actualDoubleMerge_package_det_nonpos design htie hprimitive
        boundary hatom hfirstIndex hfirstEqual hfirstUnsat hsecondIndex
        hsecondEqual hsecondUnsat hbaseTie firstChoice secondChoice excluded)

end Gtz
