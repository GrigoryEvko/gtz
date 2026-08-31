/-
# Excluding a recentered simple-merge limit

Compose actual six-point tie signs with the moving same-weight five-three tie
baseline.  The kept, dropped, and unsplit determinant limits give the two-sided
recentered system, which is empty by the full-split kill.

The theorem deliberately exposes the moving tie baseline.  Constructing that
baseline from `exists_sameWeightTie_recenter` is the final gauge-level join.
-/
import Gtz.Wave.FiveThreeRecenteredSignedActiveDetSlope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset Filter Topology

/-- **AN ACTUAL PRIMITIVE SIX-POINT TIE SEQUENCE CANNOT REALIZE THE
RECENTERED FULL-SPLIT LIMIT SYSTEM.** -/
theorem false_of_primitiveTie_recenteredFullSplit_limit
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (base : WeightedDesign 5 3)
    (data : FiveThreeOrientedCheckerboardData base)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hsurvivor : ∀ index : Fin 5, index ≠ keptIndex →
      Tendsto (fun n => (design n).atom (dropLabel.succAbove index))
        atTop (nhds (base.atom index)))
    (hfirstAtom : ∀ index : Fin 5, Tendsto
      (fun n => (primitiveTieCorrectedMergedDesign
        (design n) (htie n) (hprimitive n) hdistinct hkeptIndex).atom index)
      atTop (nhds (base.atom index)))
    (tiePath : ℕ → WeightedDesign 5 3)
    (hfirstProjection : Tendsto
      (fun n => projectionOfDesign (primitiveTieCorrectedMergedDesign
        (design n) (htie n) (hprimitive n) hdistinct hkeptIndex))
      atTop (nhds (projectionOfDesign base)))
    (htieProjection : Tendsto (fun n => projectionOfDesign (tiePath n))
      atTop (nhds (projectionOfDesign base)))
    (htieWeight : Tendsto (fun n => (tiePath n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n,
      (primitiveTieCorrectedMergedDesign
        (design n) (htie n) (hprimitive n) hdistinct hkeptIndex).weight
        = (tiePath n).weight)
    (htieGap : ∀ n active,
      (subsetSum (tiePath n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0)
    {commonScale : ℕ → ℝ} (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (chartLimit : EuclideanSpace ℝ (Fin 5 × Fin 5))
    (hdirectionMatrix : directionMatrix =
      (fun row column => chartLimit.ofLp (row, column)))
    (htangent : IsChartTangent (projectionOfDesign base) directionMatrix 0)
    (hsecant : Tendsto (fun n => projectorPairSecant
      (projectionOfDesign (primitiveTieCorrectedMergedDesign
        (design n) (htie n) (hprimitive n) hdistinct hkeptIndex))
      (projectionOfDesign (tiePath n)) (commonScale n))
      atTop (nhds directionMatrix))
    (velocity : Fin 3 → ℝ) (hvelocityUnit : velocity ⬝ᵥ velocity = 1)
    (splitRatio : ℝ) (hnormSum : ‖chartLimit‖ + splitRatio = 1)
    {leftWeightLimit rightWeightLimit : ℝ}
    (hleftWeight : Tendsto (fun n => (design n).weight keptLabel)
      atTop (nhds leftWeightLimit))
    (hrightWeight : Tendsto (fun n => (design n).weight dropLabel)
      atTop (nhds rightWeightLimit))
    (hleftWeightPos : 0 < leftWeightLimit)
    (hrightWeightPos : 0 < rightWeightLimit)
    {reducedMassLimit : ℝ}
    (hmass : Tendsto
      (fun n => arbitraryMergeReducedMass (design n) keptLabel dropLabel)
      atTop (nhds reducedMassLimit))
    (hcenter : Tendsto (fun n => mergedAtom
      ((design n).weight keptLabel) ((design n).weight dropLabel)
      ((design n).atom keptLabel) ((design n).atom dropLabel))
      atTop (nhds (base.atom keptIndex)))
    (hdifference : Tendsto
      (fun n => (design n).atom keptLabel-(design n).atom dropLabel)
      atTop (nhds 0))
    (hnormalized : Tendsto (fun n => (commonScale n)⁻¹ •
      ((design n).atom keptLabel-(design n).atom dropLabel))
      atTop (nhds (splitRatio • velocity))) :
    False := by
  let first : ℕ → WeightedDesign 5 3 := fun n =>
    primitiveTieCorrectedMergedDesign
      (design n) (htie n) (hprimitive n) hdistinct hkeptIndex
  let reducedMass : ℕ → ℝ := fun n =>
    arbitraryMergeReducedMass (design n) keptLabel dropLabel
  let center : ℕ → Fin 3 → ℝ := fun n =>
    mergedAtom ((design n).weight keptLabel) ((design n).weight dropLabel)
      ((design n).atom keptLabel) ((design n).atom dropLabel)
  let difference : ℕ → Fin 3 → ℝ := fun n =>
    (design n).atom keptLabel-(design n).atom dropLabel
  have hsum : leftWeightLimit+rightWeightLimit ≠ 0 := by positivity
  have hplusFactor : 0 < rightWeightLimit/
      (leftWeightLimit+rightWeightLimit) := by positivity
  have hminusFactor : 0 < leftWeightLimit/
      (leftWeightLimit+rightWeightLimit) := by positivity
  have hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1 := by
    intro n
    have hraw := arbitraryMerge_unsat_of_primitiveTie
      (design n) (htie n) (hprimitive n) hdistinct hkeptIndex
    simpa only [reducedMass, difference, leverageOf_eq_dotProduct] using hraw
  have hplus : ∀ active,
      fiveThreeActiveDeterminantScale base data.relabel active
        * (chartTangentSlope (data.tightRow active) directionMatrix 0
          + (rightWeightLimit/(leftWeightLimit+rightWeightLimit))
            * fiveThreeFullSplitDetProfile base data.relabel keptIndex
                (splitRatio • velocity) active) ≤ 0 := by
    intro active
    let selected := relabeledFiveThreeActiveTriple data.relabel active
    let hcard := relabeledFiveThreeActiveTriple_card_three data.relabel active
    by_cases hmem : keptIndex ∈ selected
    · have hlimit := data.tendsto_recenteredKeptActiveDet_div_scale
        keptIndex active hmem first tiePath
        (by simpa only [first] using hfirstAtom)
        (by simpa only [first] using hfirstProjection)
        htieProjection htieWeight (by simpa only [first] using hsameWeight)
        hscalePos hscale (by simpa only [first] using hsecant)
        (htieGap · active) hleftWeight hrightWeight hsum
        (by simpa only [reducedMass] using hmass)
        (by simpa only [center] using hcenter)
        (by simpa only [difference] using hdifference)
        (by simpa only [difference] using hnormalized) hunsat
      have hsign := eventually_twoSided_correctedMergePerturbation_det_nonpos
        design htie hprimitive base data.isTie data.isPrimitive hkeptIndex
        selected hcard hmem hsurvivor (fun n => by
          simpa only [leverageOf_eq_dotProduct, reducedMass, difference]
            using hunsat n)
      apply le_of_tendsto hlimit
      filter_upwards [hsign] with n hn
      exact div_nonpos_of_nonpos_of_nonneg hn.1 (hscalePos n).le
    · have hlimit := data.tendsto_recenteredUnsplitActiveDet_div_scale
        active first tiePath (by simpa only [first] using hfirstAtom)
        (by simpa only [first] using hfirstProjection)
        htieProjection htieWeight (by simpa only [first] using hsameWeight)
        hscalePos hscale (by simpa only [first] using hsecant)
        (htieGap · active) (by simpa only [reducedMass] using hmass)
        (by simpa only [difference] using hdifference)
        (by simpa only [difference] using hnormalized) hunsat
      have hsign := eventually_unsplit_correctedMergeMetric_det_nonpos
        design htie hprimitive base data.isTie data.isPrimitive hkeptIndex
        selected hcard hmem hsurvivor (fun n => by
          simpa only [leverageOf_eq_dotProduct, reducedMass, difference]
            using hunsat n)
      have hcommon : fiveThreeActiveDeterminantScale base data.relabel active
          * chartTangentSlope (data.tightRow active) directionMatrix 0 ≤ 0 := by
        apply le_of_tendsto hlimit
        filter_upwards [hsign] with n hn
        exact div_nonpos_of_nonpos_of_nonneg hn (hscalePos n).le
      have hnotMem : keptIndex ∉
          relabeledFiveThreeActiveTriple data.relabel active := by
        simpa only [selected] using hmem
      simpa only [fiveThreeFullSplitDetProfile, if_neg hnotMem,
        mul_zero, add_zero] using hcommon
  have hminus : ∀ active,
      fiveThreeActiveDeterminantScale base data.relabel active
        * (chartTangentSlope (data.tightRow active) directionMatrix 0
          - (leftWeightLimit/(leftWeightLimit+rightWeightLimit))
            * fiveThreeFullSplitDetProfile base data.relabel keptIndex
                (splitRatio • velocity) active) ≤ 0 := by
    intro active
    let selected := relabeledFiveThreeActiveTriple data.relabel active
    let hcard := relabeledFiveThreeActiveTriple_card_three data.relabel active
    by_cases hmem : keptIndex ∈ selected
    · have hlimit := data.tendsto_recenteredDroppedActiveDet_div_scale
        keptIndex active hmem first tiePath
        (by simpa only [first] using hfirstAtom)
        (by simpa only [first] using hfirstProjection)
        htieProjection htieWeight (by simpa only [first] using hsameWeight)
        hscalePos hscale (by simpa only [first] using hsecant)
        (htieGap · active) hleftWeight hrightWeight hsum
        (by simpa only [reducedMass] using hmass)
        (by simpa only [center] using hcenter)
        (by simpa only [difference] using hdifference)
        (by simpa only [difference] using hnormalized) hunsat
      have hsign := eventually_twoSided_correctedMergePerturbation_det_nonpos
        design htie hprimitive base data.isTie data.isPrimitive hkeptIndex
        selected hcard hmem hsurvivor (fun n => by
          simpa only [leverageOf_eq_dotProduct, reducedMass, difference]
            using hunsat n)
      apply le_of_tendsto hlimit
      filter_upwards [hsign] with n hn
      exact div_nonpos_of_nonpos_of_nonneg hn.2 (hscalePos n).le
    · have hlimit := data.tendsto_recenteredUnsplitActiveDet_div_scale
        active first tiePath (by simpa only [first] using hfirstAtom)
        (by simpa only [first] using hfirstProjection)
        htieProjection htieWeight (by simpa only [first] using hsameWeight)
        hscalePos hscale (by simpa only [first] using hsecant)
        (htieGap · active) (by simpa only [reducedMass] using hmass)
        (by simpa only [difference] using hdifference)
        (by simpa only [difference] using hnormalized) hunsat
      have hsign := eventually_unsplit_correctedMergeMetric_det_nonpos
        design htie hprimitive base data.isTie data.isPrimitive hkeptIndex
        selected hcard hmem hsurvivor (fun n => by
          simpa only [leverageOf_eq_dotProduct, reducedMass, difference]
            using hunsat n)
      have hcommon : fiveThreeActiveDeterminantScale base data.relabel active
          * chartTangentSlope (data.tightRow active) directionMatrix 0 ≤ 0 := by
        apply le_of_tendsto hlimit
        filter_upwards [hsign] with n hn
        exact div_nonpos_of_nonpos_of_nonneg hn (hscalePos n).le
      have hnotMem : keptIndex ∉
          relabeledFiveThreeActiveTriple data.relabel active := by
        simpa only [selected] using hmem
      simpa only [fiveThreeFullSplitDetProfile, if_neg hnotMem,
        mul_zero, sub_zero] using hcommon
  exact data.false_of_recenteredFullSplit_twoSidedNonpos
    keptIndex directionMatrix chartLimit hdirectionMatrix htangent
    velocity hvelocityUnit splitRatio hnormSum
    hplusFactor hminusFactor hplus hminus

end Gtz
