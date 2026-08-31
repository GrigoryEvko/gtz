/-
# Complete exclusion of the simple equal-pair boundary

Recenter the corrected five-point path by the exact original-gauge tie section,
extract the joint projector/split common scale, and invoke the recentered
six-point limit exclusion.  Therefore an equal-pair boundary approached by
primitive `(6,3)` ties must carry a second surviving parallel pair.
-/
import Gtz.Wave.FiveThreeTieSectionOriginalRecentering

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset Filter Topology

/-- **A SIMPLE EQUAL-PAIR BOUNDARY CANNOT BE APPROACHED BY PRIMITIVE
SIX-POINT TIES.** -/
theorem false_of_simpleMergeBoundary_primitiveTie_sequence
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (boundary : WeightedDesign 6 3) (hboundaryTie : IsTie boundary)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hdesignAtom : Tendsto (fun n => (design n).atom)
      atTop (nhds boundary.atom))
    (hdesignWeight : Tendsto (fun n => (design n).weight)
      atTop (nhds boundary.weight))
    (hparallel : boundary.atom dropLabel =
      (1 : ℝ) • boundary.atom keptLabel)
    (hnoSurviving : ∀ leftLabel rightLabel : Fin 6, ∀ ratio : ℝ,
      leftLabel ≠ rightLabel → leftLabel ≠ dropLabel →
      rightLabel ≠ dropLabel →
        boundary.atom rightLabel ≠ ratio • boundary.atom leftLabel) : False := by
  let base := mergedParallelDesign boundary keptLabel dropLabel 1
    keptIndex hkeptIndex hparallel
  have hbaseTie : IsTie base :=
    isTie_mergedParallelDesign boundary
      (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num))
      hboundaryTie hdistinct hparallel keptIndex hkeptIndex
  have hbasePrimitive : IsPrimitiveDesign base :=
    isPrimitiveDesign_mergedParallelDesign_of_noSurvivingParallel
      boundary keptIndex hkeptIndex hparallel hnoSurviving
  obtain ⟨data⟩ :=
    exists_fiveThreeOrientedCheckerboardData base hbaseTie hbasePrimitive
  let next : ℕ → WeightedDesign 5 3 := fun n =>
    primitiveTieCorrectedMergedDesign
      (design n) (htie n) (hprimitive n) hdistinct hkeptIndex
  have hequal : boundary.atom keptLabel = boundary.atom dropLabel := by
    simpa only [one_smul] using hparallel.symm
  have hmergeLimits := primitiveTieCorrectedMergedDesign_tendsto
    design htie hprimitive hdistinct hkeptIndex hdesignAtom hdesignWeight
      (boundary.weight_pos keptLabel) (boundary.weight_pos dropLabel) hequal
  have hnextWeight : ∀ index, Tendsto (fun n => (next n).weight index)
      atTop (nhds (base.weight index)) := by
    intro index
    have hraw := hmergeLimits.1 index
    rw [arbitraryMergedWeight_eq_mergedParallelDesign_weight
      boundary hkeptIndex hparallel index] at hraw
    simpa only [next, base] using hraw
  have hnextWeightPi : Tendsto (fun n => (next n).weight)
      atTop (nhds base.weight) :=
    tendsto_pi_nhds.mpr hnextWeight
  have hnextAtom : ∀ index, Tendsto (fun n => (next n).atom index)
      atTop (nhds (base.atom index)) := by
    intro index
    have hraw := hmergeLimits.2 index
    rw [arbitraryMergedAtom_eq_mergedParallelDesign_atom_of_atoms_eq
      boundary hdistinct hkeptIndex hequal index] at hraw
    simpa only [next, base] using hraw
  have hnextProjection : Tendsto (fun n => projectionOfDesign (next n))
      atTop (nhds (projectionOfDesign base)) :=
    tendsto_projectionOfDesign_of_forall base next hnextWeight hnextAtom
  obtain ⟨tiePath, htiePath, hsameWeight, hresidual, htieGap⟩ :=
    data.exists_original_sameWeightTie_recenter
      next hnextWeightPi hnextProjection
  have htieProjection : Tendsto (fun n => projectionOfDesign (tiePath n))
      atTop (nhds (projectionOfDesign base)) := by
    have hraw := hnextProjection.sub hresidual
    simpa only [sub_zero, sub_sub_cancel] using hraw
  have htieWeight : Tendsto (fun n => (tiePath n).weight)
      atTop (nhds base.weight) := by
    have heq : (fun n => (tiePath n).weight) = fun n => (next n).weight := by
      funext n
      exact hsameWeight n
    rw [heq]
    exact hnextWeightPi
  let difference : ℕ → Fin 3 → ℝ := fun n =>
    (design n).atom keptLabel-(design n).atom dropLabel
  have hdifference : Tendsto difference atTop (nhds 0) := by
    have hraw := (hdesignAtom.apply_nhds keptLabel).sub
      (hdesignAtom.apply_nhds dropLabel)
    simpa only [difference, hequal, sub_self] using hraw
  have hdifferenceNe : ∀ n, difference n ≠ 0 := by
    intro n
    exact atom_sub_ne_zero_of_isPrimitiveDesign
      (design n) (hprimitive n) hdistinct
  obtain ⟨subseq, velocity, chartLimit, splitRatio, directionMatrix,
      hsubseq, hvelocity, hvelocityUnit, hchartLimit, hratioLimit,
      hdirectionMatrix, htangent, _hratioMem, hnormSum,
      hcommonPos, hcommonZero, hsplitPos, _hsplitZero, _hsplitShape⟩ :=
    exists_designProjectionPairFullSplit_tangent_subseq
      base next tiePath hnextProjection htieProjection
      difference hdifference hdifferenceNe
  let subDesign : ℕ → WeightedDesign 6 3 := design ∘ subseq
  let firstSub : ℕ → WeightedDesign 5 3 := next ∘ subseq
  let tieSub : ℕ → WeightedDesign 5 3 := tiePath ∘ subseq
  let differenceSub : ℕ → Fin 3 → ℝ := difference ∘ subseq
  let commonScale : ℕ → ℝ := fun n => splitChartScale
    (designProjectionPairDisplacement (firstSub n) (tieSub n))
    (fullSplitScale (differenceSub n))
  have htieSub : ∀ n, IsTie (subDesign n) := fun n => htie (subseq n)
  have hprimitiveSub : ∀ n, IsPrimitiveDesign (subDesign n) :=
    fun n => hprimitive (subseq n)
  have hdesignAtomSub : Tendsto (fun n => (subDesign n).atom)
      atTop (nhds boundary.atom) := by
    simpa only [subDesign, Function.comp_def] using
      hdesignAtom.comp hsubseq.tendsto_atTop
  have hdesignWeightSub : Tendsto (fun n => (subDesign n).weight)
      atTop (nhds boundary.weight) := by
    simpa only [subDesign, Function.comp_def] using
      hdesignWeight.comp hsubseq.tendsto_atTop
  have hbaseAtom (index : Fin 5) (hindex : index ≠ keptIndex) :
      base.atom index = boundary.atom (dropLabel.succAbove index) := by
    have hraw := arbitraryMergedAtom_eq_mergedParallelDesign_atom_of_atoms_eq
      boundary hdistinct hkeptIndex hequal index
    rw [arbitraryMergedAtom, Function.update_of_ne hindex] at hraw
    exact hraw.symm
  have hsurvivorSub : ∀ index : Fin 5, index ≠ keptIndex →
      Tendsto (fun n => (subDesign n).atom (dropLabel.succAbove index))
        atTop (nhds (base.atom index)) := by
    intro index hindex
    rw [hbaseAtom index hindex]
    exact hdesignAtomSub.apply_nhds (dropLabel.succAbove index)
  have hfirstAtomSub : ∀ index, Tendsto (fun n => (firstSub n).atom index)
      atTop (nhds (base.atom index)) := by
    intro index
    exact (hnextAtom index).comp hsubseq.tendsto_atTop
  have hfirstProjectionSub : Tendsto
      (fun n => projectionOfDesign (firstSub n))
      atTop (nhds (projectionOfDesign base)) :=
    hnextProjection.comp hsubseq.tendsto_atTop
  have htieProjectionSub : Tendsto
      (fun n => projectionOfDesign (tieSub n))
      atTop (nhds (projectionOfDesign base)) :=
    htieProjection.comp hsubseq.tendsto_atTop
  have htieWeightSub : Tendsto (fun n => (tieSub n).weight)
      atTop (nhds base.weight) :=
    htieWeight.comp hsubseq.tendsto_atTop
  have hsecant := normalizedProjectionPairDisplacement_component_limits
    firstSub tieSub hsplitPos hchartLimit
  rw [← hdirectionMatrix] at hsecant
  have hnormalized := tendsto_inv_splitChartScale_smul_difference
    (fun n => designProjectionPairDisplacement (firstSub n) (tieSub n))
    differenceSub (fun n => hdifferenceNe (subseq n))
    hratioLimit hvelocity
  have hleftWeightSub : Tendsto
      (fun n => (subDesign n).weight keptLabel)
      atTop (nhds (boundary.weight keptLabel)) :=
    hdesignWeightSub.apply_nhds keptLabel
  have hrightWeightSub : Tendsto
      (fun n => (subDesign n).weight dropLabel)
      atTop (nhds (boundary.weight dropLabel)) :=
    hdesignWeightSub.apply_nhds dropLabel
  have hsum : boundary.weight keptLabel+boundary.weight dropLabel ≠ 0 := by
    exact (add_pos (boundary.weight_pos keptLabel)
      (boundary.weight_pos dropLabel)).ne'
  have hmassSub := tendsto_arbitraryMergeReducedMass
    subDesign keptLabel dropLabel hdesignWeightSub hsum
  have hcenterRaw := tendsto_mergedAtom
    hleftWeightSub hrightWeightSub hsum
    (hdesignAtomSub.apply_nhds keptLabel)
    (hdesignAtomSub.apply_nhds dropLabel)
  have htargetEq :=
    arbitraryMergedAtom_eq_mergedParallelDesign_atom_of_atoms_eq
      boundary hdistinct hkeptIndex hequal keptIndex
  simp only [arbitraryMergedAtom, Function.update_self] at htargetEq
  have hcenterSub : Tendsto (fun n => mergedAtom
      ((subDesign n).weight keptLabel) ((subDesign n).weight dropLabel)
      ((subDesign n).atom keptLabel) ((subDesign n).atom dropLabel))
      atTop (nhds (base.atom keptIndex)) := by
    rw [htargetEq] at hcenterRaw
    exact hcenterRaw
  have hdifferenceSub : Tendsto
      (fun n => (subDesign n).atom keptLabel-(subDesign n).atom dropLabel)
      atTop (nhds 0) := by
    simpa only [subDesign, difference, Function.comp_def] using
      hdifference.comp hsubseq.tendsto_atTop
  exact false_of_primitiveTie_recenteredFullSplit_limit
    subDesign htieSub hprimitiveSub base data hdistinct hkeptIndex
    hsurvivorSub (by simpa only [subDesign, firstSub, next, Function.comp_def]
      using hfirstAtomSub)
    tieSub
    (by simpa only [subDesign, firstSub, next, Function.comp_def]
      using hfirstProjectionSub)
    htieProjectionSub htieWeightSub
    (fun n => by simpa only [subDesign, firstSub, tieSub, next,
      Function.comp_def] using (hsameWeight (subseq n)).symm)
    (fun n active => htieGap (subseq n) active)
    (by simpa only [commonScale, differenceSub, firstSub, tieSub,
      Function.comp_def] using hcommonPos)
    (by simpa only [commonScale, differenceSub, firstSub, tieSub,
      Function.comp_def] using hcommonZero)
    directionMatrix chartLimit hdirectionMatrix htangent
    (by simpa only [commonScale, subDesign, firstSub, tieSub, next,
      Function.comp_def] using hsecant)
    velocity hvelocityUnit splitRatio hnormSum
    hleftWeightSub hrightWeightSub
    (boundary.weight_pos keptLabel) (boundary.weight_pos dropLabel)
    (by simpa only [subDesign, Function.comp_def] using hmassSub)
    hcenterSub hdifferenceSub
    (by simpa only [subDesign, firstSub, tieSub, next, differenceSub,
      difference, commonScale, Function.comp_def] using hnormalized)

/-- **THE ONLY EQUAL-PAIR BOUNDARY IS THE RECURSION FACE.** -/
theorem exists_survivingCollision_of_equalPairBoundary_primitiveTie_sequence
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (boundary : WeightedDesign 6 3) (hboundaryTie : IsTie boundary)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hdesignAtom : Tendsto (fun n => (design n).atom)
      atTop (nhds boundary.atom))
    (hdesignWeight : Tendsto (fun n => (design n).weight)
      atTop (nhds boundary.weight))
    (hparallel : boundary.atom dropLabel =
      (1 : ℝ) • boundary.atom keptLabel) :
    ∃ leftLabel rightLabel : Fin 6, ∃ ratio : ℝ,
      leftLabel ≠ rightLabel ∧ leftLabel ≠ dropLabel
        ∧ rightLabel ≠ dropLabel
        ∧ boundary.atom rightLabel = ratio • boundary.atom leftLabel := by
  by_contra hnone
  push Not at hnone
  exact false_of_simpleMergeBoundary_primitiveTie_sequence
    design htie hprimitive boundary hboundaryTie hdistinct hkeptIndex
    hdesignAtom hdesignWeight hparallel hnone

end Gtz
