/-
# First-order limits of the literal double-merge perturbations

The four-choice trace capstone is stated for abstract perturbation families.
`ActualDoubleMergePerturbations` names the literal families produced by two
successive corrected merges.  This module proves that those families have
exactly the limits required by the capstone.

The only label fact needed is that an injective merge-choice lift reflects
membership.  Analytically, continuity of the first corrected merge gives the
limiting five-point design; the second whitener tends to the identity; and the
uniform one-merge perturbation theorem applies at each merge.
-/
import Gtz.Wave.ActualDoubleMergePerturbations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Filter Topology

/-- An injective merge-choice lift reflects as well as preserves membership. -/
theorem mergeChoiceLabel_mem_lift_iff
    {size : ℕ} (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (chooseKept : Bool) {selected : Finset (Fin size)} {index : Fin size} :
    mergeChoiceLabel keptLabel dropLabel keptIndex hkeptIndex chooseKept index
        ∈ mergeChoiceLift keptLabel dropLabel keptIndex hkeptIndex
          chooseKept selected
      ↔ index ∈ selected := by
  constructor
  · intro hmem
    rw [mergeChoiceLift, Finset.mem_image] at hmem
    obtain ⟨source, hsource, heq⟩ := hmem
    have hindex : source = index :=
      mergeChoiceLabel_injective hkeptIndex chooseKept heq
    simpa only [hindex] using hsource
  · exact mergeChoiceLabel_mem_lift keptLabel dropLabel keptIndex
      hkeptIndex chooseKept

/-- **THE LITERAL TWO-MERGE PERTURBATIONS HAVE THE FOUR-CHOICE LIMITS.**
The first target is assumed to survive the second deletion and to differ from
the second merged target.  Under the two normalized pair-difference limits,
the later whitener tends to `I`, and both actual perturbation families tend to
the corresponding `fourThreeMergeChoiceLimit`. -/
theorem actualDoubleMerge_perturbation_limits
    (design : ℕ → WeightedDesign 6 3)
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
    (firstTarget : Fin 4)
    (hfirstTarget : secondDrop.succAbove firstTarget = firstKeptIndex)
    (hfirstTargetNe : firstTarget ≠ secondKeptIndex)
    {commonScale : ℕ → ℝ}
    {firstDifferenceLimit secondDifferenceLimit : Fin 3 → ℝ}
    (hfirstNormalized : Tendsto (fun n => (commonScale n)⁻¹ •
      ((design n).atom firstKept-(design n).atom firstDrop))
      atTop (nhds firstDifferenceLimit))
    (hsecondNormalized : Tendsto (fun n => (commonScale n)⁻¹ •
      ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).atom secondKept
        -(actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).atom secondDrop))
      atTop (nhds secondDifferenceLimit)) :
    let firstLimit := mergedParallelDesign boundary firstKept firstDrop 1
      firstKeptIndex hfirstIndex
        (by simpa only [one_smul] using hfirstEqual.symm)
    let base := mergedParallelDesign firstLimit secondKept secondDrop 1
      secondKeptIndex hsecondIndex
        (by simpa only [one_smul] using hsecondEqual.symm)
    Tendsto (actualDoubleMergeSecondWhitener design firstKept firstDrop
        firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop)
      atTop (nhds 1)
      ∧ (∀ firstChoice secondChoice excluded,
        Tendsto (fun n => (commonScale n)⁻¹ •
          actualDoubleMergeFirstPerturbation design firstKept firstDrop
            firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop
            secondKeptIndex hsecondIndex firstChoice secondChoice excluded n)
          atTop (nhds (fourThreeMergeChoiceLimit base firstTarget excluded
            firstDifferenceLimit firstChoice
            (boundary.weight firstKept) (boundary.weight firstDrop))))
      ∧ (∀ firstChoice secondChoice excluded,
        Tendsto (fun n => (commonScale n)⁻¹ •
          actualDoubleMergeSecondPerturbation design firstKept firstDrop
            firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop
            secondKeptIndex firstChoice secondChoice excluded n)
          atTop (nhds (fourThreeMergeChoiceLimit base secondKeptIndex excluded
            secondDifferenceLimit secondChoice
            (firstLimit.weight secondKept) (firstLimit.weight secondDrop)))) := by
  let firstLimit := mergedParallelDesign boundary firstKept firstDrop 1
    firstKeptIndex hfirstIndex
      (by simpa only [one_smul] using hfirstEqual.symm)
  let base := mergedParallelDesign firstLimit secondKept secondDrop 1
    secondKeptIndex hsecondIndex
      (by simpa only [one_smul] using hsecondEqual.symm)
  have hsecondEqual' : firstLimit.atom secondKept
      = firstLimit.atom secondDrop := by
    simpa only [firstLimit] using hsecondEqual
  have hfirstDistinct : firstKept ≠ firstDrop := by
    rw [← hfirstIndex]
    exact Fin.succAbove_ne firstDrop firstKeptIndex
  have hfirstLimits := correctedArbitraryMergedDesign_tendsto
    design hfirstIndex hfirstUnsat hatom hweight
      (boundary.weight_pos firstKept) (boundary.weight_pos firstDrop) hfirstEqual
  have hfirstWeight : Tendsto (fun n =>
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat n).weight) atTop (nhds firstLimit.weight) := by
    apply tendsto_pi_nhds.mpr
    intro index
    have hraw := hfirstLimits.1 index
    rw [arbitraryMergedWeight_eq_mergedParallelDesign_weight
      boundary hfirstIndex
        (by simpa only [one_smul] using hfirstEqual.symm) index] at hraw
    simpa only [actualDoubleMergeFirstPath, firstLimit] using hraw
  have hfirstAtom : Tendsto (fun n =>
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat n).atom) atTop (nhds firstLimit.atom) := by
    apply tendsto_pi_nhds.mpr
    intro index
    have hraw := hfirstLimits.2 index
    rw [arbitraryMergedAtom_eq_mergedParallelDesign_atom_of_atoms_eq
      boundary hfirstDistinct hfirstIndex hfirstEqual index] at hraw
    simpa only [actualDoubleMergeFirstPath, firstLimit] using hraw
  have hfirstDifference : Tendsto (fun n =>
      (design n).atom firstKept-(design n).atom firstDrop)
      atTop (nhds 0) := by
    have hraw := (hatom.apply_nhds firstKept).sub
      (hatom.apply_nhds firstDrop)
    simpa only [hfirstEqual, sub_self] using hraw
  have hsecondDifference : Tendsto (fun n =>
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).atom secondKept
        -(actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).atom secondDrop)
      atTop (nhds 0) := by
    have hraw := (hfirstAtom.apply_nhds secondKept).sub
      (hfirstAtom.apply_nhds secondDrop)
    rw [hsecondEqual'] at hraw
    simpa only [sub_self] using hraw
  have hfirstSum : boundary.weight firstKept+boundary.weight firstDrop ≠ 0 := by
    exact (add_pos (boundary.weight_pos firstKept)
      (boundary.weight_pos firstDrop)).ne'
  have hsecondSum : firstLimit.weight secondKept+firstLimit.weight secondDrop ≠ 0 :=
    (add_pos (firstLimit.weight_pos secondKept)
      (firstLimit.weight_pos secondDrop)).ne'
  have hfirstMass := tendsto_arbitraryMergeReducedMass design
    firstKept firstDrop hweight hfirstSum
  have hsecondMass := tendsto_arbitraryMergeReducedMass
    (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
      hfirstIndex hfirstUnsat) secondKept secondDrop hfirstWeight hsecondSum
  have hfirstCenterRaw := tendsto_mergedAtom
    (hweight.apply_nhds firstKept) (hweight.apply_nhds firstDrop) hfirstSum
    (hatom.apply_nhds firstKept) (hatom.apply_nhds firstDrop)
  have hsecondCenterRaw := tendsto_mergedAtom
    (hfirstWeight.apply_nhds secondKept)
    (hfirstWeight.apply_nhds secondDrop) hsecondSum
    (hfirstAtom.apply_nhds secondKept) (hfirstAtom.apply_nhds secondDrop)
  have hfirstAtFirstIndex : boundary.atom firstKept
      = firstLimit.atom firstKeptIndex := by
    simpa [firstLimit, mergeChoiceLabel] using
      (atom_mergeChoiceLabel_eq_mergedParallelDesign boundary hfirstIndex
        hfirstEqual true firstKeptIndex)
  have hfirstLabel : mergeChoiceLabel secondKept secondDrop secondKeptIndex
      hsecondIndex true firstTarget = firstKeptIndex := by
    simp only [mergeChoiceLabel, hfirstTargetNe, if_false, hfirstTarget]
  have hfirstAtBase : firstLimit.atom firstKeptIndex
      = base.atom firstTarget := by
    have hraw := atom_mergeChoiceLabel_eq_mergedParallelDesign firstLimit
      hsecondIndex hsecondEqual true firstTarget
    rw [hfirstLabel] at hraw
    simpa only [base] using hraw
  have hsecondAtBase : firstLimit.atom secondKept
      = base.atom secondKeptIndex := by
    simpa [base, mergeChoiceLabel] using
      (atom_mergeChoiceLabel_eq_mergedParallelDesign firstLimit hsecondIndex
        hsecondEqual' true secondKeptIndex)
  have hfirstCenterEq : mergedAtom (boundary.weight firstKept)
        (boundary.weight firstDrop) (boundary.atom firstKept)
        (boundary.atom firstDrop) = base.atom firstTarget := by
    calc
      _ = boundary.atom firstKept := by
        rw [← hfirstEqual]
        exact mergedAtom_self hfirstSum _
      _ = firstLimit.atom firstKeptIndex := hfirstAtFirstIndex
      _ = base.atom firstTarget := hfirstAtBase
  have hsecondCenterEq : mergedAtom (firstLimit.weight secondKept)
        (firstLimit.weight secondDrop) (firstLimit.atom secondKept)
        (firstLimit.atom secondDrop) = base.atom secondKeptIndex := by
    calc
      _ = firstLimit.atom secondKept := by
        rw [← hsecondEqual']
        exact mergedAtom_self hsecondSum _
      _ = base.atom secondKeptIndex := hsecondAtBase
  have hfirstCenter : Tendsto (fun n =>
      mergedAtom ((design n).weight firstKept) ((design n).weight firstDrop)
        ((design n).atom firstKept) ((design n).atom firstDrop))
      atTop (nhds (base.atom firstTarget)) := by
    simpa only [hfirstCenterEq] using hfirstCenterRaw
  have hsecondCenter : Tendsto (fun n =>
      mergedAtom
        ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).weight secondKept)
        ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).weight secondDrop)
        ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).atom secondKept)
        ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
          hfirstIndex hfirstUnsat n).atom secondDrop))
      atTop (nhds (base.atom secondKeptIndex)) := by
    simpa only [hsecondCenterEq] using hsecondCenterRaw
  have hfirstUnsatDot : ∀ n,
      arbitraryMergeReducedMass (design n) firstKept firstDrop
        * (((design n).atom firstKept-(design n).atom firstDrop) ⬝ᵥ
          ((design n).atom firstKept-(design n).atom firstDrop)) < 1 := by
    intro n
    simpa only [leverageOf_eq_dotProduct] using hfirstUnsat n
  have hsecondUnsatDot : ∀ n,
      arbitraryMergeReducedMass
          (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
            hfirstIndex hfirstUnsat n) secondKept secondDrop
        * (((actualDoubleMergeFirstPath design firstKept firstDrop
              firstKeptIndex hfirstIndex hfirstUnsat n).atom secondKept
            -(actualDoubleMergeFirstPath design firstKept firstDrop
              firstKeptIndex hfirstIndex hfirstUnsat n).atom secondDrop) ⬝ᵥ
          ((actualDoubleMergeFirstPath design firstKept firstDrop
              firstKeptIndex hfirstIndex hfirstUnsat n).atom secondKept
            -(actualDoubleMergeFirstPath design firstKept firstDrop
              firstKeptIndex hfirstIndex hfirstUnsat n).atom secondDrop)) < 1 := by
    intro n
    simpa only [leverageOf_eq_dotProduct] using hsecondUnsat n
  have hframe : Tendsto
      (actualDoubleMergeSecondWhitener design firstKept firstDrop
        firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop)
      atTop (nhds 1) := by
    change Tendsto (fun n => arbitraryMergeWhitener
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat n) secondKept secondDrop) atTop (nhds 1)
    exact tendsto_arbitraryMergeWhitener_one
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat) secondKept secondDrop
      hsecondMass hsecondDifference hsecondUnsatDot
  refine ⟨hframe, ?_, ?_⟩
  · intro firstChoice secondChoice excluded
    let selected := fourThreeTotalTriple excluded
    have hraw := tendsto_inv_scale_smul_mergeChoicePerturbation design
      firstKept firstDrop firstKeptIndex firstChoice
      (mergeChoiceLift secondKept secondDrop secondKeptIndex hsecondIndex
        secondChoice selected)
      (hweight.apply_nhds firstKept) (hweight.apply_nhds firstDrop)
      hfirstSum hfirstMass hfirstCenter hfirstDifference hfirstNormalized
      hfirstUnsatDot
    have hlabel : mergeChoiceLabel secondKept secondDrop secondKeptIndex
        hsecondIndex secondChoice firstTarget = firstKeptIndex := by
      simp only [mergeChoiceLabel, hfirstTargetNe, if_false, hfirstTarget]
    have hmem : firstKeptIndex ∈
          mergeChoiceLift secondKept secondDrop secondKeptIndex hsecondIndex
            secondChoice selected
        ↔ firstTarget ∈ selected := by
      simpa only [hlabel] using
        (mergeChoiceLabel_mem_lift_iff secondKept secondDrop secondKeptIndex
          hsecondIndex secondChoice (selected := selected)
          (index := firstTarget))
    by_cases heq : excluded = firstTarget
    · have hnotmem : firstTarget ∉ selected := by
        simp [selected, fourThreeTotalTriple, heq]
      have hnotlift : firstKeptIndex ∉
          mergeChoiceLift secondKept secondDrop secondKeptIndex hsecondIndex
            secondChoice selected := (not_congr hmem).mpr hnotmem
      rw [if_neg hnotlift] at hraw
      simpa [selected, actualDoubleMergeFirstPerturbation,
        fourThreeMergeChoiceLimit, heq] using hraw
    · have hmemTarget : firstTarget ∈ selected := by
        simp [selected, fourThreeTotalTriple, Ne.symm heq]
      have hmemLift : firstKeptIndex ∈
          mergeChoiceLift secondKept secondDrop secondKeptIndex hsecondIndex
            secondChoice selected := hmem.mpr hmemTarget
      rw [if_pos hmemLift] at hraw
      simpa [selected, actualDoubleMergeFirstPerturbation,
        fourThreeMergeChoiceLimit, heq] using hraw
  · intro firstChoice secondChoice excluded
    let selected := fourThreeTotalTriple excluded
    have hraw := tendsto_inv_scale_smul_mergeChoicePerturbation
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat)
      secondKept secondDrop secondKeptIndex secondChoice selected
      (hfirstWeight.apply_nhds secondKept)
      (hfirstWeight.apply_nhds secondDrop) hsecondSum hsecondMass
      hsecondCenter hsecondDifference hsecondNormalized hsecondUnsatDot
    by_cases heq : excluded = secondKeptIndex
    · have hnotmem : secondKeptIndex ∉ selected := by
        simp [selected, fourThreeTotalTriple, heq]
      rw [if_neg hnotmem] at hraw
      simpa [selected, actualDoubleMergeSecondPerturbation,
        fourThreeMergeChoiceLimit, heq] using hraw
    · have hmem : secondKeptIndex ∈ selected := by
        simp [selected, fourThreeTotalTriple, Ne.symm heq]
      rw [if_pos hmem] at hraw
      simpa [selected, actualDoubleMergeSecondPerturbation,
        fourThreeMergeChoiceLimit, heq] using hraw

end Gtz
