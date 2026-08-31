/-
# Corrected primitive-tie merges have no first-order transverse split

This module closes the semantic composition between the six-point tie sign
law and the classified five-point null-span theorem.  For every canonical
active triple, an active block containing the merged index has two actual
lifts (kept and dropped); a block avoiding it has one unsplit lift.  The
finite `(6,3)` tie signs make all of these determinants nonpositive.

The signed determinant limits and stationary balance then force the entire
normalized pair-difference limit to vanish.  No compactness extraction is
performed here: this is the exact theorem consumed after a common-scale
subsequence has been selected.
-/
import Gtz.Wave.FiveThreeNullSpanSemantic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset Filter Topology

/-- Coordinatewise convergence of weights and atoms gives convergence of the
design projection. -/
theorem tendsto_projectionOfDesign_of_forall
    {size : ℕ} (base : WeightedDesign size 3)
    (next : ℕ → WeightedDesign size 3)
    (hweight : ∀ label, Tendsto (fun n => (next n).weight label)
      atTop (nhds (base.weight label)))
    (hatom : ∀ label, Tendsto (fun n => (next n).atom label)
      atTop (nhds (base.atom label))) :
    Tendsto (fun n => projectionOfDesign (next n))
      atTop (nhds (projectionOfDesign base)) := by
  apply tendsto_pi_nhds.mpr
  intro row
  apply tendsto_pi_nhds.mpr
  intro column
  have hdot := Gtz.Tendsto.dotProduct_finThree (hatom row) (hatom column)
  have hentry := (((hweight row).sqrt).mul ((hweight column).sqrt)).mul hdot
  simpa only [projectionOfDesign_apply] using hentry

/-- Coordinatewise convergence of a weighted design is exactly convergence
of its flattened chart displacement to zero. -/
theorem tendsto_designChartDisplacement_zero_of_forall
    {size : ℕ} (base : WeightedDesign size 3)
    (next : ℕ → WeightedDesign size 3)
    (hweight : ∀ label, Tendsto (fun n => (next n).weight label)
      atTop (nhds (base.weight label)))
    (hatom : ∀ label, Tendsto (fun n => (next n).atom label)
      atTop (nhds (base.atom label))) :
    Tendsto (fun n => designChartDisplacement base (next n))
      atTop (nhds 0) := by
  have hprojection := tendsto_projectionOfDesign_of_forall
    base next hweight hatom
  have hraw : Tendsto
      (fun n => (designChartDisplacement base (next n)).ofLp)
      atTop (nhds (0 : (Fin size × Fin size ⊕ Fin size) → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro coordinate
    rcases coordinate with coordinate | label
    · rcases coordinate with ⟨row, column⟩
      have hentry := (tendsto_pi_nhds.mp
        (tendsto_pi_nhds.mp hprojection row) column).sub_const
          (projectionOfDesign base row column)
      simpa only [Function.comp_def, designChartDisplacement_matrix_apply,
        sub_self, Pi.zero_apply] using hentry
    · have hentry := (hweight label).sub_const (base.weight label)
      simpa only [Function.comp_def, designChartDisplacement_weight_apply,
        sub_self, Pi.zero_apply] using hentry
  have hcontinuous : Continuous
      ((WithLp.linearEquiv 2 ℝ
        ((Fin size × Fin size ⊕ Fin size) → ℝ)).symm) :=
    (WithLp.linearEquiv 2 ℝ
      ((Fin size × Fin size ⊕ Fin size) → ℝ)).symm.toLinearMap
        |>.continuous_of_finiteDimensional
  have hlift := (hcontinuous.tendsto 0).comp hraw
  have hpath :
      ((WithLp.linearEquiv 2 ℝ
          ((Fin size × Fin size ⊕ Fin size) → ℝ)).symm ∘
        fun n => (designChartDisplacement base (next n)).ofLp)
        = fun n => designChartDisplacement base (next n) := by
    funext n
    rfl
  rw [hpath] at hlift
  simpa only [map_zero] using hlift

/-- A normalized flattened chart limit carries exactly the normalized
projector and weight component limits used by determinant differentiation. -/
theorem normalized_designChartDisplacement_component_limits
    {size : ℕ} (base : WeightedDesign size 3)
    (next : ℕ → WeightedDesign size 3)
    {splitScale : ℕ → ℝ} (hsplitPos : ∀ n, 0 < splitScale n)
    {chartLimit : EuclideanSpace ℝ (Fin size × Fin size ⊕ Fin size)}
    (hchartLimit : Tendsto
      (fun n => normalizedSplitChartVector
        (designChartDisplacement base (next n)) (splitScale n))
      atTop (nhds chartLimit)) :
    Tendsto
        (fun n => (splitChartScale
          (designChartDisplacement base (next n)) (splitScale n))⁻¹ •
            (projectionOfDesign (next n) - projectionOfDesign base))
        atTop (nhds (fun row column =>
          chartLimit.ofLp (Sum.inl (row, column))))
      ∧ Tendsto
        (fun n label => ((next n).weight label - base.weight label) /
          splitChartScale
            (designChartDisplacement base (next n)) (splitScale n))
        atTop (nhds (fun label => chartLimit.ofLp (Sum.inr label))) := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro row
    apply tendsto_pi_nhds.mpr
    intro column
    have hcoordinate :=
      ((PiLp.continuous_apply 2
        (fun _ : Fin size × Fin size ⊕ Fin size => ℝ)
        (Sum.inl (row, column))).tendsto chartLimit).comp hchartLimit
    simpa only [Function.comp_def, Matrix.smul_apply, Matrix.sub_apply,
      normalized_designChartDisplacement_matrix_apply
        base _ (hsplitPos _), smul_eq_mul, div_eq_inv_mul]
      using hcoordinate
  · apply tendsto_pi_nhds.mpr
    intro label
    have hcoordinate :=
      ((PiLp.continuous_apply 2
        (fun _ : Fin size × Fin size ⊕ Fin size => ℝ)
        (Sum.inr label)).tendsto chartLimit).comp hchartLimit
    simpa only [Function.comp_def,
      normalized_designChartDisplacement_weight_apply
        base _ (hsplitPos _)] using hcoordinate

/-- **A CORRECTED PRIMITIVE-TIE MERGE HAS ZERO TRANSVERSE FIRST-ORDER
DIFFERENCE.**

All hypotheses are direct convergence data produced by the corrected-merge
and common-scale extraction modules.  The conclusion is the physical
three-vector limit, not a chart predicate. -/
theorem normalizedDifference_eq_zero_of_primitiveTie_correctedMerge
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
    (hnextAtom : ∀ index : Fin 5, Tendsto
      (fun n => (primitiveTieCorrectedMergedDesign
        (design n) (htie n) (hprimitive n) hdistinct hkeptIndex).atom index)
      atTop (nhds (base.atom index)))
    {commonScale : ℕ → ℝ}
    (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (directionWeight : Fin 5 → ℝ)
    (htangent : IsChartTangent (projectionOfDesign base)
      directionMatrix directionWeight)
    (hprojection : Tendsto
      (fun n => (commonScale n)⁻¹ •
        (projectionOfDesign (primitiveTieCorrectedMergedDesign
            (design n) (htie n) (hprimitive n) hdistinct hkeptIndex)
          - projectionOfDesign base))
      atTop (nhds directionMatrix))
    (hweight : Tendsto
      (fun n index =>
        ((primitiveTieCorrectedMergedDesign
              (design n) (htie n) (hprimitive n) hdistinct hkeptIndex).weight index
            - base.weight index) / commonScale n)
      atTop (nhds directionWeight))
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
    (hcenter : Tendsto
      (fun n => mergedAtom
        ((design n).weight keptLabel) ((design n).weight dropLabel)
        ((design n).atom keptLabel) ((design n).atom dropLabel))
      atTop (nhds (base.atom keptIndex)))
    (hdifference : Tendsto
      (fun n => (design n).atom keptLabel - (design n).atom dropLabel)
      atTop (nhds 0))
    {differenceLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto
      (fun n => (commonScale n)⁻¹ •
        ((design n).atom keptLabel - (design n).atom dropLabel))
      atTop (nhds differenceLimit)) :
    differenceLimit = 0 := by
  let next : ℕ → WeightedDesign 5 3 := fun n =>
    primitiveTieCorrectedMergedDesign
      (design n) (htie n) (hprimitive n) hdistinct hkeptIndex
  let reducedMass : ℕ → ℝ := fun n =>
    arbitraryMergeReducedMass (design n) keptLabel dropLabel
  let center : ℕ → Fin 3 → ℝ := fun n =>
    mergedAtom ((design n).weight keptLabel) ((design n).weight dropLabel)
      ((design n).atom keptLabel) ((design n).atom dropLabel)
  let difference : ℕ → Fin 3 → ℝ := fun n =>
    (design n).atom keptLabel - (design n).atom dropLabel
  have hsum : leftWeightLimit + rightWeightLimit ≠ 0 := by positivity
  have hplusFactor : 0 < rightWeightLimit /
      (leftWeightLimit + rightWeightLimit) := by positivity
  have hminusFactor : 0 < leftWeightLimit /
      (leftWeightLimit + rightWeightLimit) := by positivity
  have hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1 := by
    intro n
    have hraw := arbitraryMerge_unsat_of_primitiveTie
      (design n) (htie n) (hprimitive n) hdistinct hkeptIndex
    simpa only [reducedMass, difference, leverageOf_eq_dotProduct] using hraw
  have htight : ∀ active,
      IsChartTightDirection (projectionOfDesign base) base.weight 0
        (relabeledFiveThreeActiveTriple data.relabel active)
        (data.tightRow active) := by
    intro active
    exact {
      isUnit := data.stationary.tightDir_unit active (Finset.mem_univ _)
      hasSupport := data.stationary.tightDir_support active (Finset.mem_univ _)
      isTight := data.stationary.tightDir_isTight active (Finset.mem_univ _)
    }
  have hplusNonpos : ∀ active,
      fiveThreeActiveDeterminantScale base data.relabel active
        * (chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight
          + (rightWeightLimit / (leftWeightLimit + rightWeightLimit))
              * fiveThreeFullSplitDetProfile
                  base data.relabel keptIndex differenceLimit active) ≤ 0 := by
    intro active
    let selected := relabeledFiveThreeActiveTriple data.relabel active
    let hcard := relabeledFiveThreeActiveTriple_card_three data.relabel active
    by_cases hmem : keptIndex ∈ selected
    · have hlimit := tendsto_keptActiveDet_div_scale
        base data.isTie data.isPrimitive data.relabel data.canonicalPattern
        data.tightRow htight keptIndex active hmem next
        (by simpa only [next] using hnextAtom)
        hscalePos hscale htangent
        (by simpa only [next] using hprojection)
        (by simpa only [next] using hweight)
        hleftWeight hrightWeight hsum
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
    · have hlimit := tendsto_unsplitActiveDet_div_scale
        base data.relabel data.tightRow htight active next
        (by simpa only [next] using hnextAtom)
        hscalePos hscale htangent
        (by simpa only [next] using hprojection)
        (by simpa only [next] using hweight)
        (by simpa only [reducedMass] using hmass)
        (by simpa only [difference] using hdifference)
        (by simpa only [difference] using hnormalized) hunsat
      have hsign := eventually_unsplit_correctedMergeMetric_det_nonpos
        design htie hprimitive base data.isTie data.isPrimitive hkeptIndex
          selected hcard hmem hsurvivor (fun n => by
            simpa only [leverageOf_eq_dotProduct, reducedMass, difference]
              using hunsat n)
      have hcommon : fiveThreeActiveDeterminantScale base data.relabel active
          * chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight ≤ 0 := by
        apply le_of_tendsto hlimit
        filter_upwards [hsign] with n hn
        exact div_nonpos_of_nonpos_of_nonneg hn (hscalePos n).le
      have hnotMem : keptIndex ∉
          relabeledFiveThreeActiveTriple data.relabel active := by
        simpa only [selected] using hmem
      simpa only [fiveThreeFullSplitDetProfile, if_neg hnotMem, mul_zero,
        add_zero] using hcommon
  have hminusNonpos : ∀ active,
      fiveThreeActiveDeterminantScale base data.relabel active
        * (chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight
          - (leftWeightLimit / (leftWeightLimit + rightWeightLimit))
              * fiveThreeFullSplitDetProfile
                  base data.relabel keptIndex differenceLimit active) ≤ 0 := by
    intro active
    let selected := relabeledFiveThreeActiveTriple data.relabel active
    let hcard := relabeledFiveThreeActiveTriple_card_three data.relabel active
    by_cases hmem : keptIndex ∈ selected
    · have hlimit := tendsto_droppedActiveDet_div_scale
        base data.isTie data.isPrimitive data.relabel data.canonicalPattern
        data.tightRow htight keptIndex active hmem next
        (by simpa only [next] using hnextAtom)
        hscalePos hscale htangent
        (by simpa only [next] using hprojection)
        (by simpa only [next] using hweight)
        hleftWeight hrightWeight hsum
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
    · have hlimit := tendsto_unsplitActiveDet_div_scale
        base data.relabel data.tightRow htight active next
        (by simpa only [next] using hnextAtom)
        hscalePos hscale htangent
        (by simpa only [next] using hprojection)
        (by simpa only [next] using hweight)
        (by simpa only [reducedMass] using hmass)
        (by simpa only [difference] using hdifference)
        (by simpa only [difference] using hnormalized) hunsat
      have hsign := eventually_unsplit_correctedMergeMetric_det_nonpos
        design htie hprimitive base data.isTie data.isPrimitive hkeptIndex
          selected hcard hmem hsurvivor (fun n => by
            simpa only [leverageOf_eq_dotProduct, reducedMass, difference]
              using hunsat n)
      have hcommon : fiveThreeActiveDeterminantScale base data.relabel active
          * chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight ≤ 0 := by
        apply le_of_tendsto hlimit
        filter_upwards [hsign] with n hn
        exact div_nonpos_of_nonpos_of_nonneg hn (hscalePos n).le
      have hnotMem : keptIndex ∉
          relabeledFiveThreeActiveTriple data.relabel active := by
        simpa only [selected] using hmem
      simpa only [fiveThreeFullSplitDetProfile, if_neg hnotMem, mul_zero,
        sub_zero] using hcommon
  exact data.velocity_eq_zero_of_twoSided_nonpos
    directionMatrix directionWeight htangent keptIndex differenceLimit
      hplusFactor hminusFactor hplusNonpos hminusNonpos

/-- **A SIMPLE MERGE FACE CAN ONLY BE APPROACHED TANGENTIALLY.**

Let primitive `(6,3)` ties converge to a tie with one named equal-atom pair,
and assume no second parallel pair survives after deleting the dropped label.
After the exact corrected merge, there is a common-scale subsequence on which
the normalized share of the physical pair difference tends to zero.  Thus no
first-order transverse split of a primitive `(5,3)` tie is realizable by
primitive `(6,3)` ties. -/
theorem exists_subseq_normalizedSplitRatio_tendsto_zero_of_simpleMergeBoundary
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
        boundary.atom rightLabel ≠ ratio • boundary.atom leftLabel) :
    let base := mergedParallelDesign boundary keptLabel dropLabel 1
      keptIndex hkeptIndex hparallel
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
      Tendsto
        (fun n => normalizedSplitRatio
          (designChartDisplacement base
            (primitiveTieCorrectedMergedDesign
              (design (subseq n)) (htie (subseq n))
              (hprimitive (subseq n)) hdistinct hkeptIndex))
          (fullSplitScale
            ((design (subseq n)).atom keptLabel
              - (design (subseq n)).atom dropLabel)))
        atTop (nhds 0) := by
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
  have hnextAtom : ∀ index, Tendsto (fun n => (next n).atom index)
      atTop (nhds (base.atom index)) := by
    intro index
    have hraw := hmergeLimits.2 index
    rw [arbitraryMergedAtom_eq_mergedParallelDesign_atom_of_atoms_eq
      boundary hdistinct hkeptIndex hequal index] at hraw
    simpa only [next, base] using hraw
  have hchart : Tendsto (fun n => designChartDisplacement base (next n))
      atTop (nhds 0) :=
    tendsto_designChartDisplacement_zero_of_forall
      base next hnextWeight hnextAtom
  let difference : ℕ → Fin 3 → ℝ := fun n =>
    (design n).atom keptLabel - (design n).atom dropLabel
  have hdifference : Tendsto difference atTop (nhds 0) := by
    have hraw := (hdesignAtom.apply_nhds keptLabel).sub
      (hdesignAtom.apply_nhds dropLabel)
    simpa only [difference, hequal, sub_self] using hraw
  have hdifferenceNe : ∀ n, difference n ≠ 0 := by
    intro n
    exact atom_sub_ne_zero_of_isPrimitiveDesign
      (design n) (hprimitive n) hdistinct
  obtain ⟨subseq, velocity, chartLimit, splitRatio,
      directionMatrix, directionWeight, hsubseq, hvelocity,
      hvelocityUnit, hchartLimit, hratioLimit, hdirectionMatrix,
      hdirectionWeight, htangent, _hratioMem, _hnormSum,
      hcommonPos, hcommonZero, _hsplitPos, _hsplitZero, _hsplitShape⟩ :=
    exists_designFullSplitChart_tangent_subseq
      base next hchart difference hdifference hdifferenceNe
  have hcomponents := normalized_designChartDisplacement_component_limits
    base (next ∘ subseq)
      (splitScale := fun n => fullSplitScale (difference (subseq n)))
      _hsplitPos hchartLimit
  let subDesign : ℕ → WeightedDesign 6 3 := design ∘ subseq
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
  have hnextAtomSub : ∀ index : Fin 5, Tendsto
      (fun n => (primitiveTieCorrectedMergedDesign
        (subDesign n) (htieSub n) (hprimitiveSub n) hdistinct hkeptIndex).atom index)
      atTop (nhds (base.atom index)) := by
    intro index
    have hraw := (hnextAtom index).comp hsubseq.tendsto_atTop
    simpa only [subDesign, next, Function.comp_def] using hraw
  have hleftWeightSub : Tendsto
      (fun n => (subDesign n).weight keptLabel)
      atTop (nhds (boundary.weight keptLabel)) :=
    hdesignWeightSub.apply_nhds keptLabel
  have hrightWeightSub : Tendsto
      (fun n => (subDesign n).weight dropLabel)
      atTop (nhds (boundary.weight dropLabel)) :=
    hdesignWeightSub.apply_nhds dropLabel
  have hsum : boundary.weight keptLabel + boundary.weight dropLabel ≠ 0 := by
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
  have hcenterSub : Tendsto
      (fun n => mergedAtom
        ((subDesign n).weight keptLabel) ((subDesign n).weight dropLabel)
        ((subDesign n).atom keptLabel) ((subDesign n).atom dropLabel))
      atTop (nhds (base.atom keptIndex)) := by
    rw [htargetEq] at hcenterRaw
    exact hcenterRaw
  have hdifferenceSub : Tendsto
      (fun n => (subDesign n).atom keptLabel - (subDesign n).atom dropLabel)
      atTop (nhds 0) := by
    simpa only [subDesign, difference, Function.comp_def] using
      hdifference.comp hsubseq.tendsto_atTop
  have hnormalizedDifference :=
    tendsto_inv_splitChartScale_smul_difference
      (fun n => designChartDisplacement base (next (subseq n)))
      (fun n => difference (subseq n))
      (fun n => hdifferenceNe (subseq n)) hratioLimit hvelocity
  have hzero : splitRatio • velocity = 0 := by
    apply normalizedDifference_eq_zero_of_primitiveTie_correctedMerge
      subDesign htieSub hprimitiveSub base data hdistinct hkeptIndex
        hsurvivorSub hnextAtomSub hcommonPos hcommonZero
        directionMatrix directionWeight htangent
    · rw [hdirectionMatrix]
      simpa only [subDesign, next, Function.comp_def] using hcomponents.1
    · rw [hdirectionWeight]
      simpa only [subDesign, next, Function.comp_def] using hcomponents.2
    · exact hleftWeightSub
    · exact hrightWeightSub
    · exact boundary.weight_pos keptLabel
    · exact boundary.weight_pos dropLabel
    · simpa only [subDesign, Function.comp_def] using hmassSub
    · exact hcenterSub
    · exact hdifferenceSub
    · simpa only [subDesign, next, difference, Function.comp_def] using
        hnormalizedDifference
  have hvelocityNe : velocity ≠ 0 := by
    intro hzeroVelocity
    rw [hzeroVelocity, dotProduct_zero] at hvelocityUnit
    norm_num at hvelocityUnit
  have hsplitRatio : splitRatio = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hvelocityNe
  refine ⟨subseq, hsubseq, ?_⟩
  simpa only [base, next, difference, hsplitRatio] using hratioLimit

/-- **THE COMPLETE EQUAL-PAIR BOUNDARY DICHOTOMY.**  Without assuming that
the merge face is simple, either a second parallel pair survives away from
the dropped label (the recursion face), or the named pair can approach the
face only tangentially in the precise normalized-rate sense above. -/
theorem survivingCollision_or_subseq_normalizedSplitRatio_tendsto_zero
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
    (∃ leftLabel rightLabel : Fin 6, ∃ ratio : ℝ,
      leftLabel ≠ rightLabel ∧ leftLabel ≠ dropLabel
        ∧ rightLabel ≠ dropLabel
        ∧ boundary.atom rightLabel = ratio • boundary.atom leftLabel)
      ∨ let base := mergedParallelDesign boundary keptLabel dropLabel 1
          keptIndex hkeptIndex hparallel
        ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
          Tendsto
            (fun n => normalizedSplitRatio
              (designChartDisplacement base
                (primitiveTieCorrectedMergedDesign
                  (design (subseq n)) (htie (subseq n))
                  (hprimitive (subseq n)) hdistinct hkeptIndex))
              (fullSplitScale
                ((design (subseq n)).atom keptLabel
                  - (design (subseq n)).atom dropLabel)))
            atTop (nhds 0) := by
  by_cases hnoSurviving : ∀ leftLabel rightLabel : Fin 6, ∀ ratio : ℝ,
      leftLabel ≠ rightLabel → leftLabel ≠ dropLabel →
      rightLabel ≠ dropLabel →
        boundary.atom rightLabel ≠ ratio • boundary.atom leftLabel
  · right
    exact exists_subseq_normalizedSplitRatio_tendsto_zero_of_simpleMergeBoundary
      design htie hprimitive boundary hboundaryTie hdistinct hkeptIndex
        hdesignAtom hdesignWeight hparallel hnoSurviving
  · left
    push_neg at hnoSurviving
    exact hnoSurviving

end Gtz
