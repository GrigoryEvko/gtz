/-
# Signed determinant slopes on the canonical five-three active family

For one canonical active triple containing the merged atom, this module
composes the chart determinant slope with the complete kept/dropped merge
perturbation.  The result is factored into the positive active determinant
scale times exactly the two-sided scalar expression consumed by stationary
balance.
-/
import Gtz.Wave.FiveThreeActiveCofactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset Filter Topology

/-- Coordinatewise atom convergence transports every fixed subset sum. -/
theorem tendsto_subsetSum_of_forall_atom
    {size rank : ℕ} (base : WeightedDesign size rank)
    (next : ℕ → WeightedDesign size rank)
    (hatom : ∀ label, Tendsto (fun n => (next n).atom label)
      atTop (nhds (base.atom label)))
    (selected : Finset (Fin size)) :
    Tendsto (fun n => subsetSum (next n) selected)
      atTop (nhds (subsetSum base selected)) := by
  rw [show (fun n => subsetSum (next n) selected)
      = fun n => ∑ label ∈ selected, atomMatrix ((next n).atom label) from rfl,
    show subsetSum base selected
      = ∑ label ∈ selected, atomMatrix (base.atom label) from rfl]
  exact tendsto_finset_sum selected fun label _ =>
    ((continuous_id.matrix_vecMulVec continuous_id).tendsto (base.atom label)).comp
      (hatom label)

/-- **ONE KEPT ACTIVE DETERMINANT SLOPE, IN STATIONARY UNITS.** -/
theorem tendsto_keptActiveDet_div_scale
    (base : WeightedDesign 5 3) (htie : IsTie base)
    (hprimitive : IsPrimitiveDesign base)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern base relabel)
    (tightRow : Fin 8 → Fin 5 → ℝ)
    (htight : ∀ active, IsChartTightDirection (projectionOfDesign base)
      base.weight 0 (relabeledFiveThreeActiveTriple relabel active)
        (tightRow active))
    (target : Fin 5) (active : Fin 8)
    (hmem : target ∈ relabeledFiveThreeActiveTriple relabel active)
    (next : ℕ → WeightedDesign 5 3)
    (hatom : ∀ label, Tendsto (fun n => (next n).atom label)
      atTop (nhds (base.atom label)))
    {commonScale : ℕ → ℝ} (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    {directionMatrix : Matrix (Fin 5) (Fin 5) ℝ}
    {directionWeight : Fin 5 → ℝ}
    (htangent : IsChartTangent (projectionOfDesign base)
      directionMatrix directionWeight)
    (hprojection : Tendsto
      (fun n => (commonScale n)⁻¹ •
        (projectionOfDesign (next n) - projectionOfDesign base))
      atTop (nhds directionMatrix))
    (hweight : Tendsto
      (fun n label => ((next n).weight label - base.weight label) / commonScale n)
      atTop (nhds directionWeight))
    {leftWeight rightWeight : ℕ → ℝ}
    {leftWeightLimit rightWeightLimit : ℝ}
    (hleftWeight : Tendsto leftWeight atTop (nhds leftWeightLimit))
    (hrightWeight : Tendsto rightWeight atTop (nhds rightWeightLimit))
    (hsum : leftWeightLimit + rightWeightLimit ≠ 0)
    {reducedMass : ℕ → ℝ} {reducedMassLimit : ℝ}
    (hmass : Tendsto reducedMass atTop (nhds reducedMassLimit))
    {center : ℕ → Fin 3 → ℝ}
    (hcenter : Tendsto center atTop (nhds (base.atom target)))
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    {differenceLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto
      (fun n => (commonScale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n =>
        ((subsetSum (next n) (relabeledFiveThreeActiveTriple relabel active) - 1)
          + keptMergePerturbation
              (shearMatrix (whitenGain (reducedMass n) (difference n))
                (difference n))
              (leftWeight n) (rightWeight n) (center n) (difference n)).det
          / commonScale n)
      atTop (nhds
        (fiveThreeActiveDeterminantScale base relabel active
          * (chartTangentSlope (tightRow active)
              directionMatrix directionWeight
            + (rightWeightLimit / (leftWeightLimit + rightWeightLimit))
              * fiveThreeFullSplitDetProfile
                  base relabel target differenceLimit active))) := by
  let selected := relabeledFiveThreeActiveTriple relabel active
  let hcard := relabeledFiveThreeActiveTriple_card_three relabel active
  let baseGap := subsetSum base selected - 1
  let nextGap : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    subsetSum (next n) selected - 1
  let perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    keptMergePerturbation
      (shearMatrix (whitenGain (reducedMass n) (difference n)) (difference n))
      (leftWeight n) (rightWeight n) (center n) (difference n)
  have hnextGap : Tendsto nextGap atTop (nhds baseGap) := by
    have hsumLimit := tendsto_subsetSum_of_forall_atom base next hatom selected
    simpa only [nextGap, baseGap, sub_zero] using hsumLimit.sub tendsto_const_nhds
  have hbaseSlope := tendsto_gapDet_div_scale_of_chartTangent
    base next selected hcard (tightRow active) (htight active)
      hscalePos hscale hprojection hweight htangent.isSymmetric
  have hbaseSlope' : Tendsto (fun n => (nextGap n).det / commonScale n)
      atTop (nhds (fiveThreeActiveDeterminantScale base relabel active
        * chartTangentSlope (tightRow active) directionMatrix directionWeight)) := by
    convert hbaseSlope using 1 <;>
      simp only [nextGap, selected, hcard, fiveThreeActiveDeterminantScale,
        div_eq_mul_inv] <;> ring
  have hperturbation := tendsto_inv_scale_smul_keptMergePerturbation
    hleftWeight hrightWeight hsum hmass hcenter hdifference hnormalized hunsat
  have hdet := tendsto_det_add_perturbation_div_scale
    nextGap perturbation hnextGap hscalePos hscale hperturbation hbaseSlope'
  have htrace : Matrix.trace
      (baseGap.adjugate *
        ((rightWeightLimit / (leftWeightLimit + rightWeightLimit)) •
          linePairForm (base.atom target) differenceLimit))
      = fiveThreeActiveDeterminantScale base relabel active
          * ((rightWeightLimit / (leftWeightLimit + rightWeightLimit))
            * fiveThreeFullSplitDetProfile
                base relabel target differenceLimit active) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hprofile := trace_activeAdjugate_linePairForm_eq_scale_mul_profile
      base htie hprimitive relabel pattern target differenceLimit active hmem
    change (rightWeightLimit / (leftWeightLimit + rightWeightLimit))
        * Matrix.trace
          ((subsetSum base selected - 1).adjugate
            * linePairForm (base.atom target) differenceLimit)
      = _
    rw [hprofile]
    ring
  rw [htrace] at hdet
  convert hdet using 1 <;> ring

/-- **ONE DROPPED ACTIVE DETERMINANT SLOPE, IN STATIONARY UNITS.** -/
theorem tendsto_droppedActiveDet_div_scale
    (base : WeightedDesign 5 3) (htie : IsTie base)
    (hprimitive : IsPrimitiveDesign base)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern base relabel)
    (tightRow : Fin 8 → Fin 5 → ℝ)
    (htight : ∀ active, IsChartTightDirection (projectionOfDesign base)
      base.weight 0 (relabeledFiveThreeActiveTriple relabel active)
        (tightRow active))
    (target : Fin 5) (active : Fin 8)
    (hmem : target ∈ relabeledFiveThreeActiveTriple relabel active)
    (next : ℕ → WeightedDesign 5 3)
    (hatom : ∀ label, Tendsto (fun n => (next n).atom label)
      atTop (nhds (base.atom label)))
    {commonScale : ℕ → ℝ} (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    {directionMatrix : Matrix (Fin 5) (Fin 5) ℝ}
    {directionWeight : Fin 5 → ℝ}
    (htangent : IsChartTangent (projectionOfDesign base)
      directionMatrix directionWeight)
    (hprojection : Tendsto
      (fun n => (commonScale n)⁻¹ •
        (projectionOfDesign (next n) - projectionOfDesign base))
      atTop (nhds directionMatrix))
    (hweight : Tendsto
      (fun n label => ((next n).weight label - base.weight label) / commonScale n)
      atTop (nhds directionWeight))
    {leftWeight rightWeight : ℕ → ℝ}
    {leftWeightLimit rightWeightLimit : ℝ}
    (hleftWeight : Tendsto leftWeight atTop (nhds leftWeightLimit))
    (hrightWeight : Tendsto rightWeight atTop (nhds rightWeightLimit))
    (hsum : leftWeightLimit + rightWeightLimit ≠ 0)
    {reducedMass : ℕ → ℝ} {reducedMassLimit : ℝ}
    (hmass : Tendsto reducedMass atTop (nhds reducedMassLimit))
    {center : ℕ → Fin 3 → ℝ}
    (hcenter : Tendsto center atTop (nhds (base.atom target)))
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    {differenceLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto
      (fun n => (commonScale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n =>
        ((subsetSum (next n) (relabeledFiveThreeActiveTriple relabel active) - 1)
          + droppedMergePerturbation
              (shearMatrix (whitenGain (reducedMass n) (difference n))
                (difference n))
              (leftWeight n) (rightWeight n) (center n) (difference n)).det
          / commonScale n)
      atTop (nhds
        (fiveThreeActiveDeterminantScale base relabel active
          * (chartTangentSlope (tightRow active)
              directionMatrix directionWeight
            - (leftWeightLimit / (leftWeightLimit + rightWeightLimit))
              * fiveThreeFullSplitDetProfile
                  base relabel target differenceLimit active))) := by
  let selected := relabeledFiveThreeActiveTriple relabel active
  let hcard := relabeledFiveThreeActiveTriple_card_three relabel active
  let baseGap := subsetSum base selected - 1
  let nextGap : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    subsetSum (next n) selected - 1
  let perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    droppedMergePerturbation
      (shearMatrix (whitenGain (reducedMass n) (difference n)) (difference n))
      (leftWeight n) (rightWeight n) (center n) (difference n)
  have hnextGap : Tendsto nextGap atTop (nhds baseGap) := by
    have hsumLimit := tendsto_subsetSum_of_forall_atom base next hatom selected
    simpa only [nextGap, baseGap, sub_zero] using hsumLimit.sub tendsto_const_nhds
  have hbaseSlope := tendsto_gapDet_div_scale_of_chartTangent
    base next selected hcard (tightRow active) (htight active)
      hscalePos hscale hprojection hweight htangent.isSymmetric
  have hbaseSlope' : Tendsto (fun n => (nextGap n).det / commonScale n)
      atTop (nhds (fiveThreeActiveDeterminantScale base relabel active
        * chartTangentSlope (tightRow active) directionMatrix directionWeight)) := by
    convert hbaseSlope using 1 <;>
      simp only [nextGap, selected, hcard, fiveThreeActiveDeterminantScale,
        div_eq_mul_inv] <;> ring
  have hperturbation := tendsto_inv_scale_smul_droppedMergePerturbation
    hleftWeight hrightWeight hsum hmass hcenter hdifference hnormalized hunsat
  have hdet := tendsto_det_add_perturbation_div_scale
    nextGap perturbation hnextGap hscalePos hscale hperturbation hbaseSlope'
  have htrace : Matrix.trace
      (baseGap.adjugate *
        ((-(leftWeightLimit / (leftWeightLimit + rightWeightLimit))) •
          linePairForm (base.atom target) differenceLimit))
      = fiveThreeActiveDeterminantScale base relabel active
          * (-(leftWeightLimit / (leftWeightLimit + rightWeightLimit))
            * fiveThreeFullSplitDetProfile
                base relabel target differenceLimit active) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hprofile := trace_activeAdjugate_linePairForm_eq_scale_mul_profile
      base htie hprimitive relabel pattern target differenceLimit active hmem
    change (-(leftWeightLimit / (leftWeightLimit + rightWeightLimit)))
        * Matrix.trace
          ((subsetSum base selected - 1).adjugate
            * linePairForm (base.atom target) differenceLimit)
      = _
    rw [hprofile]
    ring
  rw [htrace] at hdet
  convert hdet using 1 <;> ring

/-- **AN ACTIVE BLOCK AVOIDING THE MERGED INDEX HAS ONLY THE COMMON
DETERMINANT SLOPE.** -/
theorem tendsto_unsplitActiveDet_div_scale
    (base : WeightedDesign 5 3)
    (relabel : Equiv.Perm (Fin 5))
    (tightRow : Fin 8 → Fin 5 → ℝ)
    (htight : ∀ active, IsChartTightDirection (projectionOfDesign base)
      base.weight 0 (relabeledFiveThreeActiveTriple relabel active)
        (tightRow active))
    (active : Fin 8)
    (next : ℕ → WeightedDesign 5 3)
    (hatom : ∀ label, Tendsto (fun n => (next n).atom label)
      atTop (nhds (base.atom label)))
    {commonScale : ℕ → ℝ} (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    {directionMatrix : Matrix (Fin 5) (Fin 5) ℝ}
    {directionWeight : Fin 5 → ℝ}
    (htangent : IsChartTangent (projectionOfDesign base)
      directionMatrix directionWeight)
    (hprojection : Tendsto
      (fun n => (commonScale n)⁻¹ •
        (projectionOfDesign (next n) - projectionOfDesign base))
      atTop (nhds directionMatrix))
    (hweight : Tendsto
      (fun n label => ((next n).weight label - base.weight label) / commonScale n)
      atTop (nhds directionWeight))
    {reducedMass : ℕ → ℝ} {reducedMassLimit : ℝ}
    (hmass : Tendsto reducedMass atTop (nhds reducedMassLimit))
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    {differenceLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto
      (fun n => (commonScale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n =>
        ((subsetSum (next n) (relabeledFiveThreeActiveTriple relabel active) - 1)
          + (1 -
            (shearMatrix (whitenGain (reducedMass n) (difference n))
              (difference n))ᵀ
              * shearMatrix (whitenGain (reducedMass n) (difference n))
                (difference n))).det / commonScale n)
      atTop (nhds
        (fiveThreeActiveDeterminantScale base relabel active
          * chartTangentSlope (tightRow active)
              directionMatrix directionWeight)) := by
  let selected := relabeledFiveThreeActiveTriple relabel active
  let hcard := relabeledFiveThreeActiveTriple_card_three relabel active
  let baseGap := subsetSum base selected - 1
  let nextGap : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    subsetSum (next n) selected - 1
  let perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    1 - (shearMatrix (whitenGain (reducedMass n) (difference n))
      (difference n))ᵀ * shearMatrix (whitenGain (reducedMass n) (difference n))
        (difference n)
  have hnextGap : Tendsto nextGap atTop (nhds baseGap) := by
    have hsumLimit := tendsto_subsetSum_of_forall_atom base next hatom selected
    simpa only [nextGap, baseGap, sub_zero] using hsumLimit.sub tendsto_const_nhds
  have hbaseSlope := tendsto_gapDet_div_scale_of_chartTangent
    base next selected hcard (tightRow active) (htight active)
      hscalePos hscale hprojection hweight htangent.isSymmetric
  have hbaseSlope' : Tendsto (fun n => (nextGap n).det / commonScale n)
      atTop (nhds (fiveThreeActiveDeterminantScale base relabel active
        * chartTangentSlope (tightRow active) directionMatrix directionWeight)) := by
    convert hbaseSlope using 1 <;>
      simp only [selected, hcard, fiveThreeActiveDeterminantScale,
        div_eq_mul_inv] <;> ring
  have hperturbation : Tendsto
      (fun n => (commonScale n)⁻¹ • perturbation n) atTop (nhds 0) :=
    tendsto_inv_scale_smul_mergeMetric_zero
      hmass hdifference hnormalized hunsat
  have hdet := tendsto_det_add_perturbation_div_scale
    nextGap perturbation hnextGap hscalePos hscale hperturbation hbaseSlope'
  simpa only [nextGap, perturbation, selected, Matrix.mul_zero,
    Matrix.trace_zero, add_zero] using hdet

end Gtz
