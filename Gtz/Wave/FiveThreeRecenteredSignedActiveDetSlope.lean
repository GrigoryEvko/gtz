/-
# Signed active determinant slopes after exact same-weight recentering

Replace the fixed five-three base in the corrected-merge determinant formulas
by a moving exact tie of the same weight.  Its active determinant is exactly
zero, so the common determinant slope is the zero-weight recentered projector
slope.  The kept/dropped split perturbations are unchanged.
-/
import Gtz.Wave.FiveThreeRecenteredFullSplitKill

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset Filter Topology

/-- The active physical determinant of a path, recentered by a same-weight
moving singular path, has the canonical active slope. -/
theorem FiveThreeOrientedCheckerboardData.tendsto_recenteredActiveGapDet_div_scale
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base) (active : Fin 8)
    (first second : ℕ → WeightedDesign 5 3)
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin 5) (Fin 5) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction))
    (hsecondGap : ∀ n,
      (subsetSum (second n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0) :
    Tendsto (fun n =>
        (subsetSum (first n)
          (relabeledFiveThreeActiveTriple data.relabel active)-1).det / scale n)
      atTop (nhds
        (fiveThreeActiveDeterminantScale base data.relabel active
          * chartTangentSlope (data.tightRow active) direction 0)) := by
  let selected := relabeledFiveThreeActiveTriple data.relabel active
  let hcard := relabeledFiveThreeActiveTriple_card_three data.relabel active
  have htight : IsChartTightDirection (projectionOfDesign base)
      base.weight 0 selected (data.tightRow active) := {
    isUnit := data.stationary.tightDir_unit active (Finset.mem_univ _)
    hasSupport := data.stationary.tightDir_support active (Finset.mem_univ _)
    isTight := data.stationary.tightDir_isTight active (Finset.mem_univ _) }
  have hdiff := tendsto_gapDet_sub_gapDet_div_scale_of_recentered
    base first second selected hcard (data.tightRow active) htight
    hfirstProjection hsecondProjection hsecondWeight hsameWeight
    hscalePos hscale hsecant
  have hfirstOnly : Tendsto (fun n =>
      (subsetSum (first n) selected-1).det / scale n)
      atTop (nhds
        ((secondInvariantOfThree (projectionBlockGap base selected hcard)
            * chartTangentSlope (data.tightRow active) direction 0)
          / (∏ label ∈ selected, base.weight label))) := by
    exact hdiff.congr' (Filter.Eventually.of_forall fun n => by
      rw [hsecondGap n, sub_zero])
  convert hfirstOnly using 1 <;>
    simp only [selected, hcard, fiveThreeActiveDeterminantScale,
      div_eq_mul_inv] <;> ring

/-- Recentered kept-copy determinant slope. -/
theorem FiveThreeOrientedCheckerboardData.tendsto_recenteredKeptActiveDet_div_scale
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base)
    (target : Fin 5) (active : Fin 8)
    (hmem : target ∈ relabeledFiveThreeActiveTriple data.relabel active)
    (first second : ℕ → WeightedDesign 5 3)
    (hatom : ∀ label, Tendsto (fun n => (first n).atom label)
      atTop (nhds (base.atom label)))
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin 5) (Fin 5) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction))
    (hsecondGap : ∀ n,
      (subsetSum (second n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0)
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
    (hnormalized : Tendsto (fun n => (scale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n =>
        ((subsetSum (first n)
              (relabeledFiveThreeActiveTriple data.relabel active)-1)
          + keptMergePerturbation
              (shearMatrix (whitenGain (reducedMass n) (difference n))
                (difference n))
              (leftWeight n) (rightWeight n) (center n) (difference n)).det
          / scale n)
      atTop (nhds
        (fiveThreeActiveDeterminantScale base data.relabel active
          * (chartTangentSlope (data.tightRow active) direction 0
            + (rightWeightLimit/(leftWeightLimit+rightWeightLimit))
              * fiveThreeFullSplitDetProfile
                  base data.relabel target differenceLimit active))) := by
  let selected := relabeledFiveThreeActiveTriple data.relabel active
  let baseGap := subsetSum base selected-1
  let firstGap : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    subsetSum (first n) selected-1
  let perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    keptMergePerturbation
      (shearMatrix (whitenGain (reducedMass n) (difference n)) (difference n))
      (leftWeight n) (rightWeight n) (center n) (difference n)
  have hfirstGap : Tendsto firstGap atTop (nhds baseGap) := by
    have hsumLimit := tendsto_subsetSum_of_forall_atom base first hatom selected
    simpa only [firstGap, baseGap, sub_zero] using hsumLimit.sub tendsto_const_nhds
  have hbaseSlope := data.tendsto_recenteredActiveGapDet_div_scale
    active first second hfirstProjection hsecondProjection hsecondWeight
    hsameWeight hscalePos hscale hsecant hsecondGap
  have hperturbation := tendsto_inv_scale_smul_keptMergePerturbation
    hleftWeight hrightWeight hsum hmass hcenter hdifference hnormalized hunsat
  have hdet := tendsto_det_add_perturbation_div_scale
    firstGap perturbation hfirstGap hscalePos hscale hperturbation
      (by simpa only [firstGap, selected] using hbaseSlope)
  have htrace : Matrix.trace (baseGap.adjugate *
      ((rightWeightLimit/(leftWeightLimit+rightWeightLimit)) •
        linePairForm (base.atom target) differenceLimit))
      = fiveThreeActiveDeterminantScale base data.relabel active
        * ((rightWeightLimit/(leftWeightLimit+rightWeightLimit))
          * fiveThreeFullSplitDetProfile
              base data.relabel target differenceLimit active) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hprofile := trace_activeAdjugate_linePairForm_eq_scale_mul_profile
      base data.isTie data.isPrimitive data.relabel data.canonicalPattern
      target differenceLimit active hmem
    change (rightWeightLimit/(leftWeightLimit+rightWeightLimit))
        * Matrix.trace ((subsetSum base selected-1).adjugate
          * linePairForm (base.atom target) differenceLimit) = _
    rw [hprofile]
    ring
  rw [htrace] at hdet
  convert hdet using 1 <;> ring

/-- Recentered dropped-copy determinant slope. -/
theorem FiveThreeOrientedCheckerboardData.tendsto_recenteredDroppedActiveDet_div_scale
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base)
    (target : Fin 5) (active : Fin 8)
    (hmem : target ∈ relabeledFiveThreeActiveTriple data.relabel active)
    (first second : ℕ → WeightedDesign 5 3)
    (hatom : ∀ label, Tendsto (fun n => (first n).atom label)
      atTop (nhds (base.atom label)))
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin 5) (Fin 5) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction))
    (hsecondGap : ∀ n,
      (subsetSum (second n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0)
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
    (hnormalized : Tendsto (fun n => (scale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n =>
        ((subsetSum (first n)
              (relabeledFiveThreeActiveTriple data.relabel active)-1)
          + droppedMergePerturbation
              (shearMatrix (whitenGain (reducedMass n) (difference n))
                (difference n))
              (leftWeight n) (rightWeight n) (center n) (difference n)).det
          / scale n)
      atTop (nhds
        (fiveThreeActiveDeterminantScale base data.relabel active
          * (chartTangentSlope (data.tightRow active) direction 0
            - (leftWeightLimit/(leftWeightLimit+rightWeightLimit))
              * fiveThreeFullSplitDetProfile
                  base data.relabel target differenceLimit active))) := by
  let selected := relabeledFiveThreeActiveTriple data.relabel active
  let baseGap := subsetSum base selected-1
  let firstGap : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    subsetSum (first n) selected-1
  let perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    droppedMergePerturbation
      (shearMatrix (whitenGain (reducedMass n) (difference n)) (difference n))
      (leftWeight n) (rightWeight n) (center n) (difference n)
  have hfirstGap : Tendsto firstGap atTop (nhds baseGap) := by
    have hsumLimit := tendsto_subsetSum_of_forall_atom base first hatom selected
    simpa only [firstGap, baseGap, sub_zero] using hsumLimit.sub tendsto_const_nhds
  have hbaseSlope := data.tendsto_recenteredActiveGapDet_div_scale
    active first second hfirstProjection hsecondProjection hsecondWeight
    hsameWeight hscalePos hscale hsecant hsecondGap
  have hperturbation := tendsto_inv_scale_smul_droppedMergePerturbation
    hleftWeight hrightWeight hsum hmass hcenter hdifference hnormalized hunsat
  have hdet := tendsto_det_add_perturbation_div_scale
    firstGap perturbation hfirstGap hscalePos hscale hperturbation
      (by simpa only [firstGap, selected] using hbaseSlope)
  have htrace : Matrix.trace (baseGap.adjugate *
      ((-(leftWeightLimit/(leftWeightLimit+rightWeightLimit))) •
        linePairForm (base.atom target) differenceLimit))
      = fiveThreeActiveDeterminantScale base data.relabel active
        * (-(leftWeightLimit/(leftWeightLimit+rightWeightLimit))
          * fiveThreeFullSplitDetProfile
              base data.relabel target differenceLimit active) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hprofile := trace_activeAdjugate_linePairForm_eq_scale_mul_profile
      base data.isTie data.isPrimitive data.relabel data.canonicalPattern
      target differenceLimit active hmem
    change (-(leftWeightLimit/(leftWeightLimit+rightWeightLimit)))
        * Matrix.trace ((subsetSum base selected-1).adjugate
          * linePairForm (base.atom target) differenceLimit) = _
    rw [hprofile]
    ring
  rw [htrace] at hdet
  convert hdet using 1 <;> ring

/-- Recentered determinant slope for an active block avoiding the merged
index.  Only the quadratic whitening correction remains, and it is
first-order silent. -/
theorem FiveThreeOrientedCheckerboardData.tendsto_recenteredUnsplitActiveDet_div_scale
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base) (active : Fin 8)
    (first second : ℕ → WeightedDesign 5 3)
    (hatom : ∀ label, Tendsto (fun n => (first n).atom label)
      atTop (nhds (base.atom label)))
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin 5) (Fin 5) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction))
    (hsecondGap : ∀ n,
      (subsetSum (second n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0)
    {reducedMass : ℕ → ℝ} {reducedMassLimit : ℝ}
    (hmass : Tendsto reducedMass atTop (nhds reducedMassLimit))
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    {differenceLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto (fun n => (scale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n =>
        ((subsetSum (first n)
              (relabeledFiveThreeActiveTriple data.relabel active)-1)
          + (1-(shearMatrix
              (whitenGain (reducedMass n) (difference n)) (difference n))ᵀ
            * shearMatrix (whitenGain (reducedMass n) (difference n))
                (difference n))).det / scale n)
      atTop (nhds
        (fiveThreeActiveDeterminantScale base data.relabel active
          * chartTangentSlope (data.tightRow active) direction 0)) := by
  let selected := relabeledFiveThreeActiveTriple data.relabel active
  let baseGap := subsetSum base selected-1
  let firstGap : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    subsetSum (first n) selected-1
  let perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    1-(shearMatrix (whitenGain (reducedMass n) (difference n))
      (difference n))ᵀ * shearMatrix
        (whitenGain (reducedMass n) (difference n)) (difference n)
  have hfirstGap : Tendsto firstGap atTop (nhds baseGap) := by
    have hsumLimit := tendsto_subsetSum_of_forall_atom base first hatom selected
    simpa only [firstGap, baseGap, sub_zero] using hsumLimit.sub tendsto_const_nhds
  have hbaseSlope := data.tendsto_recenteredActiveGapDet_div_scale
    active first second hfirstProjection hsecondProjection hsecondWeight
    hsameWeight hscalePos hscale hsecant hsecondGap
  have hperturbation : Tendsto
      (fun n => (scale n)⁻¹ • perturbation n) atTop (nhds 0) :=
    tendsto_inv_scale_smul_mergeMetric_zero
      hmass hdifference hnormalized hunsat
  have hdet := tendsto_det_add_perturbation_div_scale
    firstGap perturbation hfirstGap hscalePos hscale hperturbation
      (by simpa only [firstGap, selected] using hbaseSlope)
  simpa only [firstGap, perturbation, selected, Matrix.mul_zero,
    Matrix.trace_zero, add_zero] using hdet

end Gtz
