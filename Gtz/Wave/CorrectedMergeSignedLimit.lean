/-
# The two signed first-order limits of a corrected merge

This module packages the three correction terms appearing in the exact
kept/dropped copy expansions.  At the joint full-split/chart scale, the metric
and quadratic pieces vanish and only the unequal signed line-pair term
survives.
-/
import Gtz.Wave.CorrectedMergeCorrectionLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Filter Topology

/-- The perturbation added to the corrected gap when the kept copy is restored. -/
noncomputable def keptMergePerturbation
    (frame : Matrix (Fin 3) (Fin 3) ℝ)
    (leftWeight rightWeight : ℝ) (center difference : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - frameᵀ * frame)
    + (rightWeight / (leftWeight + rightWeight)) •
        (frameᵀ * linePairForm center difference * frame)
    + (rightWeight / (leftWeight + rightWeight))^2 •
        (frameᵀ * atomMatrix difference * frame)

/-- The perturbation added when the dropped copy is restored. -/
noncomputable def droppedMergePerturbation
    (frame : Matrix (Fin 3) (Fin 3) ℝ)
    (leftWeight rightWeight : ℝ) (center difference : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - frameᵀ * frame)
    + (-(leftWeight / (leftWeight + rightWeight))) •
        (frameᵀ * linePairForm center difference * frame)
    + (-(leftWeight / (leftWeight + rightWeight)))^2 •
        (frameᵀ * atomMatrix difference * frame)

/-- The exact actual kept-copy lift is the corrected merged gap plus the
packaged kept perturbation. -/
theorem congruent_keptMergeLift_gap_eq_corrected_add_perturbation
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected) :
    (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (subsetSum D (keptMergeLift keptLabel dropLabel keptIndex selected) - 1)
        * arbitraryMergeWhitener D keptLabel dropLabel
      = (subsetSum (correctedArbitraryMergedDesign D keptLabel dropLabel
            keptIndex hkeptIndex hunsat) selected - 1)
        + keptMergePerturbation
            (arbitraryMergeWhitener D keptLabel dropLabel)
            (D.weight keptLabel) (D.weight dropLabel)
            (mergedAtom (D.weight keptLabel) (D.weight dropLabel)
              (D.atom keptLabel) (D.atom dropLabel))
            (D.atom keptLabel - D.atom dropLabel) := by
  rw [congruent_keptMergeLift_gap_expansion D hkeptIndex hunsat hmem,
    keptMergePerturbation]
  abel

/-- The corresponding exact dropped-copy identity. -/
theorem congruent_droppedMergeLift_gap_eq_corrected_add_perturbation
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected) :
    (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (subsetSum D (droppedMergeLift dropLabel keptIndex selected) - 1)
        * arbitraryMergeWhitener D keptLabel dropLabel
      = (subsetSum (correctedArbitraryMergedDesign D keptLabel dropLabel
            keptIndex hkeptIndex hunsat) selected - 1)
        + droppedMergePerturbation
            (arbitraryMergeWhitener D keptLabel dropLabel)
            (D.weight keptLabel) (D.weight dropLabel)
            (mergedAtom (D.weight keptLabel) (D.weight dropLabel)
              (D.atom keptLabel) (D.atom dropLabel))
            (D.atom keptLabel - D.atom dropLabel) := by
  rw [congruent_droppedMergeLift_gap_expansion D hkeptIndex hunsat hmem,
    droppedMergePerturbation]
  abel

/-- **THE KEPT-COPY PERTURBATION LIMIT.** -/
theorem tendsto_inv_scale_smul_keptMergePerturbation
    {commonScale : ℕ → ℝ}
    {leftWeight rightWeight : ℕ → ℝ}
    {leftWeightLimit rightWeightLimit : ℝ}
    (hleftWeight : Tendsto leftWeight atTop (nhds leftWeightLimit))
    (hrightWeight : Tendsto rightWeight atTop (nhds rightWeightLimit))
    (hsum : leftWeightLimit + rightWeightLimit ≠ 0)
    {reducedMass : ℕ → ℝ} {reducedMassLimit : ℝ}
    (hmass : Tendsto reducedMass atTop (nhds reducedMassLimit))
    {center : ℕ → Fin 3 → ℝ} {centerLimit : Fin 3 → ℝ}
    (hcenter : Tendsto center atTop (nhds centerLimit))
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    {differenceLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto
      (fun n => (commonScale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n => (commonScale n)⁻¹ •
        keptMergePerturbation
          (shearMatrix (whitenGain (reducedMass n) (difference n))
            (difference n))
          (leftWeight n) (rightWeight n) (center n) (difference n))
      atTop (nhds
        ((rightWeightLimit / (leftWeightLimit + rightWeightLimit)) •
          linePairForm centerLimit differenceLimit)) := by
  let frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    shearMatrix (whitenGain (reducedMass n) (difference n)) (difference n)
  have hframe : Tendsto frame atTop (nhds 1) :=
    tendsto_shearMatrix_whitenGain_axis_zero hmass hdifference hunsat
  have hmetric := tendsto_inv_scale_smul_mergeMetric_zero
    hmass hdifference hnormalized hunsat
  have hline := tendsto_inv_scale_smul_congruent_linePairForm
    hcenter hnormalized hframe
  have hquad := tendsto_inv_scale_smul_congruent_atomMatrix_zero
    hdifference hnormalized hframe
  have hdenominator := hleftWeight.add hrightWeight
  have hratio : Tendsto
      (fun n => rightWeight n / (leftWeight n + rightWeight n))
      atTop (nhds (rightWeightLimit / (leftWeightLimit + rightWeightLimit))) :=
    hrightWeight.div hdenominator hsum
  have hratioSq : Tendsto
      (fun n => (rightWeight n / (leftWeight n + rightWeight n))^2)
      atTop (nhds ((rightWeightLimit / (leftWeightLimit + rightWeightLimit))^2)) :=
    hratio.pow 2
  have htotal := hmetric.add ((hratio.smul hline).add (hratioSq.smul hquad))
  have htotal' : Tendsto
      (fun n => (commonScale n)⁻¹ • (1 - (frame n)ᵀ * frame n)
        + ((rightWeight n / (leftWeight n + rightWeight n)) •
            ((commonScale n)⁻¹ •
              ((frame n)ᵀ * linePairForm (center n) (difference n) * frame n))
          + (rightWeight n / (leftWeight n + rightWeight n))^2 •
            ((commonScale n)⁻¹ •
              ((frame n)ᵀ * atomMatrix (difference n) * frame n))))
      atTop (nhds
        ((rightWeightLimit / (leftWeightLimit + rightWeightLimit)) •
          linePairForm centerLimit differenceLimit)) := by
    simpa only [zero_add, smul_zero, add_zero] using htotal
  refine htotal'.congr' (Filter.Eventually.of_forall fun n => ?_)
  simp only [keptMergePerturbation, frame]
  module

/-- **THE DROPPED-COPY PERTURBATION LIMIT.** -/
theorem tendsto_inv_scale_smul_droppedMergePerturbation
    {commonScale : ℕ → ℝ}
    {leftWeight rightWeight : ℕ → ℝ}
    {leftWeightLimit rightWeightLimit : ℝ}
    (hleftWeight : Tendsto leftWeight atTop (nhds leftWeightLimit))
    (hrightWeight : Tendsto rightWeight atTop (nhds rightWeightLimit))
    (hsum : leftWeightLimit + rightWeightLimit ≠ 0)
    {reducedMass : ℕ → ℝ} {reducedMassLimit : ℝ}
    (hmass : Tendsto reducedMass atTop (nhds reducedMassLimit))
    {center : ℕ → Fin 3 → ℝ} {centerLimit : Fin 3 → ℝ}
    (hcenter : Tendsto center atTop (nhds centerLimit))
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    {differenceLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto
      (fun n => (commonScale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n => (commonScale n)⁻¹ •
        droppedMergePerturbation
          (shearMatrix (whitenGain (reducedMass n) (difference n))
            (difference n))
          (leftWeight n) (rightWeight n) (center n) (difference n))
      atTop (nhds
        ((-(leftWeightLimit / (leftWeightLimit + rightWeightLimit))) •
          linePairForm centerLimit differenceLimit)) := by
  let frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    shearMatrix (whitenGain (reducedMass n) (difference n)) (difference n)
  have hframe : Tendsto frame atTop (nhds 1) :=
    tendsto_shearMatrix_whitenGain_axis_zero hmass hdifference hunsat
  have hmetric := tendsto_inv_scale_smul_mergeMetric_zero
    hmass hdifference hnormalized hunsat
  have hline := tendsto_inv_scale_smul_congruent_linePairForm
    hcenter hnormalized hframe
  have hquad := tendsto_inv_scale_smul_congruent_atomMatrix_zero
    hdifference hnormalized hframe
  have hdenominator := hleftWeight.add hrightWeight
  have hratio : Tendsto
      (fun n => -(leftWeight n / (leftWeight n + rightWeight n)))
      atTop (nhds (-(leftWeightLimit / (leftWeightLimit + rightWeightLimit)))) :=
    (hleftWeight.div hdenominator hsum).neg
  have hratioSq : Tendsto
      (fun n => (-(leftWeight n / (leftWeight n + rightWeight n)))^2)
      atTop (nhds ((-(leftWeightLimit / (leftWeightLimit + rightWeightLimit)))^2)) :=
    hratio.pow 2
  have htotal := hmetric.add ((hratio.smul hline).add (hratioSq.smul hquad))
  have htotal' : Tendsto
      (fun n => (commonScale n)⁻¹ • (1 - (frame n)ᵀ * frame n)
        + ((-(leftWeight n / (leftWeight n + rightWeight n))) •
            ((commonScale n)⁻¹ •
              ((frame n)ᵀ * linePairForm (center n) (difference n) * frame n))
          + (-(leftWeight n / (leftWeight n + rightWeight n)))^2 •
            ((commonScale n)⁻¹ •
              ((frame n)ᵀ * atomMatrix (difference n) * frame n))))
      atTop (nhds
        ((-(leftWeightLimit / (leftWeightLimit + rightWeightLimit))) •
          linePairForm centerLimit differenceLimit)) := by
    simpa only [zero_add, smul_zero, add_zero] using htotal
  refine htotal'.congr' (Filter.Eventually.of_forall fun n => ?_)
  simp only [droppedMergePerturbation, frame]
  module

/-- Add any normalized perturbation limit to a known moving-base determinant
slope. -/
theorem tendsto_det_add_perturbation_div_scale
    (basePath perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {base : Matrix (Fin 3) (Fin 3) ℝ}
    (hbase : Tendsto basePath atTop (nhds base))
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin 3) (Fin 3) ℝ}
    (hperturbation : Tendsto
      (fun n => (scale n)⁻¹ • perturbation n) atTop (nhds direction))
    {baseSlope : ℝ}
    (hbaseSlope : Tendsto (fun n => (basePath n).det / scale n)
      atTop (nhds baseSlope)) :
    Tendsto (fun n => (basePath n + perturbation n).det / scale n)
      atTop (nhds (baseSlope + Matrix.trace (base.adjugate * direction))) := by
  let directionPath : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    (scale n)⁻¹ • perturbation n
  have hraw := tendsto_det_add_scaledDirection_div_scale
    basePath hbase directionPath hperturbation hscalePos hscale hbaseSlope
  refine hraw.congr' (Filter.Eventually.of_forall fun n => ?_)
  have hcancel : scale n * (scale n)⁻¹ = 1 :=
    mul_inv_cancel₀ (hscalePos n).ne'
  dsimp only [directionPath]
  rw [smul_smul, hcancel, one_smul]

end Gtz
