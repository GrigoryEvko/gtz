/-
# The uniform first-order limit of a corrected merge choice

The exact corrected-merge transport has three cases: restore the kept copy,
restore the dropped copy, or avoid the merged label.  This module gives all
three cases one first-order interface.  The two restored copies contribute
opposite line-pair forms with the true unequal weight fractions; the unsplit
case contributes zero.

This is the one-merge analytic input for the nested two-merge boundary.  It
matches the asymmetric four-corner kill exactly, without pretending that the
two copy coefficients have equal magnitude.
-/
import Gtz.Wave.NestedCorrectedMergeTieSign

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Filter Topology

/-- Magnitude of the kept-copy displacement from the weighted merge center. -/
noncomputable def mergeChoicePlusCoefficient (leftWeight rightWeight : ℝ) : ℝ :=
  rightWeight / (leftWeight + rightWeight)

/-- Magnitude of the dropped-copy displacement from the weighted merge center. -/
noncomputable def mergeChoiceMinusCoefficient (leftWeight rightWeight : ℝ) : ℝ :=
  leftWeight / (leftWeight + rightWeight)

/-- The signed coefficient selected by a kept/dropped Boolean choice. -/
noncomputable def mergeChoiceSignedCoefficient
    (chooseKept : Bool) (leftWeight rightWeight : ℝ) : ℝ :=
  if chooseKept then
    mergeChoicePlusCoefficient leftWeight rightWeight
  else
    -mergeChoiceMinusCoefficient leftWeight rightWeight

@[simp] theorem mergeChoiceSignedCoefficient_true (leftWeight rightWeight : ℝ) :
    mergeChoiceSignedCoefficient true leftWeight rightWeight
      = mergeChoicePlusCoefficient leftWeight rightWeight := by
  rfl

@[simp] theorem mergeChoiceSignedCoefficient_false (leftWeight rightWeight : ℝ) :
    mergeChoiceSignedCoefficient false leftWeight rightWeight
      = -mergeChoiceMinusCoefficient leftWeight rightWeight := by
  rfl

/-- Both restored-copy magnitudes are positive at positive limiting weights. -/
theorem mergeChoiceCoefficients_pos {leftWeight rightWeight : ℝ}
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    0 < mergeChoicePlusCoefficient leftWeight rightWeight
      ∧ 0 < mergeChoiceMinusCoefficient leftWeight rightWeight := by
  exact ⟨div_pos hright (add_pos hleft hright),
    div_pos hleft (add_pos hleft hright)⟩

/-- The two displacement magnitudes add exactly to one. -/
theorem mergeChoicePlus_add_minus_eq_one {leftWeight rightWeight : ℝ}
    (hsum : leftWeight + rightWeight ≠ 0) :
    mergeChoicePlusCoefficient leftWeight rightWeight
      + mergeChoiceMinusCoefficient leftWeight rightWeight = 1 := by
  rw [mergeChoicePlusCoefficient, mergeChoiceMinusCoefficient]
  field_simp [hsum]
  ring

/-- **THE UNIFORM MERGE-CHOICE PERTURBATION LIMIT.**  If the selected subset
contains the merged index, the normalized perturbation tends to the signed
line-pair form chosen by the restored copy.  If it avoids the merged index,
the normalized metric correction tends to zero. -/
theorem tendsto_inv_scale_smul_mergeChoicePerturbation
    {size : ℕ} (design : ℕ → WeightedDesign (size+1) 3)
    (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (chooseKept : Bool) (selected : Finset (Fin size))
    {commonScale : ℕ → ℝ}
    {leftWeightLimit rightWeightLimit : ℝ}
    (hleftWeight : Tendsto (fun n => (design n).weight keptLabel)
      atTop (nhds leftWeightLimit))
    (hrightWeight : Tendsto (fun n => (design n).weight dropLabel)
      atTop (nhds rightWeightLimit))
    (hsum : leftWeightLimit + rightWeightLimit ≠ 0)
    {reducedMassLimit : ℝ}
    (hmass : Tendsto
      (fun n => arbitraryMergeReducedMass (design n) keptLabel dropLabel)
      atTop (nhds reducedMassLimit))
    {centerLimit : Fin 3 → ℝ}
    (hcenter : Tendsto (fun n =>
      mergedAtom ((design n).weight keptLabel) ((design n).weight dropLabel)
        ((design n).atom keptLabel) ((design n).atom dropLabel))
      atTop (nhds centerLimit))
    (hdifference : Tendsto
      (fun n => (design n).atom keptLabel - (design n).atom dropLabel)
      atTop (nhds 0))
    {differenceLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto (fun n => (commonScale n)⁻¹ •
      ((design n).atom keptLabel - (design n).atom dropLabel))
      atTop (nhds differenceLimit))
    (hunsat : ∀ n,
      arbitraryMergeReducedMass (design n) keptLabel dropLabel
        * dotProduct ((design n).atom keptLabel - (design n).atom dropLabel)
          ((design n).atom keptLabel - (design n).atom dropLabel) < 1) :
    Tendsto (fun n => (commonScale n)⁻¹ •
        mergeChoicePerturbation (design n) keptLabel dropLabel keptIndex
          chooseKept selected)
      atTop (nhds
        (if keptIndex ∈ selected then
          mergeChoiceSignedCoefficient chooseKept leftWeightLimit rightWeightLimit •
            linePairForm centerLimit differenceLimit
        else 0)) := by
  by_cases hmem : keptIndex ∈ selected
  · cases chooseKept
    · have hlimit := tendsto_inv_scale_smul_droppedMergePerturbation
        hleftWeight hrightWeight hsum hmass hcenter hdifference hnormalized hunsat
      simpa only [mergeChoicePerturbation, hmem, if_pos, Bool.false_eq_true,
        if_false, arbitraryMergeWhitener, mergeChoiceSignedCoefficient_false,
        mergeChoiceMinusCoefficient] using hlimit
    · have hlimit := tendsto_inv_scale_smul_keptMergePerturbation
        hleftWeight hrightWeight hsum hmass hcenter hdifference hnormalized hunsat
      simpa only [mergeChoicePerturbation, hmem, if_pos,
        arbitraryMergeWhitener, mergeChoiceSignedCoefficient_true,
        mergeChoicePlusCoefficient] using hlimit
  · have hlimit := tendsto_inv_scale_smul_mergeMetric_zero
      hmass hdifference hnormalized hunsat
    simpa only [mergeChoicePerturbation, hmem, if_false, arbitraryMergeWhitener]
      using hlimit

/-- Conjugation by a frame tending to the identity preserves the normalized
limit of an arbitrary matrix perturbation. -/
theorem tendsto_inv_scale_smul_congruent_perturbation
    {commonScale : ℕ → ℝ}
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1))
    {perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    {perturbationLimit : Matrix (Fin 3) (Fin 3) ℝ}
    (hperturbation : Tendsto
      (fun n => (commonScale n)⁻¹ • perturbation n)
      atTop (nhds perturbationLimit)) :
    Tendsto (fun n => (commonScale n)⁻¹ •
        ((frame n)ᵀ * perturbation n * frame n))
      atTop (nhds perturbationLimit) := by
  have htranspose : Tendsto (fun n => (frame n)ᵀ) atTop (nhds 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.transpose_one] using
      (continuous_id.matrix_transpose.tendsto
        (1 : Matrix (Fin 3) (Fin 3) ℝ)).comp hframe
  have hleft : Tendsto
      (fun n => (frame n)ᵀ * ((commonScale n)⁻¹ • perturbation n))
      atTop (nhds perturbationLimit) := by
    have hmul := ((continuous_fst.matrix_mul continuous_snd).tendsto
      ((1 : Matrix (Fin 3) (Fin 3) ℝ), perturbationLimit)).comp
        (htranspose.prodMk_nhds hperturbation)
    simpa only [Function.comp_def, Matrix.one_mul] using hmul
  have hboth : Tendsto
      (fun n => ((frame n)ᵀ * ((commonScale n)⁻¹ • perturbation n)) * frame n)
      atTop (nhds perturbationLimit) := by
    have hmul := ((continuous_fst.matrix_mul continuous_snd).tendsto
      (perturbationLimit, (1 : Matrix (Fin 3) (Fin 3) ℝ))).comp
        (hleft.prodMk_nhds hframe)
    simpa only [Function.comp_def, Matrix.mul_one] using hmul
  refine hboth.congr' (Filter.Eventually.of_forall fun n => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The two perturbations in the exact nested-merge congruence add at first
order; the earlier perturbation may first be conjugated by the later
whitener. -/
theorem tendsto_inv_scale_smul_add_congruent_perturbations
    {commonScale : ℕ → ℝ}
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1))
    {firstPerturbation secondPerturbation :
      ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    {firstLimit secondLimit : Matrix (Fin 3) (Fin 3) ℝ}
    (hfirst : Tendsto
      (fun n => (commonScale n)⁻¹ • firstPerturbation n)
      atTop (nhds firstLimit))
    (hsecond : Tendsto
      (fun n => (commonScale n)⁻¹ • secondPerturbation n)
      atTop (nhds secondLimit)) :
    Tendsto (fun n => (commonScale n)⁻¹ •
        (secondPerturbation n
          + (frame n)ᵀ * firstPerturbation n * frame n))
      atTop (nhds (secondLimit + firstLimit)) := by
  have hcongruent := tendsto_inv_scale_smul_congruent_perturbation
    hframe hfirst
  have hsum := hsecond.add hcongruent
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
  change _ + _ = (commonScale n)⁻¹ •
    (secondPerturbation n + (frame n)ᵀ * firstPerturbation n * frame n)
  rw [smul_add]

end Gtz
