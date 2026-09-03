/-
# The flat-weight exclusion with no support hypothesis, and the count-five rung

`Gtz/Wave/FlatWeightExclusion.lean` kills a flat weight direction under ACTIVE FULL
SUPPORT: an annihilated block then lies inside the zero set of the direction, which
holds at most four triples, against the five annihilated blocks of the kernel floor.
This module removes that hypothesis.  The count-five rung follows, so the index ladder
starts at six.

## The three steps

**The chain is monotone.**  A block at the level after a step `s` is at the level after
every smaller step, because the level block at a smaller step is a convex combination of
the level block at zero and the level block at `s`
(`posSemidef_sub_smul_of_le_of_posSemidef_sub_smul`).  So the argmax families of the
perturbed cruxes GROW as the step shrinks.

**A repeat exists.**  Each of those families has at least five members (the kernel floor
at each perturbed crux) and at most twenty (the kernel ceiling).  Seventeen halvings of
the step bound cannot all give a strict increase, so two consecutive families agree
(`exists_eq_succ_of_monotone_of_card_le`).

**The repeat kills the direction.**  Fix such a pair `s < s'`.  At the perturbed crux at
step `s`, a block `T` of its argmax family carries a unit tight vector `w` with
`(M_T - s D_T) w = 0`, where `M_T` is the level block at the original crux and `D_T` is
the restricted diagonal of the direction.  `M_T` is positive semidefinite because `T` is
active at the original crux, and `M_T - s' D_T` is positive semidefinite because `T` is
active at step `s'` as well.  Then `w^T D_T w <= 0` from the larger step and
`w^T M_T w = s w^T D_T w <= 0` from the tightness, so `w^T M_T w = 0` and `M_T w = 0`,
and `D_T w = 0` follows (`mulVec_eq_zero_of_posSemidef_of_posSemidef_sub_smul`).  So the
direction vanishes at every atom where `w` does not.  At an atom where the direction does
NOT vanish every tight vector of the perturbed datum vanishes, and the assembly diagonal
there reads zero rather than one sixth.  A crux has no nonzero flat weight direction.

## What is here

* `chartLevelBlock` and `posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily`.
* `mulVec_eq_zero_of_posSemidef_of_posSemidef_sub_smul` --- the two-step kernel lemma.
* `perturbedArgmaxFamily` and its monotonicity in the step.
* `SixThreeCrux.flatWeightDirection_eq_zero` --- no support hypothesis.
* `SixThreeCrux.six_le_card_chartArgmaxFamily` --- UNCONDITIONAL.
* `isSixThreeActiveCountExcluded_five` and the fifteen-rung spine.
* `SixThreeCrux.levelBlock_le_smul_one` --- the level block sits below `1 - floor` times
  the identity, the upper bound a second-order certificate consumes.

## Vacuity

Every statement about `Gtz.SixThreeCrux` is vacuous if `Gtz.GtzWeighted 6 3` holds.  The
matrix lemmas and the family lemmas hold at every chart point.
-/
import Mathlib
import Gtz.Wave.FlatWeightExclusion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## The level block -/

section LevelBlock

variable {size rank : ℕ} [Nonempty (Fin rank)]

/-- **THE LEVEL BLOCK.**  The principal block of the chart gap, shifted down by the chart
objective.  A block is at the level exactly when this matrix is positive semidefinite. -/
noncomputable def chartLevelBlock (point : ChartPoint size rank) (selected : Finset (Fin size))
    (hcard : selected.card = rank) : Matrix (Fin rank) (Fin rank) ℝ :=
  (chartPointGap point).submatrix (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
    - chartObjective point • (1 : Matrix (Fin rank) (Fin rank) ℝ)

/-- The level block is symmetric. -/
theorem chartLevelBlock_transpose (point : ChartPoint size rank) (selected : Finset (Fin size))
    (hcard : selected.card = rank) :
    (chartLevelBlock point selected hcard)ᵀ = chartLevelBlock point selected hcard := by
  rw [chartLevelBlock, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_submatrix, chartPointGap_transpose]

/-- **THE ARGMAX FAMILY IS THE POSITIVE SEMIDEFINITE LEVEL BLOCKS.**  Membership is the
inequality `objective <= block value`, and that inequality is definiteness of the level
block. -/
theorem posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily (point : ChartPoint size rank)
    {selected : Finset (Fin size)} (hcard : selected.card = rank) :
    (chartLevelBlock point selected hcard).PosSemidef ↔ selected ∈ chartArgmaxFamily point := by
  rw [mem_chartArgmaxFamily_iff, chartBlockValue_chartConfig point hcard, chartLevelBlock,
    ← le_lambdaMinMat_iff_posSemidef_sub_smul_one _ (by
      rw [Matrix.transpose_submatrix, chartPointGap_transpose])]
  exact ⟨fun hle => ⟨hcard, hle⟩, fun hpair => hpair.2⟩

omit [Nonempty (Fin rank)] in
/-- The gap of a perturbed chart point, in closed form. -/
theorem chartPointGap_perturbedWeightChartPoint (point : ChartPoint size rank)
    (direction : Fin size → ℝ) (step : ℝ)
    (hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex)
    (hsum : ∑ atomIndex, direction atomIndex = 0) :
    chartPointGap (perturbedWeightChartPoint point direction step hnonneg hsum)
      = chartPointGap point - step • Matrix.diagonal direction := by
  rw [chartPointGap, chartPointGap]
  exact chartPointGap_perturbedWeight point.chart point.weight direction step

/-- **THE LEVEL BLOCK OF A PERTURBED POINT**, when the objective is unchanged: the
original level block minus the step times the restricted diagonal. -/
theorem chartLevelBlock_perturbedWeightChartPoint (point : ChartPoint size rank)
    (direction : Fin size → ℝ) (step : ℝ)
    (hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    {selected : Finset (Fin size)} (hcard : selected.card = rank)
    (hvalue : chartObjective (perturbedWeightChartPoint point direction step hnonneg hsum)
      = chartObjective point) :
    chartLevelBlock (perturbedWeightChartPoint point direction step hnonneg hsum) selected hcard
      = chartLevelBlock point selected hcard
        - step • (Matrix.diagonal direction).submatrix (selected.orderEmbOfFin hcard)
            (selected.orderEmbOfFin hcard) := by
  ext rowIndex colIndex
  rw [chartLevelBlock, chartLevelBlock, hvalue,
    chartPointGap_perturbedWeightChartPoint point direction step hnonneg hsum]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
  ring

end LevelBlock

/-! ## The two-step kernel lemma -/

section TwoStep

variable {dim : ℕ}

/-- The sum of two positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_add_of_posSemidef {first second : Matrix (Fin dim) (Fin dim) ℝ}
    (hfirst : first.PosSemidef) (hsecond : second.PosSemidef) : (first + second).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hfirst.isHermitian.add hsecond.isHermitian,
    fun probe => ?_⟩
  have hfirstForm := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hfirst).2 probe
  have hsecondForm := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsecond).2 probe
  rw [star_trivial] at hfirstForm hsecondForm ⊢
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- A nonnegative multiple of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_smul_of_posSemidef {target : Matrix (Fin dim) (Fin dim) ℝ}
    (htarget : target.PosSemidef) {scale : ℝ} (hscale : 0 ≤ scale) :
    (scale • target).PosSemidef := by
  have htranspose : targetᵀ = target := by
    have hhermitian := htarget.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hhermitian
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_transpose_eq (by
    rw [Matrix.transpose_smul, htranspose]), fun probe => ?_⟩
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp htarget).2 probe
  rw [star_trivial] at hform ⊢
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hscale hform

/-- **THE LEVEL SET IS AN INTERVAL IN THE STEP.**  A definite level block at a step stays
definite at every smaller nonnegative step, because the smaller step reads a convex
combination of the two ends. -/
theorem posSemidef_sub_smul_of_le_of_posSemidef_sub_smul
    {target perturbation : Matrix (Fin dim) (Fin dim) ℝ} (htarget : target.PosSemidef)
    {step smallStep : ℝ} (hstepPos : 0 < step) (hsmallNonneg : 0 ≤ smallStep)
    (hsmallLe : smallStep ≤ step) (hstep : (target - step • perturbation).PosSemidef) :
    (target - smallStep • perturbation).PosSemidef := by
  have hratio : (0 : ℝ) ≤ smallStep / step := div_nonneg hsmallNonneg hstepPos.le
  have hcomplement : 0 ≤ 1 - smallStep / step := by
    rw [sub_nonneg, div_le_one hstepPos]
    exact hsmallLe
  have hcombination : target - smallStep • perturbation
      = (1 - smallStep / step) • target + (smallStep / step) • (target - step • perturbation) := by
    rw [smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ (ne_of_gt hstepPos)]
    abel
  rw [hcombination]
  exact posSemidef_add_of_posSemidef (posSemidef_smul_of_posSemidef htarget hcomplement)
    (posSemidef_smul_of_posSemidef hstep hratio)

/-- **THE TWO-STEP KERNEL LEMMA.**  A positive semidefinite matrix, a perturbation that
keeps it positive semidefinite at a LARGER step, and a vector in the kernel at the smaller
step.  Then the perturbation annihilates that vector, and so does the matrix.

The larger step forces `w^T D w <= 0`, the kernel at the smaller step turns that into
`w^T M w <= 0`, and definiteness closes the sign.  This is what replaces the full-support
hypothesis of `Gtz/Wave/FlatWeightExclusion.lean`. -/
theorem mulVec_eq_zero_of_posSemidef_of_posSemidef_sub_smul
    {target perturbation : Matrix (Fin dim) (Fin dim) ℝ} (htarget : target.PosSemidef)
    {step largerStep : ℝ} (hstepPos : 0 < step) (hlarger : step < largerStep)
    (hlargerPosSemidef : (target - largerStep • perturbation).PosSemidef)
    {vec : Fin dim → ℝ} (hkernel : (target - step • perturbation) *ᵥ vec = 0) :
    target *ᵥ vec = 0 ∧ perturbation *ᵥ vec = 0 := by
  set targetForm : ℝ := vec ⬝ᵥ (target *ᵥ vec) with htargetForm
  set perturbForm : ℝ := vec ⬝ᵥ (perturbation *ᵥ vec) with hperturbForm
  have hexpand : ∀ scale : ℝ, vec ⬝ᵥ ((target - scale • perturbation) *ᵥ vec)
      = targetForm - scale * perturbForm := by
    intro scale
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      htargetForm, hperturbForm]
  have hkernelForm : targetForm - step * perturbForm = 0 := by
    rw [← hexpand step, hkernel, dotProduct_zero]
  have hlargerForm : 0 ≤ targetForm - largerStep * perturbForm := by
    have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlargerPosSemidef).2 vec
    rw [star_trivial, hexpand largerStep] at hform
    exact hform
  have hperturbNonpos : perturbForm ≤ 0 := by nlinarith
  have hTargetNonneg : 0 ≤ targetForm := by
    have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp htarget).2 vec
    rw [star_trivial, ← htargetForm] at hform
    exact hform
  have hTargetZero : targetForm = 0 := by nlinarith
  have hTargetKernel : target *ᵥ vec = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_zero htarget hTargetZero
  refine ⟨hTargetKernel, ?_⟩
  have hstepMul : step • (perturbation *ᵥ vec) = 0 := by
    have hsplit : (target - step • perturbation) *ᵥ vec
        = target *ᵥ vec - step • (perturbation *ᵥ vec) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hsplit, hTargetKernel, zero_sub, neg_eq_zero] at hkernel
    exact hkernel
  exact (smul_eq_zero.mp hstepMul).resolve_left (ne_of_gt hstepPos)

end TwoStep

/-! ## The perturbed argmax family -/

section PerturbedFamily

open Classical in
/-- **THE ARGMAX FAMILY AFTER A WEIGHT STEP**, as a function of the step alone.  The
junk branch is never used at a feasible step. -/
noncomputable def perturbedArgmaxFamily (point : ChartPoint 6 3) (direction : Fin 6 → ℝ)
    (hsum : ∑ atomIndex, direction atomIndex = 0) (step : ℝ) : Finset (Finset (Fin 6)) :=
  if hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex then
    chartArgmaxFamily (perturbedWeightChartPoint point direction step hnonneg hsum)
  else ∅

/-- At a feasible step the family is the argmax family of the perturbed point. -/
theorem perturbedArgmaxFamily_of_nonneg (point : ChartPoint 6 3) (direction : Fin 6 → ℝ)
    (hsum : ∑ atomIndex, direction atomIndex = 0) (step : ℝ)
    (hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex) :
    perturbedArgmaxFamily point direction hsum step
      = chartArgmaxFamily (perturbedWeightChartPoint point direction step hnonneg hsum) := by
  rw [perturbedArgmaxFamily, dif_pos hnonneg]

/-- **AN ADMISSIBLE STEP.**  The two conditions the weight-slice machinery asks of a step:
the weights stay strictly positive, and no inactive block spends its own gap.  At a chart
point with strictly positive weights every small enough step is admissible
(`Gtz.exists_pos_stepBound_forall_lt`). -/
def IsAdmissibleWeightStep (point : ChartPoint 6 3) (direction : Fin 6 → ℝ)
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ)) (step : ℝ) : Prop :=
  (∀ atomIndex : Fin 6, 0 < point.weight atomIndex + step * direction atomIndex)
  ∧ ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      selected ∉ chartArgmaxFamily point →
        chartBlockValue 3 ((point.chart, point.weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected - chartObjective point
          < step * (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
              (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
                *ᵥ tightVec selected))

/-- Every step below the bound of `Gtz.exists_pos_stepBound_forall_lt` is admissible. -/
theorem exists_pos_stepBound_isAdmissibleWeightStep (point : ChartPoint 6 3)
    (hweightPos : ∀ atomIndex : Fin 6, 0 < point.weight atomIndex)
    (direction : Fin 6 → ℝ) (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1) :
    ∃ stepBound : ℝ, 0 < stepBound ∧ ∀ step : ℝ, 0 < step → step < stepBound →
      IsAdmissibleWeightStep point direction tightVec step := by
  obtain ⟨stepBound, hboundPos, hsteps⟩ :=
    exists_pos_stepBound_forall_lt point hweightPos direction tightVec hunit
  exact ⟨stepBound, hboundPos, fun step hstepPos hstepLt => hsteps step hstepPos hstepLt⟩

/-- The weights stay nonnegative at an admissible step. -/
theorem nonneg_of_isAdmissibleWeightStep {point : ChartPoint 6 3} {direction : Fin 6 → ℝ}
    {tightVec : Finset (Fin 6) → (Fin 3 → ℝ)} {step : ℝ}
    (hadmissible : IsAdmissibleWeightStep point direction tightVec step) :
    ∀ atomIndex : Fin 6, 0 ≤ point.weight atomIndex + step * direction atomIndex :=
  fun atomIndex => (hadmissible.1 atomIndex).le

end PerturbedFamily

/-! ## The chain of perturbed cruxes -/

namespace SixThreeCrux

variable (crux : SixThreeCrux)

/-- The objective of the perturbed point at an admissible step along a flat direction. -/
theorem chartObjective_perturbedArgmax_eq (direction : Fin 6 → ℝ)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      (chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected • tightVec selected)
    (hflat : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) →
        tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected) = 0)
    {step : ℝ} (hadmissible : IsAdmissibleWeightStep (chartPointOfDesign crux.design) direction
      tightVec step) :
    chartObjective (perturbedWeightChartPoint (chartPointOfDesign crux.design) direction step
        (nonneg_of_isAdmissibleWeightStep hadmissible) hsum)
      = chartObjective (chartPointOfDesign crux.design) :=
  crux.chartObjective_perturbedWeight_eq_of_flat direction step
    (nonneg_of_isAdmissibleWeightStep hadmissible) hsum tightVec hunit hEigen hflat
    hadmissible.2

/-- **THE PERTURBED FAMILY GROWS AS THE STEP SHRINKS.**  A block at the level after the
larger step is at the level after the smaller one, by the convex-combination lemma. -/
theorem perturbedArgmaxFamily_subset_of_le (direction : Fin 6 → ℝ)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      (chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected • tightVec selected)
    (hflat : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) →
        tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected) = 0)
    {smallStep largeStep : ℝ} (hsmallPos : 0 < smallStep) (hle : smallStep ≤ largeStep)
    (hsmall : IsAdmissibleWeightStep (chartPointOfDesign crux.design) direction tightVec
      smallStep)
    (hlarge : IsAdmissibleWeightStep (chartPointOfDesign crux.design) direction tightVec
      largeStep) :
    perturbedArgmaxFamily (chartPointOfDesign crux.design) direction hsum largeStep
      ⊆ perturbedArgmaxFamily (chartPointOfDesign crux.design) direction hsum smallStep := by
  have hlargePos : 0 < largeStep := lt_of_lt_of_le hsmallPos hle
  have hsmallValue := crux.chartObjective_perturbedArgmax_eq direction hsum tightVec hunit hEigen
    hflat hsmall
  have hlargeValue := crux.chartObjective_perturbedArgmax_eq direction hsum tightVec hunit hEigen
    hflat hlarge
  rw [perturbedArgmaxFamily_of_nonneg _ _ _ _ (nonneg_of_isAdmissibleWeightStep hlarge),
    perturbedArgmaxFamily_of_nonneg _ _ _ _ (nonneg_of_isAdmissibleWeightStep hsmall)]
  intro selected hmem
  have hcard : selected.card = 3 := ((mem_chartArgmaxFamily_iff _ selected).mp hmem).1
  have hactive : selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) :=
    chartArgmaxFamily_perturbedWeight_subset_annihilated _ direction (ne_of_gt hlargePos)
      (nonneg_of_isAdmissibleWeightStep hlarge) hsum tightVec hunit hEigen hflat hlarge.2
      hlargeValue hmem |> annihilatedArgmaxFamily_subset _ direction tightVec
  have horiginal : (chartLevelBlock (chartPointOfDesign crux.design) selected hcard).PosSemidef :=
    (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily _ hcard).mpr hactive
  have hlargeBlock := (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily _ hcard).mpr hmem
  rw [chartLevelBlock_perturbedWeightChartPoint _ direction largeStep _ hsum hcard hlargeValue]
    at hlargeBlock
  refine (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily _ hcard).mp ?_
  rw [chartLevelBlock_perturbedWeightChartPoint _ direction smallStep _ hsum hcard hsmallValue]
  exact posSemidef_sub_smul_of_le_of_posSemidef_sub_smul horiginal hlargePos hsmallPos.le hle
    hlargeBlock

/-- Each perturbed family has at least five members: it is the argmax family of a crux. -/
theorem five_le_card_perturbedArgmaxFamily (direction : Fin 6 → ℝ)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      (chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected • tightVec selected)
    (hflat : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) →
        tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected) = 0)
    {step : ℝ}
    (hadmissible : IsAdmissibleWeightStep (chartPointOfDesign crux.design) direction tightVec
      step) :
    5 ≤ (perturbedArgmaxFamily (chartPointOfDesign crux.design) direction hsum step).card := by
  obtain ⟨perturbed, hperturbed⟩ := crux.exists_perturbed_of_flat direction
    (nonneg_of_isAdmissibleWeightStep hadmissible) hsum hadmissible.1 tightVec hunit hEigen hflat
    hadmissible.2
  have hfloor := perturbed.five_le_card_chartArgmaxFamily
  rw [hperturbed,
    ← perturbedArgmaxFamily_of_nonneg _ direction hsum step
      (nonneg_of_isAdmissibleWeightStep hadmissible)] at hfloor
  exact hfloor

/-- Each perturbed family has at most twenty members, by the kernel ceiling at the
perturbed crux. -/
theorem card_perturbedArgmaxFamily_le_twenty (direction : Fin 6 → ℝ)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      (chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected • tightVec selected)
    (hflat : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) →
        tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected) = 0)
    {step : ℝ}
    (hadmissible : IsAdmissibleWeightStep (chartPointOfDesign crux.design) direction tightVec
      step) :
    (perturbedArgmaxFamily (chartPointOfDesign crux.design) direction hsum step).card ≤ 20 := by
  obtain ⟨perturbed, hperturbed⟩ := crux.exists_perturbed_of_flat direction
    (nonneg_of_isAdmissibleWeightStep hadmissible) hsum hadmissible.1 tightVec hunit hEigen hflat
    hadmissible.2
  have hceiling := perturbed.card_chartArgmaxFamily_le_twenty
  rw [hperturbed,
    ← perturbedArgmaxFamily_of_nonneg _ direction hsum step
      (nonneg_of_isAdmissibleWeightStep hadmissible)] at hceiling
  exact hceiling

end SixThreeCrux

/-! ## The pigeonhole -/

section Pigeonhole

variable {alpha : Type*} [DecidableEq alpha]

omit [DecidableEq alpha] in
/-- A strictly larger step of a monotone family of finite sets raises the count. -/
theorem card_add_le_card_of_forall_ne (family : ℕ → Finset alpha)
    (hmono : ∀ index : ℕ, family index ⊆ family (index + 1)) (count : ℕ)
    (hne : ∀ index : ℕ, index < count → family index ≠ family (index + 1)) :
    (family 0).card + count ≤ (family count).card := by
  induction count with
  | zero => simp
  | succ previous hprevious =>
      have hstep : (family previous).card < (family (previous + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hmono previous, hne previous (by omega)⟩)
      have hearlier := hprevious fun index hindex => hne index (by omega)
      omega

/-- **THE PIGEONHOLE.**  A monotone family of finite sets, bounded in size, repeats: with
a base count `base`, a ceiling `bound` and `bound < base + count` steps, two consecutive
members agree. -/
theorem exists_eq_succ_of_monotone_of_card_le (family : ℕ → Finset alpha)
    (hmono : ∀ index : ℕ, family index ⊆ family (index + 1)) {base bound count : ℕ}
    (hbase : base ≤ (family 0).card) (hbound : (family count).card ≤ bound)
    (hcount : bound < base + count) :
    ∃ index < count, family index = family (index + 1) := by
  by_contra hcontra
  push Not at hcontra
  have hgrow := card_add_le_card_of_forall_ne family hmono count fun index hindex =>
    hcontra index hindex
  omega

end Pigeonhole

/-! ## The kill -/

namespace SixThreeCrux

variable (crux : SixThreeCrux)

/-- **NO NONZERO FLAT WEIGHT DIRECTION AT A CRUX**, with NO support hypothesis.

A flat direction gives a chain of perturbed cruxes whose argmax families grow as the step
shrinks.  Seventeen halvings of the step bound force two consecutive families to agree, so
some block stays at the level at a strictly larger step.  The two-step kernel lemma then
makes the restricted diagonal annihilate that block's tight vector at the smaller step.
At an atom where the direction does not vanish every such tight vector vanishes, and the
assembly diagonal of the perturbed crux reads zero rather than one sixth. -/
theorem flatWeightDirection_eq_zero (direction : Fin 6 → ℝ)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      (chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected • tightVec selected)
    (hflat : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) →
        tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected) = 0) :
    direction = 0 := by
  classical
  by_contra hnonzero
  obtain ⟨badAtom, hbadAtom⟩ := Function.ne_iff.mp hnonzero
  simp only [Pi.zero_apply] at hbadAtom
  obtain ⟨stepBound, hboundPos, hadmissible⟩ :=
    exists_pos_stepBound_isAdmissibleWeightStep (chartPointOfDesign crux.design) crux.weight_pos
      direction tightVec hunit
  have hstepPos : ∀ index : ℕ, 0 < stepBound / 2 ^ (index + 1) := by
    intro index
    positivity
  have hstepLt : ∀ index : ℕ, stepBound / 2 ^ (index + 1) < stepBound := by
    intro index
    have hpow : (1 : ℝ) < 2 ^ (index + 1) :=
      one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero index)
    exact div_lt_self hboundPos hpow
  have hstepAdmissible : ∀ index : ℕ, IsAdmissibleWeightStep (chartPointOfDesign crux.design)
      direction tightVec (stepBound / 2 ^ (index + 1)) :=
    fun index => hadmissible _ (hstepPos index) (hstepLt index)
  have hstepAnti : ∀ index : ℕ,
      stepBound / 2 ^ (index + 1 + 1) < stepBound / 2 ^ (index + 1) := by
    intro index
    have hpow : (0 : ℝ) < 2 ^ (index + 1) := by positivity
    have hgrow : (2 : ℝ) ^ (index + 1) < 2 ^ (index + 1 + 1) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact div_lt_div_of_pos_left hboundPos hpow hgrow
  have hmono : ∀ index : ℕ,
      perturbedArgmaxFamily (chartPointOfDesign crux.design) direction hsum
          (stepBound / 2 ^ (index + 1))
        ⊆ perturbedArgmaxFamily (chartPointOfDesign crux.design) direction hsum
            (stepBound / 2 ^ (index + 1 + 1)) :=
    fun index => crux.perturbedArgmaxFamily_subset_of_le direction hsum tightVec hunit hEigen
      hflat (hstepPos (index + 1)) (hstepAnti index).le (hstepAdmissible (index + 1))
      (hstepAdmissible index)
  obtain ⟨index, hindexLt, hrepeat⟩ :=
    exists_eq_succ_of_monotone_of_card_le
      (fun index : ℕ => perturbedArgmaxFamily (chartPointOfDesign crux.design) direction hsum
        (stepBound / 2 ^ (index + 1)))
      hmono (base := 5) (bound := 20) (count := 16)
      (crux.five_le_card_perturbedArgmaxFamily direction hsum tightVec hunit hEigen hflat
        (hstepAdmissible 0))
      (crux.card_perturbedArgmaxFamily_le_twenty direction hsum tightVec hunit hEigen hflat
        (hstepAdmissible 16))
      (by omega)
  have hsmallPos : 0 < stepBound / 2 ^ (index + 1 + 1) := hstepPos (index + 1)
  have hsmallLt : stepBound / 2 ^ (index + 1 + 1) < stepBound / 2 ^ (index + 1) := hstepAnti index
  have hsmallAdmissible := hstepAdmissible (index + 1)
  have hlargeAdmissible := hstepAdmissible index
  have hsmallValue := crux.chartObjective_perturbedArgmax_eq direction hsum tightVec hunit hEigen
    hflat hsmallAdmissible
  have hlargeValue := crux.chartObjective_perturbedArgmax_eq direction hsum tightVec hunit hEigen
    hflat hlargeAdmissible
  obtain ⟨perturbed, hperturbed⟩ := crux.exists_perturbed_of_flat direction
    (nonneg_of_isAdmissibleWeightStep hsmallAdmissible) hsum hsmallAdmissible.1 tightVec hunit
    hEigen hflat hsmallAdmissible.2
  obtain ⟨perturbedVec, hperturbedUnit, hperturbedEigen⟩ :=
    exists_unit_chartBlockEigenvectorFamily (chartPointOfDesign perturbed.design)
  obtain ⟨multiplier, hassembly⟩ :=
    perturbed.exists_multiplier_assembly_totalEigenSquareRow perturbedVec hperturbedUnit
      hperturbedEigen
  have hrow : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign perturbed.design),
      totalEigenSquareRow perturbedVec selected badAtom = 0 := by
    intro selected hmem
    have hcard : selected.card = 3 := ((mem_chartArgmaxFamily_iff _ selected).mp hmem).1
    have hmemSmall : selected ∈ perturbedArgmaxFamily (chartPointOfDesign crux.design) direction
        hsum (stepBound / 2 ^ (index + 1 + 1)) := by
      rw [perturbedArgmaxFamily_of_nonneg (chartPointOfDesign crux.design) direction hsum
        (stepBound / 2 ^ (index + 1 + 1)) (nonneg_of_isAdmissibleWeightStep hsmallAdmissible),
        ← hperturbed]
      exact hmem
    have hmemLarge : selected ∈ perturbedArgmaxFamily (chartPointOfDesign crux.design) direction
        hsum (stepBound / 2 ^ (index + 1)) := by
      rw [hrepeat]
      exact hmemSmall
    have hactive : selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) := by
      have hstep := chartArgmaxFamily_perturbedWeight_subset_annihilated
        (chartPointOfDesign crux.design) direction (ne_of_gt hsmallPos)
        (nonneg_of_isAdmissibleWeightStep hsmallAdmissible) hsum tightVec hunit hEigen hflat
        hsmallAdmissible.2 hsmallValue
        (by
          rw [← perturbedArgmaxFamily_of_nonneg (chartPointOfDesign crux.design) direction hsum
            (stepBound / 2 ^ (index + 1 + 1))
            (nonneg_of_isAdmissibleWeightStep hsmallAdmissible)]
          exact hmemSmall)
      exact annihilatedArgmaxFamily_subset (chartPointOfDesign crux.design) direction tightVec
        hstep
    have horiginal :
        (chartLevelBlock (chartPointOfDesign crux.design) selected hcard).PosSemidef :=
      (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily _ hcard).mpr hactive
    have hlargeBlock : (chartLevelBlock (chartPointOfDesign crux.design) selected hcard
        - (stepBound / 2 ^ (index + 1)) •
            (Matrix.diagonal direction).submatrix (selected.orderEmbOfFin hcard)
              (selected.orderEmbOfFin hcard)).PosSemidef := by
      have hpsd := (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily
        (perturbedWeightChartPoint (chartPointOfDesign crux.design) direction
          (stepBound / 2 ^ (index + 1))
          (nonneg_of_isAdmissibleWeightStep hlargeAdmissible) hsum) hcard).mpr
        (by
          rw [← perturbedArgmaxFamily_of_nonneg (chartPointOfDesign crux.design) direction hsum
            (stepBound / 2 ^ (index + 1))
            (nonneg_of_isAdmissibleWeightStep hlargeAdmissible)]
          exact hmemLarge)
      rwa [chartLevelBlock_perturbedWeightChartPoint (chartPointOfDesign crux.design) direction
        (stepBound / 2 ^ (index + 1)) _ hsum hcard hlargeValue] at hpsd
    have hkernel : (chartLevelBlock (chartPointOfDesign crux.design) selected hcard
        - (stepBound / 2 ^ (index + 1 + 1)) •
            (Matrix.diagonal direction).submatrix (selected.orderEmbOfFin hcard)
              (selected.orderEmbOfFin hcard)) *ᵥ perturbedVec selected = 0 := by
      have hvalueBlock : chartBlockValue 3 (((chartPointOfDesign perturbed.design).chart,
          (chartPointOfDesign perturbed.design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ))
            selected = chartObjective (chartPointOfDesign perturbed.design) :=
        le_antisymm (chartBlockValue_le_chartObjective _ hcard)
          ((mem_chartArgmaxFamily_iff _ selected).mp hmem).2
      have hlevel : chartLevelBlock (chartPointOfDesign perturbed.design) selected hcard
          *ᵥ perturbedVec selected = 0 := by
        rw [chartLevelBlock, Matrix.sub_mulVec, hperturbedEigen selected hcard, hvalueBlock,
          Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
      rw [hperturbed, chartLevelBlock_perturbedWeightChartPoint (chartPointOfDesign crux.design)
        direction (stepBound / 2 ^ (index + 1 + 1)) _ hsum hcard hsmallValue] at hlevel
      exact hlevel
    obtain ⟨-, hannihilated⟩ := mulVec_eq_zero_of_posSemidef_of_posSemidef_sub_smul horiginal
      hsmallPos hsmallLt hlargeBlock hkernel
    rw [totalEigenSquareRow_of_card perturbedVec hcard, eigenSquareRow]
    refine Finset.sum_eq_zero fun blockIndex _ => ?_
    by_cases hhit : selected.orderEmbOfFin hcard blockIndex = badAtom
    · rw [if_pos hhit]
      have hentry := congrFun hannihilated blockIndex
      rw [submatrix_diagonal_orderEmbOfFin, Matrix.mulVec_diagonal, Pi.zero_apply, hhit] at hentry
      have hzero : perturbedVec selected blockIndex = 0 :=
        (mul_eq_zero.mp hentry).resolve_left hbadAtom
      rw [hzero]
      ring
    · rw [if_neg hhit]
  have hcontradiction := hassembly badAtom
  rw [Finset.sum_eq_zero fun selected hmem => by rw [hrow selected hmem, mul_zero]]
    at hcontradiction
  norm_num at hcontradiction

/-- **SIX ACTIVE BLOCKS AT A CRUX, WITH NO HYPOTHESIS.**  With at most five argmax blocks
the eigen-square rows leave a nonzero common annihilator, and the assembly diagonal makes
that annihilator sum to zero.  It is then a nonzero flat weight direction, and there is
none. -/
theorem six_le_card_chartArgmaxFamily :
    6 ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  classical
  obtain ⟨tightVec, hunit, hEigen⟩ :=
    exists_unit_chartBlockEigenvectorFamily (chartPointOfDesign crux.design)
  set family := chartArgmaxFamily (chartPointOfDesign crux.design) with hfamily
  by_contra hcontra
  have hlt : family.card < 6 := by omega
  obtain ⟨multiplier, hassembly⟩ :=
    crux.exists_multiplier_assembly_totalEigenSquareRow tightVec hunit hEigen
  obtain ⟨direction, hnonzero, hflatRows⟩ :=
    exists_ne_zero_forall_dotProduct_eq_zero_of_card_lt
      (fun label : Fin family.card =>
        totalEigenSquareRow tightVec (family.equivFin.symm label : Finset (Fin 6)))
      hlt
  have hrows : ∀ selected ∈ family, totalEigenSquareRow tightVec selected ⬝ᵥ direction = 0 := by
    intro selected hmem
    have hlabel := hflatRows (family.equivFin ⟨selected, hmem⟩)
    simpa using hlabel
  have hsum : ∑ atomIndex, direction atomIndex = 0 := by
    have hexpand : ∀ atomIndex : Fin 6, direction atomIndex
        = 6 * ∑ selected ∈ family,
            multiplier selected * totalEigenSquareRow tightVec selected atomIndex
              * direction atomIndex := by
      intro atomIndex
      rw [← Finset.sum_mul, hassembly atomIndex]
      push_cast
      ring
    calc ∑ atomIndex, direction atomIndex
        = ∑ atomIndex, 6 * ∑ selected ∈ family,
            multiplier selected * totalEigenSquareRow tightVec selected atomIndex
              * direction atomIndex :=
          Finset.sum_congr rfl fun atomIndex _ => hexpand atomIndex
      _ = 6 * ∑ selected ∈ family,
            multiplier selected * (totalEigenSquareRow tightVec selected ⬝ᵥ direction) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun selected _ => ?_
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun atomIndex _ => ?_
          ring
      _ = 0 := by
          rw [Finset.sum_eq_zero fun selected hmem => by rw [hrows selected hmem, mul_zero],
            mul_zero]
  refine hnonzero (crux.flatWeightDirection_eq_zero direction hsum tightVec hunit hEigen
    fun selected hcard hmem => ?_)
  rw [← eigenSquareRow_dotProduct selected hcard (tightVec selected) direction,
    ← totalEigenSquareRow_of_card tightVec hcard]
  exact hrows selected hmem

/-- **THE EIGEN-SQUARE ROWS HAVE NO COMMON ANNIHILATOR OF SUM ZERO.**  The remark form of
the exclusion: the rows of a crux, together with the constant vector, span the whole
weight space. -/
theorem eigenSquareRow_annihilator_eq_zero
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      (chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected • tightVec selected)
    (direction : Fin 6 → ℝ) (hsum : ∑ atomIndex, direction atomIndex = 0)
    (hrows : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      totalEigenSquareRow tightVec selected ⬝ᵥ direction = 0) :
    direction = 0 := by
  refine crux.flatWeightDirection_eq_zero direction hsum tightVec hunit hEigen
    fun selected hcard hmem => ?_
  rw [← eigenSquareRow_dotProduct selected hcard (tightVec selected) direction,
    ← totalEigenSquareRow_of_card tightVec hcard]
  exact hrows selected hmem

/-- **THE NARROWED WINDOW.**  The active count of a counterexample lies in `[6, 20]`. -/
theorem card_chartArgmaxFamily_mem_sixWindow :
    6 ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card
      ∧ (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 20 :=
  ⟨crux.six_le_card_chartArgmaxFamily, crux.card_chartArgmaxFamily_le_twenty⟩

end SixThreeCrux

/-! ## The count-five rung and the shorter spine -/

/-- **THE FIFTH RUNG, UNCONDITIONAL.**  No counterexample has exactly five active
blocks. -/
theorem isSixThreeActiveCountExcluded_five : IsSixThreeActiveCountExcluded 5 := by
  intro crux hcard
  have hfloor := crux.six_le_card_chartArgmaxFamily
  omega

/-- Every count below six is excluded outright. -/
theorem isSixThreeActiveCountExcluded_of_lt_six (count : ℕ) (hcount : count < 6) :
    IsSixThreeActiveCountExcluded count := by
  intro crux hequal
  have hfloor := crux.six_le_card_chartArgmaxFamily
  omega

/-- Excluding the fifteen counts `6, ..., 20` leaves a counterexample with nowhere to
sit. -/
theorem false_of_sixThreeCrux_of_forall_isSixThreeActiveCountExcluded_six_to_twenty
    (hladder : ∀ count : ℕ, 6 ≤ count → count ≤ 20 → IsSixThreeActiveCountExcluded count)
    (crux : SixThreeCrux) : False := by
  obtain ⟨hfloor, hceiling⟩ := crux.card_chartArgmaxFamily_mem_sixWindow
  exact hladder (chartArgmaxFamily (chartPointOfDesign crux.design)).card hfloor hceiling
    crux rfl

/-- **THE SPINE, ONE RUNG SHORTER AGAIN.**  Fifteen rungs `6, ..., 20` prove the cell. -/
theorem gtzWeighted_six_three_of_forall_isSixThreeActiveCountExcluded_six_to_twenty
    (hladder : ∀ count : ℕ, 6 ≤ count → count ≤ 20 → IsSixThreeActiveCountExcluded count) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_isEmpty_sixThreeCrux
    ⟨false_of_sixThreeCrux_of_forall_isSixThreeActiveCountExcluded_six_to_twenty hladder⟩

/-- The fifteen rungs are still jointly EQUIVALENT to the cell, so the shorter list is
lossless. -/
theorem forall_isSixThreeActiveCountExcluded_six_to_twenty_iff_gtzWeighted_six_three :
    (∀ count : ℕ, 6 ≤ count → count ≤ 20 → IsSixThreeActiveCountExcluded count)
      ↔ GtzWeighted 6 3 := by
  constructor
  · exact gtzWeighted_six_three_of_forall_isSixThreeActiveCountExcluded_six_to_twenty
  · intro hcell count _ _ crux
    exact absurd hcell (not_gtzWeighted_six_three_of_sixThreeCrux crux)

/-! ## The upper bound on a level block -/

/-- **A PRINCIPAL BLOCK OF A CHART SITS BELOW THE IDENTITY.**  The chart is a symmetric
idempotent, so `1 - chart` is positive semidefinite, and a principal submatrix of a
positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_one_sub_chart_submatrix {size rank : ℕ} (point : ChartPoint size rank)
    {selected : Finset (Fin size)} (hcard : selected.card = rank) :
    ((1 : Matrix (Fin rank) (Fin rank) ℝ)
      - point.chart.submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard)).PosSemidef := by
  have hcomplement : ((1 : Matrix (Fin size) (Fin size) ℝ) - point.chart).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_transpose_eq (by
      rw [Matrix.transpose_sub, Matrix.transpose_one, point.isSymmetric]), fun probe => ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg]
    exact dotProduct_mulVec_le_self_of_symmetricIdempotent point.isSymmetric point.isIdempotent
      probe
  have hsub := hcomplement.submatrix (selected.orderEmbOfFin hcard)
  have hentry : ((1 : Matrix (Fin size) (Fin size) ℝ) - point.chart).submatrix
        (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
      = (1 : Matrix (Fin rank) (Fin rank) ℝ)
        - point.chart.submatrix (selected.orderEmbOfFin hcard)
            (selected.orderEmbOfFin hcard) := by
    ext rowIndex colIndex
    simp only [Matrix.submatrix_apply, Matrix.sub_apply]
    congr 1
    by_cases hdiagonal : rowIndex = colIndex
    · subst hdiagonal
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne fun hcollide =>
        hdiagonal ((selected.orderEmbOfFin hcard).injective hcollide),
        Matrix.one_apply_ne hdiagonal]
  rwa [hentry] at hsub

/-- **THE LEVEL BLOCK SITS BELOW A CONSTANT STRICTLY UNDER ONE.**  The chart block is at
most the identity and the shifted weights are at least the floor, so the level block is at
most `1 - floor` times the identity.  At a crux the floor is strictly positive
(`Gtz.SixThreeCrux.weight_add_value_pos`), so the constant is strictly below one. -/
theorem SixThreeCrux.levelBlock_le_smul_one (crux : SixThreeCrux)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) {floorValue : ℝ}
    (hfloor : ∀ atomIndex ∈ selected, floorValue ≤ crux.design.weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) :
    ((1 - floorValue) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - chartLevelBlock (chartPointOfDesign crux.design) selected hcard).PosSemidef := by
  have hshifted : (1 - floorValue) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - chartLevelBlock (chartPointOfDesign crux.design) selected hcard
      = ((1 : Matrix (Fin 3) (Fin 3) ℝ)
          - (chartPointOfDesign crux.design).chart.submatrix (selected.orderEmbOfFin hcard)
              (selected.orderEmbOfFin hcard))
        + Matrix.diagonal (fun blockIndex : Fin 3 =>
            crux.design.weight (selected.orderEmbOfFin hcard blockIndex)
              + chartObjective (chartPointOfDesign crux.design) - floorValue) := by
    ext rowIndex colIndex
    simp only [chartLevelBlock, chartPointGap, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
    by_cases hdiagonal : rowIndex = colIndex
    · subst hdiagonal
      rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      have hweight : (chartPointOfDesign crux.design).weight
          (selected.orderEmbOfFin hcard rowIndex)
          = crux.design.weight (selected.orderEmbOfFin hcard rowIndex) := rfl
      rw [hweight]
      ring
    · rw [Matrix.one_apply_ne hdiagonal, Matrix.diagonal_apply_ne _ hdiagonal,
        Matrix.diagonal_apply_ne _ fun hcollide =>
          hdiagonal ((selected.orderEmbOfFin hcard).injective hcollide)]
      ring
  rw [hshifted]
  refine posSemidef_add_of_posSemidef
    (posSemidef_one_sub_chart_submatrix (chartPointOfDesign crux.design) hcard) ?_
  refine Matrix.posSemidef_diagonal_iff.mpr fun blockIndex => ?_
  have hmem : selected.orderEmbOfFin hcard blockIndex ∈ selected := by
    have hrange : selected.orderEmbOfFin hcard blockIndex
        ∈ Set.range (selected.orderEmbOfFin hcard) := ⟨blockIndex, rfl⟩
    rw [Finset.range_orderEmbOfFin selected hcard] at hrange
    exact hrange
  have hbound := hfloor _ hmem
  linarith

end Gtz
