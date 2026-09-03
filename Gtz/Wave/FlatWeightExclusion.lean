/-
# The flat-weight exclusion at a `(6,3)` crux

A flat weight direction at a crux is a direction `dt` of sum zero whose first-order
effect vanishes at every argmax block.  The shipped weight-slice escape
(`Gtz.SixThreeCrux.exists_tight_annihilated_of_flatWeightDirection`) says that ONE argmax
block has its tight vector annihilated by such a direction.  This module reads the same
segment of chart points as a segment of CRUXES and gets FIVE.

## The mechanism

Along a flat direction every argmax block keeps its Rayleigh value, so the objective
cannot rise.  At a crux it cannot fall.  So every point of a short segment is a global
minimiser with the same negative value, and such a point is a crux
(`Gtz.SixThreeCrux.ofChartMinimiser`).  The unconditional floor
`Gtz.SixThreeCrux.five_le_card_chartArgmaxFamily` applies to the perturbed crux.  Its
argmax family lies inside the annihilated blocks of the original crux: a block whose
tight vector the direction moves drops strictly (the escape brick), and an inactive
block stays below for a short step.  So at least five argmax blocks of the original
crux are annihilated.

Under active full support an annihilated block lies inside the zero set of the
direction.  A nonzero direction of sum zero has at least two nonzero entries, so the
zero set has at most four atoms and at most four triples fit inside it.  So no
nonzero flat direction exists.  A flat direction always exists when the argmax family
has at most five members and the eigen-square rows carry a balanced multiplier, so
the argmax family of a crux with active full support has at least six members.

## What is here

* `SixThreeCrux.ofChartMinimiser` and `exists_sixThreeCrux_of_chartPoint`: every
  strictly interior global chart minimiser with negative value is a crux.
* `chartObjective_perturbedWeight_le_of_slope_nonneg` and its flat form: the objective
  along a weight direction with nonnegative first-order slopes at the argmax blocks.
* `SixThreeCrux.exists_perturbed_of_flat`: the perturbed crux, on the whole segment
  `(0, stepBound)`.
* `annihilatedArgmaxFamily` with the inclusion
  `chartArgmaxFamily_perturbedWeight_subset_annihilated`, and the equality
  `chartArgmaxFamily_perturbedWeight_eq_annihilated_of_gap` under a spectral gap at the
  annihilated blocks.
* `SixThreeCrux.five_le_card_annihilatedArgmaxFamily`: five annihilated blocks.
* `SixThreeCrux.flatWeightDirection_eq_zero_of_activeFullSupport` and
  `SixThreeCrux.six_le_card_chartArgmaxFamily_of_activeFullSupport`.

## What is not here

Tight vectors with a zero coordinate (support two) leave the count open: a block whose
tight support lies in the zero set of the direction is annihilated although its third
atom moves, so the four-triple count does not apply.  Every statement is quantified
over `Gtz.SixThreeCrux`, which is conjecturally empty, so all of it is vacuous if the
cell holds.
-/
import Mathlib
import Gtz.Quantitative.ChartSecondOrderStep
import Gtz.Quantitative.DeformationAndCurvature
import Gtz.Quantitative.StrongStationarityIndexFloor
import Gtz.Reduction.ChartPointFactorisation
import Gtz.Wave.ChartBlockCeiling
import Gtz.Wave.RungFourIndexFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## The crux constructor -/

section Constructor

variable {size rank : ℕ} [Nonempty (Fin rank)]

/-- A design with a dominated subset of the right size has a nonnegative chart value. -/
theorem zero_le_chartObjective_of_dominates (design : WeightedDesign size rank)
    {selected : Finset (Fin size)} (hcard : selected.card = rank)
    (hdominates : Dominates design selected) :
    0 ≤ chartObjective (chartPointOfDesign design) :=
  (zero_le_chartObjective_iff_exists_chartDominates (chartPointOfDesign design)).mpr
    ⟨selected, hcard, (dominates_iff_chartDominates design selected hcard).mp hdominates⟩

/-- A design with a negative chart value dominates no subset of the right size. -/
theorem not_dominates_of_chartObjective_neg (design : WeightedDesign size rank)
    (hnegative : chartObjective (chartPointOfDesign design) < 0)
    (selected : Finset (Fin size)) (hcard : selected.card = rank) :
    ¬ Dominates design selected := fun hdominates =>
  absurd (zero_le_chartObjective_of_dominates design hcard hdominates) (not_le.mpr hnegative)

end Constructor

/-- **THE CRUX CONSTRUCTOR.**  Every design whose chart point is a global chart minimiser
with a negative value is a crux.  The two primitive fields are the hypotheses.  The
other six are the contrapositives that the assembly
`Gtz.nonempty_sixThreeCrux_of_not_gtzWeighted_six_three` uses, together with
`Gtz.allHeavy_of_chartObjective_neg`, which reads all-heaviness off the value alone. -/
def SixThreeCrux.ofChartMinimiser (design : WeightedDesign 6 3)
    (hmin : ∀ point : ChartPoint 6 3,
      chartObjective (chartPointOfDesign design) ≤ chartObjective point)
    (hnegative : chartObjective (chartPointOfDesign design) < 0) : SixThreeCrux where
  design := design
  isChartMinimiser := hmin
  hasNegativeChartValue := hnegative
  hasNoDominatingTriple := not_dominates_of_chartObjective_neg design hnegative
  isAllHeavy := allHeavy_of_chartObjective_neg design hnegative
  hasStrictlyDominatingCoSingletons := fun atomIndex => by
    by_contra hnotPosDef
    obtain ⟨selected, hcard, hdominates⟩ :=
      dominating_of_coSingleton_not_posDef_sixThree design atomIndex hnotPosDef
    exact not_dominates_of_chartObjective_neg design hnegative selected hcard hdominates
  hasNoParallelPair := by
    rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
    obtain ⟨selected, hcard, hdominates⟩ :=
      dominating_of_parallel_pair (m := 5) design
        (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) hdistinct hparallel
    exact not_dominates_of_chartObjective_neg design hnegative selected hcard hdominates
  avoidsEqualShareStratum := by
    intro hequal
    obtain ⟨selected, hcard, hdominates⟩ := gtzWeighted_six_three_of_isEqualShare design hequal
    exact not_dominates_of_chartObjective_neg design hnegative selected hcard hdominates

/-- The constructor keeps its design. -/
theorem SixThreeCrux.design_ofChartMinimiser (design : WeightedDesign 6 3)
    (hmin : ∀ point : ChartPoint 6 3,
      chartObjective (chartPointOfDesign design) ≤ chartObjective point)
    (hnegative : chartObjective (chartPointOfDesign design) < 0) :
    (SixThreeCrux.ofChartMinimiser design hmin hnegative).design = design := rfl

/-- **A CRUX AT EVERY INTERIOR MINIMISER.**  A chart point with strictly positive weights
that minimises the chart objective globally at a negative value is the chart point of a
crux.  The design comes from `Gtz.chartPointHasDesign`. -/
theorem exists_sixThreeCrux_of_chartPoint (point : ChartPoint 6 3)
    (hpositive : ∀ atomIndex, 0 < point.weight atomIndex)
    (hmin : ∀ other : ChartPoint 6 3, chartObjective point ≤ chartObjective other)
    (hnegative : chartObjective point < 0) :
    ∃ crux : SixThreeCrux, chartPointOfDesign crux.design = point := by
  obtain ⟨design, hdesign⟩ := chartPointHasDesign 6 3 point hpositive
  refine ⟨SixThreeCrux.ofChartMinimiser design ?_ ?_, hdesign⟩
  · intro other
    rw [hdesign]
    exact hmin other
  · rw [hdesign]
    exact hnegative

/-! ## The objective along a weight direction -/

section WeightLine

variable {size rank : ℕ} [Nonempty (Fin rank)]

/-- The objective is at most a level when every block is.  The dual of
`Gtz.chartObjective_lt_of_forall_chartBlockValue_lt`. -/
theorem chartObjective_le_of_forall_chartBlockValue_le (point : ChartPoint size rank)
    (level : ℝ)
    (hblocks : ∀ selected : Finset (Fin size), selected.card = rank →
      chartBlockValue rank
        ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ)) selected
        ≤ level) :
    chartObjective point ≤ level := by
  rw [chartObjective, chartObjectiveRaw, Finset.sup'_le_iff]
  intro selected hmem
  exact hblocks selected ((mem_chartCandidates_iff size rank selected).mp hmem)

/-- The Rayleigh value of a perturbed block at its own tight vector. -/
theorem dotProduct_sub_smul_mulVec_tightVec {dim : ℕ}
    {block perturbation : Matrix (Fin dim) (Fin dim) ℝ} {blockValue : ℝ}
    {tightVec : Fin dim → ℝ} (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hEigen : block *ᵥ tightVec = blockValue • tightVec) (step : ℝ) :
    tightVec ⬝ᵥ ((block - step • perturbation) *ᵥ tightVec)
      = blockValue - step * (tightVec ⬝ᵥ (perturbation *ᵥ tightVec)) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hEigen,
    dotProduct_smul, hunit, smul_eq_mul, smul_eq_mul, mul_one]

/-- **A NONNEGATIVE SLOPE CANNOT RAISE A BLOCK.**  For a nonnegative step, a block whose
first-order response along the direction is nonnegative keeps a value at most its own.
Rayleigh alone. -/
theorem lambdaMinMat_sub_smul_le_of_slope_nonneg {dim : ℕ} [Nonempty (Fin dim)]
    {block perturbation : Matrix (Fin dim) (Fin dim) ℝ} {blockValue : ℝ}
    {tightVec : Fin dim → ℝ} (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hEigen : block *ᵥ tightVec = blockValue • tightVec)
    (hslope : 0 ≤ tightVec ⬝ᵥ (perturbation *ᵥ tightVec)) {step : ℝ} (hstep : 0 ≤ step) :
    lambdaMinMat (block - step • perturbation) ≤ blockValue := by
  have hbound := lambdaMinMat_le_dotProduct_of_unit (block - step • perturbation) hunit
  rw [dotProduct_sub_smul_mulVec_tightVec hunit hEigen step] at hbound
  nlinarith [mul_nonneg hstep hslope]

/-- **THE OBJECTIVE CANNOT RISE ALONG A DIRECTION WITH NONNEGATIVE SLOPES.**  At every
argmax block the first-order response is nonnegative and the step is nonnegative, and at
every inactive block the step does not spend the gap.  Then the perturbed objective is at
most the original one.  Flatness is the special case of zero slopes. -/
theorem chartObjective_perturbedWeight_le_of_slope_nonneg (point : ChartPoint size rank)
    (direction : Fin size → ℝ) {step : ℝ} (hstepNonneg : 0 ≤ step)
    (hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    (hunit : ∀ selected : Finset (Fin size), selected.card = rank →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      (chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected • tightVec selected)
    (hslope : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∈ chartArgmaxFamily point →
        0 ≤ tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected))
    (hstepSmall : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∉ chartArgmaxFamily point →
        chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected - chartObjective point
          < step * (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
              (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
                *ᵥ tightVec selected))) :
    chartObjective (perturbedWeightChartPoint point direction step hnonneg hsum)
      ≤ chartObjective point := by
  refine chartObjective_le_of_forall_chartBlockValue_le _ _ fun selected hcard => ?_
  rw [chartBlockValue_perturbedWeightChartPoint point direction step hnonneg hsum hcard]
  by_cases hactive : selected ∈ chartArgmaxFamily point
  · exact (lambdaMinMat_sub_smul_le_of_slope_nonneg (hunit selected hcard)
      (hEigen selected hcard) (hslope selected hcard hactive) hstepNonneg).trans
      (chartBlockValue_le_chartObjective point hcard)
  · exact (lambdaMinMat_sub_smul_lt_of_lt (hunit selected hcard) (hEigen selected hcard)
      (hstepSmall selected hcard hactive)).le

/-- **A FLAT DIRECTION CANNOT RAISE THE OBJECTIVE**, at any step for which the inactive
blocks keep their gap.  Both signs of the step are permitted. -/
theorem chartObjective_perturbedWeight_le_of_flat (point : ChartPoint size rank)
    (direction : Fin size → ℝ) (step : ℝ)
    (hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    (hunit : ∀ selected : Finset (Fin size), selected.card = rank →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      (chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected • tightVec selected)
    (hflat : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∈ chartArgmaxFamily point →
        tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected) = 0)
    (hstepSmall : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∉ chartArgmaxFamily point →
        chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected - chartObjective point
          < step * (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
              (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
                *ᵥ tightVec selected))) :
    chartObjective (perturbedWeightChartPoint point direction step hnonneg hsum)
      ≤ chartObjective point := by
  refine chartObjective_le_of_forall_chartBlockValue_le _ _ fun selected hcard => ?_
  rw [chartBlockValue_perturbedWeightChartPoint point direction step hnonneg hsum hcard]
  by_cases hactive : selected ∈ chartArgmaxFamily point
  · exact (lambdaMinMat_sub_smul_le_of_dotProduct_zero (hunit selected hcard)
      (hEigen selected hcard) (hflat selected hcard hactive) step).trans
      (chartBlockValue_le_chartObjective point hcard)
  · exact (lambdaMinMat_sub_smul_lt_of_lt (hunit selected hcard) (hEigen selected hcard)
      (hstepSmall selected hcard hactive)).le

/-- **THE STEP SEGMENT.**  At a chart point with strictly positive weights there is a
positive bound such that every smaller positive step keeps the weights strictly positive
and keeps every inactive block below the objective.  The bound is the step of
`Gtz.exists_pos_step_feasible_and_gapPreserving`; a smaller step is feasible because the
weights are affine in the step, and it keeps the gaps because an inactive block sits
strictly below the objective. -/
theorem exists_pos_stepBound_forall_lt (point : ChartPoint size rank)
    (hweightPos : ∀ atomIndex : Fin size, 0 < point.weight atomIndex)
    (direction : Fin size → ℝ) (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    (hunit : ∀ selected : Finset (Fin size), selected.card = rank →
      tightVec selected ⬝ᵥ tightVec selected = 1) :
    ∃ stepBound : ℝ, 0 < stepBound ∧ ∀ step : ℝ, 0 < step → step < stepBound →
      (∀ atomIndex : Fin size, 0 < point.weight atomIndex + step * direction atomIndex)
      ∧ ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
          selected ∉ chartArgmaxFamily point →
            chartBlockValue rank
                ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
                selected - chartObjective point
              < step * (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
                  (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
                    *ᵥ tightVec selected)) := by
  obtain ⟨stepBound, hboundPos, hnonneg, hstepSmall⟩ :=
    exists_pos_step_feasible_and_gapPreserving point hweightPos direction tightVec hunit
  refine ⟨stepBound, hboundPos, fun step hstepPos hstepLt =>
    ⟨fun atomIndex => ?_, fun selected hcard hinactive => ?_⟩⟩
  · have hweight := hweightPos atomIndex
    have hfeasible := hnonneg atomIndex
    rcases le_or_gt 0 (direction atomIndex) with hdir | hdir
    · nlinarith [mul_nonneg hstepPos.le hdir]
    · have hmono := mul_lt_mul_of_neg_right hstepLt hdir
      linarith
  · have hgap := hstepSmall selected hcard hinactive
    have hstrict := chartBlockValue_lt_chartObjective_of_notMem_chartArgmaxFamily point
      hcard hinactive
    rcases le_or_gt 0 (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
        (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
          *ᵥ tightVec selected)) with hslope | hslope
    · nlinarith [mul_nonneg hstepPos.le hslope]
    · have hmono := mul_lt_mul_of_neg_right hstepLt hslope
      linarith

/-- The general lemma of the segment: with nonnegative slopes at the argmax blocks, every
small positive step keeps the objective at most the original one. -/
theorem exists_pos_stepBound_chartObjective_perturbedWeight_le (point : ChartPoint size rank)
    (hweightPos : ∀ atomIndex : Fin size, 0 < point.weight atomIndex)
    (direction : Fin size → ℝ) (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    (hunit : ∀ selected : Finset (Fin size), selected.card = rank →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      (chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected • tightVec selected)
    (hslope : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∈ chartArgmaxFamily point →
        0 ≤ tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected)) :
    ∃ stepBound : ℝ, 0 < stepBound ∧ ∀ step : ℝ, 0 < step → step < stepBound →
      ∀ hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex,
        chartObjective (perturbedWeightChartPoint point direction step hnonneg hsum)
          ≤ chartObjective point := by
  obtain ⟨stepBound, hboundPos, hsteps⟩ :=
    exists_pos_stepBound_forall_lt point hweightPos direction tightVec hunit
  refine ⟨stepBound, hboundPos, fun step hstepPos hstepLt hnonneg => ?_⟩
  exact chartObjective_perturbedWeight_le_of_slope_nonneg point direction hstepPos.le hnonneg
    hsum tightVec hunit hEigen hslope (hsteps step hstepPos hstepLt).2

end WeightLine

/-! ## The perturbed crux -/

namespace SixThreeCrux

variable (crux : SixThreeCrux)

/-- **THE OBJECTIVE IS CONSTANT ALONG A FLAT DIRECTION.**  At a crux the perturbed
objective is at most the value by flatness and at least the value by minimality. -/
theorem chartObjective_perturbedWeight_eq_of_flat (direction : Fin 6 → ℝ) (step : ℝ)
    (hnonneg : ∀ atomIndex,
      0 ≤ (chartPointOfDesign crux.design).weight atomIndex + step * direction atomIndex)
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
    (hstepSmall : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      selected ∉ chartArgmaxFamily (chartPointOfDesign crux.design) →
        chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
              (chartPointOfDesign crux.design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ))
            selected - chartObjective (chartPointOfDesign crux.design)
          < step * (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
              (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
                *ᵥ tightVec selected))) :
    chartObjective (perturbedWeightChartPoint (chartPointOfDesign crux.design) direction step
        hnonneg hsum)
      = chartObjective (chartPointOfDesign crux.design) :=
  le_antisymm
    (chartObjective_perturbedWeight_le_of_flat _ direction step hnonneg hsum tightVec hunit
      hEigen hflat hstepSmall)
    (crux.isChartMinimiser _)

/-- **THE PERTURBED CRUX.**  Along a flat direction, at a step that keeps the weights
strictly positive and the inactive gaps unspent, the perturbed chart point is the chart
point of a crux. -/
theorem exists_perturbed_of_flat (direction : Fin 6 → ℝ) {step : ℝ}
    (hnonneg : ∀ atomIndex,
      0 ≤ (chartPointOfDesign crux.design).weight atomIndex + step * direction atomIndex)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (hpositive : ∀ atomIndex,
      0 < (chartPointOfDesign crux.design).weight atomIndex + step * direction atomIndex)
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
    (hstepSmall : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      selected ∉ chartArgmaxFamily (chartPointOfDesign crux.design) →
        chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
              (chartPointOfDesign crux.design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ))
            selected - chartObjective (chartPointOfDesign crux.design)
          < step * (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
              (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
                *ᵥ tightVec selected))) :
    ∃ perturbed : SixThreeCrux,
      chartPointOfDesign perturbed.design
        = perturbedWeightChartPoint (chartPointOfDesign crux.design) direction step
            hnonneg hsum := by
  have hvalue := crux.chartObjective_perturbedWeight_eq_of_flat direction step hnonneg hsum
    tightVec hunit hEigen hflat hstepSmall
  refine exists_sixThreeCrux_of_chartPoint _ (fun atomIndex => ?_) ?_ ?_
  · show 0 < (chartPointOfDesign crux.design).weight atomIndex + step * direction atomIndex
    exact hpositive atomIndex
  · intro other
    rw [hvalue]
    exact crux.isChartMinimiser other
  · rw [hvalue]
    exact crux.hasNegativeChartValue

/-- **THE SEGMENT OF CRUXES.**  Along a flat direction every small positive step gives a
crux, with no side condition beyond flatness. -/
theorem exists_stepBound_perturbed_of_flatWeightDirection (direction : Fin 6 → ℝ)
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
    ∃ stepBound : ℝ, 0 < stepBound ∧ ∀ step : ℝ, 0 < step → step < stepBound →
      ∀ hnonneg : ∀ atomIndex,
          0 ≤ (chartPointOfDesign crux.design).weight atomIndex + step * direction atomIndex,
        ∃ perturbed : SixThreeCrux,
          chartPointOfDesign perturbed.design
            = perturbedWeightChartPoint (chartPointOfDesign crux.design) direction step
                hnonneg hsum := by
  obtain ⟨stepBound, hboundPos, hsteps⟩ :=
    exists_pos_stepBound_forall_lt _ crux.weight_pos direction tightVec hunit
  refine ⟨stepBound, hboundPos, fun step hstepPos hstepLt hnonneg => ?_⟩
  obtain ⟨hpositive, hstepSmall⟩ := hsteps step hstepPos hstepLt
  exact crux.exists_perturbed_of_flat direction hnonneg hsum hpositive tightVec hunit hEigen
    hflat hstepSmall

end SixThreeCrux

/-! ## The annihilated argmax family -/

section Annihilated

variable {size rank : ℕ} [Nonempty (Fin rank)]

open Classical in
/-- **THE ANNIHILATED BLOCKS.**  The argmax blocks whose tight vector the restricted
diagonal of the direction sends to zero. -/
noncomputable def annihilatedArgmaxFamily (point : ChartPoint size rank)
    (direction : Fin size → ℝ) (tightVec : Finset (Fin size) → (Fin rank → ℝ)) :
    Finset (Finset (Fin size)) :=
  (chartArgmaxFamily point).filter fun selected =>
    ∀ hcard : selected.card = rank,
      (Matrix.diagonal direction).submatrix (selected.orderEmbOfFin hcard)
        (selected.orderEmbOfFin hcard) *ᵥ tightVec selected = 0

/-- Membership in the annihilated family. -/
theorem mem_annihilatedArgmaxFamily_iff (point : ChartPoint size rank)
    (direction : Fin size → ℝ) (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    (selected : Finset (Fin size)) :
    selected ∈ annihilatedArgmaxFamily point direction tightVec
      ↔ selected ∈ chartArgmaxFamily point
        ∧ ∀ hcard : selected.card = rank,
          (Matrix.diagonal direction).submatrix (selected.orderEmbOfFin hcard)
            (selected.orderEmbOfFin hcard) *ᵥ tightVec selected = 0 := by
  unfold annihilatedArgmaxFamily
  exact Finset.mem_filter

/-- The annihilated family is a subfamily of the argmax family. -/
theorem annihilatedArgmaxFamily_subset (point : ChartPoint size rank)
    (direction : Fin size → ℝ) (tightVec : Finset (Fin size) → (Fin rank → ℝ)) :
    annihilatedArgmaxFamily point direction tightVec ⊆ chartArgmaxFamily point :=
  fun _selected hmem =>
    ((mem_annihilatedArgmaxFamily_iff point direction tightVec _).mp hmem).1

/-- An annihilated block is flat: the first-order response vanishes. -/
theorem dotProduct_eq_zero_of_mem_annihilatedArgmaxFamily (point : ChartPoint size rank)
    (direction : Fin size → ℝ) (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    {selected : Finset (Fin size)} (hcard : selected.card = rank)
    (hmem : selected ∈ annihilatedArgmaxFamily point direction tightVec) :
    tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
      (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected)
      = 0 := by
  rw [((mem_annihilatedArgmaxFamily_iff point direction tightVec selected).mp hmem).2 hcard,
    dotProduct_zero]

/-- **THE PERTURBED ARGMAX FAMILY LIES IN THE ANNIHILATED BLOCKS.**  When the perturbed
objective equals the original one, every block at the perturbed value is an original
argmax block whose tight vector the direction annihilates: a moved active tight vector
drops the block strictly (the escape brick), and an inactive block stays below. -/
theorem chartArgmaxFamily_perturbedWeight_subset_annihilated (point : ChartPoint size rank)
    (direction : Fin size → ℝ) {step : ℝ} (hstep : step ≠ 0)
    (hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    (hunit : ∀ selected : Finset (Fin size), selected.card = rank →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      (chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected • tightVec selected)
    (hflat : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∈ chartArgmaxFamily point →
        tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected) = 0)
    (hstepSmall : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∉ chartArgmaxFamily point →
        chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected - chartObjective point
          < step * (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
              (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
                *ᵥ tightVec selected)))
    (hvalue : chartObjective (perturbedWeightChartPoint point direction step hnonneg hsum)
      = chartObjective point) :
    chartArgmaxFamily (perturbedWeightChartPoint point direction step hnonneg hsum)
      ⊆ annihilatedArgmaxFamily point direction tightVec := by
  intro selected hmem
  obtain ⟨hcard, hle⟩ := (mem_chartArgmaxFamily_iff _ selected).mp hmem
  rw [hvalue, chartBlockValue_perturbedWeightChartPoint point direction step hnonneg hsum hcard]
    at hle
  rw [mem_annihilatedArgmaxFamily_iff]
  by_cases hactive : selected ∈ chartArgmaxFamily point
  · refine ⟨hactive, fun _hcard' => ?_⟩
    by_contra hmoves
    have hkernel : ((chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
        (selected.orderEmbOfFin hcard)
        - chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected • (1 : Matrix (Fin rank) (Fin rank) ℝ)) *ᵥ tightVec selected = 0 := by
      rw [Matrix.sub_mulVec, hEigen selected hcard, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_self]
    have hdrop := lambdaMinMat_lt_of_mulVec_ne_zero hkernel (hflat selected hcard hactive)
      hmoves (by rw [Matrix.transpose_submatrix, chartPointGap_transpose])
      (transpose_submatrix_diagonal direction hcard) hstep
    have hceiling := chartBlockValue_le_chartObjective point hcard
    linarith
  · have hdrop := lambdaMinMat_sub_smul_lt_of_lt (hunit selected hcard) (hEigen selected hcard)
      (hstepSmall selected hcard hactive)
    exact absurd hle (not_le.mpr hdrop)

end Annihilated

/-! ## The reverse inclusion under a spectral gap -/

section Gap

variable {dim : ℕ}

/-- The quadratic form of a symmetric matrix commutes its two arguments. -/
theorem dotProduct_mulVec_swap_of_symmetric {form : Matrix (Fin dim) (Fin dim) ℝ}
    (hsymmetric : formᵀ = form) (leftVec rightVec : Fin dim → ℝ) :
    leftVec ⬝ᵥ (form *ᵥ rightVec) = rightVec ⬝ᵥ (form *ᵥ leftVec) := by
  have htranspose := Gtz.dotProduct_mulVec_transpose form leftVec rightVec
  rw [hsymmetric] at htranspose
  rw [← htranspose, dotProduct_comm]

/-- A symmetric matrix that annihilates a vector reads the same quadratic form at a probe
and at the probe's component orthogonal to that vector. -/
theorem dotProduct_mulVec_sub_smul_of_mulVec_eq_zero {form : Matrix (Fin dim) (Fin dim) ℝ}
    (hsymmetric : formᵀ = form) {tightVec : Fin dim → ℝ} (hkernel : form *ᵥ tightVec = 0)
    (probe : Fin dim → ℝ) (scale : ℝ) :
    (probe - scale • tightVec) ⬝ᵥ (form *ᵥ (probe - scale • tightVec))
      = probe ⬝ᵥ (form *ᵥ probe) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hkernel, smul_zero, sub_zero, sub_dotProduct,
    smul_dotProduct, dotProduct_mulVec_swap_of_symmetric hsymmetric tightVec probe, hkernel,
    dotProduct_zero, smul_zero, sub_zero]

/-- **ANNIHILATION PLUS A GAP KEEPS A BLOCK POSITIVE SEMIDEFINITE.**  A symmetric matrix
that is nonnegative on the complement of a kernel vector with a positive gap, minus a
small multiple of a symmetric perturbation that also annihilates that vector and is capped
on quadratic forms, stays positive semidefinite. -/
theorem posSemidef_sub_smul_of_annihilated_of_gap
    {gapMatrix perturbation : Matrix (Fin dim) (Fin dim) ℝ} {tightVec : Fin dim → ℝ}
    (hgapSymmetric : gapMatrixᵀ = gapMatrix) (hperturbSymmetric : perturbationᵀ = perturbation)
    (hunit : tightVec ⬝ᵥ tightVec = 1) (hkernel : gapMatrix *ᵥ tightVec = 0)
    (hannihilated : perturbation *ᵥ tightVec = 0) {gap cap : ℝ}
    (hgap : ∀ probe : Fin dim → ℝ, probe ⬝ᵥ tightVec = 0 →
      gap * (probe ⬝ᵥ probe) ≤ probe ⬝ᵥ (gapMatrix *ᵥ probe))
    (hcap : ∀ probe : Fin dim → ℝ,
      probe ⬝ᵥ (perturbation *ᵥ probe) ≤ cap * (probe ⬝ᵥ probe))
    {step : ℝ} (hstepNonneg : 0 ≤ step) (hstepGap : step * cap ≤ gap) :
    (gapMatrix - step • perturbation).PosSemidef := by
  have hsymmetric : (gapMatrix - step • perturbation)ᵀ = gapMatrix - step • perturbation := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hgapSymmetric, hperturbSymmetric]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq hsymmetric, fun probe => ?_⟩
  rw [star_trivial]
  set orthogonal : Fin dim → ℝ := probe - (probe ⬝ᵥ tightVec) • tightVec with horthogonal
  have hperp : orthogonal ⬝ᵥ tightVec = 0 := by
    rw [horthogonal, sub_dotProduct, smul_dotProduct, hunit, smul_eq_mul, mul_one, sub_self]
  have hgapForm : probe ⬝ᵥ (gapMatrix *ᵥ probe) = orthogonal ⬝ᵥ (gapMatrix *ᵥ orthogonal) :=
    (dotProduct_mulVec_sub_smul_of_mulVec_eq_zero hgapSymmetric hkernel probe _).symm
  have hperturbForm : probe ⬝ᵥ (perturbation *ᵥ probe)
      = orthogonal ⬝ᵥ (perturbation *ᵥ orthogonal) :=
    (dotProduct_mulVec_sub_smul_of_mulVec_eq_zero hperturbSymmetric hannihilated probe _).symm
  have hlower := hgap orthogonal hperp
  have hupper := hcap orthogonal
  have hsquare : 0 ≤ orthogonal ⬝ᵥ orthogonal := by
    rw [dotProduct_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hgapForm,
    hperturbForm, smul_eq_mul]
  nlinarith [mul_nonneg hstepNonneg hsquare, mul_le_mul_of_nonneg_left hupper hstepNonneg]

end Gap

section GapBlock

variable {size rank : ℕ} [Nonempty (Fin rank)]

omit [Nonempty (Fin rank)] in
/-- **THE CAP OF A RESTRICTED DIAGONAL.**  Its quadratic form at any probe is at most
`Gtz.chartWeightCap direction` times the probe's dot square. -/
theorem dotProduct_submatrix_diagonal_mulVec_le_chartWeightCap (direction : Fin size → ℝ)
    {selected : Finset (Fin size)} (hcard : selected.card = rank) (probe : Fin rank → ℝ) :
    probe ⬝ᵥ ((Matrix.diagonal direction).submatrix (selected.orderEmbOfFin hcard)
        (selected.orderEmbOfFin hcard) *ᵥ probe)
      ≤ chartWeightCap direction * (probe ⬝ᵥ probe) := by
  rw [dotProduct_submatrix_diagonal_mulVec, dotProduct_self_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun blockIndex _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hbounds := abs_le.mp (abs_directionWeight_le_chartWeightCap direction
    (selected.orderEmbOfFin hcard blockIndex))
  exact hbounds.2

/-- **AN ANNIHILATED BLOCK WITH A GAP KEEPS ITS VALUE.**  For a nonnegative step at most
`gap / chartWeightCap direction`, the perturbed block value equals the original one:
Rayleigh caps it from above, and positive semidefiniteness of the shifted block from
below. -/
theorem chartBlockValue_perturbedWeight_eq_of_annihilated_of_gap (point : ChartPoint size rank)
    (direction : Fin size → ℝ) {step : ℝ} (hstepNonneg : 0 ≤ step)
    (hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    {selected : Finset (Fin size)} (hcard : selected.card = rank)
    (hunit : tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : (chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected • tightVec selected)
    (hannihilated : (Matrix.diagonal direction).submatrix (selected.orderEmbOfFin hcard)
      (selected.orderEmbOfFin hcard) *ᵥ tightVec selected = 0)
    {gap : ℝ}
    (hgap : ∀ probe : Fin rank → ℝ, probe ⬝ᵥ tightVec selected = 0 →
      gap * (probe ⬝ᵥ probe)
        ≤ probe ⬝ᵥ (((chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
            (selected.orderEmbOfFin hcard)
          - chartBlockValue rank
              ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
              selected • (1 : Matrix (Fin rank) (Fin rank) ℝ)) *ᵥ probe))
    (hstepGap : step * chartWeightCap direction ≤ gap) :
    chartBlockValue rank
        ((perturbedWeightChartPoint point direction step hnonneg hsum).chart,
          (perturbedWeightChartPoint point direction step hnonneg hsum).weight) selected
      = chartBlockValue rank
          ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ)) selected := by
  rw [chartBlockValue_perturbedWeightChartPoint point direction step hnonneg hsum hcard]
  set block := (chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
    (selected.orderEmbOfFin hcard) with hblock
  set restricted := (Matrix.diagonal direction).submatrix (selected.orderEmbOfFin hcard)
    (selected.orderEmbOfFin hcard) with hrestricted
  set blockValue := chartBlockValue rank
    ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ)) selected
    with hblockValue
  have hflat : tightVec selected ⬝ᵥ (restricted *ᵥ tightVec selected) = 0 := by
    rw [hannihilated, dotProduct_zero]
  refine le_antisymm (lambdaMinMat_sub_smul_le_of_dotProduct_zero hunit hEigen hflat step) ?_
  have hblockSymmetric : blockᵀ = block := by
    rw [hblock, Matrix.transpose_submatrix, chartPointGap_transpose]
  have hgapSymmetric : (block - blockValue • (1 : Matrix (Fin rank) (Fin rank) ℝ))ᵀ
      = block - blockValue • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hblockSymmetric]
  have hkernel : (block - blockValue • (1 : Matrix (Fin rank) (Fin rank) ℝ)) *ᵥ tightVec selected
      = 0 := by
    rw [Matrix.sub_mulVec, hEigen, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hposSemidef := posSemidef_sub_smul_of_annihilated_of_gap hgapSymmetric
    (transpose_submatrix_diagonal direction hcard) hunit hkernel hannihilated hgap
    (dotProduct_submatrix_diagonal_mulVec_le_chartWeightCap direction hcard) hstepNonneg hstepGap
  have hshift : (block - step • restricted) - blockValue • (1 : Matrix (Fin rank) (Fin rank) ℝ)
      = (block - blockValue • 1) - step • restricted := by abel
  have hsymmetric : (block - step • restricted)ᵀ = block - step • restricted := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hblockSymmetric,
      transpose_submatrix_diagonal direction hcard]
  rw [le_lambdaMinMat_iff_posSemidef_sub_smul_one _ hsymmetric, hshift]
  exact hposSemidef

/-- **THE PERTURBED ARGMAX FAMILY IS EXACTLY THE ANNIHILATED FAMILY**, under a common
spectral gap at the annihilated blocks and a step small against that gap: every
annihilated block keeps its value, which is the common objective. -/
theorem chartArgmaxFamily_perturbedWeight_eq_annihilated_of_gap (point : ChartPoint size rank)
    (direction : Fin size → ℝ) {step : ℝ} (hstepPos : 0 < step)
    (hnonneg : ∀ atomIndex, 0 ≤ point.weight atomIndex + step * direction atomIndex)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    (hunit : ∀ selected : Finset (Fin size), selected.card = rank →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      (chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected • tightVec selected)
    (hflat : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∈ chartArgmaxFamily point →
        tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
            *ᵥ tightVec selected) = 0)
    (hstepSmall : ∀ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      selected ∉ chartArgmaxFamily point →
        chartBlockValue rank
            ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
            selected - chartObjective point
          < step * (tightVec selected ⬝ᵥ ((Matrix.diagonal direction).submatrix
              (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
                *ᵥ tightVec selected)))
    (hvalue : chartObjective (perturbedWeightChartPoint point direction step hnonneg hsum)
      = chartObjective point)
    {gap : ℝ}
    (hgap : ∀ selected ∈ annihilatedArgmaxFamily point direction tightVec,
      ∀ (hcard : selected.card = rank) (probe : Fin rank → ℝ), probe ⬝ᵥ tightVec selected = 0 →
        gap * (probe ⬝ᵥ probe)
          ≤ probe ⬝ᵥ (((chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
              (selected.orderEmbOfFin hcard)
            - chartBlockValue rank
                ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ))
                selected • (1 : Matrix (Fin rank) (Fin rank) ℝ)) *ᵥ probe))
    (hstepGap : step * chartWeightCap direction ≤ gap) :
    chartArgmaxFamily (perturbedWeightChartPoint point direction step hnonneg hsum)
      = annihilatedArgmaxFamily point direction tightVec := by
  refine Finset.Subset.antisymm (chartArgmaxFamily_perturbedWeight_subset_annihilated point
    direction (ne_of_gt hstepPos) hnonneg hsum tightVec hunit hEigen hflat hstepSmall hvalue)
    fun selected hmem => ?_
  obtain ⟨hactive, hannihilated⟩ :=
    (mem_annihilatedArgmaxFamily_iff point direction tightVec selected).mp hmem
  obtain ⟨hcard, hle⟩ := (mem_chartArgmaxFamily_iff point selected).mp hactive
  refine (mem_chartArgmaxFamily_iff _ selected).mpr ⟨hcard, ?_⟩
  rw [hvalue, chartBlockValue_perturbedWeight_eq_of_annihilated_of_gap point direction
    hstepPos.le hnonneg hsum tightVec hcard (hunit selected hcard) (hEigen selected hcard)
    (hannihilated hcard) (hgap selected hmem hcard) hstepGap]
  exact hle

end GapBlock

/-! ## Five annihilated blocks -/

namespace SixThreeCrux

variable (crux : SixThreeCrux)

/-- **FIVE ANNIHILATED BLOCKS.**  A flat weight direction at a crux annihilates the tight
vector of at least five argmax blocks.  The perturbed point at half the step bound is a
crux, its argmax family has at least five members by the unconditional floor, and that
family lies inside the annihilated blocks of the original crux. -/
theorem five_le_card_annihilatedArgmaxFamily (direction : Fin 6 → ℝ)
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
    5 ≤ (annihilatedArgmaxFamily (chartPointOfDesign crux.design) direction tightVec).card := by
  obtain ⟨stepBound, hboundPos, hsteps⟩ :=
    exists_pos_stepBound_forall_lt _ crux.weight_pos direction tightVec hunit
  have hhalfPos : 0 < stepBound / 2 := by positivity
  have hhalfLt : stepBound / 2 < stepBound := by linarith
  obtain ⟨hpositive, hstepSmall⟩ := hsteps (stepBound / 2) hhalfPos hhalfLt
  have hnonneg : ∀ atomIndex, 0 ≤ (chartPointOfDesign crux.design).weight atomIndex
      + stepBound / 2 * direction atomIndex := fun atomIndex => (hpositive atomIndex).le
  have hvalue := crux.chartObjective_perturbedWeight_eq_of_flat direction (stepBound / 2)
    hnonneg hsum tightVec hunit hEigen hflat hstepSmall
  obtain ⟨perturbed, hperturbed⟩ := crux.exists_perturbed_of_flat direction hnonneg hsum
    hpositive tightVec hunit hEigen hflat hstepSmall
  have hfloor := perturbed.five_le_card_chartArgmaxFamily
  rw [hperturbed] at hfloor
  have hsubset := chartArgmaxFamily_perturbedWeight_subset_annihilated _ direction
    (ne_of_gt hhalfPos) hnonneg hsum tightVec hunit hEigen hflat hstepSmall hvalue
  exact hfloor.trans (Finset.card_le_card hsubset)

/-- The shipped one-block conclusion, recovered from the five-block one. -/
theorem annihilatedArgmaxFamily_nonempty (direction : Fin 6 → ℝ)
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
    (annihilatedArgmaxFamily (chartPointOfDesign crux.design) direction tightVec).Nonempty := by
  have hfive := crux.five_le_card_annihilatedArgmaxFamily direction hsum tightVec hunit hEigen
    hflat
  have hpos : 0 < (annihilatedArgmaxFamily (chartPointOfDesign crux.design) direction
      tightVec).card := by omega
  exact Finset.card_pos.mp hpos

end SixThreeCrux

/-! ## Active full support -/

section FullSupport

/-- Under active full support, an annihilated block lies inside the zero set of the
direction: the restricted diagonal annihilates a vector with no zero coordinate only
when the direction vanishes at every atom of the block. -/
theorem annihilated_subset_zeroSet_of_fullSupport {size rank : ℕ} [Nonempty (Fin rank)]
    (point : ChartPoint size rank) (direction : Fin size → ℝ)
    (tightVec : Finset (Fin size) → (Fin rank → ℝ))
    (hfull : ∀ selected ∈ chartArgmaxFamily point,
      ∀ blockIndex : Fin rank, tightVec selected blockIndex ≠ 0)
    {selected : Finset (Fin size)}
    (hmem : selected ∈ annihilatedArgmaxFamily point direction tightVec) :
    selected ⊆ Finset.univ.filter fun atomIndex => direction atomIndex = 0 := by
  obtain ⟨hactive, hannihilated⟩ :=
    (mem_annihilatedArgmaxFamily_iff point direction tightVec selected).mp hmem
  have hcard := ((mem_chartArgmaxFamily_iff point selected).mp hactive).1
  intro atomIndex hatom
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, eq_zero_of_submatrix_diagonal_mulVec_eq_zero direction hcard
    (hannihilated hcard) (hfull selected hactive) hatom⟩

/-- **A NONZERO DIRECTION OF SUM ZERO HAS AT LEAST TWO NONZERO ENTRIES.**  One nonzero
entry alone is the whole sum. -/
theorem two_le_card_support_of_ne_zero_of_sum_eq_zero {size : ℕ} (direction : Fin size → ℝ)
    (hnonzero : direction ≠ 0) (hsum : ∑ atomIndex, direction atomIndex = 0) :
    2 ≤ (Finset.univ.filter fun atomIndex => ¬ direction atomIndex = 0).card := by
  set support := Finset.univ.filter fun atomIndex => ¬ direction atomIndex = 0 with hsupport
  have hsumSupport : ∑ atomIndex ∈ support, direction atomIndex
      = ∑ atomIndex, direction atomIndex := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun atomIndex _ hmiss => ?_
    by_contra hne
    exact hmiss (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hnonempty : support.Nonempty := by
    obtain ⟨atomIndex, hatom⟩ := Function.ne_iff.mp hnonzero
    exact ⟨atomIndex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hatom⟩⟩
  by_contra hlt
  have hone : support.card = 1 := by
    have hpos := Finset.card_pos.mpr hnonempty
    omega
  obtain ⟨atomIndex, hsingleton⟩ := Finset.card_eq_one.mp hone
  have hmem : atomIndex ∈ support := by
    rw [hsingleton]
    exact Finset.mem_singleton_self _
  have hne : ¬ direction atomIndex = 0 := (Finset.mem_filter.mp hmem).2
  rw [hsingleton, Finset.sum_singleton, hsum] at hsumSupport
  exact hne hsumSupport

/-- The zero set of a nonzero direction of sum zero on six atoms has at most four atoms. -/
theorem card_zeroSet_le_four (direction : Fin 6 → ℝ) (hnonzero : direction ≠ 0)
    (hsum : ∑ atomIndex, direction atomIndex = 0) :
    (Finset.univ.filter fun atomIndex => direction atomIndex = 0).card ≤ 4 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 6))) (fun atomIndex => direction atomIndex = 0)
  have htwo := two_le_card_support_of_ne_zero_of_sum_eq_zero direction hnonzero hsum
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  omega

/-- **AT MOST FOUR ANNIHILATED BLOCKS UNDER ACTIVE FULL SUPPORT.**  Every annihilated
block is a triple inside the zero set of the direction, which has at most four atoms. -/
theorem card_annihilatedArgmaxFamily_le_four_of_fullSupport (point : ChartPoint 6 3)
    (direction : Fin 6 → ℝ) (hnonzero : direction ≠ 0)
    (hsum : ∑ atomIndex, direction atomIndex = 0)
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hfull : ∀ selected ∈ chartArgmaxFamily point,
      ∀ blockIndex : Fin 3, tightVec selected blockIndex ≠ 0) :
    (annihilatedArgmaxFamily point direction tightVec).card ≤ 4 := by
  set zeroSet := Finset.univ.filter fun atomIndex => direction atomIndex = 0 with hzeroSet
  have hsubset : annihilatedArgmaxFamily point direction tightVec ⊆ zeroSet.powersetCard 3 := by
    intro selected hmem
    rw [Finset.mem_powersetCard]
    refine ⟨annihilated_subset_zeroSet_of_fullSupport point direction tightVec hfull hmem, ?_⟩
    exact ((mem_chartArgmaxFamily_iff point selected).mp
      (annihilatedArgmaxFamily_subset point direction tightVec hmem)).1
  calc (annihilatedArgmaxFamily point direction tightVec).card
      ≤ (zeroSet.powersetCard 3).card := Finset.card_le_card hsubset
    _ = Nat.choose zeroSet.card 3 := Finset.card_powersetCard 3 zeroSet
    _ ≤ Nat.choose 4 3 := Nat.choose_le_choose 3 (card_zeroSet_le_four direction hnonzero hsum)
    _ = 4 := by decide

end FullSupport

namespace SixThreeCrux

variable (crux : SixThreeCrux)

/-- **NO FLAT WEIGHT DIRECTION UNDER ACTIVE FULL SUPPORT.**  A flat direction annihilates
at least five argmax blocks, and under active full support at most four blocks can be
annihilated by a nonzero direction.  So the direction is zero. -/
theorem flatWeightDirection_eq_zero_of_activeFullSupport (direction : Fin 6 → ℝ)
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
    (hfull : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ blockIndex : Fin 3, tightVec selected blockIndex ≠ 0) :
    direction = 0 := by
  by_contra hnonzero
  have hfive := crux.five_le_card_annihilatedArgmaxFamily direction hsum tightVec hunit hEigen
    hflat
  have hfour := card_annihilatedArgmaxFamily_le_four_of_fullSupport _ direction hnonzero hsum
    tightVec hfull
  omega

/-- **THE FLAT MAP IS INJECTIVE ON SUM-ZERO DIRECTIONS.**  Under active full support, the
map that sends a weight direction to its first-order responses at the argmax blocks has
trivial kernel on the directions of sum zero. -/
theorem eigenSquareRow_injective_of_activeFullSupport
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      (chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected • tightVec selected)
    (hfull : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ blockIndex : Fin 3, tightVec selected blockIndex ≠ 0)
    (direction : Fin 6 → ℝ) (hsum : ∑ atomIndex, direction atomIndex = 0)
    (hrows : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      totalEigenSquareRow tightVec selected ⬝ᵥ direction = 0) :
    direction = 0 := by
  refine crux.flatWeightDirection_eq_zero_of_activeFullSupport direction hsum tightVec hunit
    hEigen (fun selected hcard hmem => ?_) hfull
  rw [← eigenSquareRow_dotProduct selected hcard (tightVec selected) direction,
    ← totalEigenSquareRow_of_card tightVec hcard]
  exact hrows selected hmem

/-- **SIX ACTIVE BLOCKS UNDER ACTIVE FULL SUPPORT.**  With at most five argmax blocks
there is a nonzero direction on which every eigen-square row vanishes; the balanced
multiplier of `Gtz.SixThreeCrux.exists_multiplier_assembly_totalEigenSquareRow` then
makes it sum to zero, so it is a nonzero flat weight direction.  There is none. -/
theorem six_le_card_chartArgmaxFamily_of_activeFullSupport
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
    (hunit : ∀ selected : Finset (Fin 6), selected.card = 3 →
      tightVec selected ⬝ᵥ tightVec selected = 1)
    (hEigen : ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      (chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) *ᵥ tightVec selected
        = chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected • tightVec selected)
    (hfull : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ blockIndex : Fin 3, tightVec selected blockIndex ≠ 0) :
    6 ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  classical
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
  exact hnonzero (crux.eigenSquareRow_injective_of_activeFullSupport tightVec hunit hEigen hfull
    direction hsum hrows)

end SixThreeCrux

end Gtz
