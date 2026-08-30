/-
# A common scale for chart motion and angular splitting

Normalize a collapsing configuration by the sum of two nonnegative sizes:
the positive centered split scale and the norm of the chart displacement.
Compactness gives a subsequential chart direction and split ratio.  Their
sizes add to one, so the blow-up has exactly two honest regimes: a live split
ratio, or a nonzero unit chart direction.
-/
import Gtz.Wave.CenteredSplitExtraction
import Mathlib.Topology.MetricSpace.ProperSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Filter Topology

/-- The joint positive scale. -/
noncomputable def splitChartScale
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) (splitScale : ℝ) : ℝ :=
  splitScale + ‖chartVector‖

/-- The chart component normalized by the joint scale. -/
noncomputable def normalizedSplitChartVector
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) (splitScale : ℝ) :
    EuclideanSpace ℝ coord :=
  (splitChartScale chartVector splitScale)⁻¹ • chartVector

/-- The split share of the joint scale. -/
noncomputable def normalizedSplitRatio
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) (splitScale : ℝ) : ℝ :=
  splitScale / splitChartScale chartVector splitScale

theorem splitChartScale_pos
    {coord : Type*} [Fintype coord]
    {chartVector : EuclideanSpace ℝ coord} {splitScale : ℝ}
    (hsplit : 0 < splitScale) :
    0 < splitChartScale chartVector splitScale := by
  exact add_pos_of_pos_of_nonneg hsplit (norm_nonneg chartVector)

/-- The two normalized sizes sum to one. -/
theorem norm_normalizedSplitChartVector_add_ratio
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) {splitScale : ℝ}
    (hsplit : 0 < splitScale) :
    ‖normalizedSplitChartVector chartVector splitScale‖
      + normalizedSplitRatio chartVector splitScale = 1 := by
  have htotal : 0 < splitChartScale chartVector splitScale :=
    splitChartScale_pos hsplit
  rw [normalizedSplitChartVector, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr htotal), normalizedSplitRatio]
  rw [inv_eq_one_div]
  field_simp [htotal.ne']
  rw [splitChartScale]
  ring

/-- The split ratio lies in the unit interval. -/
theorem normalizedSplitRatio_mem_Icc
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) {splitScale : ℝ}
    (hsplit : 0 < splitScale) :
    normalizedSplitRatio chartVector splitScale ∈ Set.Icc (0 : ℝ) 1 := by
  have htotal : 0 < splitChartScale chartVector splitScale :=
    splitChartScale_pos hsplit
  refine ⟨(div_nonneg hsplit.le htotal.le), ?_⟩
  exact (div_le_one htotal).mpr (by
    rw [splitChartScale]
    exact le_add_of_nonneg_right (norm_nonneg chartVector))

/-- The normalized chart vector lies in the closed unit ball. -/
theorem normalizedSplitChartVector_mem_closedBall
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) {splitScale : ℝ}
    (hsplit : 0 < splitScale) :
    normalizedSplitChartVector chartVector splitScale ∈
      Metric.closedBall (0 : EuclideanSpace ℝ coord) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsum := norm_normalizedSplitChartVector_add_ratio chartVector hsplit
  have hratio := (normalizedSplitRatio_mem_Icc chartVector hsplit).1
  linarith

/-- The original chart displacement is the joint scale times its normalized
component. -/
theorem splitChartScale_smul_normalized_eq
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) {splitScale : ℝ}
    (hsplit : 0 < splitScale) :
    splitChartScale chartVector splitScale •
        normalizedSplitChartVector chartVector splitScale = chartVector := by
  have htotal : splitChartScale chartVector splitScale ≠ 0 :=
    ne_of_gt (splitChartScale_pos hsplit)
  rw [normalizedSplitChartVector, smul_smul,
    mul_inv_cancel₀ htotal, one_smul]

/-- **THE COMMON-SCALE SUBSEQUENCE.** -/
theorem exists_splitChart_commonScale_subseq
    {coord : Type*} [Fintype coord]
    {chartVector : ℕ → EuclideanSpace ℝ coord}
    (hchart : Tendsto chartVector atTop (nhds 0))
    {splitScale : ℕ → ℝ} (hsplitPos : ∀ n, 0 < splitScale n)
    (hsplit : Tendsto splitScale atTop (nhds 0)) :
    ∃ (subseq : ℕ → ℕ) (chartLimit : EuclideanSpace ℝ coord)
      (splitRatio : ℝ),
      StrictMono subseq
        ∧ Tendsto (fun n => normalizedSplitChartVector
            (chartVector (subseq n)) (splitScale (subseq n))) atTop
            (nhds chartLimit)
        ∧ Tendsto (fun n => normalizedSplitRatio
            (chartVector (subseq n)) (splitScale (subseq n))) atTop
            (nhds splitRatio)
        ∧ splitRatio ∈ Set.Icc (0 : ℝ) 1
        ∧ ‖chartLimit‖ + splitRatio = 1
        ∧ (∀ n, 0 < splitChartScale
            (chartVector (subseq n)) (splitScale (subseq n)))
        ∧ Tendsto (fun n => splitChartScale
            (chartVector (subseq n)) (splitScale (subseq n))) atTop (nhds 0)
        ∧ (∀ n, splitChartScale
            (chartVector (subseq n)) (splitScale (subseq n)) •
              normalizedSplitChartVector
                (chartVector (subseq n)) (splitScale (subseq n))
            = chartVector (subseq n)) := by
  let normalizedPair : ℕ → EuclideanSpace ℝ coord × ℝ := fun n =>
    (normalizedSplitChartVector (chartVector n) (splitScale n),
      normalizedSplitRatio (chartVector n) (splitScale n))
  let compactSet : Set (EuclideanSpace ℝ coord × ℝ) :=
    Metric.closedBall 0 1 ×ˢ Set.Icc 0 1
  have hcompact : IsCompact compactSet := by
    dsimp only [compactSet]
    exact (ProperSpace.isCompact_closedBall
      (0 : EuclideanSpace ℝ coord) 1).prod
        (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
  have hmem : ∀ n, normalizedPair n ∈ compactSet := by
    intro n
    exact ⟨normalizedSplitChartVector_mem_closedBall
        (chartVector n) (hsplitPos n),
      normalizedSplitRatio_mem_Icc (chartVector n) (hsplitPos n)⟩
  obtain ⟨limitPair, hlimitMem, subseq, hsubseq, hlimit⟩ :=
    hcompact.tendsto_subseq (x := normalizedPair) hmem
  let chartLimit := limitPair.1
  let splitRatio := limitPair.2
  have hchartLimit : Tendsto
      (fun n => normalizedSplitChartVector
        (chartVector (subseq n)) (splitScale (subseq n))) atTop
      (nhds chartLimit) := by
    simpa only [normalizedPair, chartLimit, Function.comp_def] using
      (continuous_fst.tendsto limitPair).comp hlimit
  have hratioLimit : Tendsto
      (fun n => normalizedSplitRatio
        (chartVector (subseq n)) (splitScale (subseq n))) atTop
      (nhds splitRatio) := by
    simpa only [normalizedPair, splitRatio, Function.comp_def] using
      (continuous_snd.tendsto limitPair).comp hlimit
  have hsumLimit : ‖chartLimit‖ + splitRatio = 1 := by
    have hcontinuous : Continuous
        (fun pair : EuclideanSpace ℝ coord × ℝ => ‖pair.1‖ + pair.2) :=
      (continuous_norm.comp continuous_fst).add continuous_snd
    have htendsto := (hcontinuous.tendsto limitPair).comp hlimit
    have hone : Tendsto
        (fun n => ‖((normalizedPair ∘ subseq) n).1‖
          + ((normalizedPair ∘ subseq) n).2) atTop (nhds 1) := by
      have hpoint : ∀ n,
          ‖(normalizedPair (subseq n)).1‖ + (normalizedPair (subseq n)).2 = 1 := by
        intro n
        exact norm_normalizedSplitChartVector_add_ratio
          (chartVector (subseq n)) (hsplitPos (subseq n))
      simpa only [Function.comp_apply, hpoint] using tendsto_const_nhds
    exact tendsto_nhds_unique htendsto hone
  have hchartNorm : Tendsto (fun n => ‖chartVector n‖) atTop (nhds 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.tendsto 0).comp hchart
  have htotal : Tendsto
      (fun n => splitChartScale (chartVector n) (splitScale n)) atTop
      (nhds 0) := by
    simpa only [splitChartScale, zero_add] using hsplit.add hchartNorm
  have htotalSubseq : Tendsto
      (fun n => splitChartScale
        (chartVector (subseq n)) (splitScale (subseq n))) atTop
      (nhds 0) := by
    simpa only [Function.comp_def] using htotal.comp hsubseq.tendsto_atTop
  refine ⟨subseq, chartLimit, splitRatio, hsubseq, hchartLimit, hratioLimit,
    hlimitMem.2, hsumLimit, fun n => splitChartScale_pos (hsplitPos (subseq n)),
    htotalSubseq, fun n => ?_⟩
  exact splitChartScale_smul_normalized_eq
    (chartVector (subseq n)) (hsplitPos (subseq n))

/-- The common-scale limit has a genuine live component: either the split
ratio is positive, or the chart limit has unit norm. -/
theorem splitRatio_pos_or_chartLimit_unit
    {coord : Type*} [Fintype coord]
    {chartLimit : EuclideanSpace ℝ coord} {splitRatio : ℝ}
    (hratio : 0 ≤ splitRatio) (hsum : ‖chartLimit‖ + splitRatio = 1) :
    0 < splitRatio ∨ ‖chartLimit‖ = 1 := by
  rcases eq_or_lt_of_le hratio with hzero | hpos
  · right
    linarith
  · exact Or.inl hpos

end Gtz
