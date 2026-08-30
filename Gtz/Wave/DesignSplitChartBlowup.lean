/-
# The common-scale blow-up of actual weighted-design charts

Flatten the projector and weight differences of two weighted designs into one
Euclidean chart-displacement vector.  The common-scale compactness theorem then
produces a subsequential limit.  Reading its coordinates and applying the
secant theorem proves that this limit is an actual `IsChartTangent`.
-/
import Gtz.Wave.SplitChartCommonScale

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- Projector entries and weight entries flattened into one Euclidean vector. -/
noncomputable def designChartDisplacement
    {size rank : ℕ} (base next : WeightedDesign size rank) :
    EuclideanSpace ℝ (Fin size × Fin size ⊕ Fin size) :=
  WithLp.toLp 2 fun coordinate =>
    match coordinate with
    | Sum.inl (row, column) =>
        projectionOfDesign next row column - projectionOfDesign base row column
    | Sum.inr label => next.weight label - base.weight label

@[simp] theorem designChartDisplacement_matrix_apply
    {size rank : ℕ} (base next : WeightedDesign size rank)
    (row column : Fin size) :
    (designChartDisplacement base next).ofLp (Sum.inl (row, column))
      = projectionOfDesign next row column
        - projectionOfDesign base row column := rfl

@[simp] theorem designChartDisplacement_weight_apply
    {size rank : ℕ} (base next : WeightedDesign size rank)
    (label : Fin size) :
    (designChartDisplacement base next).ofLp (Sum.inr label)
      = next.weight label - base.weight label := rfl

theorem normalized_designChartDisplacement_matrix_apply
    {size rank : ℕ} (base next : WeightedDesign size rank)
    {splitScale : ℝ} (_hsplit : 0 < splitScale)
    (row column : Fin size) :
    (normalizedSplitChartVector (designChartDisplacement base next) splitScale).ofLp
        (Sum.inl (row, column))
      = (projectionOfDesign next row column - projectionOfDesign base row column)
          / splitChartScale (designChartDisplacement base next) splitScale := by
  rw [normalizedSplitChartVector, WithLp.ofLp_smul]
  simp only [Pi.smul_apply, smul_eq_mul,
    designChartDisplacement_matrix_apply, div_eq_inv_mul]

theorem normalized_designChartDisplacement_weight_apply
    {size rank : ℕ} (base next : WeightedDesign size rank)
    {splitScale : ℝ} (_hsplit : 0 < splitScale)
    (label : Fin size) :
    (normalizedSplitChartVector (designChartDisplacement base next) splitScale).ofLp
        (Sum.inr label)
      = (next.weight label - base.weight label)
          / splitChartScale (designChartDisplacement base next) splitScale := by
  rw [normalizedSplitChartVector, WithLp.ofLp_smul]
  simp only [Pi.smul_apply, smul_eq_mul,
    designChartDisplacement_weight_apply, div_eq_inv_mul]

/-- **THE ACTUAL DESIGN BLOW-UP HAS A CHART-TANGENT LIMIT.** -/
theorem exists_designSplitChart_tangent_subseq
    {size rank : ℕ} (base : WeightedDesign size rank)
    (next : ℕ → WeightedDesign size rank)
    (hchart : Tendsto (fun n => designChartDisplacement base (next n))
      atTop (nhds 0))
    {splitScale : ℕ → ℝ} (hsplitPos : ∀ n, 0 < splitScale n)
    (hsplit : Tendsto splitScale atTop (nhds 0)) :
    ∃ (subseq : ℕ → ℕ)
      (chartLimit : EuclideanSpace ℝ (Fin size × Fin size ⊕ Fin size))
      (splitRatio : ℝ)
      (directionMatrix : Matrix (Fin size) (Fin size) ℝ)
      (directionWeight : Fin size → ℝ),
      StrictMono subseq
        ∧ Tendsto (fun n => normalizedSplitChartVector
            (designChartDisplacement base (next (subseq n)))
            (splitScale (subseq n))) atTop (nhds chartLimit)
        ∧ Tendsto (fun n => normalizedSplitRatio
            (designChartDisplacement base (next (subseq n)))
            (splitScale (subseq n))) atTop (nhds splitRatio)
        ∧ directionMatrix = (fun row column => chartLimit.ofLp (Sum.inl (row, column)))
        ∧ directionWeight = (fun label => chartLimit.ofLp (Sum.inr label))
        ∧ IsChartTangent (projectionOfDesign base)
            directionMatrix directionWeight
        ∧ splitRatio ∈ Set.Icc (0 : ℝ) 1
        ∧ ‖chartLimit‖ + splitRatio = 1
        ∧ (∀ n, 0 < splitChartScale
            (designChartDisplacement base (next (subseq n)))
            (splitScale (subseq n)))
        ∧ Tendsto (fun n => splitChartScale
            (designChartDisplacement base (next (subseq n)))
            (splitScale (subseq n))) atTop (nhds 0) := by
  obtain ⟨subseq, chartLimit, splitRatio, hsubseq, hchartLimit,
      hratioLimit, hratioMem, hnormSum, hscalePos, hscale, _hscaleVector⟩ :=
    exists_splitChart_commonScale_subseq hchart hsplitPos hsplit
  let directionMatrix : Matrix (Fin size) (Fin size) ℝ := fun row column =>
    chartLimit.ofLp (Sum.inl (row, column))
  let directionWeight : Fin size → ℝ := fun label =>
    chartLimit.ofLp (Sum.inr label)
  have hmatrixLimit : Tendsto
      (fun n => (splitChartScale
        (designChartDisplacement base (next (subseq n)))
        (splitScale (subseq n)))⁻¹ •
          (projectionOfDesign (next (subseq n)) - projectionOfDesign base))
      atTop (nhds directionMatrix) := by
    apply tendsto_pi_nhds.mpr
    intro row
    apply tendsto_pi_nhds.mpr
    intro column
    have hcoordinate :=
      ((PiLp.continuous_apply 2
        (fun _ : Fin size × Fin size ⊕ Fin size => ℝ)
        (Sum.inl (row, column))).tendsto chartLimit).comp hchartLimit
    simpa only [Function.comp_def, directionMatrix, Matrix.smul_apply,
      Matrix.sub_apply,
      normalized_designChartDisplacement_matrix_apply
        base _ (hsplitPos (subseq _)), smul_eq_mul, div_eq_inv_mul]
      using hcoordinate
  have hweightLimit : Tendsto
      (fun n label => ((next (subseq n)).weight label - base.weight label)
        / splitChartScale
          (designChartDisplacement base (next (subseq n)))
          (splitScale (subseq n)))
      atTop (nhds directionWeight) := by
    apply tendsto_pi_nhds.mpr
    intro label
    have hcoordinate :=
      ((PiLp.continuous_apply 2
        (fun _ : Fin size × Fin size ⊕ Fin size => ℝ)
        (Sum.inr label)).tendsto chartLimit).comp hchartLimit
    simpa only [Function.comp_def, directionWeight,
      normalized_designChartDisplacement_weight_apply
        base _ (hsplitPos (subseq _))]
      using hcoordinate
  have htangent : IsChartTangent (projectionOfDesign base)
      directionMatrix directionWeight :=
    isChartTangent_of_design_secants base (next ∘ subseq)
      hscalePos hscale hmatrixLimit hweightLimit
  exact ⟨subseq, chartLimit, splitRatio, directionMatrix, directionWeight,
    hsubseq, hchartLimit, hratioLimit, rfl, rfl, htangent, hratioMem,
    hnormSum, hscalePos, hscale⟩

end Gtz
