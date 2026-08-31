/-
# Extracting the full two-copy split direction

The exact corrected-merge expansion contains the full atom difference.  Its
component parallel to the merged atom need not be comparable with the angular
component.  This module therefore normalizes the full difference, without an
unstated radial-rate hypothesis.
-/
import Gtz.Wave.SplitDeterminantIncrement

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- Euclidean size of a full pair difference. -/
noncomputable def fullSplitScale (difference : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (difference ⬝ᵥ difference)

/-- Unit direction of a full pair difference. -/
noncomputable def fullSplitDirection (difference : Fin 3 → ℝ) : Fin 3 → ℝ :=
  unitize difference

theorem fullSplitScale_pos {difference : Fin 3 → ℝ}
    (hdifference : difference ≠ 0) : 0 < fullSplitScale difference :=
  Real.sqrt_pos.mpr (dotProduct_self_pos hdifference)

theorem fullSplitDirection_unit {difference : Fin 3 → ℝ}
    (hdifference : difference ≠ 0) :
    fullSplitDirection difference ⬝ᵥ fullSplitDirection difference = 1 :=
  unitize_dotProduct_self hdifference

/-- The full difference is its positive scale times its unit direction. -/
theorem fullSplitScale_smul_direction {difference : Fin 3 → ℝ}
    (hdifference : difference ≠ 0) :
    fullSplitScale difference • fullSplitDirection difference = difference := by
  have hscale : fullSplitScale difference ≠ 0 :=
    (fullSplitScale_pos hdifference).ne'
  change Real.sqrt (difference ⬝ᵥ difference) ≠ 0 at hscale
  rw [fullSplitScale, fullSplitDirection, unitize, smul_smul,
    mul_inv_cancel₀ hscale, one_smul]

/-- The full difference divided by the joint chart/split scale is exactly the
split ratio times its unit direction. -/
theorem inv_splitChartScale_smul_difference_eq
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord)
    {difference : Fin 3 → ℝ} (hdifference : difference ≠ 0) :
    (splitChartScale chartVector (fullSplitScale difference))⁻¹ • difference
      = normalizedSplitRatio chartVector (fullSplitScale difference) •
          fullSplitDirection difference := by
  calc
    (splitChartScale chartVector (fullSplitScale difference))⁻¹ • difference
        = (splitChartScale chartVector (fullSplitScale difference))⁻¹ •
            (fullSplitScale difference • fullSplitDirection difference) := by
              rw [fullSplitScale_smul_direction hdifference]
    _ = normalizedSplitRatio chartVector (fullSplitScale difference) •
          fullSplitDirection difference := by
            rw [smul_smul, normalizedSplitRatio]
            congr 1
            ring

/-- Converging normalized split ratios and directions give the normalized
full pair-difference limit. -/
theorem tendsto_inv_splitChartScale_smul_difference
    {coord : Type*} [Fintype coord]
    (chartVector : ℕ → EuclideanSpace ℝ coord)
    (difference : ℕ → Fin 3 → ℝ) (hdifference : ∀ n, difference n ≠ 0)
    {splitRatio : ℝ} (hratio : Tendsto
      (fun n => normalizedSplitRatio (chartVector n)
        (fullSplitScale (difference n))) atTop (nhds splitRatio))
    {velocity : Fin 3 → ℝ} (hvelocity : Tendsto
      (fun n => fullSplitDirection (difference n)) atTop (nhds velocity)) :
    Tendsto (fun n =>
        (splitChartScale (chartVector n) (fullSplitScale (difference n)))⁻¹
          • difference n)
      atTop (nhds (splitRatio • velocity)) := by
  have hproduct := hratio.smul hvelocity
  refine hproduct.congr' (Filter.Eventually.of_forall fun n => ?_)
  exact (inv_splitChartScale_smul_difference_eq
    (chartVector n) (hdifference n)).symm

/-- Distinct labels of a primitive design have nonzero difference. -/
theorem atom_sub_ne_zero_of_isPrimitiveDesign
    {size rank : ℕ} (D : WeightedDesign size rank)
    (hprimitive : IsPrimitiveDesign D)
    {leftLabel rightLabel : Fin size} (hdistinct : leftLabel ≠ rightLabel) :
    D.atom leftLabel - D.atom rightLabel ≠ 0 := by
  intro hzero
  have heq : D.atom rightLabel = D.atom leftLabel := by
    exact (sub_eq_zero.mp hzero).symm
  exact hprimitive leftLabel rightLabel 1 hdistinct (by simpa using heq)

/-- A vanishing difference has vanishing full split scale. -/
theorem tendsto_fullSplitScale_zero
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0)) :
    Tendsto (fun n => fullSplitScale (difference n)) atTop (nhds 0) := by
  have henergy : Tendsto (fun n => difference n ⬝ᵥ difference n)
      atTop (nhds 0) := by
    simpa only [dotProduct_zero] using
      Gtz.Tendsto.dotProduct_finThree hdifference hdifference
  simpa only [fullSplitScale, Real.sqrt_zero] using henergy.sqrt

/-- **EVERY NONZERO COLLAPSING PAIR HAS A FULL UNIT SPLIT GERM.** -/
theorem exists_fullSplitDirection_subseq
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    (hdifferenceNe : ∀ n, difference n ≠ 0) :
    ∃ (subseq : ℕ → ℕ) (velocity : Fin 3 → ℝ),
      StrictMono subseq
        ∧ Tendsto (fun n => fullSplitDirection (difference (subseq n)))
            atTop (nhds velocity)
        ∧ velocity ⬝ᵥ velocity = 1
        ∧ (∀ n, 0 < fullSplitScale (difference (subseq n)))
        ∧ Tendsto (fun n => fullSplitScale (difference (subseq n)))
            atTop (nhds 0)
        ∧ (∀ n, fullSplitScale (difference (subseq n)) •
              fullSplitDirection (difference (subseq n))
            = difference (subseq n)) := by
  have hunit : ∀ n,
      fullSplitDirection (difference n) ⬝ᵥ
        fullSplitDirection (difference n) = 1 :=
    fun n => fullSplitDirection_unit (hdifferenceNe n)
  obtain ⟨velocity, hvelocityUnit, subseq, hsubseq, hvelocity⟩ :=
    isCompact_unitDotSphere.tendsto_subseq
      (x := fun n => fullSplitDirection (difference n)) hunit
  have hscale := (tendsto_fullSplitScale_zero hdifference).comp
    hsubseq.tendsto_atTop
  exact ⟨subseq, velocity, hsubseq,
    by simpa only [Function.comp_def] using hvelocity,
    hvelocityUnit, fun n => fullSplitScale_pos (hdifferenceNe (subseq n)),
    by simpa only [Function.comp_def] using hscale,
    fun n => fullSplitScale_smul_direction (hdifferenceNe (subseq n))⟩

/-- **THE ACTUAL FULL-SPLIT / CHART BLOW-UP.**  One subsequence carries both
the unit full-difference direction and the genuine corrected-design chart
tangent, normalized by their common positive scale. -/
theorem exists_designFullSplitChart_tangent_subseq
    {size rank : ℕ} (base : WeightedDesign size rank)
    (next : ℕ → WeightedDesign size rank)
    (hchart : Tendsto (fun n => designChartDisplacement base (next n))
      atTop (nhds 0))
    (difference : ℕ → Fin 3 → ℝ)
    (hdifference : Tendsto difference atTop (nhds 0))
    (hdifferenceNe : ∀ n, difference n ≠ 0) :
    ∃ (subseq : ℕ → ℕ) (velocity : Fin 3 → ℝ)
      (chartLimit : EuclideanSpace ℝ (Fin size × Fin size ⊕ Fin size))
      (splitRatio : ℝ)
      (directionMatrix : Matrix (Fin size) (Fin size) ℝ)
      (directionWeight : Fin size → ℝ),
      StrictMono subseq
        ∧ Tendsto (fun n => fullSplitDirection (difference (subseq n)))
            atTop (nhds velocity)
        ∧ velocity ⬝ᵥ velocity = 1
        ∧ Tendsto (fun n => normalizedSplitChartVector
            (designChartDisplacement base (next (subseq n)))
            (fullSplitScale (difference (subseq n))))
            atTop (nhds chartLimit)
        ∧ Tendsto (fun n => normalizedSplitRatio
            (designChartDisplacement base (next (subseq n)))
            (fullSplitScale (difference (subseq n))))
            atTop (nhds splitRatio)
        ∧ directionMatrix =
            (fun row column => chartLimit.ofLp (Sum.inl (row, column)))
        ∧ directionWeight = (fun label => chartLimit.ofLp (Sum.inr label))
        ∧ IsChartTangent (projectionOfDesign base)
            directionMatrix directionWeight
        ∧ splitRatio ∈ Set.Icc (0 : ℝ) 1
        ∧ ‖chartLimit‖ + splitRatio = 1
        ∧ (∀ n, 0 < splitChartScale
            (designChartDisplacement base (next (subseq n)))
            (fullSplitScale (difference (subseq n))))
        ∧ Tendsto (fun n => splitChartScale
            (designChartDisplacement base (next (subseq n)))
            (fullSplitScale (difference (subseq n)))) atTop (nhds 0)
        ∧ (∀ n, 0 < fullSplitScale (difference (subseq n)))
        ∧ Tendsto (fun n => fullSplitScale (difference (subseq n)))
            atTop (nhds 0)
        ∧ (∀ n, fullSplitScale (difference (subseq n)) •
              fullSplitDirection (difference (subseq n))
            = difference (subseq n)) := by
  obtain ⟨firstSubseq, velocity, hfirst, hvelocity, hvelocityUnit,
      hsplitPos, hsplitZero, hsplitShape⟩ :=
    exists_fullSplitDirection_subseq hdifference hdifferenceNe
  let firstNext : ℕ → WeightedDesign size rank := next ∘ firstSubseq
  let firstDifference : ℕ → Fin 3 → ℝ := difference ∘ firstSubseq
  have hfirstChart : Tendsto
      (fun n => designChartDisplacement base (firstNext n))
      atTop (nhds 0) := by
    simpa only [firstNext, Function.comp_def] using
      hchart.comp hfirst.tendsto_atTop
  have hfirstSplitPos : ∀ n, 0 < fullSplitScale (firstDifference n) := by
    intro n
    simpa only [firstDifference, Function.comp_def] using hsplitPos n
  have hfirstSplitZero : Tendsto
      (fun n => fullSplitScale (firstDifference n)) atTop (nhds 0) := by
    simpa only [firstDifference, Function.comp_def] using hsplitZero
  obtain ⟨secondSubseq, chartLimit, splitRatio, directionMatrix,
      directionWeight, hsecond, hchartLimit, hratioLimit,
      hdirectionMatrix, hdirectionWeight, htangent, hratioMem,
      hnormSum, hcommonPos, hcommonZero⟩ :=
    exists_designSplitChart_tangent_subseq base firstNext hfirstChart
      hfirstSplitPos hfirstSplitZero
  let subseq := firstSubseq ∘ secondSubseq
  have hsubseq : StrictMono subseq := hfirst.comp hsecond
  have hvelocity' : Tendsto
      (fun n => fullSplitDirection (difference (subseq n)))
      atTop (nhds velocity) := by
    simpa only [subseq, Function.comp_def] using
      hvelocity.comp hsecond.tendsto_atTop
  refine ⟨subseq, velocity, chartLimit, splitRatio, directionMatrix,
    directionWeight, hsubseq, hvelocity', hvelocityUnit, ?_, ?_,
    hdirectionMatrix, hdirectionWeight, htangent, hratioMem, hnormSum,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [subseq, firstNext, firstDifference, Function.comp_def] using
      hchartLimit
  · simpa only [subseq, firstNext, firstDifference, Function.comp_def] using
      hratioLimit
  · intro n
    simpa only [subseq, firstNext, firstDifference, Function.comp_def] using
      hcommonPos n
  · simpa only [subseq, firstNext, firstDifference, Function.comp_def] using
      hcommonZero
  · intro n
    simpa only [subseq, firstDifference, Function.comp_def] using
      hfirstSplitPos (secondSubseq n)
  · simpa only [subseq, firstDifference, Function.comp_def] using
      hfirstSplitZero.comp hsecond.tendsto_atTop
  · intro n
    simpa only [subseq, firstDifference, Function.comp_def] using
      hsplitShape (secondSubseq n)

end Gtz
