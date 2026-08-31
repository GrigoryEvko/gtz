/-
# Joint extraction of a recentered projector residual and a full atom split

Normalize the difference of two nearby design projectors together with a
collapsing physical pair difference.  The projector difference has no weight
component, so its cluster limit is automatically a zero-weight chart tangent.
The norm of that tangent component plus the split ratio is exactly one.

This is the compactness interface for the final simple-merge exclusion.
-/
import Gtz.Wave.FiveThreeRecenteredSecantRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Filter Topology

/-- The flattened Euclidean projector difference of two designs. -/
noncomputable def designProjectionPairDisplacement
    {size rank : ℕ} (first second : WeightedDesign size rank) :
    EuclideanSpace ℝ (Fin size × Fin size) :=
  WithLp.toLp 2 fun coordinate =>
    projectionOfDesign first coordinate.1 coordinate.2
      - projectionOfDesign second coordinate.1 coordinate.2

@[simp] theorem designProjectionPairDisplacement_apply
    {size rank : ℕ} (first second : WeightedDesign size rank)
    (row column : Fin size) :
    (designProjectionPairDisplacement first second).ofLp (row, column)
      = projectionOfDesign first row column
        - projectionOfDesign second row column := rfl

/-- Two projector paths with a common limit have vanishing flattened
difference. -/
theorem tendsto_designProjectionPairDisplacement_zero
    {size rank : ℕ} (base : WeightedDesign size rank)
    (first second : ℕ → WeightedDesign size rank)
    (hfirst : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecond : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base))) :
    Tendsto (fun n => designProjectionPairDisplacement (first n) (second n))
      atTop (nhds 0) := by
  have hmatrix := hfirst.sub hsecond
  have hflat : Tendsto
      (fun n (coordinate : Fin size × Fin size) =>
        (projectionOfDesign (first n)-projectionOfDesign (second n))
          coordinate.1 coordinate.2)
      atTop (nhds (0 : (Fin size × Fin size) → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro coordinate
    simpa only [Matrix.sub_apply, sub_self, Pi.zero_apply] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmatrix
        coordinate.1) coordinate.2
  have hcontinuous : Continuous
      ((WithLp.linearEquiv 2 ℝ
        ((Fin size × Fin size) → ℝ)).symm) :=
    (WithLp.linearEquiv 2 ℝ
      ((Fin size × Fin size) → ℝ)).symm.toLinearMap
        |>.continuous_of_finiteDimensional
  have hlift := (hcontinuous.tendsto 0).comp hflat
  have hpath :
      ((WithLp.linearEquiv 2 ℝ
          ((Fin size × Fin size) → ℝ)).symm ∘
        fun n coordinate =>
          (projectionOfDesign (first n)-projectionOfDesign (second n))
            coordinate.1 coordinate.2)
        = fun n => designProjectionPairDisplacement (first n) (second n) := by
    funext n
    rfl
  rw [hpath] at hlift
  simpa only [map_zero] using hlift

/-- The normalized Euclidean projector residual has the corresponding matrix
secant as its coordinate limit. -/
theorem normalizedProjectionPairDisplacement_component_limits
    {size rank : ℕ} (first second : ℕ → WeightedDesign size rank)
    {splitScale : ℕ → ℝ} (hsplitPos : ∀ n, 0 < splitScale n)
    {chartLimit : EuclideanSpace ℝ (Fin size × Fin size)}
    (hchartLimit : Tendsto
      (fun n => normalizedSplitChartVector
        (designProjectionPairDisplacement (first n) (second n))
        (splitScale n)) atTop (nhds chartLimit)) :
    Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (splitChartScale
          (designProjectionPairDisplacement (first n) (second n))
          (splitScale n)))
      atTop (nhds (fun row column => chartLimit.ofLp (row, column))) := by
  apply tendsto_pi_nhds.mpr
  intro row
  apply tendsto_pi_nhds.mpr
  intro column
  have hcoordinate :=
    ((PiLp.continuous_apply 2
      (fun _ : Fin size × Fin size => ℝ) (row, column)).tendsto chartLimit).comp
        hchartLimit
  simpa only [Function.comp_def, normalizedSplitChartVector,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    designProjectionPairDisplacement_apply, projectorPairSecant,
    Matrix.smul_apply, Matrix.sub_apply, div_eq_inv_mul] using hcoordinate

/-- **THE RECENTERED FULL-SPLIT COMMON-SCALE EXTRACTION.** -/
theorem exists_designProjectionPairFullSplit_tangent_subseq
    {size rank : ℕ} (base : WeightedDesign size rank)
    (first second : ℕ → WeightedDesign size rank)
    (hfirst : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecond : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (difference : ℕ → Fin 3 → ℝ)
    (hdifference : Tendsto difference atTop (nhds 0))
    (hdifferenceNe : ∀ n, difference n ≠ 0) :
    ∃ (subseq : ℕ → ℕ) (velocity : Fin 3 → ℝ)
      (chartLimit : EuclideanSpace ℝ (Fin size × Fin size))
      (splitRatio : ℝ)
      (directionMatrix : Matrix (Fin size) (Fin size) ℝ),
      StrictMono subseq
        ∧ Tendsto (fun n => fullSplitDirection (difference (subseq n)))
            atTop (nhds velocity)
        ∧ velocity ⬝ᵥ velocity = 1
        ∧ Tendsto (fun n => normalizedSplitChartVector
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (difference (subseq n))))
            atTop (nhds chartLimit)
        ∧ Tendsto (fun n => normalizedSplitRatio
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (difference (subseq n))))
            atTop (nhds splitRatio)
        ∧ directionMatrix =
            (fun row column => chartLimit.ofLp (row, column))
        ∧ IsChartTangent (projectionOfDesign base) directionMatrix 0
        ∧ splitRatio ∈ Set.Icc (0 : ℝ) 1
        ∧ ‖chartLimit‖ + splitRatio = 1
        ∧ (∀ n, 0 < splitChartScale
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (difference (subseq n))))
        ∧ Tendsto (fun n => splitChartScale
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (difference (subseq n)))) atTop (nhds 0)
        ∧ (∀ n, 0 < fullSplitScale (difference (subseq n)))
        ∧ Tendsto (fun n => fullSplitScale (difference (subseq n)))
            atTop (nhds 0)
        ∧ (∀ n, fullSplitScale (difference (subseq n)) •
              fullSplitDirection (difference (subseq n))
            = difference (subseq n)) := by
  obtain ⟨firstSubseq, velocity, hfirstSubseq, hvelocity, hvelocityUnit,
      hsplitPos, hsplitZero, hsplitShape⟩ :=
    exists_fullSplitDirection_subseq hdifference hdifferenceNe
  let firstPath : ℕ → WeightedDesign size rank := first ∘ firstSubseq
  let secondPath : ℕ → WeightedDesign size rank := second ∘ firstSubseq
  let firstDifference : ℕ → Fin 3 → ℝ := difference ∘ firstSubseq
  have hfirstProjection : Tendsto
      (fun n => projectionOfDesign (firstPath n))
      atTop (nhds (projectionOfDesign base)) := by
    simpa only [firstPath, Function.comp_def] using
      hfirst.comp hfirstSubseq.tendsto_atTop
  have hsecondProjection : Tendsto
      (fun n => projectionOfDesign (secondPath n))
      atTop (nhds (projectionOfDesign base)) := by
    simpa only [secondPath, Function.comp_def] using
      hsecond.comp hfirstSubseq.tendsto_atTop
  have hchart : Tendsto
      (fun n => designProjectionPairDisplacement (firstPath n) (secondPath n))
      atTop (nhds 0) :=
    tendsto_designProjectionPairDisplacement_zero
      base firstPath secondPath hfirstProjection hsecondProjection
  have hfirstSplitPos : ∀ n, 0 < fullSplitScale (firstDifference n) := by
    intro n
    simpa only [firstDifference, Function.comp_def] using hsplitPos n
  have hfirstSplitZero : Tendsto
      (fun n => fullSplitScale (firstDifference n)) atTop (nhds 0) := by
    simpa only [firstDifference, Function.comp_def] using hsplitZero
  obtain ⟨secondSubseq, chartLimit, splitRatio, hsecondSubseq,
      hchartLimit, hratioLimit, hratioMem, hnormSum,
      hcommonPos, hcommonZero, _hchartShape⟩ :=
    exists_splitChart_commonScale_subseq hchart hfirstSplitPos hfirstSplitZero
  let subseq := firstSubseq ∘ secondSubseq
  let directionMatrix : Matrix (Fin size) (Fin size) ℝ :=
    fun row column => chartLimit.ofLp (row, column)
  have hmatrixLimit := normalizedProjectionPairDisplacement_component_limits
    (firstPath ∘ secondSubseq) (secondPath ∘ secondSubseq)
    (fun n => hfirstSplitPos (secondSubseq n))
    (by simpa only [Function.comp_def] using hchartLimit)
  have hfirstFinal : Tendsto
      (fun n => projectionOfDesign ((firstPath ∘ secondSubseq) n))
      atTop (nhds (projectionOfDesign base)) :=
    hfirstProjection.comp hsecondSubseq.tendsto_atTop
  have hsecondFinal : Tendsto
      (fun n => projectionOfDesign ((secondPath ∘ secondSubseq) n))
      atTop (nhds (projectionOfDesign base)) :=
    hsecondProjection.comp hsecondSubseq.tendsto_atTop
  have htangent : IsChartTangent (projectionOfDesign base)
      directionMatrix 0 := by
    exact isChartTangent_zeroWeight_of_designProjectionPairSecants
      base (firstPath ∘ secondSubseq) (secondPath ∘ secondSubseq)
      hfirstFinal hsecondFinal
      (fun n => splitChartScale
        (designProjectionPairDisplacement
          ((firstPath ∘ secondSubseq) n) ((secondPath ∘ secondSubseq) n))
        (fullSplitScale (firstDifference (secondSubseq n))))
      (by simpa only [directionMatrix] using hmatrixLimit)
  refine ⟨subseq, velocity, chartLimit, splitRatio, directionMatrix,
    hfirstSubseq.comp hsecondSubseq, ?_, hvelocityUnit, ?_, ?_, rfl,
    htangent, hratioMem, hnormSum, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [subseq, Function.comp_def] using
      hvelocity.comp hsecondSubseq.tendsto_atTop
  · simpa only [subseq, firstPath, secondPath, firstDifference,
      Function.comp_def] using hchartLimit
  · simpa only [subseq, firstPath, secondPath, firstDifference,
      Function.comp_def] using hratioLimit
  · intro n
    simpa only [subseq, firstPath, secondPath, firstDifference,
      Function.comp_def] using hcommonPos n
  · simpa only [subseq, firstPath, secondPath, firstDifference,
      Function.comp_def] using hcommonZero
  · intro n
    simpa only [subseq, firstDifference, Function.comp_def] using
      hfirstSplitPos (secondSubseq n)
  · simpa only [subseq, firstDifference, Function.comp_def] using
      hfirstSplitZero.comp hsecondSubseq.tendsto_atTop
  · intro n
    simpa only [subseq, firstDifference, Function.comp_def] using
      hsplitShape (secondSubseq n)

end Gtz
