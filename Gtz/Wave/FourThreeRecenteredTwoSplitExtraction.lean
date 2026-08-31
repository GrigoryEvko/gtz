/-
# Joint extraction of a four-point residual and two full splits

Extract unit directions for two collapsing atom differences, then normalize
their two positive scales together with the same-weight four-point projector
residual.  The chart component is a zero-weight tangent at the common
four-three tie, and the two split ratios plus its norm sum to one.
-/
import Gtz.Wave.TwoSplitChartCommonScale
import Gtz.Wave.FiveThreeRecenteredFullSplitExtraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Filter Topology

/-- Coordinate limit of a projector-pair residual under the two-split scale. -/
theorem normalizedTwoSplitProjectionPair_component_limits
    {size rank : ℕ} (first second : ℕ → WeightedDesign size rank)
    (firstScale secondScale : ℕ → ℝ)
    {chartLimit : EuclideanSpace ℝ (Fin size × Fin size)}
    (hchartLimit : Tendsto (fun n => normalizedTwoSplitChartVector
      (designProjectionPairDisplacement (first n) (second n))
      (firstScale n) (secondScale n)) atTop (nhds chartLimit)) :
    Tendsto (fun n => projectorPairSecant
      (projectionOfDesign (first n)) (projectionOfDesign (second n))
      (twoSplitChartScale
        (designProjectionPairDisplacement (first n) (second n))
        (firstScale n) (secondScale n)))
      atTop (nhds (fun row column => chartLimit.ofLp (row, column))) := by
  apply tendsto_pi_nhds.mpr
  intro row
  apply tendsto_pi_nhds.mpr
  intro column
  have hcoordinate :=
    ((PiLp.continuous_apply 2
      (fun _ : Fin size × Fin size => ℝ) (row, column)).tendsto chartLimit).comp
        hchartLimit
  simpa only [Function.comp_def, normalizedTwoSplitChartVector,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    designProjectionPairDisplacement_apply, projectorPairSecant,
    Matrix.smul_apply, Matrix.sub_apply, div_eq_inv_mul] using hcoordinate

/-- **THE RECENTERED TWO-SPLIT COMMON-SCALE EXTRACTION.** -/
theorem exists_designProjectionPairTwoFullSplit_tangent_subseq
    {size rank : ℕ} (base : WeightedDesign size rank)
    (first second : ℕ → WeightedDesign size rank)
    (hfirst : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecond : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (firstDifference secondDifference : ℕ → Fin 3 → ℝ)
    (hfirstDifference : Tendsto firstDifference atTop (nhds 0))
    (hsecondDifference : Tendsto secondDifference atTop (nhds 0))
    (hfirstNe : ∀ n, firstDifference n ≠ 0)
    (hsecondNe : ∀ n, secondDifference n ≠ 0) :
    ∃ (subseq : ℕ → ℕ) (firstVelocity secondVelocity : Fin 3 → ℝ)
      (chartLimit : EuclideanSpace ℝ (Fin size × Fin size))
      (firstRatio secondRatio : ℝ)
      (directionMatrix : Matrix (Fin size) (Fin size) ℝ),
      StrictMono subseq
        ∧ Tendsto (fun n => fullSplitDirection (firstDifference (subseq n)))
            atTop (nhds firstVelocity)
        ∧ firstVelocity ⬝ᵥ firstVelocity = 1
        ∧ Tendsto (fun n => fullSplitDirection (secondDifference (subseq n)))
            atTop (nhds secondVelocity)
        ∧ secondVelocity ⬝ᵥ secondVelocity = 1
        ∧ Tendsto (fun n => normalizedTwoSplitChartVector
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (firstDifference (subseq n)))
            (fullSplitScale (secondDifference (subseq n))))
            atTop (nhds chartLimit)
        ∧ Tendsto (fun n => normalizedFirstSplitRatio
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (firstDifference (subseq n)))
            (fullSplitScale (secondDifference (subseq n))))
            atTop (nhds firstRatio)
        ∧ Tendsto (fun n => normalizedSecondSplitRatio
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (firstDifference (subseq n)))
            (fullSplitScale (secondDifference (subseq n))))
            atTop (nhds secondRatio)
        ∧ directionMatrix = (fun row column => chartLimit.ofLp (row, column))
        ∧ IsChartTangent (projectionOfDesign base) directionMatrix 0
        ∧ ‖chartLimit‖+firstRatio+secondRatio = 1
        ∧ (∀ n, 0 < twoSplitChartScale
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (firstDifference (subseq n)))
            (fullSplitScale (secondDifference (subseq n))))
        ∧ Tendsto (fun n => twoSplitChartScale
            (designProjectionPairDisplacement
              (first (subseq n)) (second (subseq n)))
            (fullSplitScale (firstDifference (subseq n)))
            (fullSplitScale (secondDifference (subseq n)))) atTop (nhds 0)
        ∧ Tendsto (fun n =>
            (twoSplitChartScale
              (designProjectionPairDisplacement
                (first (subseq n)) (second (subseq n)))
              (fullSplitScale (firstDifference (subseq n)))
              (fullSplitScale (secondDifference (subseq n))))⁻¹
              • firstDifference (subseq n))
            atTop (nhds (firstRatio • firstVelocity))
        ∧ Tendsto (fun n =>
            (twoSplitChartScale
              (designProjectionPairDisplacement
                (first (subseq n)) (second (subseq n)))
              (fullSplitScale (firstDifference (subseq n)))
              (fullSplitScale (secondDifference (subseq n))))⁻¹
              • secondDifference (subseq n))
            atTop (nhds (secondRatio • secondVelocity)) := by
  obtain ⟨firstSubseq, firstVelocity, hfirstSubseq, hfirstVelocity,
      hfirstUnit, _hfirstScalePos, _hfirstScaleZero, _hfirstShape⟩ :=
    exists_fullSplitDirection_subseq hfirstDifference hfirstNe
  let secondDifference₁ := secondDifference ∘ firstSubseq
  have hsecondDifference₁ : Tendsto secondDifference₁ atTop (nhds 0) :=
    hsecondDifference.comp hfirstSubseq.tendsto_atTop
  have hsecondNe₁ : ∀ n, secondDifference₁ n ≠ 0 :=
    fun n => hsecondNe (firstSubseq n)
  obtain ⟨secondSubseq, secondVelocity, hsecondSubseq, hsecondVelocity,
      hsecondUnit, _hsecondScalePos, _hsecondScaleZero, _hsecondShape⟩ :=
    exists_fullSplitDirection_subseq hsecondDifference₁ hsecondNe₁
  let preSubseq := firstSubseq ∘ secondSubseq
  let firstPath := first ∘ preSubseq
  let secondPath := second ∘ preSubseq
  let firstDifference₂ := firstDifference ∘ preSubseq
  let secondDifference₂ := secondDifference ∘ preSubseq
  have hpreSubseq : StrictMono preSubseq := hfirstSubseq.comp hsecondSubseq
  have hfirstVelocity₂ : Tendsto
      (fun n => fullSplitDirection (firstDifference₂ n))
      atTop (nhds firstVelocity) := by
    simpa only [firstDifference₂, preSubseq, Function.comp_def] using
      hfirstVelocity.comp hsecondSubseq.tendsto_atTop
  have hsecondVelocity₂ : Tendsto
      (fun n => fullSplitDirection (secondDifference₂ n))
      atTop (nhds secondVelocity) := by
    simpa only [secondDifference₂, secondDifference₁, preSubseq,
      Function.comp_def] using hsecondVelocity
  have hfirstProjection₂ : Tendsto
      (fun n => projectionOfDesign (firstPath n))
      atTop (nhds (projectionOfDesign base)) :=
    hfirst.comp hpreSubseq.tendsto_atTop
  have hsecondProjection₂ : Tendsto
      (fun n => projectionOfDesign (secondPath n))
      atTop (nhds (projectionOfDesign base)) :=
    hsecond.comp hpreSubseq.tendsto_atTop
  have hchart := tendsto_designProjectionPairDisplacement_zero
    base firstPath secondPath hfirstProjection₂ hsecondProjection₂
  have hfirstScalePos₂ : ∀ n, 0 < fullSplitScale (firstDifference₂ n) :=
    fun n => fullSplitScale_pos (hfirstNe (preSubseq n))
  have hsecondScalePos₂ : ∀ n, 0 < fullSplitScale (secondDifference₂ n) :=
    fun n => fullSplitScale_pos (hsecondNe (preSubseq n))
  have hfirstScaleZero₂ : Tendsto
      (fun n => fullSplitScale (firstDifference₂ n)) atTop (nhds 0) :=
    (tendsto_fullSplitScale_zero hfirstDifference).comp
      hpreSubseq.tendsto_atTop
  have hsecondScaleZero₂ : Tendsto
      (fun n => fullSplitScale (secondDifference₂ n)) atTop (nhds 0) :=
    (tendsto_fullSplitScale_zero hsecondDifference).comp
      hpreSubseq.tendsto_atTop
  obtain ⟨thirdSubseq, chartLimit, firstRatio, secondRatio,
      hthirdSubseq, hchartLimit, hfirstRatioLimit, hsecondRatioLimit,
      _hfirstRatioMem, _hsecondRatioMem, hnormSum,
      hcommonPos, hcommonZero⟩ :=
    exists_twoSplitChart_commonScale_subseq hchart
      hfirstScalePos₂ hsecondScalePos₂ hfirstScaleZero₂ hsecondScaleZero₂
  let subseq := preSubseq ∘ thirdSubseq
  let directionMatrix : Matrix (Fin size) (Fin size) ℝ :=
    fun row column => chartLimit.ofLp (row, column)
  have hmatrixLimit := normalizedTwoSplitProjectionPair_component_limits
    (firstPath ∘ thirdSubseq) (secondPath ∘ thirdSubseq)
    (fun n => fullSplitScale (firstDifference₂ (thirdSubseq n)))
    (fun n => fullSplitScale (secondDifference₂ (thirdSubseq n)))
    (by simpa only [Function.comp_def] using hchartLimit)
  have hfirstFinal := hfirstProjection₂.comp hthirdSubseq.tendsto_atTop
  have hsecondFinal := hsecondProjection₂.comp hthirdSubseq.tendsto_atTop
  have htangent : IsChartTangent (projectionOfDesign base)
      directionMatrix 0 :=
    isChartTangent_zeroWeight_of_designProjectionPairSecants
      base (firstPath ∘ thirdSubseq) (secondPath ∘ thirdSubseq)
      hfirstFinal hsecondFinal
      (fun n => twoSplitChartScale
        (designProjectionPairDisplacement
          ((firstPath ∘ thirdSubseq) n) ((secondPath ∘ thirdSubseq) n))
        (fullSplitScale (firstDifference₂ (thirdSubseq n)))
        (fullSplitScale (secondDifference₂ (thirdSubseq n))))
      (by simpa only [directionMatrix] using hmatrixLimit)
  have hfirstNormalized := tendsto_inv_twoSplitChartScale_smul_firstDifference
    (fun n => designProjectionPairDisplacement
      (firstPath (thirdSubseq n)) (secondPath (thirdSubseq n)))
    (fun n => firstDifference₂ (thirdSubseq n))
    (fun n => secondDifference₂ (thirdSubseq n))
    (fun n => hfirstNe (subseq n))
    (by simpa only [Function.comp_def] using hfirstRatioLimit)
    (hfirstVelocity₂.comp hthirdSubseq.tendsto_atTop)
  have hsecondNormalized := tendsto_inv_twoSplitChartScale_smul_secondDifference
    (fun n => designProjectionPairDisplacement
      (firstPath (thirdSubseq n)) (secondPath (thirdSubseq n)))
    (fun n => firstDifference₂ (thirdSubseq n))
    (fun n => secondDifference₂ (thirdSubseq n))
    (fun n => hsecondNe (subseq n))
    (by simpa only [Function.comp_def] using hsecondRatioLimit)
    (hsecondVelocity₂.comp hthirdSubseq.tendsto_atTop)
  refine ⟨subseq, firstVelocity, secondVelocity, chartLimit,
    firstRatio, secondRatio, directionMatrix, hpreSubseq.comp hthirdSubseq,
    ?_, hfirstUnit, ?_, hsecondUnit, ?_, ?_, ?_, rfl, htangent,
    hnormSum, ?_, ?_, ?_, ?_⟩
  · simpa only [subseq, firstDifference₂, Function.comp_def] using
      hfirstVelocity₂.comp hthirdSubseq.tendsto_atTop
  · simpa only [subseq, secondDifference₂, Function.comp_def] using
      hsecondVelocity₂.comp hthirdSubseq.tendsto_atTop
  · simpa only [subseq, firstPath, secondPath, firstDifference₂,
      secondDifference₂, Function.comp_def] using hchartLimit
  · simpa only [subseq, firstPath, secondPath, firstDifference₂,
      secondDifference₂, Function.comp_def] using hfirstRatioLimit
  · simpa only [subseq, firstPath, secondPath, firstDifference₂,
      secondDifference₂, Function.comp_def] using hsecondRatioLimit
  · intro n
    simpa only [subseq, firstPath, secondPath, firstDifference₂,
      secondDifference₂, Function.comp_def] using hcommonPos n
  · simpa only [subseq, firstPath, secondPath, firstDifference₂,
      secondDifference₂, Function.comp_def] using hcommonZero
  · simpa only [subseq, firstPath, secondPath, firstDifference₂,
      secondDifference₂, Function.comp_def] using hfirstNormalized
  · simpa only [subseq, firstPath, secondPath, firstDifference₂,
      secondDifference₂, Function.comp_def] using hsecondNormalized

end Gtz
