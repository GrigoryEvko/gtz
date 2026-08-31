/-
# A common scale for one chart residual and two physical splits

Normalize three nonnegative sizes by their sum: the Euclidean chart norm and
two positive split scales.  Compactness gives a subsequential chart limit and
two split ratios whose sizes add exactly to one.
-/
import Gtz.Wave.FourThreeZeroWeightTangentRigidity
import Gtz.Wave.SplitChartCommonScale

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Filter Topology

noncomputable def twoSplitChartScale
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) (firstScale secondScale : ℝ) : ℝ :=
  firstScale+secondScale+‖chartVector‖

noncomputable def normalizedTwoSplitChartVector
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) (firstScale secondScale : ℝ) :
    EuclideanSpace ℝ coord :=
  (twoSplitChartScale chartVector firstScale secondScale)⁻¹ • chartVector

noncomputable def normalizedFirstSplitRatio
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) (firstScale secondScale : ℝ) : ℝ :=
  firstScale/twoSplitChartScale chartVector firstScale secondScale

noncomputable def normalizedSecondSplitRatio
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) (firstScale secondScale : ℝ) : ℝ :=
  secondScale/twoSplitChartScale chartVector firstScale secondScale

theorem twoSplitChartScale_pos
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord)
    {firstScale secondScale : ℝ} (hfirst : 0 < firstScale)
    (hsecond : 0 < secondScale) :
    0 < twoSplitChartScale chartVector firstScale secondScale := by
  exact add_pos_of_pos_of_nonneg (add_pos hfirst hsecond) (norm_nonneg _)

theorem norm_normalizedTwoSplitChartVector_add_ratios
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord)
    {firstScale secondScale : ℝ} (hfirst : 0 < firstScale)
    (hsecond : 0 < secondScale) :
    ‖normalizedTwoSplitChartVector chartVector firstScale secondScale‖
      + normalizedFirstSplitRatio chartVector firstScale secondScale
      + normalizedSecondSplitRatio chartVector firstScale secondScale = 1 := by
  have htotal := twoSplitChartScale_pos chartVector hfirst hsecond
  rw [normalizedTwoSplitChartVector, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr htotal), normalizedFirstSplitRatio,
    normalizedSecondSplitRatio, inv_eq_one_div]
  field_simp [htotal.ne']
  rw [twoSplitChartScale]
  ring

theorem normalizedFirstSplitRatio_mem_Icc
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord)
    {firstScale secondScale : ℝ} (hfirst : 0 < firstScale)
    (hsecond : 0 < secondScale) :
    normalizedFirstSplitRatio chartVector firstScale secondScale
      ∈ Set.Icc (0 : ℝ) 1 := by
  have htotal := twoSplitChartScale_pos chartVector hfirst hsecond
  refine ⟨div_nonneg hfirst.le htotal.le, (div_le_one htotal).mpr ?_⟩
  rw [twoSplitChartScale]
  linarith [norm_nonneg chartVector]

theorem normalizedSecondSplitRatio_mem_Icc
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord)
    {firstScale secondScale : ℝ} (hfirst : 0 < firstScale)
    (hsecond : 0 < secondScale) :
    normalizedSecondSplitRatio chartVector firstScale secondScale
      ∈ Set.Icc (0 : ℝ) 1 := by
  have htotal := twoSplitChartScale_pos chartVector hfirst hsecond
  refine ⟨div_nonneg hsecond.le htotal.le, (div_le_one htotal).mpr ?_⟩
  rw [twoSplitChartScale]
  linarith [norm_nonneg chartVector]

theorem normalizedTwoSplitChartVector_mem_closedBall
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord)
    {firstScale secondScale : ℝ} (hfirst : 0 < firstScale)
    (hsecond : 0 < secondScale) :
    normalizedTwoSplitChartVector chartVector firstScale secondScale
      ∈ Metric.closedBall (0 : EuclideanSpace ℝ coord) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsum := norm_normalizedTwoSplitChartVector_add_ratios
    chartVector hfirst hsecond
  have hfirstRatio :=
    (normalizedFirstSplitRatio_mem_Icc chartVector hfirst hsecond).1
  have hsecondRatio :=
    (normalizedSecondSplitRatio_mem_Icc chartVector hfirst hsecond).1
  linarith

theorem inv_twoSplitChartScale_smul_firstDifference_eq
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord)
    {firstDifference : Fin 3 → ℝ} (hfirst : firstDifference ≠ 0)
    (secondScale : ℝ) :
    (twoSplitChartScale chartVector (fullSplitScale firstDifference)
      secondScale)⁻¹ • firstDifference
      = normalizedFirstSplitRatio chartVector
          (fullSplitScale firstDifference) secondScale
        • fullSplitDirection firstDifference := by
  calc
    _ = (twoSplitChartScale chartVector (fullSplitScale firstDifference)
          secondScale)⁻¹ •
        (fullSplitScale firstDifference • fullSplitDirection firstDifference) := by
          rw [fullSplitScale_smul_direction hfirst]
    _ = _ := by
      rw [smul_smul, normalizedFirstSplitRatio]
      congr 1
      ring

theorem inv_twoSplitChartScale_smul_secondDifference_eq
    {coord : Type*} [Fintype coord]
    (chartVector : EuclideanSpace ℝ coord) (firstScale : ℝ)
    {secondDifference : Fin 3 → ℝ} (hsecond : secondDifference ≠ 0) :
    (twoSplitChartScale chartVector firstScale
      (fullSplitScale secondDifference))⁻¹ • secondDifference
      = normalizedSecondSplitRatio chartVector firstScale
          (fullSplitScale secondDifference)
        • fullSplitDirection secondDifference := by
  calc
    _ = (twoSplitChartScale chartVector firstScale
          (fullSplitScale secondDifference))⁻¹ •
        (fullSplitScale secondDifference • fullSplitDirection secondDifference) := by
          rw [fullSplitScale_smul_direction hsecond]
    _ = _ := by
      rw [smul_smul, normalizedSecondSplitRatio]
      congr 1
      ring

theorem tendsto_inv_twoSplitChartScale_smul_firstDifference
    {coord : Type*} [Fintype coord]
    (chartVector : ℕ → EuclideanSpace ℝ coord)
    (firstDifference secondDifference : ℕ → Fin 3 → ℝ)
    (hfirstNe : ∀ n, firstDifference n ≠ 0)
    {firstRatio : ℝ}
    (hratio : Tendsto (fun n => normalizedFirstSplitRatio (chartVector n)
      (fullSplitScale (firstDifference n))
      (fullSplitScale (secondDifference n))) atTop (nhds firstRatio))
    {velocity : Fin 3 → ℝ}
    (hvelocity : Tendsto (fun n => fullSplitDirection (firstDifference n))
      atTop (nhds velocity)) :
    Tendsto (fun n =>
      (twoSplitChartScale (chartVector n)
        (fullSplitScale (firstDifference n))
        (fullSplitScale (secondDifference n)))⁻¹ • firstDifference n)
      atTop (nhds (firstRatio • velocity)) := by
  have hproduct := hratio.smul hvelocity
  refine hproduct.congr' (Filter.Eventually.of_forall fun n => ?_)
  exact (inv_twoSplitChartScale_smul_firstDifference_eq
    (chartVector n) (hfirstNe n) (fullSplitScale (secondDifference n))).symm

theorem tendsto_inv_twoSplitChartScale_smul_secondDifference
    {coord : Type*} [Fintype coord]
    (chartVector : ℕ → EuclideanSpace ℝ coord)
    (firstDifference secondDifference : ℕ → Fin 3 → ℝ)
    (hsecondNe : ∀ n, secondDifference n ≠ 0)
    {secondRatio : ℝ}
    (hratio : Tendsto (fun n => normalizedSecondSplitRatio (chartVector n)
      (fullSplitScale (firstDifference n))
      (fullSplitScale (secondDifference n))) atTop (nhds secondRatio))
    {velocity : Fin 3 → ℝ}
    (hvelocity : Tendsto (fun n => fullSplitDirection (secondDifference n))
      atTop (nhds velocity)) :
    Tendsto (fun n =>
      (twoSplitChartScale (chartVector n)
        (fullSplitScale (firstDifference n))
        (fullSplitScale (secondDifference n)))⁻¹ • secondDifference n)
      atTop (nhds (secondRatio • velocity)) := by
  have hproduct := hratio.smul hvelocity
  refine hproduct.congr' (Filter.Eventually.of_forall fun n => ?_)
  exact (inv_twoSplitChartScale_smul_secondDifference_eq
    (chartVector n) (fullSplitScale (firstDifference n)) (hsecondNe n)).symm

/-- **THE THREE-COMPONENT COMMON-SCALE SUBSEQUENCE.** -/
theorem exists_twoSplitChart_commonScale_subseq
    {coord : Type*} [Fintype coord]
    {chartVector : ℕ → EuclideanSpace ℝ coord}
    (hchart : Tendsto chartVector atTop (nhds 0))
    {firstScale secondScale : ℕ → ℝ}
    (hfirstPos : ∀ n, 0 < firstScale n)
    (hsecondPos : ∀ n, 0 < secondScale n)
    (hfirstZero : Tendsto firstScale atTop (nhds 0))
    (hsecondZero : Tendsto secondScale atTop (nhds 0)) :
    ∃ (subseq : ℕ → ℕ) (chartLimit : EuclideanSpace ℝ coord)
      (firstRatio secondRatio : ℝ),
      StrictMono subseq
        ∧ Tendsto (fun n => normalizedTwoSplitChartVector
            (chartVector (subseq n)) (firstScale (subseq n))
            (secondScale (subseq n))) atTop (nhds chartLimit)
        ∧ Tendsto (fun n => normalizedFirstSplitRatio
            (chartVector (subseq n)) (firstScale (subseq n))
            (secondScale (subseq n))) atTop (nhds firstRatio)
        ∧ Tendsto (fun n => normalizedSecondSplitRatio
            (chartVector (subseq n)) (firstScale (subseq n))
            (secondScale (subseq n))) atTop (nhds secondRatio)
        ∧ firstRatio ∈ Set.Icc (0 : ℝ) 1
        ∧ secondRatio ∈ Set.Icc (0 : ℝ) 1
        ∧ ‖chartLimit‖+firstRatio+secondRatio = 1
        ∧ (∀ n, 0 < twoSplitChartScale
            (chartVector (subseq n)) (firstScale (subseq n))
            (secondScale (subseq n)))
        ∧ Tendsto (fun n => twoSplitChartScale
            (chartVector (subseq n)) (firstScale (subseq n))
            (secondScale (subseq n))) atTop (nhds 0) := by
  let normalizedTriple : ℕ →
      (EuclideanSpace ℝ coord × ℝ) × ℝ := fun n =>
    ((normalizedTwoSplitChartVector (chartVector n)
        (firstScale n) (secondScale n),
      normalizedFirstSplitRatio (chartVector n)
        (firstScale n) (secondScale n)),
      normalizedSecondSplitRatio (chartVector n)
        (firstScale n) (secondScale n))
  let compactSet : Set ((EuclideanSpace ℝ coord × ℝ) × ℝ) :=
    (Metric.closedBall 0 1 ×ˢ Set.Icc 0 1) ×ˢ Set.Icc 0 1
  have hcompact : IsCompact compactSet :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ coord) 1).prod
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).prod
        (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
  have hmem : ∀ n, normalizedTriple n ∈ compactSet := by
    intro n
    exact ⟨⟨normalizedTwoSplitChartVector_mem_closedBall
        (chartVector n) (hfirstPos n) (hsecondPos n),
      normalizedFirstSplitRatio_mem_Icc
        (chartVector n) (hfirstPos n) (hsecondPos n)⟩,
      normalizedSecondSplitRatio_mem_Icc
        (chartVector n) (hfirstPos n) (hsecondPos n)⟩
  obtain ⟨limitTriple, hlimitMem, subseq, hsubseq, hlimit⟩ :=
    hcompact.tendsto_subseq (x := normalizedTriple) hmem
  let chartLimit := limitTriple.1.1
  let firstRatio := limitTriple.1.2
  let secondRatio := limitTriple.2
  have hchartLimit : Tendsto (fun n => normalizedTwoSplitChartVector
      (chartVector (subseq n)) (firstScale (subseq n))
      (secondScale (subseq n))) atTop (nhds chartLimit) := by
    simpa only [normalizedTriple, chartLimit, Function.comp_def] using
      (continuous_fst.comp continuous_fst).tendsto limitTriple |>.comp hlimit
  have hfirstRatioLimit : Tendsto (fun n => normalizedFirstSplitRatio
      (chartVector (subseq n)) (firstScale (subseq n))
      (secondScale (subseq n))) atTop (nhds firstRatio) := by
    simpa only [normalizedTriple, firstRatio, Function.comp_def] using
      (continuous_snd.comp continuous_fst).tendsto limitTriple |>.comp hlimit
  have hsecondRatioLimit : Tendsto (fun n => normalizedSecondSplitRatio
      (chartVector (subseq n)) (firstScale (subseq n))
      (secondScale (subseq n))) atTop (nhds secondRatio) := by
    simpa only [normalizedTriple, secondRatio, Function.comp_def] using
      continuous_snd.tendsto limitTriple |>.comp hlimit
  have hsum : ‖chartLimit‖+firstRatio+secondRatio = 1 := by
    have hcontinuous : Continuous
        (fun triple : (EuclideanSpace ℝ coord × ℝ) × ℝ =>
          ‖triple.1.1‖+triple.1.2+triple.2) :=
      ((continuous_norm.comp (continuous_fst.comp continuous_fst)).add
        (continuous_snd.comp continuous_fst)).add continuous_snd
    have htendsto := (hcontinuous.tendsto limitTriple).comp hlimit
    have hone : Tendsto
        (fun n => ‖((normalizedTriple ∘ subseq) n).1.1‖
          + ((normalizedTriple ∘ subseq) n).1.2
          + ((normalizedTriple ∘ subseq) n).2) atTop (nhds 1) := by
      have hpoint : ∀ n,
          ‖(normalizedTriple (subseq n)).1.1‖
            +(normalizedTriple (subseq n)).1.2
            +(normalizedTriple (subseq n)).2 = 1 := by
        intro n
        exact norm_normalizedTwoSplitChartVector_add_ratios
          (chartVector (subseq n)) (hfirstPos (subseq n))
          (hsecondPos (subseq n))
      simpa only [Function.comp_apply, hpoint] using tendsto_const_nhds
    exact tendsto_nhds_unique htendsto hone
  have hchartNorm : Tendsto (fun n => ‖chartVector n‖)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.tendsto 0).comp hchart
  have htotal : Tendsto (fun n => twoSplitChartScale
      (chartVector n) (firstScale n) (secondScale n)) atTop (nhds 0) := by
    simpa only [twoSplitChartScale, zero_add] using
      (hfirstZero.add hsecondZero).add hchartNorm
  refine ⟨subseq, chartLimit, firstRatio, secondRatio, hsubseq,
    hchartLimit, hfirstRatioLimit, hsecondRatioLimit,
    hlimitMem.1.2, hlimitMem.2, hsum,
    fun n => twoSplitChartScale_pos _ (hfirstPos (subseq n))
      (hsecondPos (subseq n)), ?_⟩
  simpa only [Function.comp_def] using htotal.comp hsubseq.tendsto_atTop

end Gtz
