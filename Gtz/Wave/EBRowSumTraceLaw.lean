/-
# The `E_B` row-sum law and the flat-critical trace law

`FlatCriticalTraceLawSixThree` (`Gtz/Wave/ChartSecondOrderDescent.lean`) asks, at every crux
with the annihilator package and active count at most nine, for a finite family of chart
directions, flat on every active block, with a negative total second-order average. The total
of one family member is the multiplier sum of the straight coefficients
`c2_T(K, z) = z^T G z + z^T S y + y^T S z + y^T C y` of the active blocks, with `G` the shifted
gap, `S = 2 [K, P]` the slope at weight direction zero, `C = 4 P K K - 4 K P K` the straight
curvature, `y` the tight vector of the block and `z` its test vector.

**The split.** The slope image `w = S y` has a kernel part `k = (1 - P) w` and a range part
`r = P w`. For a chart direction `K = K0 X V0^T - V0 X^T K0^T` in the two frames, `k = 2 K0 (X a)`
and `r = 2 V0 (X^T b)` with `a = V0^T y` and `b = K0^T y`, and the straight curvature splits as

    y^T C y = |r|^2 - |k|^2 = 4 |X^T b|^2 - 4 |X a|^2,

the `E_B` curvature minus the `E_A` curvature (`tightVec_curvature_split_of_frames`). The
**`E_B` row** of the block is the straight coefficient with the `E_A` curvature put back:

    row_T(K, z) = c2_T(K, z) + |k|^2.

So `c2_T = row_T - |k|^2 <= row_T` at every direction and every test vector, and a family
whose multiplier-weighted row total is negative has a negative total average. That is the
whole content of `flatCriticalTraceLawSixThree_of_EBRowSum`: the `E_B` row-sum law
`EBRowSumLawSixThree` is a SUFFICIENT condition for the flat-critical trace law, and it is the
wall that the population measures at 96 of 96 data (`scratchpad/fakecrux/logs/qmain_popblocks.log`).

**The cross-sum reduction.** At the optimal test vector `z* = - N w`, with `N` the pseudo-inverse
of the gap on the block (symmetric, positive semidefinite, `N y = 0`, supported on the triple,
and `N (G z) = z` on the plane of the triple orthogonal to `y`), the straight coefficient is
`y^T C y - w^T N w` (`ebRowBlockRow_optimal_eq`), and the row splits as

    row_T(K, z*) = (|r|^2 - r^T N r) + (- 2 k^T N r) - k^T N k
                 <= rangeTerm + crossTerm,

because `k^T N k >= 0` (`ebRowBlockRow_optimal_le`). In the frames the range term is
`4 [ |X^T b|^2 - (V0 X^T b)_T^T N (V0 X^T b)_T ]`, which is the `E_B` form `4 q_BB` of
`Gtz/Wave/SingleBlockPointwiseEB.lean`, nonpositive when the triple's atoms are linearly
independent, and the cross term is `- 8 (K0 X a)_T^T N (V0 X^T b)_T = 8 q_AB`. So the open content of
the trace law is the multiplier-weighted CROSS SUM `sum_T mu_T (- 2 k_T^T N_T r_T)` against the two
nonpositive diagonal parts.

**The measured record.** At the population data `nc_r2_649`, `nc_r2_721`, `nc_r4_942`
(count six, `dim S0 = 4`), the four identities of this module hold at 256 bits with residuals
below `1e-75`, the row total over an orthonormal basis of the flat-critical space is
`-0.245`, `-0.345`, `-0.343`, the `E_B` row sum `q_BB + 2 q_AB` is `-0.225`, `-0.299`, `-0.288`,
and the full trace is `-0.306`, `-0.446`, `-0.442` (`scratchpad/fakecrux/logs/qla_rowsplit.log`).
The curvature split fails for a general skew (residual `13` at a random skew) and holds for
its off-diagonal part, so the frame readings are stated for off-diagonal skews only, while
the definitions, the Prop and the implication hold for every skew.
-/
import Mathlib
import Gtz.Wave.SingleBlockPointwiseEB

namespace Gtz

open Matrix

/-! ## Part I: the two parts of the slope image and the `E_B` row -/

/-- **THE KERNEL PART OF THE SLOPE IMAGE** `k = (1 - P) S y` at weight direction zero. -/
def ebRowKernelSlope (projection skew : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  (1 - projection) *ᵥ (chartSlopeMatrix projection skew 0 *ᵥ tightVec)

/-- **THE RANGE PART OF THE SLOPE IMAGE** `r = P S y` at weight direction zero. -/
def ebRowRangeSlope (projection skew : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  projection *ᵥ (chartSlopeMatrix projection skew 0 *ᵥ tightVec)

/-- The two parts sum to the slope image. -/
theorem ebRowKernelSlope_add_ebRowRangeSlope (projection skew : Matrix (Fin 6) (Fin 6) ℝ)
    (tightVec : Fin 6 → ℝ) :
    ebRowKernelSlope projection skew tightVec + ebRowRangeSlope projection skew tightVec
      = chartSlopeMatrix projection skew 0 *ᵥ tightVec := by
  rw [ebRowKernelSlope, ebRowRangeSlope, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]

/-- **THE `E_B` ROW OF A BLOCK**: the straight second coefficient plus the `E_A` curvature
`|k|^2`. -/
noncomputable def ebRowBlockRow (point : ChartPoint 6 3) (skew : Matrix (Fin 6) (Fin 6) ℝ)
    (weightDir tightVec testVec : Fin 6 → ℝ) : ℝ :=
  straightSecondCoefficient point skew weightDir tightVec testVec
    + ebRowKernelSlope point.chart skew tightVec ⬝ᵥ ebRowKernelSlope point.chart skew tightVec

/-- **THE `E_B` ROW AVERAGE**: the multiplier average of the rows of the active blocks. -/
noncomputable def ebRowAverage (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ))
    (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ) : ℝ :=
  ∑ triple ∈ family, multiplier triple
    * ebRowBlockRow point skew weightDir (tightDir triple) (testVec triple)

/-- A real dot product of a vector with itself is nonnegative. -/
theorem ebRow_dotProduct_self_nonneg (vec : Fin 6 → ℝ) : 0 ≤ vec ⬝ᵥ vec := by
  have hstar := dotProduct_self_star_nonneg vec
  rwa [star_trivial] at hstar

/-- **THE STRAIGHT COEFFICIENT IS AT MOST THE ROW**, because the `E_A` curvature is a square. -/
theorem straightSecondCoefficient_le_ebRowBlockRow (point : ChartPoint 6 3)
    (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir tightVec testVec : Fin 6 → ℝ) :
    straightSecondCoefficient point skew weightDir tightVec testVec
      ≤ ebRowBlockRow point skew weightDir tightVec testVec := by
  rw [ebRowBlockRow]
  linarith [ebRow_dotProduct_self_nonneg (ebRowKernelSlope point.chart skew tightVec)]

/-- **THE AVERAGE IS AT MOST THE ROW AVERAGE** for nonnegative multipliers. -/
theorem averageStraightCoefficient_le_ebRowAverage (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)) (skew : Matrix (Fin 6) (Fin 6) ℝ)
    (weightDir : Fin 6 → ℝ) :
    averageStraightCoefficient point family multiplier tightDir testVec skew weightDir
      ≤ ebRowAverage point family multiplier tightDir testVec skew weightDir := by
  rw [averageStraightCoefficient, ebRowAverage]
  exact Finset.sum_le_sum fun triple hmem => mul_le_mul_of_nonneg_left
    (straightSecondCoefficient_le_ebRowBlockRow point skew weightDir (tightDir triple)
      (testVec triple)) (hnonneg triple hmem)

/-! ## Part II: the `E_B` row-sum law and the implication -/

/-- **THE `E_B` ROW-SUM LAW, IN THE FAMILY FORM.**  At every crux with the annihilator package
and active count at most nine, some finite family of chart directions with weight direction
zero, each first-order flat on every active block, has a negative total `E_B` row average. The
hypotheses are those of `FlatCriticalTraceLawSixThree`, in the same order, and the conclusion
replaces the total average by the total row average, which is larger. So this Prop is a
SUFFICIENT condition for the trace law. It is the wall that the population measures at 96 of 96
data. -/
def EBRowSumLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 9 →
      ∃ (count : ℕ) (skew : Fin count → Matrix (Fin 6) (Fin 6) ℝ)
        (testVec : Fin count → Finset (Fin 6) → (Fin 6 → ℝ)),
        (∀ dirIndex : Fin count, (skew dirIndex)ᵀ = -skew dirIndex)
          ∧ (∀ dirIndex : Fin count,
              ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec dirIndex triple atomIndex = 0)
          ∧ (∀ dirIndex : Fin count,
              ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                chartFlatFunctional (chartPointOfDesign crux.design).chart (skew dirIndex) 0
                  (tightDir triple) = 0)
          ∧ ∑ dirIndex : Fin count,
              ebRowAverage (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
                (testVec dirIndex) (skew dirIndex) 0 < 0

/-- **THE ROW-SUM LAW GIVES THE TRACE LAW.**  The same family serves: its total average is at
most its total row average, which is negative. -/
theorem flatCriticalTraceLawSixThree_of_EBRowSum (hlaw : EBRowSumLawSixThree) :
    FlatCriticalTraceLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  obtain ⟨count, skew, testVec, hskew, hsupport, hflat, htotal⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
      hcount
  refine ⟨count, skew, testVec, hskew, hsupport, hflat, ?_⟩
  calc ∑ dirIndex : Fin count,
        averageStraightCoefficient (chartPointOfDesign crux.design)
          (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
          (testVec dirIndex) (skew dirIndex) 0
      ≤ ∑ dirIndex : Fin count,
          ebRowAverage (chartPointOfDesign crux.design)
            (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
            (testVec dirIndex) (skew dirIndex) 0 :=
        Finset.sum_le_sum fun dirIndex _ =>
          averageStraightCoefficient_le_ebRowAverage (chartPointOfDesign crux.design) hnonneg
            tightDir (testVec dirIndex) (skew dirIndex) 0
    _ < 0 := htotal

/-- **THE ROW-SUM LAW GIVES THE FLAT-CRITICAL DESCENT LAW.** -/
theorem flatCriticalDescentLawSixThree_of_EBRowSum (hlaw : EBRowSumLawSixThree) :
    FlatCriticalDescentLawSixThree :=
  flatCriticalDescentLawSixThree_of_traceLaw (flatCriticalTraceLawSixThree_of_EBRowSum hlaw)

/-- **THE AVERAGE LAW FROM THE ROW-SUM LAW AND THE HIGH-COUNT LAW.** -/
theorem averageDescentLawSixThree_of_EBRowSum_of_highCount (hlaw : EBRowSumLawSixThree)
    (hhigh : HighCountAverageDescentLawSixThree) : AverageDescentLawSixThree :=
  averageDescentLawSixThree_of_flatCriticalTrace_of_highCount
    (flatCriticalTraceLawSixThree_of_EBRowSum hlaw) hhigh

/-! ## Part III: the frame readings of the slope image and the curvature split -/

/-- `frame^T frame = 1` makes the frame an isometry: `|frame w|^2 = |w|^2`. -/
theorem ebRow_dotProduct_frame_mulVec_self {frame : Matrix (Fin 6) (Fin 3) ℝ}
    (hunit : frameᵀ * frame = 1) (vec : Fin 3 → ℝ) :
    (frame *ᵥ vec) ⬝ᵥ (frame *ᵥ vec) = vec ⬝ᵥ vec := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hunit,
    Matrix.one_mulVec]

/-- The chart kills the complementary frame. -/
theorem ebRow_chart_mul_frameK {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) : chart * frameK = 0 := by
  rw [← hchartV, Matrix.mul_assoc, hcross, Matrix.mul_zero]

/-- The chart fixes the range frame. -/
theorem ebRow_chart_mul_frameV {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) : chart * frameV = frameV := by
  rw [← hchartV, Matrix.mul_assoc, hunitV, Matrix.mul_one]

/-- The chart kills the images of the complementary frame. -/
theorem ebRow_chart_mulVec_frameK_mulVec {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (vec : Fin 3 → ℝ) : chart *ᵥ (frameK *ᵥ vec) = 0 := by
  rw [Matrix.mulVec_mulVec, ebRow_chart_mul_frameK hchartV hcross, Matrix.zero_mulVec]

/-- The chart fixes the images of the range frame. -/
theorem ebRow_chart_mulVec_frameV_mulVec {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (vec : Fin 3 → ℝ) :
    chart *ᵥ (frameV *ᵥ vec) = frameV *ᵥ vec := by
  rw [Matrix.mulVec_mulVec, ebRow_chart_mul_frameV hunitV hchartV]

/-- The complementary projector fixes the images of the complementary frame. -/
theorem ebRow_one_sub_chart_mulVec_frameK_mulVec {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (vec : Fin 3 → ℝ) :
    (1 - chart) *ᵥ (frameK *ᵥ vec) = frameK *ᵥ vec := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ebRow_chart_mulVec_frameK_mulVec hchartV hcross,
    sub_zero]

/-- The complementary projector kills the images of the range frame. -/
theorem ebRow_one_sub_chart_mulVec_frameV_mulVec {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (vec : Fin 3 → ℝ) :
    (1 - chart) *ᵥ (frameV *ᵥ vec) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ebRow_chart_mulVec_frameV_mulVec hunitV hchartV,
    sub_self]

/-- A chart direction in the two frames is skew. -/
theorem ebRow_frameSkew_transpose {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)ᵀ
      = -(frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul]
  simp only [Matrix.transpose_transpose]
  rw [neg_sub]
  simp [Matrix.mul_assoc]

/-- **THE SLOPE MATRIX OF A CHART DIRECTION IN THE TWO FRAMES**, at weight direction zero:
`S = 2 (K0 X V0^T + V0 X^T K0^T)`. -/
theorem chartSlopeMatrix_zero_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) :
    chartSlopeMatrix chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0
      = (2 : ℝ) • (frameK * X * frameVᵀ + frameV * Xᵀ * frameKᵀ) := by
  have hcrossK : frameKᵀ * frameV = 0 := by
    have hstep := congrArg Matrix.transpose hcross
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at hstep
    exact hstep
  have hskewChart : (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) * chart
      = frameK * X * frameVᵀ := by
    rw [← hchartV, Matrix.sub_mul,
      show frameK * X * frameVᵀ * (frameV * frameVᵀ)
        = frameK * (X * ((frameVᵀ * frameV) * frameVᵀ)) from by simp [Matrix.mul_assoc],
      hunitV, Matrix.one_mul,
      show frameV * Xᵀ * frameKᵀ * (frameV * frameVᵀ)
        = frameV * (Xᵀ * ((frameKᵀ * frameV) * frameVᵀ)) from by simp [Matrix.mul_assoc],
      hcrossK, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
    simp [Matrix.mul_assoc]
  have hchartSkew : chart * (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
      = -(frameV * Xᵀ * frameKᵀ) := by
    rw [← hchartV, Matrix.mul_sub,
      show frameV * frameVᵀ * (frameK * X * frameVᵀ)
        = frameV * ((frameVᵀ * frameK) * (X * frameVᵀ)) from by simp [Matrix.mul_assoc],
      hcross, Matrix.zero_mul, Matrix.mul_zero, zero_sub,
      show frameV * frameVᵀ * (frameV * Xᵀ * frameKᵀ)
        = frameV * ((frameVᵀ * frameV) * (Xᵀ * frameKᵀ)) from by simp [Matrix.mul_assoc],
      hunitV, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  rw [chartSlopeMatrix, hdiagonalZero, sub_zero, hskewChart, hchartSkew, sub_neg_eq_add]

/-- **THE SLOPE IMAGE IN THE TWO FRAMES**: `S y = 2 (K0 (X a) + V0 (X^T b))`. -/
theorem chartSlopeMatrix_zero_mulVec_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (tightVec : Fin 6 → ℝ) :
    chartSlopeMatrix chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0 *ᵥ tightVec
      = (2 : ℝ) • (frameK *ᵥ (X *ᵥ (frameVᵀ *ᵥ tightVec))
          + frameV *ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec))) := by
  rw [chartSlopeMatrix_zero_of_frames X hunitV hchartV hcross, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- **THE KERNEL PART IN THE FRAMES**: `k = 2 K0 (X a)`. -/
theorem ebRowKernelSlope_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (tightVec : Fin 6 → ℝ) :
    ebRowKernelSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
      = (2 : ℝ) • (frameK *ᵥ (X *ᵥ (frameVᵀ *ᵥ tightVec))) := by
  rw [ebRowKernelSlope, chartSlopeMatrix_zero_mulVec_of_frames X hunitV hchartV hcross,
    Matrix.mulVec_smul, Matrix.mulVec_add, ebRow_one_sub_chart_mulVec_frameK_mulVec hchartV hcross,
    ebRow_one_sub_chart_mulVec_frameV_mulVec hunitV hchartV, add_zero]

/-- **THE RANGE PART IN THE FRAMES**: `r = 2 V0 (X^T b)`. -/
theorem ebRowRangeSlope_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (tightVec : Fin 6 → ℝ) :
    ebRowRangeSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
      = (2 : ℝ) • (frameV *ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec))) := by
  rw [ebRowRangeSlope, chartSlopeMatrix_zero_mulVec_of_frames X hunitV hchartV hcross,
    Matrix.mulVec_smul, Matrix.mulVec_add, ebRow_chart_mulVec_frameK_mulVec hchartV hcross,
    ebRow_chart_mulVec_frameV_mulVec hunitV hchartV, zero_add]

/-- **THE `E_A` CURVATURE IN THE FRAMES**: `|k|^2 = 4 |X a|^2`. -/
theorem ebRowKernelSlope_dotProduct_self_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0) (tightVec : Fin 6 → ℝ) :
    ebRowKernelSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
        ⬝ᵥ ebRowKernelSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
      = 4 * ((X *ᵥ (frameVᵀ *ᵥ tightVec)) ⬝ᵥ (X *ᵥ (frameVᵀ *ᵥ tightVec))) := by
  rw [ebRowKernelSlope_of_frames X hunitV hchartV hcross, dotProduct_smul, smul_dotProduct,
    ebRow_dotProduct_frame_mulVec_self hunitK, smul_eq_mul, smul_eq_mul]
  ring

/-- **THE `E_B` CURVATURE IN THE FRAMES**: `|r|^2 = 4 |X^T b|^2`. -/
theorem ebRowRangeSlope_dotProduct_self_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (tightVec : Fin 6 → ℝ) :
    ebRowRangeSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
        ⬝ᵥ ebRowRangeSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
      = 4 * ((Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec)) ⬝ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec))) := by
  rw [ebRowRangeSlope_of_frames X hunitV hchartV hcross, dotProduct_smul, smul_dotProduct,
    ebRow_dotProduct_frame_mulVec_self hunitV, smul_eq_mul, smul_eq_mul]
  ring

/-- **THE STRAIGHT CURVATURE SPLITS**: `y^T C y = |r|^2 - |k|^2`, the `E_B` curvature minus the
`E_A` curvature, for every chart direction in the two frames. -/
theorem tightVec_curvature_split_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0) (tightVec : Fin 6 → ℝ) :
    tightVec ⬝ᵥ (chartStraightCurvatureMatrix chart
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) *ᵥ tightVec)
      = ebRowRangeSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
          ⬝ᵥ ebRowRangeSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
        - ebRowKernelSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
          ⬝ᵥ ebRowKernelSlope chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec := by
  rw [chartStraightCurvatureMatrix_of_frames X hunitV hchartV hunitK hcross,
    ebRowRangeSlope_dotProduct_self_of_frames X hunitV hchartV hcross,
    ebRowKernelSlope_dotProduct_self_of_frames X hunitV hchartV hunitK hcross,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hleft : tightVec ⬝ᵥ ((frameK * X * Xᵀ * frameKᵀ) *ᵥ tightVec)
      = (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec)) ⬝ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hright : tightVec ⬝ᵥ ((frameV * Xᵀ * X * frameVᵀ) *ᵥ tightVec)
      = (X *ᵥ (frameVᵀ *ᵥ tightVec)) ⬝ᵥ (X *ᵥ (frameVᵀ *ᵥ tightVec)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hleft, hright]

/-- The slope matrix at weight direction zero is symmetric for a skew generator and a symmetric
chart. -/
theorem ebRow_chartSlopeMatrix_zero_transpose {projection skew : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) (hskew : skewᵀ = -skew) :
    (chartSlopeMatrix projection skew 0)ᵀ = chartSlopeMatrix projection skew 0 := by
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  rw [chartSlopeMatrix, hdiagonalZero, sub_zero, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hsymm, hskew,
    Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub]

/-- **THE ROW IN THE FRAMES** at weight direction zero:
`row = z^T G z + 4 z . (K0 (X a) + V0 (X^T b)) + 4 |X^T b|^2`. -/
theorem ebRowBlockRow_of_frames (point : ChartPoint 6 3)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = point.chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0)
    (tightVec testVec : Fin 6 → ℝ) :
    ebRowBlockRow point (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0 tightVec testVec
      = testVec ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point) *ᵥ testVec)
        + 4 * (testVec ⬝ᵥ (frameK *ᵥ (X *ᵥ (frameVᵀ *ᵥ tightVec))
            + frameV *ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec))))
        + 4 * ((Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec)) ⬝ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec))) := by
  have hskew := ebRow_frameSkew_transpose (frameV := frameV) (frameK := frameK) X
  have hsymmS : tightVec ⬝ᵥ (chartSlopeMatrix point.chart
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0 *ᵥ testVec)
      = testVec ⬝ᵥ (chartSlopeMatrix point.chart
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0 *ᵥ tightVec) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ebRow_chartSlopeMatrix_zero_transpose point.isSymmetric hskew, dotProduct_comm]
  rw [ebRowBlockRow, straightSecondCoefficient, rayleighCoefficientTwo, hsymmS,
    tightVec_curvature_split_of_frames X hunitV hchartV hunitK hcross,
    ebRowRangeSlope_dotProduct_self_of_frames X hunitV hchartV hcross,
    chartSlopeMatrix_zero_mulVec_of_frames X hunitV hchartV hcross, dotProduct_smul, smul_eq_mul]
  ring

/-! ## Part IV: the pseudo-inverse of a block and the cross-sum reduction -/

/-- **THE PSEUDO-INVERSE OF THE GAP ON A BLOCK**, in the ambient space: symmetric, positive
semidefinite, supported on the triple, killing the tight vector, and inverting the gap on the
vectors of the triple that are orthogonal to the tight vector. -/
structure IsEBRowPseudoInverse (gap : Matrix (Fin 6) (Fin 6) ℝ) (triple : Finset (Fin 6))
    (tightVec : Fin 6 → ℝ) (inv : Matrix (Fin 6) (Fin 6) ℝ) : Prop where
  symm : invᵀ = inv
  psd : inv.PosSemidef
  kernel : inv *ᵥ tightVec = 0
  support : ∀ rowIndex colIndex : Fin 6, (rowIndex ∉ triple ∨ colIndex ∉ triple) →
    inv rowIndex colIndex = 0
  reconstruct : ∀ probe : Fin 6 → ℝ, (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0)
    → tightVec ⬝ᵥ probe = 0 → inv *ᵥ (gap *ᵥ probe) = probe

/-- The image of the pseudo-inverse is supported on the triple. -/
theorem IsEBRowPseudoInverse.mulVec_support {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) (vec : Fin 6 → ℝ) :
    ∀ atomIndex : Fin 6, atomIndex ∉ triple → (inv *ᵥ vec) atomIndex = 0 := by
  intro atomIndex hnot
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun colIndex _ => by
    rw [hpi.support atomIndex colIndex (Or.inl hnot), zero_mul]

/-- The image of the pseudo-inverse is orthogonal to the tight vector. -/
theorem IsEBRowPseudoInverse.tightVec_dotProduct_mulVec {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) (vec : Fin 6 → ℝ) :
    tightVec ⬝ᵥ (inv *ᵥ vec) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hpi.symm, hpi.kernel,
    zero_dotProduct]

/-- The pseudo-inverse inverts the gap on its own image: `N (G (N w)) = N w`. -/
theorem IsEBRowPseudoInverse.mulVec_gap_mulVec {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) (vec : Fin 6 → ℝ) :
    inv *ᵥ (gap *ᵥ (inv *ᵥ vec)) = inv *ᵥ vec :=
  hpi.reconstruct (inv *ᵥ vec) (hpi.mulVec_support vec) (hpi.tightVec_dotProduct_mulVec vec)

/-- The quadratic form of the gap at an image of the pseudo-inverse is the form of the
pseudo-inverse: `(N w)^T G (N w) = w^T N w`. -/
theorem IsEBRowPseudoInverse.dotProduct_gap_mulVec {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) (vec : Fin 6 → ℝ) :
    (inv *ᵥ vec) ⬝ᵥ (gap *ᵥ (inv *ᵥ vec)) = vec ⬝ᵥ (inv *ᵥ vec) := by
  have hmove := dotProduct_mulVec_transpose invᵀ vec (gap *ᵥ (inv *ᵥ vec))
  rw [Matrix.transpose_transpose, hpi.symm] at hmove
  rw [hmove, hpi.mulVec_gap_mulVec]

/-- **THE OPTIMAL TEST VECTOR** `z* = - N (S y)` of a block. -/
def ebRowOptimalTestVec (projection skew inv : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  -(inv *ᵥ (chartSlopeMatrix projection skew 0 *ᵥ tightVec))

/-- The optimal test vector is supported on the triple. -/
theorem ebRowOptimalTestVec_support {gap projection skew inv : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) :
    ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      ebRowOptimalTestVec projection skew inv tightVec atomIndex = 0 := by
  intro atomIndex hnot
  rw [ebRowOptimalTestVec, Pi.neg_apply, hpi.mulVec_support _ atomIndex hnot, neg_zero]

/-- **THE STRAIGHT COEFFICIENT AT THE OPTIMAL TEST VECTOR** is the curvature minus the
pseudo-inverse form of the slope image: `c2(K, z*) = y^T C y - w^T N w`, `w = S y`. -/
theorem straightSecondCoefficient_optimal_eq (point : ChartPoint 6 3)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew) {triple : Finset (Fin 6)}
    {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
      triple tightVec inv) :
    straightSecondCoefficient point skew 0 tightVec
        (ebRowOptimalTestVec point.chart skew inv tightVec)
      = tightVec ⬝ᵥ (chartStraightCurvatureMatrix point.chart skew *ᵥ tightVec)
        - (chartSlopeMatrix point.chart skew 0 *ᵥ tightVec)
          ⬝ᵥ (inv *ᵥ (chartSlopeMatrix point.chart skew 0 *ᵥ tightVec)) := by
  obtain ⟨slopeImage, hslope⟩ : ∃ w : Fin 6 → ℝ, w = chartSlopeMatrix point.chart skew 0 *ᵥ tightVec :=
    ⟨_, rfl⟩
  have hgapForm : (-(inv *ᵥ slopeImage)) ⬝ᵥ (chartShiftedGap point.chart point.weight
        (chartObjective point) *ᵥ (-(inv *ᵥ slopeImage)))
      = slopeImage ⬝ᵥ (inv *ᵥ slopeImage) := by
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, hpi.dotProduct_gap_mulVec]
  have hleftForm : (-(inv *ᵥ slopeImage)) ⬝ᵥ slopeImage
      = -(slopeImage ⬝ᵥ (inv *ᵥ slopeImage)) := by
    rw [neg_dotProduct, dotProduct_comm]
  have hrightForm : tightVec ⬝ᵥ (chartSlopeMatrix point.chart skew 0 *ᵥ (-(inv *ᵥ slopeImage)))
      = -(slopeImage ⬝ᵥ (inv *ᵥ slopeImage)) := by
    rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ebRow_chartSlopeMatrix_zero_transpose point.isSymmetric hskew, ← hslope]
  rw [straightSecondCoefficient, rayleighCoefficientTwo, ebRowOptimalTestVec, ← hslope, hgapForm,
    hleftForm, hrightForm]
  ring

/-- **THE ROW AT THE OPTIMAL TEST VECTOR**: `row(K, z*) = y^T C y + |k|^2 - w^T N w`. -/
theorem ebRowBlockRow_optimal_eq (point : ChartPoint 6 3)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew) {triple : Finset (Fin 6)}
    {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
      triple tightVec inv) :
    ebRowBlockRow point skew 0 tightVec (ebRowOptimalTestVec point.chart skew inv tightVec)
      = tightVec ⬝ᵥ (chartStraightCurvatureMatrix point.chart skew *ᵥ tightVec)
        + ebRowKernelSlope point.chart skew tightVec ⬝ᵥ ebRowKernelSlope point.chart skew tightVec
        - (chartSlopeMatrix point.chart skew 0 *ᵥ tightVec)
          ⬝ᵥ (inv *ᵥ (chartSlopeMatrix point.chart skew 0 *ᵥ tightVec)) := by
  rw [ebRowBlockRow, straightSecondCoefficient_optimal_eq point hskew hpi]
  ring

/-- **THE RANGE TERM** `|r|^2 - r^T N r` of a block: the `E_B` form `4 q_BB` in the frames. -/
def ebRowRangeTerm (projection skew inv : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) : ℝ :=
  ebRowRangeSlope projection skew tightVec ⬝ᵥ ebRowRangeSlope projection skew tightVec
    - ebRowRangeSlope projection skew tightVec ⬝ᵥ (inv *ᵥ ebRowRangeSlope projection skew tightVec)

/-- **THE CROSS TERM** `- 2 k^T N r` of a block: the cross block `8 q_AB` in the frames. -/
def ebRowCrossTerm (projection skew inv : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) : ℝ :=
  -(2 * (ebRowKernelSlope projection skew tightVec
    ⬝ᵥ (inv *ᵥ ebRowRangeSlope projection skew tightVec)))

/-- The pseudo-inverse form of the slope image in the kernel and range parts. -/
theorem slope_dotProduct_inv_mulVec_split {projection skew inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : invᵀ = inv) (tightVec : Fin 6 → ℝ) :
    (chartSlopeMatrix projection skew 0 *ᵥ tightVec)
        ⬝ᵥ (inv *ᵥ (chartSlopeMatrix projection skew 0 *ᵥ tightVec))
      = ebRowKernelSlope projection skew tightVec
          ⬝ᵥ (inv *ᵥ ebRowKernelSlope projection skew tightVec)
        + 2 * (ebRowKernelSlope projection skew tightVec
          ⬝ᵥ (inv *ᵥ ebRowRangeSlope projection skew tightVec))
        + ebRowRangeSlope projection skew tightVec
          ⬝ᵥ (inv *ᵥ ebRowRangeSlope projection skew tightVec) := by
  have hcross : ebRowRangeSlope projection skew tightVec
        ⬝ᵥ (inv *ᵥ ebRowKernelSlope projection skew tightVec)
      = ebRowKernelSlope projection skew tightVec
        ⬝ᵥ (inv *ᵥ ebRowRangeSlope projection skew tightVec) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  rw [← ebRowKernelSlope_add_ebRowRangeSlope, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, hcross]
  ring

/-- **THE CROSS-SUM REDUCTION OF ONE BLOCK.**  For a chart direction in the two frames and a
pseudo-inverse of its block, the row at the optimal test vector is at most the range term plus
the cross term, because the kernel form `k^T N k` is nonnegative. -/
theorem ebRowBlockRow_optimal_le (point : ChartPoint 6 3)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = point.chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0)
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
      triple tightVec inv) :
    ebRowBlockRow point (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0 tightVec
        (ebRowOptimalTestVec point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv
          tightVec)
      ≤ ebRowRangeTerm point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv tightVec
        + ebRowCrossTerm point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv
          tightVec := by
  have hskew := ebRow_frameSkew_transpose (frameV := frameV) (frameK := frameK) X
  have hkernelForm : 0 ≤ ebRowKernelSlope point.chart
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec
      ⬝ᵥ (inv *ᵥ ebRowKernelSlope point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
        tightVec) := by
    have hpsd := hpi.psd.dotProduct_mulVec_nonneg
      (ebRowKernelSlope point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) tightVec)
    rwa [star_trivial] at hpsd
  rw [ebRowBlockRow_optimal_eq point hskew hpi, tightVec_curvature_split_of_frames X hunitV hchartV
    hunitK hcross, slope_dotProduct_inv_mulVec_split hpi.symm, ebRowRangeTerm, ebRowCrossTerm]
  linarith

/-- **THE CROSS-SUM REDUCTION OF THE AVERAGE.**  With nonnegative multipliers and a
pseudo-inverse at every active block, the row average at the optimal test vectors is at most
the multiplier sum of the range terms plus the multiplier sum of the cross terms. -/
theorem ebRowAverage_optimal_le (point : ChartPoint 6 3)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = point.chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ)
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple)) :
    ebRowAverage point family multiplier tightDir
        (fun triple => ebRowOptimalTestVec point.chart
          (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) (inv triple) (tightDir triple))
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0
      ≤ (∑ triple ∈ family, multiplier triple
          * ebRowRangeTerm point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
            (inv triple) (tightDir triple))
        + ∑ triple ∈ family, multiplier triple
          * ebRowCrossTerm point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
            (inv triple) (tightDir triple) := by
  rw [ebRowAverage, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun triple hmem => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (ebRowBlockRow_optimal_le point X hunitV hchartV hunitK hcross (hpi triple hmem))
    (hnonneg triple hmem)

/-- **THE RANGE TERM IN THE FRAMES** is four times the `E_B` form of the block:
`4 (|X^T b|^2 - (V0 (X^T b))^T N (V0 (X^T b)))`. -/
theorem ebRowRangeTerm_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (inv : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) :
    ebRowRangeTerm chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv tightVec
      = 4 * ((Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec)) ⬝ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec))
        - (frameV *ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec)))
          ⬝ᵥ (inv *ᵥ (frameV *ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec))))) := by
  rw [ebRowRangeTerm, ebRowRangeSlope_dotProduct_self_of_frames X hunitV hchartV hcross,
    ebRowRangeSlope_of_frames X hunitV hchartV hcross, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- **THE CROSS TERM IN THE FRAMES** is `- 8 (K0 (X a))^T N (V0 (X^T b))`. -/
theorem ebRowCrossTerm_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (inv : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) :
    ebRowCrossTerm chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv tightVec
      = -(8 * ((frameK *ᵥ (X *ᵥ (frameVᵀ *ᵥ tightVec)))
          ⬝ᵥ (inv *ᵥ (frameV *ᵥ (Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec)))))) := by
  rw [ebRowCrossTerm, ebRowKernelSlope_of_frames X hunitV hchartV hcross,
    ebRowRangeSlope_of_frames X hunitV hchartV hcross, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

end Gtz
