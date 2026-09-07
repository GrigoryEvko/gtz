/-
# The diagonal-test average in the two frames

`Gtz/Wave/ChartSecondOrderDescent.lean` collapses the multiplier average of the straight
second coefficients at the test vectors `zeta ⊙ y_T` into the average curvature, the pairing
of `zeta` with the diagonal of `Xi S`, and a quadratic in `zeta`
(`averageStraightCoefficient_diagonalTest_eq`). This module reads all three parts in the two
frames `V0` (range of the chart) and `K0` (kernel of the chart). With the kernel-side assembly
`B = K0^T Xi K0`, the range-side assembly `Ra = V0^T Xi V0`, a chart direction `X` (kernel index
by range index), its skew `K_X = K0 X V0^T - V0 X^T K0^T`, and the diagonal direction
`Y = K0^T diag(zeta) V0`:

    Curv(K_X) = 4 [tr(X^T B X) - tr(X Ra X^T)]                    (`averageCurvature_frames_eq`)
    sum_c zeta_c (Xi S_X)_cc = 2 [tr(Y^T B X) + tr(Y Ra X^T)]     (`sum_diag_assembly_slope_frames_eq`)
    K_zeta = K_{Y/2}                                                (`diagonalInducedSkew_eq_frames`)

and the three parts assemble into one identity, for EVERY `X` and EVERY `zeta`, with no
flatness:

    avg(X, - zeta ⊙ y) = tr((2X - Y)^T B (2X - Y)) - tr((2X + Y) Ra (2X + Y)^T)
                                                       (`averageStraightCoefficient_frames_eq`).

The ingredients are the commutation `Xi P = P Xi`, in the form `Xi K0 = K0 B` and
`Xi V0 = V0 Ra`, and the diagonal law through the landed curvature at `K_zeta`. At `X = Y/2`
the identity gives `- 4 tr(Y Ra Y^T) = - 4 h^T Q h`, the landed diagonal-induced value. No `Q`,
no `A`, no slope diagonal and no block pseudo-inverse remain.

**The rung.** `DiagonalTestFrameLawSixThree`: at every crux with the annihilator package and at
most nine active blocks, some frames, some `X` flat on every active block
(`b_T^T X a_T = 0`) and some `zeta` have the `B`-distance of `2X` to `Y` below the `Ra`-size of
`2X + Y`. It proves `FlatCriticalDescentLawSixThree`
(`flatCriticalDescentLawSixThree_of_diagonalTestFrame`) with the witness
`(K_X, - zeta ⊙ y_T)`. `DiagonalTestFrameLawNine` is the count-nine instance, and it proves
`FlatCriticalDescentLawAtCount 9`.

**The measured record** (`scratchpad/fakecrux/logs/qcoord_frameform.log`, 256 bits): the
identity holds at 248 stationary data of counts four to nine at three random pairs `(X, zeta)`
each, worst residual `3.7e-71`. At the 14 count-nine data with a one-dimensional flat space the
inequality holds at `zeta = h` (the diagonal of the projection of `X*`), at the `B`-projection
and at the optimal `zeta`, 14 of 14, with `tr((2X - Y)^T B (2X - Y))` between `0` and `0.0077`
against `tr((2X + Y) Ra (2X + Y)^T)` between `0.078` and `0.170`. The curvature is positive
definite (`lambda_min(B) > lambda_max(Ra)`) at 227 of the 248 data only.
-/
import Mathlib
import Gtz.Wave.DiagonalRemainderNine
import Gtz.Wave.EBRowSumTraceLaw
import Gtz.Wave.GradientSpanCrossLaw

namespace Gtz

open Matrix

/-- `v^T M v` is the trace of `M` against the dyad `v v^T`. -/
theorem dotProduct_mulVec_self_eq_trace (M : Matrix (Fin 6) (Fin 6) ℝ)
    (v : Fin 6 → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = Matrix.trace (M * Matrix.vecMulVec v v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => ?_
  ring

/-- The multiplier sum of the traces against the atom dyads is the trace against the
assembly. -/
theorem sum_multiplier_trace_atom_eq (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (M : Matrix (Fin 6) (Fin 6) ℝ) :
    ∑ triple ∈ family, multiplier triple
        * Matrix.trace (M * Matrix.vecMulVec (tightDir triple) (tightDir triple))
      = Matrix.trace (M * chartAssemblyMatrix family multiplier tightDir) := by
  rw [chartAssemblyMatrix, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [atomMatrix, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **THE AVERAGE CURVATURE IN THE FRAMES**: `Curv(K_X) = 4 [tr(X^T B X) - tr(X Ra X^T)]`. -/
theorem averageCurvature_frames_eq (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = point.chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    averageCurvature point family multiplier tightDir
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
      = 4 * (Matrix.trace (Xᵀ * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
              * X)
          - Matrix.trace (X * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
              * Xᵀ)) := by
  rw [averageCurvature, chartStraightCurvatureMatrix_of_frames X hunitV hchartV hunitK hcross]
  have hblock : ∀ tightVec : Fin 6 → ℝ,
      tightVec ⬝ᵥ (((4 : ℝ) • (frameK * X * Xᵀ * frameKᵀ)
          - (4 : ℝ) • (frameV * Xᵀ * X * frameVᵀ)) *ᵥ tightVec)
        = 4 * Matrix.trace ((frameK * X * Xᵀ * frameKᵀ) * Matrix.vecMulVec tightVec tightVec)
          - 4 * Matrix.trace ((frameV * Xᵀ * X * frameVᵀ)
              * Matrix.vecMulVec tightVec tightVec) := by
    intro tightVec
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_mulVec_self_eq_trace, dotProduct_mulVec_self_eq_trace]
  simp only [hblock, mul_sub, Finset.sum_sub_distrib]
  have hleft : ∑ triple ∈ family, multiplier triple
      * (4 * Matrix.trace ((frameK * X * Xᵀ * frameKᵀ)
          * Matrix.vecMulVec (tightDir triple) (tightDir triple)))
      = 4 * Matrix.trace ((frameK * X * Xᵀ * frameKᵀ)
          * chartAssemblyMatrix family multiplier tightDir) := by
    rw [← sum_multiplier_trace_atom_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun triple _ => by ring
  have hright : ∑ triple ∈ family, multiplier triple
      * (4 * Matrix.trace ((frameV * Xᵀ * X * frameVᵀ)
          * Matrix.vecMulVec (tightDir triple) (tightDir triple)))
      = 4 * Matrix.trace ((frameV * Xᵀ * X * frameVᵀ)
          * chartAssemblyMatrix family multiplier tightDir) := by
    rw [← sum_multiplier_trace_atom_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun triple _ => by ring
  rw [hleft, hright]
  have hcycleK : Matrix.trace ((frameK * X * Xᵀ * frameKᵀ)
        * chartAssemblyMatrix family multiplier tightDir)
      = Matrix.trace (Xᵀ * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
          * X) := by
    rw [show frameK * X * Xᵀ * frameKᵀ * chartAssemblyMatrix family multiplier tightDir
        = (frameK * X * Xᵀ) * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir) from by
          simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show frameKᵀ * chartAssemblyMatrix family multiplier tightDir * (frameK * X * Xᵀ)
        = (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK * X) * Xᵀ from by
          simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    all_goals simp [Matrix.mul_assoc]
  have hcycleV : Matrix.trace ((frameV * Xᵀ * X * frameVᵀ)
        * chartAssemblyMatrix family multiplier tightDir)
      = Matrix.trace (X * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
          * Xᵀ) := by
    rw [show frameV * Xᵀ * X * frameVᵀ * chartAssemblyMatrix family multiplier tightDir
        = (frameV * Xᵀ * X) * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir) from by
          simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show frameVᵀ * chartAssemblyMatrix family multiplier tightDir * (frameV * Xᵀ * X)
        = (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV * Xᵀ) * X from by
          simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    all_goals simp [Matrix.mul_assoc]
  rw [hcycleK, hcycleV]

/-- The chart annihilates the kernel frame: `P K0 = 0`. -/
theorem chart_mul_frameK_eq_zero {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) : chart * frameK = 0 := by
  rw [← hchartV, Matrix.mul_assoc, hcross, Matrix.mul_zero]

/-- The chart fixes the range frame: `P V0 = V0`. -/
theorem chart_mul_frameV_eq {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) : chart * frameV = frameV := by
  rw [← hchartV, Matrix.mul_assoc, hunitV, Matrix.mul_one]

/-- **THE ASSEMBLY MOVES THROUGH THE KERNEL FRAME**: `Xi K0 = K0 (K0^T Xi K0)`, from the
commutation with the chart. -/
theorem assembly_mul_frameK_eq {chart assembly : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) (hcommute : chart * assembly = assembly * chart) :
    assembly * frameK = frameK * (frameKᵀ * assembly * frameK) := by
  have hcomplete := frame_mul_transpose_add_eq_one hunitV hunitK hcross
  rw [hchartV] at hcomplete
  have hKK : frameK * frameKᵀ = 1 - chart := by rw [← hcomplete, add_sub_cancel_left]
  have hframeK : (1 - chart) * frameK = frameK := by
    rw [Matrix.sub_mul, Matrix.one_mul, chart_mul_frameK_eq_zero hchartV hcross, sub_zero]
  have hcommuteComp : assembly * (1 - chart) = (1 - chart) * assembly := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcommute]
  calc assembly * frameK = assembly * ((1 - chart) * frameK) := by rw [hframeK]
    _ = (assembly * (1 - chart)) * frameK := by rw [Matrix.mul_assoc]
    _ = ((1 - chart) * assembly) * frameK := by rw [hcommuteComp]
    _ = frameK * frameKᵀ * assembly * frameK := by rw [hKK]
    _ = frameK * (frameKᵀ * assembly * frameK) := by simp [Matrix.mul_assoc]

/-- **THE ASSEMBLY MOVES THROUGH THE RANGE FRAME**: `Xi V0 = V0 (V0^T Xi V0)`. -/
theorem assembly_mul_frameV_eq {chart assembly : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hcommute : chart * assembly = assembly * chart) :
    assembly * frameV = frameV * (frameVᵀ * assembly * frameV) := by
  calc assembly * frameV = assembly * (chart * frameV) := by rw [chart_mul_frameV_eq hunitV hchartV]
    _ = (assembly * chart) * frameV := by rw [Matrix.mul_assoc]
    _ = (chart * assembly) * frameV := by rw [hcommute]
    _ = frameV * frameVᵀ * assembly * frameV := by rw [hchartV]
    _ = frameV * (frameVᵀ * assembly * frameV) := by simp [Matrix.mul_assoc]

/-- A weighted diagonal sum is the trace against the diagonal matrix. -/
theorem sum_mul_diag_eq_trace_diagonal_mul (zeta : Fin 6 → ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) :
    ∑ atomIndex, zeta atomIndex * M atomIndex atomIndex
      = Matrix.trace (Matrix.diagonal zeta * M) := by
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- **THE SLOPE PAIRING IN THE FRAMES**:
`sum_c zeta_c (Xi S_X)_cc = 2 [tr(Y^T B X) + tr(Y Ra X^T)]` with `Y = K0^T diag(zeta) V0`. -/
theorem sum_diag_assembly_slope_frames_eq {chart assembly : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) (hcommute : chart * assembly = assembly * chart)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (zeta : Fin 6 → ℝ) :
    ∑ atomIndex, zeta atomIndex
        * (assembly * chartSlopeMatrix chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0)
          atomIndex atomIndex
      = 2 * (Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
              * (frameKᵀ * assembly * frameK) * X)
          + Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)
              * (frameVᵀ * assembly * frameV) * Xᵀ)) := by
  rw [sum_mul_diag_eq_trace_diagonal_mul, chartSlopeMatrix_zero_of_frames X hunitV hchartV hcross,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.trace_add]
  have hK : Matrix.trace (Matrix.diagonal zeta * (assembly * (frameK * X * frameVᵀ)))
      = Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
          * (frameKᵀ * assembly * frameK) * X) := by
    rw [show assembly * (frameK * X * frameVᵀ) = (assembly * frameK) * (X * frameVᵀ) from by
        simp [Matrix.mul_assoc],
      assembly_mul_frameK_eq hunitV hchartV hunitK hcross hcommute,
      show Matrix.diagonal zeta * (frameK * (frameKᵀ * assembly * frameK) * (X * frameVᵀ))
        = (Matrix.diagonal zeta * frameK * (frameKᵀ * assembly * frameK) * X) * frameVᵀ from by
          simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    simp [Matrix.mul_assoc]
  have hV : Matrix.trace (Matrix.diagonal zeta * (assembly * (frameV * Xᵀ * frameKᵀ)))
      = Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)
          * (frameVᵀ * assembly * frameV) * Xᵀ) := by
    rw [show assembly * (frameV * Xᵀ * frameKᵀ) = (assembly * frameV) * (Xᵀ * frameKᵀ) from by
        simp [Matrix.mul_assoc],
      assembly_mul_frameV_eq hunitV hchartV hcommute,
      show Matrix.diagonal zeta * (frameV * (frameVᵀ * assembly * frameV) * (Xᵀ * frameKᵀ))
        = (Matrix.diagonal zeta * frameV * (frameVᵀ * assembly * frameV) * Xᵀ) * frameKᵀ from by
          simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [hK, hV]

/-- **THE DIAGONAL-INDUCED SKEW IN THE FRAMES**: `K_zeta = K_{Y/2}` with
`Y = K0^T diag(zeta) V0`. -/
theorem diagonalInducedSkew_eq_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) (zeta : Fin 6 → ℝ) :
    diagonalInducedSkew chart zeta
      = frameK * ((1 / 2 : ℝ) • (frameKᵀ * Matrix.diagonal zeta * frameV)) * frameVᵀ
        - frameV * ((1 / 2 : ℝ) • (frameKᵀ * Matrix.diagonal zeta * frameV))ᵀ * frameKᵀ := by
  have hcomplete := frame_mul_transpose_add_eq_one hunitV hunitK hcross
  rw [hchartV] at hcomplete
  have hKK : frameK * frameKᵀ = 1 - chart := by rw [← hcomplete, add_sub_cancel_left]
  have hfirst : frameK * (frameKᵀ * Matrix.diagonal zeta * frameV) * frameVᵀ
      = (1 - chart) * Matrix.diagonal zeta * chart := by
    rw [← hKK, ← hchartV]
    simp [Matrix.mul_assoc]
  have hsecond : frameV * (frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ * frameKᵀ
      = chart * Matrix.diagonal zeta * (1 - chart) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← hKK, ← hchartV]
    simp [Matrix.mul_assoc]
  rw [diagonalInducedSkew, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hfirst, hsecond]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

/-- **THE DIAGONAL-TEST AVERAGE IN THE FRAMES.**  At the skew `K_X`, weight direction zero and
the test vectors `- zeta ⊙ y_T`, with `Y = K0^T diag(zeta) V0`, `B = K0^T Xi K0` and
`Ra = V0^T Xi V0`:
`avg = tr((2X - Y)^T B (2X - Y)) - tr((2X + Y) Ra (2X + Y)^T)`. -/
theorem averageStraightCoefficient_frames_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = point.chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) (X : Matrix (Fin 3) (Fin 3) ℝ) (zeta : Fin 6 → ℝ) :
    averageStraightCoefficient point family multiplier tightDir
        (fun triple atomIndex => -zeta atomIndex * tightDir triple atomIndex)
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0
      = Matrix.trace (((2 : ℝ) • X - frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
            * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
            * ((2 : ℝ) • X - frameKᵀ * Matrix.diagonal zeta * frameV))
        - Matrix.trace (((2 : ℝ) • X + frameKᵀ * Matrix.diagonal zeta * frameV)
            * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
            * ((2 : ℝ) • X + frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ) := by
  have hcrossK : frameKᵀ * frameV = 0 := by
    have htrans := congrArg Matrix.transpose hcross
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at htrans
  have hskewX : (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)ᵀ
      = -(frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, neg_sub]
    simp [Matrix.mul_assoc]
  have hcollapse := averageStraightCoefficient_diagonalTest_eq point family multiplier tightDir
    hskewX (fun atomIndex => -zeta atomIndex) hassembly
  beta_reduce at hcollapse
  have hcurvX := averageCurvature_frames_eq point family multiplier tightDir hunitV hchartV hunitK
    hcross X
  have hslope := sum_diag_assembly_slope_frames_eq hunitV hchartV hunitK hcross hcommute X zeta
  have hslopeNeg : ∑ atomIndex, -zeta atomIndex
        * (chartAssemblyMatrix family multiplier tightDir
          * chartSlopeMatrix point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0)
          atomIndex atomIndex
      = -∑ atomIndex, zeta atomIndex
        * (chartAssemblyMatrix family multiplier tightDir
          * chartSlopeMatrix point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0)
          atomIndex atomIndex := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  have hquadNeg : (∑ rowIndex, ∑ colIndex, -zeta rowIndex * -zeta colIndex
        * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
          * point.chart rowIndex colIndex))
        - (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * (-zeta atomIndex) ^ 2
      = averageCurvature point family multiplier tightDir (diagonalInducedSkew point.chart zeta) := by
    rw [averageCurvature_diagonalInduced_eq point htight hassembly hcommute zeta]
    congr 1
    · exact Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring
    · congr 1
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
  have hdiagCurv : averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart zeta)
      = Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
            * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
            * (frameKᵀ * Matrix.diagonal zeta * frameV))
          - Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)
            * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
            * (frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ) := by
    rw [diagonalInducedSkew_eq_frames hunitV hchartV hunitK hcross zeta,
      averageCurvature_frames_eq point family multiplier tightDir hunitV hchartV hunitK hcross]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    ring
  have hsymmXi := transpose_chartAssemblyMatrix family multiplier tightDir
  have hsymB : Matrix.trace (Xᵀ * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
        * (frameKᵀ * Matrix.diagonal zeta * frameV))
      = Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
        * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK) * X) := by
    have htrans := Matrix.trace_transpose (Xᵀ
      * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
      * (frameKᵀ * Matrix.diagonal zeta * frameV))
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      hsymmXi, Matrix.mul_assoc] at htrans ⊢
    exact htrans.symm
  have hsymR : Matrix.trace (X * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
        * (frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ)
      = Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)
        * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV) * Xᵀ) := by
    have htrans := Matrix.trace_transpose (X
      * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
      * (frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ)
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      hsymmXi, Matrix.mul_assoc] at htrans ⊢
    exact htrans.symm
  have hexpB : Matrix.trace (((2 : ℝ) • X - frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
        * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
        * ((2 : ℝ) • X - frameKᵀ * Matrix.diagonal zeta * frameV))
      = 4 * Matrix.trace (Xᵀ * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
            * X)
        - 2 * Matrix.trace (Xᵀ * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
            * (frameKᵀ * Matrix.diagonal zeta * frameV))
        - 2 * Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
            * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK) * X)
        + Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
            * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
            * (frameKᵀ * Matrix.diagonal zeta * frameV)) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  have hexpR : Matrix.trace (((2 : ℝ) • X + frameKᵀ * Matrix.diagonal zeta * frameV)
        * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
        * ((2 : ℝ) • X + frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ)
      = 4 * Matrix.trace (X * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
            * Xᵀ)
        + 2 * Matrix.trace (X * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
            * (frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ)
        + 2 * Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)
            * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV) * Xᵀ)
        + Matrix.trace ((frameKᵀ * Matrix.diagonal zeta * frameV)
            * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
            * (frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hcollapse, hcurvX, hslopeNeg, hslope, hquadNeg, hdiagCurv, hexpB, hexpR]
  linarith [hsymB, hsymR]

/-- The skew of a chart direction in the frames is skew. -/
theorem transpose_frameSkew (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)ᵀ
      = -(frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, neg_sub]
  simp [Matrix.mul_assoc]

/-- **THE DIAGONAL-TEST FRAME LAW.**  At every crux with the annihilator package and at most
nine active blocks, some frames, some chart direction `X` flat on every active block
(`b_T^T X a_T = 0`) and some `zeta` have
`tr((2X - Y)^T B (2X - Y)) < tr((2X + Y) Ra (2X + Y)^T)`, `Y = K0^T diag(zeta) V0`. -/
def DiagonalTestFrameLawSixThree : Prop :=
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
      ∃ (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
        (zeta : Fin 6 → ℝ),
        frameVᵀ * frameV = 1
          ∧ frameV * frameVᵀ = (chartPointOfDesign crux.design).chart
          ∧ frameKᵀ * frameK = 1
          ∧ frameVᵀ * frameK = 0
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              (frameKᵀ *ᵥ tightDir triple) ⬝ᵥ (X *ᵥ (frameVᵀ *ᵥ tightDir triple)) = 0)
          ∧ Matrix.trace (((2 : ℝ) • X - frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
                * (frameKᵀ * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
                    multiplier tightDir * frameK)
                * ((2 : ℝ) • X - frameKᵀ * Matrix.diagonal zeta * frameV))
            < Matrix.trace (((2 : ℝ) • X + frameKᵀ * Matrix.diagonal zeta * frameV)
                * (frameVᵀ * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
                    multiplier tightDir * frameV)
                * ((2 : ℝ) • X + frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ)

/-- **THE FLAT-CRITICAL LAW FROM THE FRAME LAW**, with the witness `(K_X, - zeta ⊙ y_T)` and
the diagonal-test average in the frames. -/
theorem flatCriticalDescentLawSixThree_of_diagonalTestFrame
    (hlaw : DiagonalTestFrameLawSixThree) : FlatCriticalDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  obtain ⟨frameV, frameK, X, zeta, hunitV, hchartV, hunitK, hcross, hflat, hlt⟩ := hlaw crux
    tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute hcount
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  refine ⟨frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ,
    fun triple atomIndex => -zeta atomIndex * tightDir triple atomIndex,
    transpose_frameSkew frameV frameK X, fun triple hmem atomIndex hout => ?_,
    fun triple hmem => ?_, ?_⟩
  · show -zeta atomIndex * tightDir triple atomIndex = 0
    rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]
  · rw [chartFlatFunctional_of_frames hunitV hchartV hcross X 0 (tightDir triple),
      hflat triple hmem]
    simp
  · have hvalue := averageStraightCoefficient_frames_eq (chartPointOfDesign crux.design) htight
      hassembly hcommuteBlock hunitV hchartV hunitK hcross X zeta
    rw [averageStraightCoefficient] at hvalue
    rw [hvalue]
    linarith

/-- **THE FRAME LAW AT COUNT NINE**: the count-nine instance of the frame law. -/
def DiagonalTestFrameLawNine : Prop :=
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 9 →
      ∃ (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
        (zeta : Fin 6 → ℝ),
        frameVᵀ * frameV = 1
          ∧ frameV * frameVᵀ = (chartPointOfDesign crux.design).chart
          ∧ frameKᵀ * frameK = 1
          ∧ frameVᵀ * frameK = 0
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              (frameKᵀ *ᵥ tightDir triple) ⬝ᵥ (X *ᵥ (frameVᵀ *ᵥ tightDir triple)) = 0)
          ∧ Matrix.trace (((2 : ℝ) • X - frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ
                * (frameKᵀ * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
                    multiplier tightDir * frameK)
                * ((2 : ℝ) • X - frameKᵀ * Matrix.diagonal zeta * frameV))
            < Matrix.trace (((2 : ℝ) • X + frameKᵀ * Matrix.diagonal zeta * frameV)
                * (frameVᵀ * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
                    multiplier tightDir * frameV)
                * ((2 : ℝ) • X + frameKᵀ * Matrix.diagonal zeta * frameV)ᵀ)

/-- The frame law restricts to count nine. -/
theorem diagonalTestFrameLawNine_of_diagonalTestFrameLaw (hlaw : DiagonalTestFrameLawSixThree) :
    DiagonalTestFrameLawNine :=
  fun crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcard =>
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
      (le_of_eq hcard)

/-- **THE COUNT-NINE FLAT-CRITICAL LAW FROM THE FRAME LAW AT NINE.** -/
theorem flatCriticalDescentLawAtCount_nine_of_diagonalTestFrame
    (hlaw : DiagonalTestFrameLawNine) : FlatCriticalDescentLawAtCount 9 := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  obtain ⟨frameV, frameK, X, zeta, hunitV, hchartV, hunitK, hcross, hflat, hlt⟩ := hlaw crux
    tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute hcount
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  refine ⟨frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ,
    fun triple atomIndex => -zeta atomIndex * tightDir triple atomIndex,
    transpose_frameSkew frameV frameK X, fun triple hmem atomIndex hout => ?_,
    fun triple hmem => ?_, ?_⟩
  · show -zeta atomIndex * tightDir triple atomIndex = 0
    rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]
  · rw [chartFlatFunctional_of_frames hunitV hchartV hcross X 0 (tightDir triple),
      hflat triple hmem]
    simp
  · have hvalue := averageStraightCoefficient_frames_eq (chartPointOfDesign crux.design) htight
      hassembly hcommuteBlock hunitV hchartV hunitK hcross X zeta
    rw [averageStraightCoefficient] at hvalue
    rw [hvalue]
    linarith

end Gtz
