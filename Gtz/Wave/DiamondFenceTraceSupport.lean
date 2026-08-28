/-
# The global trace support of the two diamond KKT rays

The two extreme KKT multipliers of the diamond are stronger than first-order
stationarity.  Their assemblies have the diamond range as their three lowest
eigenspaces, with an exact gap `1/6` to the kernel.  Consequently every
rank-three orthogonal projection `Q` satisfies

```
  1/5 + (1/6) * tr((1 - Pdiamond) Q) <= tr(Aray Q).
```

This is a finite, global inequality on the whole Grassmannian.  It supplies the
coercive term that a fence-sequence argument needs when its five-atom component
moves faster than the inserted weight.
-/
import Gtz.Wave.DiamondFenceKktRays
import Gtz.Quantitative.ChartDescentFromMinimality
import Gtz.Wave.SharedPrivateComplementTrace
import Gtz.Design.TwoFamilyTightFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace Gtz

open Matrix

/-! ## The five orthogonal spectral lines -/

noncomputable def diamondRaySumUnit : Fin 5 → ℝ :=
  (1 / 2 : ℝ) • (diamondAxisFirst + diamondAxisSecond)

noncomputable def diamondRayDiffUnit : Fin 5 → ℝ :=
  (1 / 2 : ℝ) • (diamondAxisFirst - diamondAxisSecond)

noncomputable def diamondAxisFourthUnit : Fin 5 → ℝ :=
  (1 / 2 : ℝ) • diamondAxisFourth

noncomputable def diamondRaySumProjection : Matrix (Fin 5) (Fin 5) ℝ :=
  atomMatrix diamondRaySumUnit

noncomputable def diamondRayDiffProjection : Matrix (Fin 5) (Fin 5) ℝ :=
  atomMatrix diamondRayDiffUnit

noncomputable def diamondAxisThirdProjection : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 40 : ℝ) • atomMatrix diamondAxisThird

noncomputable def diamondAxisFourthProjection : Matrix (Fin 5) (Fin 5) ℝ :=
  atomMatrix diamondAxisFourthUnit

noncomputable def diamondAxisFifthProjection : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 10 : ℝ) • atomMatrix diamondAxisFifth

theorem diamondRaySumUnit_dot_self :
    diamondRaySumUnit ⬝ᵥ diamondRaySumUnit = 1 := by
  simp [diamondRaySumUnit, add_dotProduct, dotProduct_add, dotProduct_smul,
    smul_dotProduct, diamondAxisFirst_dot_first, diamondAxisFirst_dot_second,
    dotProduct_comm diamondAxisSecond diamondAxisFirst,
    diamondAxisSecond_dot_second]
  norm_num

theorem diamondRayDiffUnit_dot_self :
    diamondRayDiffUnit ⬝ᵥ diamondRayDiffUnit = 1 := by
  simp [diamondRayDiffUnit, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, diamondAxisFirst_dot_first, diamondAxisFirst_dot_second,
    dotProduct_comm diamondAxisSecond diamondAxisFirst,
    diamondAxisSecond_dot_second]
  norm_num

theorem diamondAxisFourthUnit_dot_self :
    diamondAxisFourthUnit ⬝ᵥ diamondAxisFourthUnit = 1 := by
  simp [diamondAxisFourthUnit, dotProduct_smul, smul_dotProduct,
    diamondAxisFourth_dot_fourth]
  norm_num

/-- The first three spectral lines resolve the diamond range. -/
theorem diamondChartProjection_eq_raySpectralSum :
    diamondChartProjection =
      diamondRaySumProjection + diamondRayDiffProjection + diamondAxisThirdProjection := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [diamondChartProjection, diamondRaySumProjection, diamondRayDiffProjection,
      diamondAxisThirdProjection, diamondRaySumUnit, diamondRayDiffUnit,
      diamondAxisFirst, diamondAxisSecond, diamondAxisThird, atomMatrix] <;>
    ring

/-- The five spectral lines resolve the identity. -/
theorem one_eq_diamondRaySpectralSum :
    (1 : Matrix (Fin 5) (Fin 5) ℝ) =
      diamondRaySumProjection + diamondRayDiffProjection + diamondAxisThirdProjection
        + diamondAxisFourthProjection + diamondAxisFifthProjection := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [diamondRaySumProjection, diamondRayDiffProjection,
      diamondAxisThirdProjection, diamondAxisFourthProjection,
      diamondAxisFifthProjection, diamondRaySumUnit, diamondRayDiffUnit,
      diamondAxisFourthUnit, diamondAxisFirst, diamondAxisSecond,
      diamondAxisThird, diamondAxisFourth, diamondAxisFifth, atomMatrix] <;>
    ring_nf <;> nlinarith [rootSix_sq]

/-! ## Exact spectra of the two assemblies -/

theorem diamondChartRayPlusAssembly_spectral :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        diamondChartRayPlusWeight diamondChartTightDir =
      (1 / 30 : ℝ) • diamondRaySumProjection
        + (1 / 15 : ℝ) • diamondRayDiffProjection
        + (1 / 10 : ℝ) • diamondAxisThirdProjection
        + (8 / 15 : ℝ) • diamondAxisFourthProjection
        + (4 / 15 : ℝ) • diamondAxisFifthProjection := by
  rw [diamondChartRayPlusAssembly_eq, diamondChartSyzygyAssembly_eq]
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [diamondChartMultiplier, diamondChartRawDirection,
      diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
      diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
      diamondRawRimThird, diamondRawRimFourth, diamondRaySumProjection,
      diamondRayDiffProjection, diamondAxisThirdProjection,
      diamondAxisFourthProjection, diamondAxisFifthProjection,
      diamondRaySumUnit, diamondRayDiffUnit, diamondAxisFourthUnit,
      diamondAxisFirst, diamondAxisSecond, diamondAxisThird,
      diamondAxisFourth, diamondAxisFifth, Fin.sum_univ_eight, atomMatrix] <;>
    ring_nf <;> nlinarith [rootSix_sq]

theorem diamondChartRayMinusAssembly_spectral :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        diamondChartRayMinusWeight diamondChartTightDir =
      (1 / 15 : ℝ) • diamondRaySumProjection
        + (1 / 30 : ℝ) • diamondRayDiffProjection
        + (1 / 10 : ℝ) • diamondAxisThirdProjection
        + (8 / 15 : ℝ) • diamondAxisFourthProjection
        + (4 / 15 : ℝ) • diamondAxisFifthProjection := by
  rw [diamondChartRayMinusAssembly_eq, diamondChartSyzygyAssembly_eq]
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [diamondChartMultiplier, diamondChartRawDirection,
      diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
      diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
      diamondRawRimThird, diamondRawRimFourth, diamondRaySumProjection,
      diamondRayDiffProjection, diamondAxisThirdProjection,
      diamondAxisFourthProjection, diamondAxisFifthProjection,
      diamondRaySumUnit, diamondRayDiffUnit, diamondAxisFourthUnit,
      diamondAxisFirst, diamondAxisSecond, diamondAxisThird,
      diamondAxisFourth, diamondAxisFifth, Fin.sum_univ_eight, atomMatrix] <;>
    ring_nf <;> nlinarith [rootSix_sq]

/-! ## The global `1/6` trace floor -/

theorem diamondChartRayPlus_trace_gap_identity
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (hsymmetric : projectionᵀ = projection)
    (htrace : Matrix.trace projection = 3) :
    Matrix.trace
        (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          diamondChartRayPlusWeight diamondChartTightDir * projection)
        - 1 / 5
        - (1 / 6) * Matrix.trace ((1 - diamondChartProjection) * projection)
      = (1 / 15) *
          (1 - diamondRaySumUnit ⬝ᵥ (projection *ᵥ diamondRaySumUnit))
        + (1 / 30) *
          (1 - diamondRayDiffUnit ⬝ᵥ (projection *ᵥ diamondRayDiffUnit))
        + (4 / 15) *
          (diamondAxisFourthUnit ⬝ᵥ (projection *ᵥ diamondAxisFourthUnit)) := by
  have hsumTrace :
      Matrix.trace (diamondRaySumProjection * projection)
          + Matrix.trace (diamondRayDiffProjection * projection)
          + Matrix.trace (diamondAxisThirdProjection * projection)
          + Matrix.trace (diamondAxisFourthProjection * projection)
          + Matrix.trace (diamondAxisFifthProjection * projection) = 3 := by
    calc
      Matrix.trace (diamondRaySumProjection * projection)
            + Matrix.trace (diamondRayDiffProjection * projection)
            + Matrix.trace (diamondAxisThirdProjection * projection)
            + Matrix.trace (diamondAxisFourthProjection * projection)
            + Matrix.trace (diamondAxisFifthProjection * projection)
          = Matrix.trace
              ((diamondRaySumProjection + diamondRayDiffProjection
                  + diamondAxisThirdProjection + diamondAxisFourthProjection
                  + diamondAxisFifthProjection) * projection) := by
              rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
                Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
      _ = Matrix.trace ((1 : Matrix (Fin 5) (Fin 5) ℝ) * projection) := by
            rw [← one_eq_diamondRaySpectralSum]
      _ = 3 := by rw [Matrix.one_mul, htrace]
  rw [diamondChartRayPlusAssembly_spectral,
    diamondChartProjection_eq_raySpectralSum]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hsumRead : Matrix.trace (diamondRaySumProjection * projection) =
      diamondRaySumUnit ⬝ᵥ (projection *ᵥ diamondRaySumUnit) := by
    rw [diamondRaySumProjection, trace_atomMatrix_mul_of_symmetric _ hsymmetric]
  have hdiffRead : Matrix.trace (diamondRayDiffProjection * projection) =
      diamondRayDiffUnit ⬝ᵥ (projection *ᵥ diamondRayDiffUnit) := by
    rw [diamondRayDiffProjection, trace_atomMatrix_mul_of_symmetric _ hsymmetric]
  have hfourthRead : Matrix.trace (diamondAxisFourthProjection * projection) =
      diamondAxisFourthUnit ⬝ᵥ (projection *ᵥ diamondAxisFourthUnit) := by
    rw [diamondAxisFourthProjection, trace_atomMatrix_mul_of_symmetric _ hsymmetric]
  rw [hsumRead, hdiffRead, hfourthRead]
  nlinarith [hsumTrace]

theorem diamondChartRayMinus_trace_gap_identity
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (hsymmetric : projectionᵀ = projection)
    (htrace : Matrix.trace projection = 3) :
    Matrix.trace
        (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          diamondChartRayMinusWeight diamondChartTightDir * projection)
        - 1 / 5
        - (1 / 6) * Matrix.trace ((1 - diamondChartProjection) * projection)
      = (1 / 30) *
          (1 - diamondRaySumUnit ⬝ᵥ (projection *ᵥ diamondRaySumUnit))
        + (1 / 15) *
          (1 - diamondRayDiffUnit ⬝ᵥ (projection *ᵥ diamondRayDiffUnit))
        + (4 / 15) *
          (diamondAxisFourthUnit ⬝ᵥ (projection *ᵥ diamondAxisFourthUnit)) := by
  have hsumTrace :
      Matrix.trace (diamondRaySumProjection * projection)
          + Matrix.trace (diamondRayDiffProjection * projection)
          + Matrix.trace (diamondAxisThirdProjection * projection)
          + Matrix.trace (diamondAxisFourthProjection * projection)
          + Matrix.trace (diamondAxisFifthProjection * projection) = 3 := by
    calc
      Matrix.trace (diamondRaySumProjection * projection)
            + Matrix.trace (diamondRayDiffProjection * projection)
            + Matrix.trace (diamondAxisThirdProjection * projection)
            + Matrix.trace (diamondAxisFourthProjection * projection)
            + Matrix.trace (diamondAxisFifthProjection * projection)
          = Matrix.trace
              ((diamondRaySumProjection + diamondRayDiffProjection
                  + diamondAxisThirdProjection + diamondAxisFourthProjection
                  + diamondAxisFifthProjection) * projection) := by
              rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
                Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
      _ = Matrix.trace ((1 : Matrix (Fin 5) (Fin 5) ℝ) * projection) := by
            rw [← one_eq_diamondRaySpectralSum]
      _ = 3 := by rw [Matrix.one_mul, htrace]
  rw [diamondChartRayMinusAssembly_spectral,
    diamondChartProjection_eq_raySpectralSum]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hsumRead : Matrix.trace (diamondRaySumProjection * projection) =
      diamondRaySumUnit ⬝ᵥ (projection *ᵥ diamondRaySumUnit) := by
    rw [diamondRaySumProjection, trace_atomMatrix_mul_of_symmetric _ hsymmetric]
  have hdiffRead : Matrix.trace (diamondRayDiffProjection * projection) =
      diamondRayDiffUnit ⬝ᵥ (projection *ᵥ diamondRayDiffUnit) := by
    rw [diamondRayDiffProjection, trace_atomMatrix_mul_of_symmetric _ hsymmetric]
  have hfourthRead : Matrix.trace (diamondAxisFourthProjection * projection) =
      diamondAxisFourthUnit ⬝ᵥ (projection *ᵥ diamondAxisFourthUnit) := by
    rw [diamondAxisFourthProjection, trace_atomMatrix_mul_of_symmetric _ hsymmetric]
  rw [hsumRead, hdiffRead, hfourthRead]
  nlinarith [hsumTrace]

/-- **GLOBAL SUPPORT, FIRST RAY.**  The first extreme ray supports the entire
rank-three Grassmannian at the diamond, with coercive constant `1/6`. -/
theorem diamondChartRayPlus_trace_floor
    (projection : Matrix (Fin 5) (Fin 5) ℝ)
    (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection)
    (htrace : Matrix.trace projection = 3) :
    1 / 5 + (1 / 6) * Matrix.trace ((1 - diamondChartProjection) * projection)
      ≤ Matrix.trace
          (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            diamondChartRayPlusWeight diamondChartTightDir * projection) := by
  have hsumCap := dotProduct_mulVec_le_self_of_symmetricIdempotent hsymmetric hidempotent
    diamondRaySumUnit
  have hdiffCap := dotProduct_mulVec_le_self_of_symmetricIdempotent hsymmetric hidempotent
    diamondRayDiffUnit
  have hfourthNonneg := dotProduct_mulVec_nonneg_of_symmetricIdempotent hsymmetric hidempotent
    diamondAxisFourthUnit
  rw [diamondRaySumUnit_dot_self] at hsumCap
  rw [diamondRayDiffUnit_dot_self] at hdiffCap
  have hidentity := diamondChartRayPlus_trace_gap_identity projection hsymmetric htrace
  nlinarith

/-- **GLOBAL SUPPORT, SECOND RAY.** -/
theorem diamondChartRayMinus_trace_floor
    (projection : Matrix (Fin 5) (Fin 5) ℝ)
    (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection)
    (htrace : Matrix.trace projection = 3) :
    1 / 5 + (1 / 6) * Matrix.trace ((1 - diamondChartProjection) * projection)
      ≤ Matrix.trace
          (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            diamondChartRayMinusWeight diamondChartTightDir * projection) := by
  have hsumCap := dotProduct_mulVec_le_self_of_symmetricIdempotent hsymmetric hidempotent
    diamondRaySumUnit
  have hdiffCap := dotProduct_mulVec_le_self_of_symmetricIdempotent hsymmetric hidempotent
    diamondRayDiffUnit
  have hfourthNonneg := dotProduct_mulVec_nonneg_of_symmetricIdempotent hsymmetric hidempotent
    diamondAxisFourthUnit
  rw [diamondRaySumUnit_dot_self] at hsumCap
  rw [diamondRayDiffUnit_dot_self] at hdiffCap
  have hidentity := diamondChartRayMinus_trace_gap_identity projection hsymmetric htrace
  nlinarith

theorem diamondChartRayPlusAssembly_diag (atomIndex : Fin 5) :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        diamondChartRayPlusWeight diamondChartTightDir atomIndex atomIndex = 1 / 5 := by
  rw [diamondChartRayPlusAssembly_eq, Matrix.add_apply,
    diamondChartMultiplier_diag, diamondChartSyzygyAssembly_diag]
  norm_num

theorem diamondChartRayMinusAssembly_diag (atomIndex : Fin 5) :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        diamondChartRayMinusWeight diamondChartTightDir atomIndex atomIndex = 1 / 5 := by
  rw [diamondChartRayMinusAssembly_eq, Matrix.sub_apply,
    diamondChartMultiplier_diag, diamondChartSyzygyAssembly_diag]
  norm_num

/-- The first global support inequality in the native block vocabulary: the
ray-weighted sum of the eight fixed diamond Rayleigh forms pays at least one
sixth of the Grassmannian leakage. -/
theorem sixth_mul_diamondKernelLeak_le_sum_rayPlus_chartTangentSlope
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection)
    (htrace : Matrix.trace projection = 3)
    (hweight : ∑ atomIndex : Fin 5, weight atomIndex = 1) :
    (1 / 6) * Matrix.trace ((1 - diamondChartProjection) * projection)
      ≤ ∑ activeLabel : Fin 8,
          diamondChartRayPlusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel) projection weight := by
  have hslope := sum_multiplier_chartTangentSlope_eq
    (Finset.univ : Finset (Fin 8)) diamondChartRayPlusWeight diamondChartTightDir
    hsymmetric weight
  have hweightDiag :
      ∑ atomIndex : Fin 5, weight atomIndex
          * chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
              diamondChartRayPlusWeight diamondChartTightDir atomIndex atomIndex = 1 / 5 := by
    rw [Finset.sum_congr rfl fun atomIndex _ => by
      rw [diamondChartRayPlusAssembly_diag], ← Finset.sum_mul, hweight]
    norm_num
  rw [hweightDiag] at hslope
  have hslope' :
      (∑ activeLabel : Fin 8,
          diamondChartRayPlusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel) projection weight)
        = Matrix.trace
            (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
              diamondChartRayPlusWeight diamondChartTightDir * projection) - 1 / 5 := by
    simpa using hslope
  rw [hslope']
  linarith [diamondChartRayPlus_trace_floor projection hsymmetric hidempotent htrace]

/-- The second extreme ray has the same exact coercive support. -/
theorem sixth_mul_diamondKernelLeak_le_sum_rayMinus_chartTangentSlope
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection)
    (htrace : Matrix.trace projection = 3)
    (hweight : ∑ atomIndex : Fin 5, weight atomIndex = 1) :
    (1 / 6) * Matrix.trace ((1 - diamondChartProjection) * projection)
      ≤ ∑ activeLabel : Fin 8,
          diamondChartRayMinusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel) projection weight := by
  have hslope := sum_multiplier_chartTangentSlope_eq
    (Finset.univ : Finset (Fin 8)) diamondChartRayMinusWeight diamondChartTightDir
    hsymmetric weight
  have hweightDiag :
      ∑ atomIndex : Fin 5, weight atomIndex
          * chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
              diamondChartRayMinusWeight diamondChartTightDir atomIndex atomIndex = 1 / 5 := by
    rw [Finset.sum_congr rfl fun atomIndex _ => by
      rw [diamondChartRayMinusAssembly_diag], ← Finset.sum_mul, hweight]
    norm_num
  rw [hweightDiag] at hslope
  have hslope' :
      (∑ activeLabel : Fin 8,
          diamondChartRayMinusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel) projection weight)
        = Matrix.trace
            (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
              diamondChartRayMinusWeight diamondChartTightDir * projection) - 1 / 5 := by
    simpa using hslope
  rw [hslope']
  linarith [diamondChartRayMinus_trace_floor projection hsymmetric hidempotent htrace]

/-! ## Equality rigidity -/

/-- Two equal-rank orthogonal projections coincide when the second has zero
leak into the first one's complementary range. -/
theorem eq_of_projectionLeak_eq_zero
    {dimension : ℕ} (first second : Matrix (Fin dimension) (Fin dimension) ℝ)
    (hfirstSymmetric : firstᵀ = first)
    (hfirstIdempotent : first * first = first)
    (hsecondSymmetric : secondᵀ = second)
    (hsecondIdempotent : second * second = second)
    (htrace : Matrix.trace first = Matrix.trace second)
    (hleak : Matrix.trace ((1 - first) * second) = 0) :
    first = second := by
  let leakMatrix : Matrix (Fin dimension) (Fin dimension) ℝ := (1 - first) * second
  have hcomplementIdempotent :
      (1 - first : Matrix (Fin dimension) (Fin dimension) ℝ)
          * (1 - first) = 1 - first := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, hfirstIdempotent]
    abel
  have htraceSquare : Matrix.trace (leakMatrixᴴ * leakMatrix) = 0 := by
    change Matrix.trace
      ((((1 - first) * second)ᴴ) * ((1 - first) * second)) = 0
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, hsecondSymmetric, Matrix.transpose_sub,
      Matrix.transpose_one, hfirstSymmetric]
    calc
      Matrix.trace
          ((second * (1 - first)) * ((1 - first) * second))
          = Matrix.trace ((second * (1 - first) * (1 - first)) * second) := by
              simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((second * (1 - first)) * second) := by
            congr 1
            calc
              second * (1 - first) * (1 - first) * second
                  = second * ((1 - first) * (1 - first)) * second := by
                      simp only [Matrix.mul_assoc]
              _ = second * (1 - first) * second := by rw [hcomplementIdempotent]
      _ = Matrix.trace (second * (second * (1 - first))) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((second * second) * (1 - first)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (second * (1 - first)) := by rw [hsecondIdempotent]
      _ = Matrix.trace ((1 - first) * second) := Matrix.trace_mul_comm _ _
      _ = 0 := hleak
  have hleakMatrix : leakMatrix = 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htraceSquare
  have hfirstSecond : first * second = second := by
    change (1 - first) * second = 0 at hleakMatrix
    rw [Matrix.sub_mul, Matrix.one_mul] at hleakMatrix
    exact (sub_eq_zero.mp hleakMatrix).symm
  have hsecondFirst : second * first = second := by
    have htranspose := congrArg Matrix.transpose hfirstSecond
    rw [Matrix.transpose_mul, hfirstSymmetric, hsecondSymmetric] at htranspose
    exact htranspose
  have hdiffSymmetric : (first - second)ᵀ = first - second := by
    rw [Matrix.transpose_sub, hfirstSymmetric, hsecondSymmetric]
  have hdiffIdempotent : (first - second) * (first - second) = first - second := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hfirstIdempotent,
      hfirstSecond, hsecondFirst, hsecondIdempotent]
    abel
  have hdiffPsd := posSemidef_of_transpose_eq_of_idem hdiffSymmetric hdiffIdempotent
  have hdiffTrace : Matrix.trace (first - second) = 0 := by
    rw [Matrix.trace_sub, htrace, sub_self]
  exact sub_eq_zero.mp (hdiffPsd.trace_eq_zero_iff.mp hdiffTrace)

theorem diamondKernelLeak_nonneg
    (projection : Matrix (Fin 5) (Fin 5) ℝ)
    (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection) :
    0 ≤ Matrix.trace ((1 - diamondChartProjection) * projection) := by
  have hcomplementSymmetric :
      (1 - diamondChartProjection : Matrix (Fin 5) (Fin 5) ℝ)ᵀ
        = 1 - diamondChartProjection := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, diamondChartProjection_transpose]
  have hcomplementIdempotent :
      (1 - diamondChartProjection : Matrix (Fin 5) (Fin 5) ℝ)
          * (1 - diamondChartProjection) = 1 - diamondChartProjection := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, diamondChartProjection_mul_self]
    abel
  exact trace_mul_nonneg_of_posSemidef
    (posSemidef_of_transpose_eq_of_idem hcomplementSymmetric hcomplementIdempotent)
    (posSemidef_of_transpose_eq_of_idem hsymmetric hidempotent)

/-- If the first ray's eight fixed diamond forms have nonpositive weighted
sum, the moving projection has no leakage and is therefore the diamond
projection itself. -/
theorem eq_diamondChartProjection_of_sum_rayPlus_chartTangentSlope_nonpos
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection)
    (htrace : Matrix.trace projection = 3)
    (hweight : ∑ atomIndex : Fin 5, weight atomIndex = 1)
    (hnonpos :
      (∑ activeLabel : Fin 8,
          diamondChartRayPlusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel) projection weight) ≤ 0) :
    projection = diamondChartProjection := by
  have hfloor := sixth_mul_diamondKernelLeak_le_sum_rayPlus_chartTangentSlope
    projection weight hsymmetric hidempotent htrace hweight
  have hleakNonneg := diamondKernelLeak_nonneg projection hsymmetric hidempotent
  have hleak : Matrix.trace ((1 - diamondChartProjection) * projection) = 0 := by
    nlinarith
  exact (eq_of_projectionLeak_eq_zero diamondChartProjection projection
    diamondChartProjection_transpose diamondChartProjection_mul_self hsymmetric
    hidempotent (by rw [diamondChartProjection_trace, htrace]; norm_num) hleak).symm

/-- The same equality rigidity from the other extreme ray. -/
theorem eq_diamondChartProjection_of_sum_rayMinus_chartTangentSlope_nonpos
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection)
    (htrace : Matrix.trace projection = 3)
    (hweight : ∑ atomIndex : Fin 5, weight atomIndex = 1)
    (hnonpos :
      (∑ activeLabel : Fin 8,
          diamondChartRayMinusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel) projection weight) ≤ 0) :
    projection = diamondChartProjection := by
  have hfloor := sixth_mul_diamondKernelLeak_le_sum_rayMinus_chartTangentSlope
    projection weight hsymmetric hidempotent htrace hweight
  have hleakNonneg := diamondKernelLeak_nonneg projection hsymmetric hidempotent
  have hleak : Matrix.trace ((1 - diamondChartProjection) * projection) = 0 := by
    nlinarith
  exact (eq_of_projectionLeak_eq_zero diamondChartProjection projection
    diamondChartProjection_transpose diamondChartProjection_mul_self hsymmetric
    hidempotent (by rw [diamondChartProjection_trace, htrace]; norm_num) hleak).symm

/-! ## Full fixed-direction rigidity -/

/-- At the diamond projection, a raw active direction reads only the deviation
of the proposed weights from the uniform weights. -/
theorem chartTangentSlope_diamondRawDirection_eq
    (activeLabel : Fin 8) (weight : Fin 5 → ℝ) :
    chartTangentSlope (diamondChartRawDirection activeLabel)
        diamondChartProjection weight
      = ∑ atomIndex : Fin 5,
          (1 / 5 - weight atomIndex) * diamondChartRawDirection activeLabel atomIndex ^ 2 := by
  fin_cases activeLabel <;>
    simp [chartTangentSlope, chartStationaryGap, diamondChartProjection,
      diamondChartRawDirection, diamondRawSpineFirst, diamondRawSpineSecond,
      diamondRawSpineThird, diamondRawSpineFourth, diamondRawRimFirst,
      diamondRawRimSecond, diamondRawRimThird, diamondRawRimFourth,
      diamondAxisFirst, diamondAxisSecond, diamondAxisThird, Matrix.mulVec,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal, dotProduct,
      Fin.sum_univ_five, atomMatrix] <;>
    ring_nf <;> nlinarith [rootSix_sq]

theorem chartTangentSlope_diamondRawDirection_eq_zero_of_tightDir_eq_zero
    (activeLabel : Fin 8) (projection : Matrix (Fin 5) (Fin 5) ℝ)
    (weight : Fin 5 → ℝ)
    (hzero : chartTangentSlope (diamondChartTightDir activeLabel) projection weight = 0) :
    chartTangentSlope (diamondChartRawDirection activeLabel) projection weight = 0 := by
  have hfactor :
      0 = ((Real.sqrt (diamondChartNormSquare activeLabel))⁻¹) ^ 2
          * chartTangentSlope (diamondChartRawDirection activeLabel) projection weight := by
    calc
      0 = chartTangentSlope (diamondChartTightDir activeLabel) projection weight := hzero.symm
      _ = ((Real.sqrt (diamondChartNormSquare activeLabel))⁻¹) ^ 2
          * chartTangentSlope (diamondChartRawDirection activeLabel) projection weight := by
            rw [diamondChartTightDir, chartTangentSlope_smul]
  have hsqrtNe : Real.sqrt (diamondChartNormSquare activeLabel) ≠ 0 :=
    (Real.sqrt_pos.mpr (diamondChartNormSquare_pos activeLabel)).ne'
  exact (mul_eq_zero.mp hfactor.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hsqrtNe))

/-- The eight fixed diamond weak directions determine the uniform weight
vector once their forms are all nonpositive. -/
theorem weight_eq_diamondChartWeight_of_forall_diamondTightSlope_nonpos
    (weight : Fin 5 → ℝ) (hweight : ∑ atomIndex : Fin 5, weight atomIndex = 1)
    (hnonpos : ∀ activeLabel : Fin 8,
      chartTangentSlope (diamondChartTightDir activeLabel)
        diamondChartProjection weight ≤ 0) :
    weight = diamondChartWeight := by
  let slope : Fin 8 → ℝ := fun activeLabel =>
    chartTangentSlope (diamondChartTightDir activeLabel) diamondChartProjection weight
  have hkill :
      (1 - diamondChartProjection : Matrix (Fin 5) (Fin 5) ℝ)
          * diamondChartProjection = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, diamondChartProjection_mul_self, sub_self]
  have hplusLower := sixth_mul_diamondKernelLeak_le_sum_rayPlus_chartTangentSlope
    diamondChartProjection weight diamondChartProjection_transpose
    diamondChartProjection_mul_self diamondChartProjection_trace hweight
  have hminusLower := sixth_mul_diamondKernelLeak_le_sum_rayMinus_chartTangentSlope
    diamondChartProjection weight diamondChartProjection_transpose
    diamondChartProjection_mul_self diamondChartProjection_trace hweight
  rw [hkill, Matrix.trace_zero, mul_zero] at hplusLower hminusLower
  change 0 ≤ ∑ activeLabel : Fin 8, diamondChartRayPlusWeight activeLabel * slope activeLabel
    at hplusLower
  change 0 ≤ ∑ activeLabel : Fin 8, diamondChartRayMinusWeight activeLabel * slope activeLabel
    at hminusLower
  have hplusUpper :
      (∑ activeLabel : Fin 8,
          diamondChartRayPlusWeight activeLabel * slope activeLabel) ≤ 0 := by
    exact Finset.sum_nonpos fun activeLabel _ =>
      mul_nonpos_of_nonneg_of_nonpos (diamondChartRayPlusWeight_nonneg activeLabel)
        (hnonpos activeLabel)
  have hminusUpper :
      (∑ activeLabel : Fin 8,
          diamondChartRayMinusWeight activeLabel * slope activeLabel) ≤ 0 := by
    exact Finset.sum_nonpos fun activeLabel _ =>
      mul_nonpos_of_nonneg_of_nonpos (diamondChartRayMinusWeight_nonneg activeLabel)
        (hnonpos activeLabel)
  have hplusEq :
      (∑ activeLabel : Fin 8,
          diamondChartRayPlusWeight activeLabel * slope activeLabel) = 0 := by linarith
  have hminusEq :
      (∑ activeLabel : Fin 8,
          diamondChartRayMinusWeight activeLabel * slope activeLabel) = 0 := by linarith
  have hs0 : slope 0 ≤ 0 := hnonpos 0
  have hs1 : slope 1 ≤ 0 := hnonpos 1
  have hs2 : slope 2 ≤ 0 := hnonpos 2
  have hs3 : slope 3 ≤ 0 := hnonpos 3
  have hs4 : slope 4 ≤ 0 := hnonpos 4
  have hs5 : slope 5 ≤ 0 := hnonpos 5
  have hs6 : slope 6 ≤ 0 := hnonpos 6
  have hs7 : slope 7 ≤ 0 := hnonpos 7
  simp [Fin.sum_univ_eight, diamondChartRayPlusWeight, diamondChartRayMinusWeight,
    diamondChartMultiplierWeight, diamondChartSyzygyWeight] at hplusEq hminusEq
  have hz0 : slope 0 = 0 := by nlinarith
  have hz1 : slope 1 = 0 := by nlinarith
  have hz2 : slope 2 = 0 := by nlinarith
  have hz4 : slope 4 = 0 := by nlinarith
  have hraw0 := chartTangentSlope_diamondRawDirection_eq_zero_of_tightDir_eq_zero
    0 diamondChartProjection weight hz0
  have hraw1 := chartTangentSlope_diamondRawDirection_eq_zero_of_tightDir_eq_zero
    1 diamondChartProjection weight hz1
  have hraw2 := chartTangentSlope_diamondRawDirection_eq_zero_of_tightDir_eq_zero
    2 diamondChartProjection weight hz2
  have hraw4 := chartTangentSlope_diamondRawDirection_eq_zero_of_tightDir_eq_zero
    4 diamondChartProjection weight hz4
  rw [chartTangentSlope_diamondRawDirection_eq] at hraw0 hraw1 hraw2 hraw4
  simp [Fin.sum_univ_five, diamondChartRawDirection, diamondRawSpineFirst,
    diamondRawSpineSecond, diamondRawSpineThird, diamondRawSpineFourth,
    diamondRawRimFirst, diamondRawRimSecond, diamondRawRimThird,
    diamondRawRimFourth] at hraw0 hraw1 hraw2 hraw4
  have hweightExpanded :
      weight 0 + weight 1 + weight 2 + weight 3 + weight 4 = 1 := by
    simpa [Fin.sum_univ_five] using hweight
  funext atomIndex
  fin_cases atomIndex <;> simp [diamondChartWeight] <;>
    all_goals nlinarith [rootSix_sq]

/-- **GLOBAL FIXED-DIRECTION RIGIDITY.**  Across the entire five-atom chart
domain, if all eight frozen diamond weak directions remain nonpositive, both
the projection and the weights are exactly the diamond point. -/
theorem eq_diamondChartPoint_of_forall_diamondTightSlope_nonpos
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection)
    (htrace : Matrix.trace projection = 3)
    (hweight : ∑ atomIndex : Fin 5, weight atomIndex = 1)
    (hnonpos : ∀ activeLabel : Fin 8,
      chartTangentSlope (diamondChartTightDir activeLabel) projection weight ≤ 0) :
    projection = diamondChartProjection ∧ weight = diamondChartWeight := by
  have hplusNonpos :
      (∑ activeLabel : Fin 8,
          diamondChartRayPlusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel) projection weight) ≤ 0 := by
    exact Finset.sum_nonpos fun activeLabel _ =>
      mul_nonpos_of_nonneg_of_nonpos (diamondChartRayPlusWeight_nonneg activeLabel)
        (hnonpos activeLabel)
  have hprojection := eq_diamondChartProjection_of_sum_rayPlus_chartTangentSlope_nonpos
    projection weight hsymmetric hidempotent htrace hweight hplusNonpos
  refine ⟨hprojection, ?_⟩
  subst projection
  exact weight_eq_diamondChartWeight_of_forall_diamondTightSlope_nonpos
    weight hweight hnonpos

/-! ## Design-side corollaries -/

theorem sixth_mul_diamondKernelLeak_le_sum_rayPlus_design
    (design : WeightedDesign 5 3) :
    (1 / 6) * Matrix.trace
        ((1 - diamondChartProjection) * projectionOfDesign design)
      ≤ ∑ activeLabel : Fin 8,
          diamondChartRayPlusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel)
                (projectionOfDesign design) design.weight := by
  exact sixth_mul_diamondKernelLeak_le_sum_rayPlus_chartTangentSlope
    (projectionOfDesign design) design.weight (projectionOfDesign_transpose design)
    (projectionOfDesign_mul_self design) (by simpa using trace_projectionOfDesign design)
    design.weight_sum_one

theorem sixth_mul_diamondKernelLeak_le_sum_rayMinus_design
    (design : WeightedDesign 5 3) :
    (1 / 6) * Matrix.trace
        ((1 - diamondChartProjection) * projectionOfDesign design)
      ≤ ∑ activeLabel : Fin 8,
          diamondChartRayMinusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel)
                (projectionOfDesign design) design.weight := by
  exact sixth_mul_diamondKernelLeak_le_sum_rayMinus_chartTangentSlope
    (projectionOfDesign design) design.weight (projectionOfDesign_transpose design)
    (projectionOfDesign_mul_self design) (by simpa using trace_projectionOfDesign design)
    design.weight_sum_one

theorem projectionOfDesign_eq_diamond_of_sum_rayPlus_nonpos
    (design : WeightedDesign 5 3)
    (hnonpos :
      (∑ activeLabel : Fin 8,
          diamondChartRayPlusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel)
                (projectionOfDesign design) design.weight) ≤ 0) :
    projectionOfDesign design = diamondChartProjection := by
  exact eq_diamondChartProjection_of_sum_rayPlus_chartTangentSlope_nonpos
    (projectionOfDesign design) design.weight (projectionOfDesign_transpose design)
    (projectionOfDesign_mul_self design) (by simpa using trace_projectionOfDesign design)
    design.weight_sum_one hnonpos

theorem projectionOfDesign_eq_diamond_of_sum_rayMinus_nonpos
    (design : WeightedDesign 5 3)
    (hnonpos :
      (∑ activeLabel : Fin 8,
          diamondChartRayMinusWeight activeLabel
            * chartTangentSlope (diamondChartTightDir activeLabel)
                (projectionOfDesign design) design.weight) ≤ 0) :
    projectionOfDesign design = diamondChartProjection := by
  exact eq_diamondChartProjection_of_sum_rayMinus_chartTangentSlope_nonpos
    (projectionOfDesign design) design.weight (projectionOfDesign_transpose design)
    (projectionOfDesign_mul_self design) (by simpa using trace_projectionOfDesign design)
    design.weight_sum_one hnonpos

theorem designChart_eq_diamond_of_forall_diamondTightSlope_nonpos
    (design : WeightedDesign 5 3)
    (hnonpos : ∀ activeLabel : Fin 8,
      chartTangentSlope (diamondChartTightDir activeLabel)
        (projectionOfDesign design) design.weight ≤ 0) :
    projectionOfDesign design = diamondChartProjection
      ∧ design.weight = diamondChartWeight := by
  exact eq_diamondChartPoint_of_forall_diamondTightSlope_nonpos
    (projectionOfDesign design) design.weight (projectionOfDesign_transpose design)
    (projectionOfDesign_mul_self design) (by simpa using trace_projectionOfDesign design)
    design.weight_sum_one hnonpos

end Gtz
