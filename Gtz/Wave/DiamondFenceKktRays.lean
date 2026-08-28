/-
# The two exact KKT rays of the diamond chart

`Gtz.Quantitative.ChartDiamondValueZero` lands one interior balanced
multiplier on the eight active diamond triples.  The multiplier polytope has
one signed direction on the four spine triples:

```
(-1, +1, +1, -1, 0, 0, 0, 0) / 15.
```

This module proves that the assembled signed direction has zero diagonal and
commutes with the diamond chart.  Adding and subtracting it from the landed
interior multiplier therefore gives two further balanced multipliers—the two
extreme rays used by the fence obstruction.  It also identifies the explicit
canonical Parseval frame with the already-landed diamond chart.
-/
import Gtz.Wave.DiamondFenceCanonicalFrame
import Gtz.Quantitative.ChartDiamondValueZero
import Gtz.LinAlg.DepthTwoDowndate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace Gtz

open Matrix

/-! ## The finite-dimensional first-order bridge -/

/-- **A BALANCED MULTIPLIER TURNS COMPENSATED SLOPES INTO OVERSHOOT.**

If every active constraint has tangent slope plus the unit insertion cost at
most its proposed squared reading, then any balanced multiplier forces the
multiplier-average reading to be at least one.  This is the exact linear
Farkas step used at a fence; it contains no differentiation or limiting
argument. -/
theorem one_le_sum_mul_reading_of_isChartBalancedMultiplier
    {size activeIndex : ℕ}
    {projection : Matrix (Fin size) (Fin size) ℝ}
    {activeSet : Finset (Fin activeIndex)}
    {multiplier : Fin activeIndex → ℝ}
    {selection : Fin activeIndex → (Fin size → ℝ)}
    (hbalanced : IsChartBalancedMultiplier projection activeSet multiplier selection)
    (directionMatrix : Matrix (Fin size) (Fin size) ℝ)
    (directionWeight : Fin size → ℝ)
    (htangent : IsChartTangent projection directionMatrix directionWeight)
    (readingSq : Fin activeIndex → ℝ)
    (hcompensated : ∀ activeLabel ∈ activeSet,
      chartTangentSlope (selection activeLabel) directionMatrix directionWeight + 1
        ≤ readingSq activeLabel) :
    1 ≤ ∑ activeLabel ∈ activeSet, multiplier activeLabel * readingSq activeLabel := by
  have hsum :
      (∑ activeLabel ∈ activeSet,
          multiplier activeLabel
            * (chartTangentSlope (selection activeLabel) directionMatrix directionWeight + 1))
        ≤ ∑ activeLabel ∈ activeSet, multiplier activeLabel * readingSq activeLabel := by
    exact Finset.sum_le_sum fun activeLabel hmem =>
      mul_le_mul_of_nonneg_left (hcompensated activeLabel hmem)
        (hbalanced.1 activeLabel hmem)
  have hexpand :
      (∑ activeLabel ∈ activeSet,
          multiplier activeLabel
            * (chartTangentSlope (selection activeLabel) directionMatrix directionWeight + 1))
        = (∑ activeLabel ∈ activeSet,
            multiplier activeLabel
              * chartTangentSlope (selection activeLabel) directionMatrix directionWeight)
          + ∑ activeLabel ∈ activeSet, multiplier activeLabel := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun activeLabel _ => by ring
  rw [hexpand, hbalanced.2.2 directionMatrix directionWeight htangent,
    hbalanced.2.1, zero_add] at hsum
  exact hsum

/-- `sqrt 2 * sqrt 3 = sqrt 6`, the bridge between the canonical physical
frame and the existing chart coordinates. -/
theorem diamondFence_sqrt_two_mul_sqrt_three :
    Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **THE CANONICAL FRAME HAS THE LANDED DIAMOND CHART.** -/
theorem projectionOfDesign_diamondFenceDesign :
    projectionOfDesign diamondFenceDesign = diamondChartProjection := by
  ext row column
  rw [projectionOfDesign_apply, diamondFenceDesign_weight, diamondFenceDesign_weight]
  have hsqrt : Real.sqrt (1 / 5 : ℝ) * Real.sqrt (1 / 5 : ℝ) = 1 / 5 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  rw [hsqrt]
  fin_cases row <;> fin_cases column <;>
    simp [diamondFenceDesign_atom, diamondFenceAtom, diamondChartProjection,
      atomMatrix, dotProduct, Fin.sum_univ_three, diamondAxisFirst,
      diamondAxisSecond, diamondAxisThird, rootSix] <;>
    ring_nf <;>
    simp [diamondFence_sqrt_two_sq, diamondFence_sqrt_three_sq,
      diamondFence_sqrt_ten_sq, rootSix_sq,
      diamondFence_sqrt_two_mul_sqrt_three, mul_comm] <;> norm_num

/-- The signed tangent direction in the diamond multiplier polytope. -/
noncomputable def diamondChartSyzygyWeight (activeLabel : Fin 8) : ℝ :=
  ![-1 / 15, 1 / 15, 1 / 15, -1 / 15, 0, 0, 0, 0] activeLabel

/-- First extreme multiplier: zero on spine triples `0,3`, `2/15` on `1,2`,
and `11/60` on the four rim triples. -/
noncomputable def diamondChartRayPlusWeight (activeLabel : Fin 8) : ℝ :=
  diamondChartMultiplierWeight activeLabel + diamondChartSyzygyWeight activeLabel

/-- Second extreme multiplier, with the two opposite spine pairs swapped. -/
noncomputable def diamondChartRayMinusWeight (activeLabel : Fin 8) : ℝ :=
  diamondChartMultiplierWeight activeLabel - diamondChartSyzygyWeight activeLabel

/-- The signed assembly. -/
noncomputable def diamondChartSyzygyAssembly : Matrix (Fin 5) (Fin 5) ℝ :=
  chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
    diamondChartSyzygyWeight diamondChartTightDir

theorem diamondFence_sqrt_eight_sq : Real.sqrt 8 ^ 2 = 8 :=
  Real.sq_sqrt (by norm_num)

/-- **THE SYZYGY IS ONE CROSS BETWEEN TWO RANGE AXES.** -/
theorem diamondChartSyzygyAssembly_eq :
    diamondChartSyzygyAssembly
      = -(1 / 120 : ℝ) •
          (Matrix.vecMulVec diamondAxisFirst diamondAxisSecond
            + Matrix.vecMulVec diamondAxisSecond diamondAxisFirst) := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [diamondChartSyzygyAssembly, chartMultiplierAssembly,
      diamondChartSyzygyWeight, diamondChartTightDir, diamondChartNormSquare,
      diamondChartRawDirection, diamondRawSpineFirst, diamondRawSpineSecond,
      diamondRawSpineThird, diamondRawSpineFourth, diamondRawRimFirst,
      diamondRawRimSecond, diamondRawRimThird, diamondRawRimFourth,
      diamondAxisFirst, diamondAxisSecond, Fin.sum_univ_eight, atomMatrix] <;>
    field_simp <;> ring_nf <;> simp [diamondFence_sqrt_eight_sq] <;> ring

/-- The syzygy contributes nothing to any diagonal stationarity equation. -/
theorem diamondChartSyzygyAssembly_diag (atomIndex : Fin 5) :
    diamondChartSyzygyAssembly atomIndex atomIndex = 0 := by
  rw [diamondChartSyzygyAssembly_eq]
  fin_cases atomIndex <;> simp [diamondAxisFirst, diamondAxisSecond]

/-- The syzygy stays entirely inside the chart range, hence commutes with the
orthogonal projection. -/
theorem diamondChartProjection_mul_syzygy_comm :
    diamondChartProjection * diamondChartSyzygyAssembly
      = diamondChartSyzygyAssembly * diamondChartProjection := by
  rw [diamondChartSyzygyAssembly_eq, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec,
    diamondChartProjection_mulVec_axisFirst, diamondChartProjection_mulVec_axisSecond,
    vecMulVec_mul, vecMulVec_mul, diamondChartProjection_transpose,
    diamondChartProjection_mulVec_axisFirst, diamondChartProjection_mulVec_axisSecond]

/-- The landed interior assembly is the named chart multiplier. -/
theorem diamondChartAssembly_eq_multiplier :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        diamondChartMultiplierWeight diamondChartTightDir
      = diamondChartMultiplier := by
  rw [diamondChartAssembly_eq]
  rfl

theorem diamondChartRayPlusAssembly_eq :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        diamondChartRayPlusWeight diamondChartTightDir
      = diamondChartMultiplier + diamondChartSyzygyAssembly := by
  rw [← diamondChartAssembly_eq_multiplier]
  ext row column
  simp [chartMultiplierAssembly, diamondChartRayPlusWeight,
    diamondChartSyzygyAssembly, Matrix.add_apply, Fin.sum_univ_eight]
  ring

theorem diamondChartRayMinusAssembly_eq :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        diamondChartRayMinusWeight diamondChartTightDir
      = diamondChartMultiplier - diamondChartSyzygyAssembly := by
  rw [← diamondChartAssembly_eq_multiplier]
  ext row column
  simp [chartMultiplierAssembly, diamondChartRayMinusWeight,
    diamondChartSyzygyAssembly, Matrix.sub_apply, Fin.sum_univ_eight]
  ring

theorem diamondChartRayPlusWeight_nonneg (activeLabel : Fin 8) :
    0 ≤ diamondChartRayPlusWeight activeLabel := by
  fin_cases activeLabel <;>
    norm_num [diamondChartRayPlusWeight, diamondChartMultiplierWeight,
      diamondChartSyzygyWeight]

theorem diamondChartRayMinusWeight_nonneg (activeLabel : Fin 8) :
    0 ≤ diamondChartRayMinusWeight activeLabel := by
  fin_cases activeLabel <;>
    norm_num [diamondChartRayMinusWeight, diamondChartMultiplierWeight,
      diamondChartSyzygyWeight]

theorem sum_diamondChartRayPlusWeight :
    ∑ activeLabel : Fin 8, diamondChartRayPlusWeight activeLabel = 1 := by
  simp [Fin.sum_univ_eight, diamondChartRayPlusWeight,
    diamondChartMultiplierWeight, diamondChartSyzygyWeight]
  norm_num

theorem sum_diamondChartRayMinusWeight :
    ∑ activeLabel : Fin 8, diamondChartRayMinusWeight activeLabel = 1 := by
  simp [Fin.sum_univ_eight, diamondChartRayMinusWeight,
    diamondChartMultiplierWeight, diamondChartSyzygyWeight]
  norm_num

/-- The interior multiplier's diagonal, in the named matrix vocabulary. -/
theorem diamondChartMultiplier_diag (atomIndex : Fin 5) :
    diamondChartMultiplier atomIndex atomIndex = (5 : ℝ)⁻¹ := by
  rw [diamondChartMultiplier, ← diamondChartAssembly_eq]
  exact diamondChart_isChartStationaryData.assembly_diagonal atomIndex

/-- **FIRST EXTREME RAY: EXACT BALANCE.** -/
theorem diamondChartRayPlus_isBalanced :
    IsChartBalancedMultiplier diamondChartProjection
      (Finset.univ : Finset (Fin 8)) diamondChartRayPlusWeight diamondChartTightDir := by
  have hunit := diamondChart_isChartStationaryData.tightDir_unit
  apply (isChartBalancedMultiplier_iff diamondChartProjection_transpose
    diamondChartProjection_mul_self (by norm_num)
    (fun activeLabel _ => diamondChartRayPlusWeight_nonneg activeLabel)
    sum_diamondChartRayPlusWeight hunit).mpr
  constructor
  · intro atomIndex
    rw [diamondChartRayPlusAssembly_eq, Matrix.add_apply,
      diamondChartMultiplier_diag, diamondChartSyzygyAssembly_diag]
    norm_num
  · rw [diamondChartRayPlusAssembly_eq, Matrix.mul_add, Matrix.add_mul,
      diamondChartProjection_mul_multiplier_comm,
      diamondChartProjection_mul_syzygy_comm]

/-- **SECOND EXTREME RAY: EXACT BALANCE.** -/
theorem diamondChartRayMinus_isBalanced :
    IsChartBalancedMultiplier diamondChartProjection
      (Finset.univ : Finset (Fin 8)) diamondChartRayMinusWeight diamondChartTightDir := by
  have hunit := diamondChart_isChartStationaryData.tightDir_unit
  apply (isChartBalancedMultiplier_iff diamondChartProjection_transpose
    diamondChartProjection_mul_self (by norm_num)
    (fun activeLabel _ => diamondChartRayMinusWeight_nonneg activeLabel)
    sum_diamondChartRayMinusWeight hunit).mpr
  constructor
  · intro atomIndex
    rw [diamondChartRayMinusAssembly_eq, Matrix.sub_apply,
      diamondChartMultiplier_diag, diamondChartSyzygyAssembly_diag]
    norm_num
  · rw [diamondChartRayMinusAssembly_eq, Matrix.mul_sub, Matrix.sub_mul,
      diamondChartProjection_mul_multiplier_comm,
      diamondChartProjection_mul_syzygy_comm]

/-- The first ray's weight-slice stationarity: every diamond atom receives
exactly `1/5` of the squared tight-direction mass. -/
theorem sum_diamondChartRayPlus_mul_tightDir_sq (atomIndex : Fin 5) :
    ∑ activeLabel : Fin 8,
        diamondChartRayPlusWeight activeLabel * diamondChartTightDir activeLabel atomIndex ^ 2
      = (5 : ℝ)⁻¹ := by
  exact sum_multiplier_sq_eq_inv_size_of_isChartBalancedMultiplier
    diamondChartProjection_transpose diamondChartProjection_mul_self (by norm_num)
    diamondChart_isChartStationaryData.tightDir_unit
    diamondChartRayPlus_isBalanced atomIndex

/-- The second ray has the same exact weight-slice marginal. -/
theorem sum_diamondChartRayMinus_mul_tightDir_sq (atomIndex : Fin 5) :
    ∑ activeLabel : Fin 8,
        diamondChartRayMinusWeight activeLabel * diamondChartTightDir activeLabel atomIndex ^ 2
      = (5 : ℝ)⁻¹ := by
  exact sum_multiplier_sq_eq_inv_size_of_isChartBalancedMultiplier
    diamondChartProjection_transpose diamondChartProjection_mul_self (by norm_num)
    diamondChart_isChartStationaryData.tightDir_unit
    diamondChartRayMinus_isBalanced atomIndex

/-! ## Transporting the chart rays back to physical space -/

theorem diamondFence_sqrt_product_six :
    Real.sqrt 2 * Real.sqrt 3 * rootSix = 6 := by
  rw [diamondFence_sqrt_two_mul_sqrt_three]
  change rootSix * rootSix = 6
  rw [← pow_two, rootSix_sq]

/-- The first chart extreme ray pulls back to the physical `RayMinus` form.
The factor five is the inverse uniform design weight. -/
theorem five_smul_conj_diamondChartRayPlus_eq_rayMinus :
    5 • ((scaledAtomRows diamondFenceDesign)ᵀ
        * chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            diamondChartRayPlusWeight diamondChartTightDir
        * scaledAtomRows diamondFenceDesign)
      = diamondFenceRayMinus := by
  rw [diamondChartRayPlusAssembly_eq, diamondChartSyzygyAssembly_eq]
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [scaledAtomRows, diamondFenceDesign_weight, diamondFenceDesign_atom,
      diamondFenceAtom, diamondChartMultiplier, diamondChartRawDirection,
      diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
      diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
      diamondRawRimThird, diamondRawRimFourth, diamondAxisFirst,
      diamondAxisSecond, diamondFenceRayMinus, Matrix.mul_apply,
      Fin.sum_univ_five, Fin.sum_univ_eight, atomMatrix] <;>
    ring_nf <;>
    simp [diamondFence_sqrt_two_sq, diamondFence_sqrt_three_sq,
      diamondFence_sqrt_ten_sq, rootSix_sq,
      diamondFence_sqrt_two_mul_sqrt_three, mul_comm] <;> norm_num
  all_goals nlinarith [diamondFence_sqrt_product_six]

/-- The other chart extreme ray pulls back to `RayPlus`. -/
theorem five_smul_conj_diamondChartRayMinus_eq_rayPlus :
    5 • ((scaledAtomRows diamondFenceDesign)ᵀ
        * chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            diamondChartRayMinusWeight diamondChartTightDir
        * scaledAtomRows diamondFenceDesign)
      = diamondFenceRayPlus := by
  rw [diamondChartRayMinusAssembly_eq, diamondChartSyzygyAssembly_eq]
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [scaledAtomRows, diamondFenceDesign_weight, diamondFenceDesign_atom,
      diamondFenceAtom, diamondChartMultiplier, diamondChartRawDirection,
      diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
      diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
      diamondRawRimThird, diamondRawRimFourth, diamondAxisFirst,
      diamondAxisSecond, diamondFenceRayPlus, Matrix.mul_apply,
      Fin.sum_univ_five, Fin.sum_univ_eight, atomMatrix] <;>
    ring_nf <;>
    simp [diamondFence_sqrt_two_sq, diamondFence_sqrt_three_sq,
      diamondFence_sqrt_ten_sq, rootSix_sq,
      diamondFence_sqrt_two_mul_sqrt_three, mul_comm] <;> norm_num
  all_goals nlinarith [diamondFence_sqrt_product_six]

end Gtz
