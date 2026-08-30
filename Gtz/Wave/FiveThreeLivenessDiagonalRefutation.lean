/-
# The diagonal equations alone do not force multiplier liveness

At the exact diamond chart there is a rational nonnegative unit-mass
multiplier whose assembly has the required constant diagonal `1/5`, but whose
first moving row is identically zero.  Its assembly does not commute with the
chart: commutator entry `(1,2)` is `-1/15`.

Thus the remaining `(5,3)` liveness proof must consume the Grassmann
commutator.  The weight-slice equations alone are formally insufficient.
-/
import Gtz.Wave.DiamondFenceKktRays
import Gtz.Wave.CheckerboardPositiveShift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unnecessarySeqFocus false

namespace Gtz

open Matrix

/-- A diagonal-stationary diamond multiplier with moving labels `0,1` dead. -/
noncomputable def diamondDiagonalRowZeroWeight (activeLabel : Fin 8) : ℝ :=
  ![0, 0, 4/15, 0, 11/120, 11/40, 11/40, 11/120] activeLabel

noncomputable def diamondDiagonalRowZeroAssembly : Matrix (Fin 5) (Fin 5) ℝ :=
  chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
    diamondDiagonalRowZeroWeight diamondChartTightDir

theorem diamondDiagonalRowZeroWeight_nonneg (activeLabel : Fin 8) :
    0 ≤ diamondDiagonalRowZeroWeight activeLabel := by
  fin_cases activeLabel <;> simp [diamondDiagonalRowZeroWeight] <;> norm_num

theorem sum_diamondDiagonalRowZeroWeight :
    ∑ activeLabel : Fin 8, diamondDiagonalRowZeroWeight activeLabel = 1 := by
  simp [Fin.sum_univ_eight, diamondDiagonalRowZeroWeight]
  norm_num

theorem diamondDiagonalRowZeroWeight_zero :
    diamondDiagonalRowZeroWeight 0 = 0
      ∧ diamondDiagonalRowZeroWeight 1 = 0 := by
  norm_num [diamondDiagonalRowZeroWeight]

/-- The rational witness satisfies every weight-slice diagonal equation. -/
theorem diamondDiagonalRowZeroAssembly_diag (atomIndex : Fin 5) :
    diamondDiagonalRowZeroAssembly atomIndex atomIndex = (5 : ℝ)⁻¹ := by
  rw [diamondDiagonalRowZeroAssembly, chartMultiplierAssembly_diagonal]
  fin_cases atomIndex <;>
    simp [Fin.sum_univ_eight, diamondDiagonalRowZeroWeight,
      diamondChartTightDir, diamondChartNormSquare, diamondChartRawDirection,
      diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
      diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
      diamondRawRimThird, diamondRawRimFourth] <;>
    field_simp <;>
    ring_nf <;>
    simp [rootSix_sq] <;>
    norm_num

/-- The missing ingredient is visible exactly: the assembly fails the
Grassmann commutator at entry `(1,2)` by `-1/15`. -/
theorem diamondDiagonalRowZero_commutator_one_two :
    (diamondChartProjection * diamondDiagonalRowZeroAssembly
      - diamondDiagonalRowZeroAssembly * diamondChartProjection) 1 2
      = -(1/15 : ℝ) := by
  simp [diamondDiagonalRowZeroAssembly, chartMultiplierAssembly,
    diamondDiagonalRowZeroWeight, diamondChartTightDir,
    diamondChartNormSquare, diamondChartRawDirection,
    diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
    diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
    diamondRawRimThird, diamondRawRimFourth, diamondChartProjection,
    diamondAxisFirst, diamondAxisSecond, diamondAxisThird,
    Matrix.mul_apply, Fin.sum_univ_five,
    Fin.sum_univ_eight, atomMatrix] <;>
    field_simp <;>
    ring_nf <;>
    simp [rootSix_sq] <;>
    norm_num

theorem diamondDiagonalRowZero_not_commute :
    diamondChartProjection * diamondDiagonalRowZeroAssembly
      ≠ diamondDiagonalRowZeroAssembly * diamondChartProjection := by
  intro hcommute
  have hentry := congrFun (congrFun hcommute 1) 2
  have hdiff :
      (diamondChartProjection * diamondDiagonalRowZeroAssembly
        - diamondDiagonalRowZeroAssembly * diamondChartProjection) 1 2 = 0 := by
    rw [Matrix.sub_apply, hentry, sub_self]
  rw [diamondDiagonalRowZero_commutator_one_two] at hdiff
  norm_num at hdiff

end Gtz
