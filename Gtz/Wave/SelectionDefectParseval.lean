/-
# The two readings of a rank-one defect Parseval system

The five-atom spike boundary is not itself a `WeightedDesign`: its weighted
moment is

```
  sum_i t_i g_i g_i^T = I - sigma d d^T.
```

Two direct readings are needed by the semantic chart.  At the unit defect axis,
the weighted squared heights total `1-sigma`.  Against every probe orthogonal
to the axis, the weighted height-times-probe readings cancel.  These theorems
are stated for raw atom and weight functions, so the compactness limit can use
them without manufacturing a false Parseval design.
-/
import Gtz.Wave.SelectionAxisMomentData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- **THE DEFECT AXIS ENERGY IS `1-sigma`.** -/
theorem defectParseval_axisEnergy
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    {axis : Fin 3 → ℝ} (hunit : axis ⬝ᵥ axis = 1) (sigma : ℝ)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix axis) :
    ∑ label, weight label * (atom label ⬝ᵥ axis)^2 = 1-sigma := by
  have hread := congrArg (fun form => axis ⬝ᵥ (form *ᵥ axis)) hparseval
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, atomMatrix_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec] at hread
  simp only [one_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hread
  have hcomm : ∀ label : Fin size,
      axis ⬝ᵥ atom label = atom label ⬝ᵥ axis := by
    intro label
    exact dotProduct_comm _ _
  simpa only [hcomm, hunit, pow_two, mul_one] using hread

/-- **THE DEFECT HAS ZERO HEIGHT-SHADOW CROSS MOMENT.** -/
theorem defectParseval_axisCross
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    {axis probe : Fin 3 → ℝ} (hperp : axis ⬝ᵥ probe = 0) (sigma : ℝ)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix axis) :
    ∑ label, weight label
      * ((atom label ⬝ᵥ axis) * (atom label ⬝ᵥ probe)) = 0 := by
  have hread := congrArg (fun form => axis ⬝ᵥ (form *ᵥ probe)) hparseval
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, atomMatrix_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec] at hread
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, zero_mul,
    mul_zero, sub_zero] at hread
  have hcomm : ∀ label : Fin size,
      axis ⬝ᵥ atom label = atom label ⬝ᵥ axis := by
    intro label
    exact dotProduct_comm _ _
  simpa only [hcomm, hperp, mul_assoc, mul_comm, mul_left_comm,
    zero_mul, mul_zero, sub_zero] using hread

end Gtz
