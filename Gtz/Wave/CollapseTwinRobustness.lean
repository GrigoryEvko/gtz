/-
# An explicit transverse radius around the finite twin perturbation

The finite twin gap of `CollapseTwinPerturbation` has the exact LDL
congruence

```
  L^T M(r,z) L = diag(1, 2r^2-1, 2(z^2-1)),
  L = [[1,0,-sqrt 2],[0,1,0],[0,0,1]].
```

Every entry of `L` has absolute value at most two.  The landed certificate
robustness theorem therefore gives a completely explicit transverse ball:
if a symmetric perturbation `E` has entries bounded by `eps`, then
`M(r,z)+E` is positive definite whenever

```
  108 eps < min(1, 2r^2-1, 2(z^2-1)).
```

This extends the twin-symmetric finite-leverage kill to arbitrary matrix
perturbations.  The remaining semantic task is only to bound the actual atom
drift by this entrywise radius.
-/
import Gtz.Wave.CollapseTwinPerturbation
import Gtz.LinAlg.CongruenceRobustness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- The fixed triangular congruence which completes the ghost square. -/
noncomputable def collapseTwinLDL : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 2 then -(Real.sqrt 2)
    else if i = j then 1
    else 0

/-- The diagonal of the twin gap after congruence. -/
noncomputable def collapseTwinDiagonal (r z : ℝ) : Fin 3 → ℝ :=
  ![1, 2 * r ^ 2 - 1, 2 * (z ^ 2 - 1)]

theorem collapseTwinLDL_det : collapseTwinLDL.det = 1 := by
  rw [Matrix.det_fin_three]
  simp [collapseTwinLDL]

theorem collapseTwinLDL_unit : IsUnit collapseTwinLDL.det := by
  rw [collapseTwinLDL_det]
  exact isUnit_iff_ne_zero.mpr one_ne_zero

theorem collapseTwinLDL_entry_abs_le_two (i j : Fin 3) :
    |collapseTwinLDL i j| ≤ 2 := by
  have hsqrtNonneg := Real.sqrt_nonneg 2
  have hsqrtSq := collapse_sq2
  fin_cases i <;> fin_cases j <;>
    simp [collapseTwinLDL, abs_of_nonneg hsqrtNonneg]

/-- The adjusted heavy-pair/ghost gap in explicit matrix entries. -/
theorem collapseTwinHeavyPairGhostGap_apply (r z : ℝ) (i j : Fin 3) :
    collapseTwinHeavyPairGhostGap r z i j
      = if i = 0 ∧ j = 0 then 1
        else if i = 0 ∧ j = 2 then Real.sqrt 2
        else if i = 2 ∧ j = 0 then Real.sqrt 2
        else if i = 1 ∧ j = 1 then 2 * r ^ 2 - 1
        else if i = 2 ∧ j = 2 then 2 * z ^ 2
        else 0 := by
  have sq2 := collapse_sq2
  fin_cases i <;> fin_cases j <;>
    simp [collapseTwinHeavyPairGhostGap, collapseTwinHeavyW,
      collapseTwinHeavyG, collapseGhostA, atomMatrix] <;> nlinarith

/-- **THE EXACT LDL CONGRUENCE OF THE TWIN GAP.** -/
theorem collapseTwinLDL_congruence (r z : ℝ) :
    collapseTwinLDLᵀ * collapseTwinHeavyPairGhostGap r z * collapseTwinLDL
      = Matrix.diagonal (collapseTwinDiagonal r z) := by
  have sq2 := collapse_sq2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [collapseTwinLDL, collapseTwinDiagonal,
      collapseTwinHeavyPairGhostGap_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three] ;
    nlinarith [sq2]

/-- **THE EXPLICIT `108 eps` TRANSVERSE ROBUSTNESS RADIUS.** -/
theorem collapseTwinHeavyPairGhostGap_posDef_of_entryPerturbation
    {r z eta eps : ℝ} {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hEsymm : Eᵀ = E)
    (hetaOne : eta ≤ 1)
    (hetaR : eta ≤ 2 * r ^ 2 - 1)
    (hetaZ : eta ≤ 2 * (z ^ 2 - 1))
    (hentry : ∀ i j, |E i j| ≤ eps)
    (heps : 0 ≤ eps)
    (hradius : 108 * eps < eta) :
    (collapseTwinHeavyPairGhostGap r z + E).PosDef := by
  apply posDef_of_congruence_entryBound
    (collapseTwinHeavyPairGhostGap_symm r z) hEsymm collapseTwinLDL_unit
    (collapseTwinLDL_congruence r z)
    (diagFloor := eta) (entryBound := eps) (pivotBound := 2)
  · intro i
    fin_cases i
    · exact hetaOne
    · exact hetaR
    · exact hetaZ
  · exact hentry
  · exact collapseTwinLDL_entry_abs_le_two
  · exact heps
  · norm_num
    nlinarith

end Gtz
