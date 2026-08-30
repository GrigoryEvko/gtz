/-
# The exact twin-symmetric perturbation kill at the singular point

Keep the spike directions and ghost directions of `CollapseSingularPoint`, but
allow the twin heavy atoms to adjust their transverse coordinates:

```
  W(r,z) = (0,r,z),   G(r,z) = (0,r,-z).
```

Let each ghost have weight `tau`, each heavy atom weight `h`, each spike
direction share `s`, and finite spike leverage `L`.  The three diagonal
Parseval equations are

```
  2 tau + 2 h + 2 s/L = 1,
  2 h r^2 + s/2       = 1,
  2 h z^2 + 2 tau     = 1.
```

With `s = (2/3)(1-4 tau)`, positive `h,s,L` force

```
  h(z^2-1)       = s/L > 0,
  h(2r^2-1)      = 1/2 + tau - s/2 + s/L > 0.
```

Therefore the heavy-pair-plus-ghost gap is positive definite.  The weak
dominator of the singular point exists only at the infinite-leverage boundary;
every finite twin-symmetric Parseval perturbation is killed exactly.
-/
import Gtz.Wave.CollapseSingularPoint
import Gtz.Design.KFourBandAtlas
import Gtz.Design.RigidityBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- The adjusted first heavy twin. -/
noncomputable def collapseTwinHeavyW (r z : ℝ) : Fin 3 → ℝ := ![0, r, z]

/-- The adjusted second heavy twin. -/
noncomputable def collapseTwinHeavyG (r z : ℝ) : Fin 3 → ℝ := ![0, r, -z]

/-- The heavy twins together with the first fixed ghost. -/
noncomputable def collapseTwinHeavyPairGhostGap (r z : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix (collapseTwinHeavyW r z) + atomMatrix (collapseTwinHeavyG r z)
    + atomMatrix collapseGhostA - 1

theorem collapseTwinHeavyPairGhostGap_symm (r z : ℝ) :
    (collapseTwinHeavyPairGhostGap r z)ᵀ = collapseTwinHeavyPairGhostGap r z := by
  simp only [collapseTwinHeavyPairGhostGap, Matrix.transpose_sub,
    Matrix.transpose_add, atomMatrix_transpose, Matrix.transpose_one]

/-- **THE ADJUSTED HEAVY-PAIR/GHOST GAP IS STRICT ABOVE BOTH MOMENT FLOORS.** -/
theorem collapseTwinHeavyPairGhostGap_posDef
    {r z : ℝ} (hr : 1 / 2 < r ^ 2) (hz : 1 < z ^ 2) :
    (collapseTwinHeavyPairGhostGap r z).PosDef := by
  apply (posDef_finThree_iff_leadingMinors _
    (collapseTwinHeavyPairGhostGap_symm r z)).mpr
  have sq2 := collapse_sq2
  constructor
  · simp only [collapseTwinHeavyPairGhostGap, collapseTwinHeavyW,
      collapseTwinHeavyG, collapseGhostA, atomMatrix, Matrix.vecMulVec_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  constructor
  · simp only [collapseTwinHeavyPairGhostGap, collapseTwinHeavyW,
      collapseTwinHeavyG, collapseGhostA, atomMatrix, Matrix.vecMulVec_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    nlinarith
  · simp only [collapseTwinHeavyPairGhostGap, collapseTwinHeavyW,
      collapseTwinHeavyG, collapseGhostA, atomMatrix, Matrix.vecMulVec_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    have sq2mul : Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith [sq2]
    rw [sq2mul]
    ring_nf
    rw [sq2]
    have hp : 0 < 2 * (2 * r ^ 2 - 1) * (z ^ 2 - 1) := by
      have hrp : 0 < 2 * r ^ 2 - 1 := by nlinarith
      have hzp : 0 < z ^ 2 - 1 := by nlinarith
      positivity
    convert hp using 1 <;> ring

/-- **FINITE TWIN-SYMMETRIC PARSEVAL PERTURBATIONS ARE STRICTLY KILLED.** -/
theorem collapseTwin_heavyPairGhost_posDef_of_moments
    {tau h s L r z : ℝ}
    (htau : 0 ≤ tau) (htauTop : tau < 1 / 4)
    (hh : 0 < h) (hL : 0 < L)
    (hs : s = (2 / 3 : ℝ) * (1 - 4 * tau))
    (hweight : 2 * tau + 2 * h + 2 * s / L = 1)
    (hplane : 2 * h * r ^ 2 + s / 2 = 1)
    (hnormal : 2 * h * z ^ 2 + 2 * tau = 1) :
    (collapseTwinHeavyPairGhostGap r z).PosDef := by
  have hsPos : 0 < s := by
    rw [hs]
    nlinarith
  have hsDivPos : 0 < s / L := div_pos hsPos hL
  have hzIdentity : h * (z ^ 2 - 1) = s / L := by
    linear_combination (1 / 2 : ℝ) * hnormal - (1 / 2 : ℝ) * hweight
  have hzFloor : 1 < z ^ 2 := by
    nlinarith
  have hrIdentity : h * (2 * r ^ 2 - 1)
      = 1 / 2 + tau - s / 2 + s / L := by
    linear_combination hplane - (1 / 2 : ℝ) * hweight
  have hrRightPos : 0 < 1 / 2 + tau - s / 2 + s / L := by
    have hbase : 0 < 1 / 2 + tau - s / 2 := by
      rw [hs]
      nlinarith
    linarith
  have hrFloor : 1 / 2 < r ^ 2 := by
    nlinarith
  exact collapseTwinHeavyPairGhostGap_posDef hrFloor hzFloor

end Gtz
