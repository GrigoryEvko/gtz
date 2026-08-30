/-
# From atom-coordinate drift to the twin gap's transverse radius

`CollapseTwinRobustness` gives an entrywise matrix radius.  This module supplies
the semantic map from three perturbed atoms to that radius.

If two scalar coordinates move by at most `d` from base coordinates bounded by
`B`, their product moves by at most

```
  d (2B+d).
```

An atom-matrix entry is one such product, and a triple gap contains three atom
matrices.  Hence coordinatewise drift `d` of the two heavy atoms and one ghost
moves every gap entry by at most `3d(2B+d)`.  The explicit LDL radius then gives
the fully semantic nonsymmetric neighborhood condition

```
  324 d (2B+d) < eta.
```
-/
import Gtz.Wave.CollapseTwinRobustness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- The actual gap of two arbitrary heavy candidates and one ghost candidate. -/
noncomputable def collapsePerturbedHeavyPairGhostGap
    (heavyOne heavyTwo ghost : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix heavyOne + atomMatrix heavyTwo + atomMatrix ghost - 1

/-- One coordinate product is Lipschitz on a bounded box. -/
theorem abs_mul_sub_mul_le_d_mul_two_B_add_d
    {xOne xTwo yOne yTwo B d : ℝ}
    (hOne : |xOne - yOne| ≤ d) (hTwo : |xTwo - yTwo| ≤ d)
    (hyOne : |yOne| ≤ B) (hyTwo : |yTwo| ≤ B)
    (hB : 0 ≤ B) (hd : 0 ≤ d) :
    |xOne * xTwo - yOne * yTwo| ≤ d * (2 * B + d) := by
  have hxTwo : |xTwo| ≤ B + d := by
    calc
      |xTwo| = |(xTwo - yTwo) + yTwo| := by congr 1; ring
      _ ≤ |xTwo - yTwo| + |yTwo| := abs_add_le _ _
      _ ≤ d + B := add_le_add hTwo hyTwo
      _ = B + d := by ring
  have hsplit : xOne * xTwo - yOne * yTwo
      = (xOne - yOne) * xTwo + yOne * (xTwo - yTwo) := by ring
  rw [hsplit]
  calc
    |(xOne - yOne) * xTwo + yOne * (xTwo - yTwo)|
        ≤ |(xOne - yOne) * xTwo| + |yOne * (xTwo - yTwo)| := abs_add_le _ _
    _ = |xOne - yOne| * |xTwo| + |yOne| * |xTwo - yTwo| := by
      rw [abs_mul, abs_mul]
    _ ≤ d * (B + d) + B * d := by
      exact add_le_add
        (mul_le_mul hOne hxTwo (abs_nonneg _) hd)
        (mul_le_mul hyOne hTwo (abs_nonneg _) hB)
    _ = d * (2 * B + d) := by ring

/-- One atom-matrix entry inherits the scalar product bound. -/
theorem abs_atomMatrix_sub_entry_le
    {actual base : Fin 3 → ℝ} {B d : ℝ}
    (hclose : ∀ i, |actual i - base i| ≤ d)
    (hbase : ∀ i, |base i| ≤ B)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (i j : Fin 3) :
    |(atomMatrix actual - atomMatrix base) i j| ≤ d * (2 * B + d) := by
  simp only [atomMatrix, Matrix.vecMulVec_apply, Matrix.sub_apply]
  exact abs_mul_sub_mul_le_d_mul_two_B_add_d
    (hclose i) (hclose j) (hbase i) (hbase j) hB hd

/-- **THREE ATOMS MOVE THE GAP BY AT MOST THREE PRODUCT BOUNDS.** -/
theorem collapsePerturbedGap_entry_drift_bound
    {r z B d : ℝ}
    {heavyOne heavyTwo ghost : Fin 3 → ℝ}
    (hcloseOne : ∀ i, |heavyOne i - collapseTwinHeavyW r z i| ≤ d)
    (hcloseTwo : ∀ i, |heavyTwo i - collapseTwinHeavyG r z i| ≤ d)
    (hcloseGhost : ∀ i, |ghost i - collapseGhostA i| ≤ d)
    (hbaseOne : ∀ i, |collapseTwinHeavyW r z i| ≤ B)
    (hbaseTwo : ∀ i, |collapseTwinHeavyG r z i| ≤ B)
    (hbaseGhost : ∀ i, |collapseGhostA i| ≤ B)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (i j : Fin 3) :
    |(collapsePerturbedHeavyPairGhostGap heavyOne heavyTwo ghost
        - collapseTwinHeavyPairGhostGap r z) i j|
      ≤ 3 * d * (2 * B + d) := by
  have hOne := abs_atomMatrix_sub_entry_le hcloseOne hbaseOne hB hd i j
  have hTwo := abs_atomMatrix_sub_entry_le hcloseTwo hbaseTwo hB hd i j
  have hGhost := abs_atomMatrix_sub_entry_le hcloseGhost hbaseGhost hB hd i j
  let deltaOne := (atomMatrix heavyOne - atomMatrix (collapseTwinHeavyW r z)) i j
  let deltaTwo := (atomMatrix heavyTwo - atomMatrix (collapseTwinHeavyG r z)) i j
  let deltaGhost := (atomMatrix ghost - atomMatrix collapseGhostA) i j
  have hshape :
      (collapsePerturbedHeavyPairGhostGap heavyOne heavyTwo ghost
          - collapseTwinHeavyPairGhostGap r z) i j
        = deltaOne + deltaTwo + deltaGhost := by
    simp only [collapsePerturbedHeavyPairGhostGap, collapseTwinHeavyPairGhostGap,
      Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      deltaOne, deltaTwo, deltaGhost]
    ring
  rw [hshape]
  calc
    |deltaOne + deltaTwo + deltaGhost|
        ≤ |deltaOne| + |deltaTwo| + |deltaGhost| := by
          exact le_trans (abs_add_le _ _)
            (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ d * (2 * B + d) + d * (2 * B + d) + d * (2 * B + d) := by
      exact add_le_add (add_le_add hOne hTwo) hGhost
    _ = 3 * d * (2 * B + d) := by ring

/-- **THE FULLY SEMANTIC NONSYMMETRIC TWIN NEIGHBORHOOD KILL.** -/
theorem collapsePerturbedHeavyPairGhostGap_posDef_of_atomClose
    {r z eta B d : ℝ}
    {heavyOne heavyTwo ghost : Fin 3 → ℝ}
    (hetaOne : eta ≤ 1)
    (hetaR : eta ≤ 2 * r ^ 2 - 1)
    (hetaZ : eta ≤ 2 * (z ^ 2 - 1))
    (hcloseOne : ∀ i, |heavyOne i - collapseTwinHeavyW r z i| ≤ d)
    (hcloseTwo : ∀ i, |heavyTwo i - collapseTwinHeavyG r z i| ≤ d)
    (hcloseGhost : ∀ i, |ghost i - collapseGhostA i| ≤ d)
    (hbaseOne : ∀ i, |collapseTwinHeavyW r z i| ≤ B)
    (hbaseTwo : ∀ i, |collapseTwinHeavyG r z i| ≤ B)
    (hbaseGhost : ∀ i, |collapseGhostA i| ≤ B)
    (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hradius : 324 * d * (2 * B + d) < eta) :
    (collapsePerturbedHeavyPairGhostGap heavyOne heavyTwo ghost).PosDef := by
  let E := collapsePerturbedHeavyPairGhostGap heavyOne heavyTwo ghost
    - collapseTwinHeavyPairGhostGap r z
  have hEsymm : Eᵀ = E := by
    dsimp only [E]
    rw [Matrix.transpose_sub, collapseTwinHeavyPairGhostGap_symm]
    simp only [collapsePerturbedHeavyPairGhostGap, Matrix.transpose_sub,
      Matrix.transpose_add, atomMatrix_transpose, Matrix.transpose_one]
  have hentry : ∀ i j, |E i j| ≤ 3 * d * (2 * B + d) := by
    intro i j
    exact collapsePerturbedGap_entry_drift_bound hcloseOne hcloseTwo hcloseGhost
      hbaseOne hbaseTwo hbaseGhost hB hd i j
  have heps : 0 ≤ 3 * d * (2 * B + d) := by positivity
  have hpos := collapseTwinHeavyPairGhostGap_posDef_of_entryPerturbation
    hEsymm hetaOne hetaR hetaZ hentry heps (by nlinarith [hradius])
  have hshape : collapseTwinHeavyPairGhostGap r z + E
      = collapsePerturbedHeavyPairGhostGap heavyOne heavyTwo ghost := by
    dsimp only [E]
    abel
  rwa [hshape] at hpos

end Gtz
