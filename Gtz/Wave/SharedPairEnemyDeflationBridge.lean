/-
# The finite-deflation bridge for the shared-pair enemy budget

This module identifies the abstract matrices of
`SharedPairEnemyTransverseBudget` with the exact finite-deflation chart.
For a deflated design `D`, inserted vector `v`, weight `t`, shared pair
`{a,b}`, and dominator-private atom `w`, put

```
  M = aa^T + bb^T + ww^T - (1-t) I - t vv^T.
```

Then `M+vv^T` is exactly the finite mixed matrix of `{a,b,w}` together with
the erased atom, while `(M+vv^T)-ww^T` is exactly the finite mixed enemy
matrix of `{a,b}` together with the erased atom.  Hence four-set positivity
and enemy refusal feed the kernel transverse budget without any hidden
change of vocabulary.
-/
import Gtz.Wave.SharedPairEnemyTransverseBudget
import Gtz.Wave.CornerFormBridge
import Gtz.Quantitative.VolumeSelectionFailure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-- The dominator gap in finite-deflation coordinates. -/
noncomputable def finiteSharedPairDominatorGap
    (D : WeightedDesign m 3) (insertWeight : ℝ) (inserted : Fin 3 → ℝ)
    (a b w : Fin m) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix (D.atom a) + atomMatrix (D.atom b) + atomMatrix (D.atom w)
    - (1 - insertWeight) • 1 - insertWeight • atomMatrix inserted

/-- Adding back the inserted atom turns the dominator gap into the exact
finite mixed four-set matrix. -/
theorem finiteSharedPairDominatorGap_add_inserted_eq_mixedTriple
    (D : WeightedDesign m 3) (insertWeight : ℝ) (inserted : Fin 3 → ℝ)
    {a b w : Fin m} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w) :
    finiteSharedPairDominatorGap D insertWeight inserted a b w
        + atomMatrix inserted
      = finiteDeflationMixedGap (subsetSum D ({a, b, w} : Finset (Fin m)))
          insertWeight inserted := by
  rw [finiteSharedPairDominatorGap, finiteDeflationMixedGap,
    subsetSum_triple_eq_add_atomMatrix D hab haw hbw]
  module

/-- Downdating the repaired dominator by its private atom is exactly the
finite mixed enemy matrix. -/
theorem finiteSharedPairDominatorGap_add_inserted_sub_private_eq_mixedPair
    (D : WeightedDesign m 3) (insertWeight : ℝ) (inserted : Fin 3 → ℝ)
    {a b w : Fin m} (hab : a ≠ b) :
    (finiteSharedPairDominatorGap D insertWeight inserted a b w
        + atomMatrix inserted) - atomMatrix (D.atom w)
      = finiteDeflationMixedGap (subsetSum D ({a, b} : Finset (Fin m)))
          insertWeight inserted := by
  rw [finiteSharedPairDominatorGap, finiteDeflationMixedGap,
    subsetSum_pair D hab]
  module

/-- The finite shared-pair dominator gap is symmetric. -/
theorem finiteSharedPairDominatorGap_transpose
    (D : WeightedDesign m 3) (insertWeight : ℝ) (inserted : Fin 3 → ℝ)
    (a b w : Fin m) :
    (finiteSharedPairDominatorGap D insertWeight inserted a b w)ᵀ
      = finiteSharedPairDominatorGap D insertWeight inserted a b w := by
  rw [finiteSharedPairDominatorGap, Matrix.transpose_sub, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, atomMatrix_transpose,
    atomMatrix_transpose, atomMatrix_transpose, atomMatrix_transpose]

/-- **THE FINITE-DEFLATION SHARED-PAIR ENEMY BUDGET.**  A positive mixed
four-set and a non-PSD mixed enemy force the repaired-inverse transverse
currency above the inserted overshoot excess and both shared-pair readings. -/
theorem finiteSharedPair_enemyBudget
    (D : WeightedDesign m 3) (insertWeight : ℝ) (inserted unitNull : Fin 3 → ℝ)
    {a b w : Fin m} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (alpha beta : ℝ)
    (hnull : finiteSharedPairDominatorGap D insertWeight inserted a b w
      *ᵥ unitNull = 0)
    (hunit : unitNull ⬝ᵥ unitNull = 1)
    (halpha : inserted ⬝ᵥ unitNull = alpha)
    (hbeta : D.atom w ⬝ᵥ unitNull = beta) (halphaNe : alpha ≠ 0)
    (hfour : (finiteDeflationMixedGap
      (subsetSum D ({a, b, w} : Finset (Fin m))) insertWeight inserted).PosDef)
    (henemy : ¬ (finiteDeflationMixedGap
      (subsetSum D ({a, b} : Finset (Fin m))) insertWeight inserted).PosSemidef) :
    (1 - insertWeight) * (alpha ^ 2 - 1)
        + (D.atom a ⬝ᵥ unitNull) ^ 2 + (D.atom b ⬝ᵥ unitNull) ^ 2
      < (alpha • D.atom w - beta • inserted) ⬝ᵥ
          (alpha • ((finiteDeflationMixedGap
            (subsetSum D ({a, b, w} : Finset (Fin m))) insertWeight inserted)⁻¹
              *ᵥ D.atom w)) := by
  let M := finiteSharedPairDominatorGap D insertWeight inserted a b w
  have hshape : M = atomMatrix (D.atom a) + atomMatrix (D.atom b)
      + atomMatrix (D.atom w) - (1 - insertWeight) • 1
        - insertWeight • atomMatrix inserted := rfl
  have hsymm : Mᵀ = M :=
    finiteSharedPairDominatorGap_transpose D insertWeight inserted a b w
  have hbaseEq : M + atomMatrix inserted
      = finiteDeflationMixedGap
          (subsetSum D ({a, b, w} : Finset (Fin m))) insertWeight inserted :=
    finiteSharedPairDominatorGap_add_inserted_eq_mixedTriple
      D insertWeight inserted hab haw hbw
  have henemyEq : (M + atomMatrix inserted) - atomMatrix (D.atom w)
      = finiteDeflationMixedGap
          (subsetSum D ({a, b} : Finset (Fin m))) insertWeight inserted :=
    finiteSharedPairDominatorGap_add_inserted_sub_private_eq_mixedPair
      D insertWeight inserted (w := w) hab
  have hbudget := overshootExcess_add_pairReadings_lt_repairedInverseCurrency
    M unitNull (D.atom a) (D.atom b) inserted (D.atom w)
      insertWeight alpha beta hshape hsymm hnull hunit halpha hbeta halphaNe
      (hbaseEq ▸ hfour) (henemyEq ▸ henemy)
  rwa [hbaseEq] at hbudget

end Gtz
