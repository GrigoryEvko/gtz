/-
# The nine-trace of the cross form of one tight block

`Gtz/Wave/CrossBlockBound.lean` splits the block form of a tight triple into a kernel part, a
range part and a cross part: for every direction `X`, with `c = X a` and `d = X^T b`,
`q(X) = [-|c|^2 - (K c)^T N (K c)] + [|d|^2 - (V d)^T N (V d)] - 2 (K c)^T N (V d)`. This module
reads the cross part alone. The cross form is `crossForm(X) = (K (X a))^T N (V (X^T b))`, and the
cross part of the split is `-2 crossForm(X)`.

**The law.** Summed over the nine matrix units, the cross form is
`(K b)^T N (V a)`, by bilinearity alone (`sum_blockCrossForm_single_eq`). At a tight block
`V a = V V^T y = w ⊙ y` and `K b = K K^T y = y - w ⊙ y`, and `N y = 0` with `N` symmetric, so the
nine-sum is `- (w ⊙ y)^T N (w ⊙ y) = - Q` (`sum_blockCrossForm_single_tight_eq`). The cross part
of the block form therefore has nine-trace `2 Q >= 0` (`sum_crossPart_single_eq`,
`sum_crossPart_single_nonneg`).

**Why it matters.** The cross sum of a crux is the trace of the multiplier average `F` of the
cross parts over the common flat space `S0`, and `S0` is the orthogonal complement of the
gradient span `V`. So `tr_{S0} F = tr_9 F - tr_V F = 2 sum_T mu_T Q_T - tr_V F`, and the
cross-sum law `tr_{S0} F < 0` reads `tr_V F > 2 sum_T mu_T Q_T >= 0`: the gradient span must
carry more than the whole nine-trace. This module supplies the first half of that identity,
in the vocabulary of the landed block modules.

**The measured record.** `tr_9 F = 2 sum_T mu_T Q_T` holds at 596 stationary data (96 of the
population, 500 of the certified count-six census) with residual at most `2.2e-71`
(`scratchpad/fakecrux/logs/qcoord_geneig.log`). At count six `2 sum mu Q` is at most `0.033`
against `tr_V F` at least `0.098`.
-/
import Mathlib
import Gtz.Wave.CrossBlockBound

namespace Gtz

open Matrix

/-- **THE CROSS FORM** of a tight block: `(K (X a))^T N (V (X^T b))`. The cross part of the split
of the block form is `-2` times it. -/
noncomputable def blockCrossForm (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    (dir : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (frameK *ᵥ (dir *ᵥ chartPart)) ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ (dirᵀ *ᵥ complementPart)))

/-- The split of the block form, with the cross part named. -/
theorem blockSecondForm_eq_split_crossForm (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : pseudoInverseᵀ = pseudoInverse) (dir : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSecondForm frameV frameK chartPart complementPart pseudoInverse dir
      = (-((dir *ᵥ chartPart) ⬝ᵥ (dir *ᵥ chartPart))
          - (frameK *ᵥ (dir *ᵥ chartPart))
            ⬝ᵥ (pseudoInverse *ᵥ (frameK *ᵥ (dir *ᵥ chartPart))))
        + ((dirᵀ *ᵥ complementPart) ⬝ᵥ (dirᵀ *ᵥ complementPart)
          - (frameV *ᵥ (dirᵀ *ᵥ complementPart))
            ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ (dirᵀ *ᵥ complementPart))))
        - 2 * blockCrossForm frameV frameK chartPart complementPart pseudoInverse dir := by
  rw [blockSecondForm_eq_split frameV frameK chartPart complementPart hsymm dir, blockCrossForm]

/-- The cross form at the matrix unit `e_i e_j^T`: `a_j b_i (K e_i)^T N (V e_j)`. -/
theorem blockCrossForm_single (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    (rowDir colDir : Fin 3) :
    blockCrossForm frameV frameK chartPart complementPart pseudoInverse
        (Matrix.single rowDir colDir (1 : ℝ))
      = chartPart colDir * complementPart rowDir
        * ((frameK *ᵥ Pi.single rowDir (1 : ℝ))
          ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ Pi.single colDir (1 : ℝ)))) := by
  rw [blockCrossForm, Matrix.transpose_single, Matrix.single_mulVec, Matrix.single_mulVec]
  have hleft : Function.update (0 : Fin 3 → ℝ) rowDir (1 * chartPart colDir)
      = chartPart colDir • Pi.single rowDir (1 : ℝ) := by
    funext atomIndex
    simp [Function.update_apply, Pi.single_apply]
  have hright : Function.update (0 : Fin 3 → ℝ) colDir (1 * complementPart rowDir)
      = complementPart rowDir • Pi.single colDir (1 : ℝ) := by
    funext atomIndex
    simp [Function.update_apply, Pi.single_apply]
  rw [hleft, hright, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **THE NINE-SUM OF THE CROSS FORM** is `(K b)^T N (V a)`, by bilinearity alone. -/
theorem sum_blockCrossForm_single_eq (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockCrossForm frameV frameK chartPart complementPart pseudoInverse
          (Matrix.single rowDir colDir (1 : ℝ))
      = (frameK *ᵥ complementPart) ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ chartPart)) := by
  simp only [blockCrossForm_single]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply, Fin.isValue,
    ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, one_ne_zero, zero_ne_one,
    Fin.reduceEq]
  ring

/-- **THE NINE-SUM AT A TIGHT BLOCK** is `- (w ⊙ y)^T N (w ⊙ y) = - Q`. -/
theorem sum_blockCrossForm_single_tight_eq {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hkernel : pseudoInverse *ᵥ tightVec = 0) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockCrossForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
          (Matrix.single rowDir colDir (1 : ℝ))
      = -((fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex)) := by
  rw [sum_blockCrossForm_single_eq, complement_mulVec_eq hframe htight]
  have hchart : frameV *ᵥ (frameVᵀ *ᵥ tightVec)
      = fun atomIndex => weight atomIndex * tightVec atomIndex := by
    rw [Matrix.mulVec_mulVec, htight]
  rw [hchart, sub_dotProduct]
  have hyN : tightVec ᵥ* pseudoInverse = 0 := by
    rw [← Matrix.mulVec_transpose, hsymm, hkernel]
  rw [Matrix.dotProduct_mulVec, hyN, zero_dotProduct, zero_sub]

/-- **THE NINE-TRACE OF THE CROSS PART** of the block form is `2 Q`, with
`Q = (w ⊙ y)^T N (w ⊙ y)`. -/
theorem sum_crossPart_single_eq {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hkernel : pseudoInverse *ᵥ tightVec = 0) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        (-2 * blockCrossForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec)
          pseudoInverse (Matrix.single rowDir colDir (1 : ℝ)))
      = 2 * ((fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex)) := by
  simp only [← Finset.mul_sum]
  rw [sum_blockCrossForm_single_tight_eq hframe htight hsymm hkernel]
  ring

/-- **THE NINE-TRACE OF THE CROSS PART IS NONNEGATIVE**, because `N` is positive semidefinite. -/
theorem sum_crossPart_single_nonneg {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hkernel : pseudoInverse *ᵥ tightVec = 0) :
    0 ≤ ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        (-2 * blockCrossForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec)
          pseudoInverse (Matrix.single rowDir colDir (1 : ℝ))) := by
  rw [sum_crossPart_single_eq hframe htight hsymm hkernel]
  have hq := hpsd.dotProduct_mulVec_nonneg (fun atomIndex => weight atomIndex * tightVec atomIndex)
  rw [star_trivial] at hq
  linarith

end Gtz

