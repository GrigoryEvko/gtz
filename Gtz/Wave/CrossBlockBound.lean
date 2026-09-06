/-
# The cross block of the block form, and the bound of the flat form by its cross term

`Gtz/Wave/SingleBlockFlatTrace.lean` reads the block form `q(X) = |X^T b|^2 - |X a|^2 - u^T N u`
of one active triple, `u = K (X a) + V (X^T b)`. `Gtz/Wave/SingleBlockPointwiseEB.lean` shows
that the form is nonpositive at every `E_B` direction `b d^T` (`d` orthogonal to `a`), by the
Löwner bound `|d|^2 + f^T diag(w) f <= (V d)^T N (V d)`.

This module puts the two halves together. With `c = X a` and `d = X^T b`, the symmetric
expansion of the concavity term gives, for EVERY direction,

    q(X) = [ - |c|^2 - (K c)^T N (K c) ] + [ |d|^2 - (V d)^T N (V d) ] - 2 (K c)^T N (V d)

(`blockSecondForm_eq_split`). On the flat plane `b^T X a = 0` the vector `c` is orthogonal to
`b` and `d` is orthogonal to `a`, so the first bracket is the `E_A` value and the second is
the `E_B` value of the form, both nonpositive, and the last term is the cross block
`2 q(c a^T, b d^T) / (|a|^2 |b|^2)` (`blockSecondBilinear_vecMulVec_cross`,
`blockSecondForm_eq_components`). The bound

    q(X) <= - |X a|^2 - 2 (K (X a))^T N (V (X^T b))       (`blockSecondForm_le_cross_of_flat`)

holds at every flat direction under the hypotheses of the pointwise `E_B` law. So the block
form on its flat plane is at most its cross term, and the trace of the multiplier average
over the common flat space `S0` is at most the cross sum `X = sum_T mu_T 2 tr(C_AB q_BA)`.

**The measured record** (`scratchpad/fakecrux/logs/qlb_cross.log`, 96 population data,
counts 4..9, 703 active blocks, 256 bits). The cross sum `X` is negative at 96 of 96 data
(largest `-0.046` at count 9, `-0.084` at count 6). The per-block cross term is negative at
671 of 703 blocks. Its closed form

    t2(T) = 2 sum_{S,S'} Gamma^+_{S S'} pi_{T S} beta_{T S'} kvec_S^T N_T rvec_{S'},

with `pi_{T S} = y_T^T P y_S`, `beta_{T S} = y_T^T (1 - P) y_S`, `Gamma = pi ∘ beta` the Gram
of the gradients (singular, `Gamma mu = 0`), `kvec_S = ((1 - P) y_S)|_T - beta_{T S} (1 - w) y_T / (1 - s)`
and `rvec_S = (P y_S)|_T - pi_{T S} w y_T / s`, agrees with the direct computation to `3e-70`.
The one-sided Cauchy-Schwarz bound `t2 <= 2 sqrt(t1 t3)` on the positive cross terms holds at
31 of 32 such blocks and fails at the block where the per-block flat trace is positive.
-/
import Mathlib
import Gtz.Wave.SingleBlockPointwiseEB

namespace Gtz

open Matrix

/-- **THE SPLIT OF THE BLOCK FORM.**  With `c = X a` and `d = X^T b`, for every direction,
`q(X) = [-|c|^2 - (K c)^T N (K c)] + [|d|^2 - (V d)^T N (V d)] - 2 (K c)^T N (V d)`. -/
theorem blockSecondForm_eq_split (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : pseudoInverseᵀ = pseudoInverse) (dir : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSecondForm frameV frameK chartPart complementPart pseudoInverse dir
      = (-((dir *ᵥ chartPart) ⬝ᵥ (dir *ᵥ chartPart))
          - (frameK *ᵥ (dir *ᵥ chartPart))
            ⬝ᵥ (pseudoInverse *ᵥ (frameK *ᵥ (dir *ᵥ chartPart))))
        + ((dirᵀ *ᵥ complementPart) ⬝ᵥ (dirᵀ *ᵥ complementPart)
          - (frameV *ᵥ (dirᵀ *ᵥ complementPart))
            ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ (dirᵀ *ᵥ complementPart))))
        - 2 * ((frameK *ᵥ (dir *ᵥ chartPart))
            ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ (dirᵀ *ᵥ complementPart)))) := by
  have hswap : (frameV *ᵥ (dirᵀ *ᵥ complementPart))
        ⬝ᵥ (pseudoInverse *ᵥ (frameK *ᵥ (dir *ᵥ chartPart)))
      = (frameK *ᵥ (dir *ᵥ chartPart))
        ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ (dirᵀ *ᵥ complementPart))) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  rw [blockSecondForm, blockCurvature, blockMotion, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, hswap]
  ring

/-- On the flat plane `b^T X a = 0`, the range-side motion `d = X^T b` is orthogonal to `a`. -/
theorem transpose_mulVec_dotProduct_of_flat {chartPart complementPart : Fin 3 → ℝ}
    {dir : Matrix (Fin 3) (Fin 3) ℝ}
    (hflat : complementPart ⬝ᵥ (dir *ᵥ chartPart) = 0) :
    (dirᵀ *ᵥ complementPart) ⬝ᵥ chartPart = 0 := by
  rw [dotProduct_mulVec_transpose]
  exact hflat

/-- On the flat plane `b^T X a = 0`, the kernel-side motion `c = X a` is orthogonal to `b`. -/
theorem mulVec_dotProduct_of_flat {chartPart complementPart : Fin 3 → ℝ}
    {dir : Matrix (Fin 3) (Fin 3) ℝ}
    (hflat : complementPart ⬝ᵥ (dir *ᵥ chartPart) = 0) :
    (dir *ᵥ chartPart) ⬝ᵥ complementPart = 0 := by
  rw [dotProduct_comm]
  exact hflat

/-- **THE CROSS BLOCK** of the bilinear form on `E_A x E_B`: for `c` orthogonal to `b` and `d`
orthogonal to `a`, `q(c a^T, b d^T) = - |a|^2 |b|^2 (K c)^T N (V d)`. -/
theorem blockSecondBilinear_vecMulVec_cross (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    {kernelProbe rangeProbe : Fin 3 → ℝ}
    (hk : kernelProbe ⬝ᵥ complementPart = 0) (hr : rangeProbe ⬝ᵥ chartPart = 0) :
    blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse
        (Matrix.vecMulVec kernelProbe chartPart) (Matrix.vecMulVec complementPart rangeProbe)
      = -((chartPart ⬝ᵥ chartPart) * (complementPart ⬝ᵥ complementPart)
          * ((frameK *ᵥ kernelProbe) ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ rangeProbe)))) := by
  simp only [blockSecondBilinear, blockMotion, Matrix.transpose_vecMulVec, vecMulVec_mulVec_eq,
    hk, hr, zero_smul, dotProduct_zero, zero_dotProduct, Matrix.mulVec_zero, add_zero, zero_add,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **`E_C` IS IN THE KERNEL OF THE BILINEAR FORM**: a direction with `X^T b = 0` and `X a = 0`
pairs to zero with every direction. -/
theorem blockSecondBilinear_eq_zero_of_kernel (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    {left : Matrix (Fin 3) (Fin 3) ℝ} (hleft : leftᵀ *ᵥ complementPart = 0)
    (hleft' : left *ᵥ chartPart = 0) (right : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse left right = 0 := by
  rw [blockSecondBilinear, blockMotion, hleft, hleft', Matrix.mulVec_zero, Matrix.mulVec_zero,
    add_zero, zero_dotProduct, zero_dotProduct, zero_dotProduct, sub_zero, sub_zero]

/-- **THE FLAT FORM IN ITS THREE COMPONENTS.**  On the flat plane, with `c = X a` and
`d = X^T b`, `q(X) = q(c a^T) / |a|^4 + q(b d^T) / |b|^4 + 2 q(c a^T, b d^T) / (|a|^2 |b|^2)`. -/
theorem blockSecondForm_eq_components (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    {chartPart complementPart : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : pseudoInverseᵀ = pseudoInverse)
    (ha : chartPart ⬝ᵥ chartPart ≠ 0) (hb : complementPart ⬝ᵥ complementPart ≠ 0)
    {dir : Matrix (Fin 3) (Fin 3) ℝ} (hflat : complementPart ⬝ᵥ (dir *ᵥ chartPart) = 0) :
    blockSecondForm frameV frameK chartPart complementPart pseudoInverse dir
      = blockSecondForm frameV frameK chartPart complementPart pseudoInverse
            (Matrix.vecMulVec (dir *ᵥ chartPart) chartPart) / (chartPart ⬝ᵥ chartPart) ^ 2
        + blockSecondForm frameV frameK chartPart complementPart pseudoInverse
            (Matrix.vecMulVec complementPart (dirᵀ *ᵥ complementPart))
          / (complementPart ⬝ᵥ complementPart) ^ 2
        + 2 * blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse
            (Matrix.vecMulVec (dir *ᵥ chartPart) chartPart)
            (Matrix.vecMulVec complementPart (dirᵀ *ᵥ complementPart))
          / ((chartPart ⬝ᵥ chartPart) * (complementPart ⬝ᵥ complementPart)) := by
  rw [blockSecondForm_vecMulVec_left frameV frameK chartPart complementPart pseudoInverse
      (mulVec_dotProduct_of_flat hflat),
    blockSecondForm_vecMulVec_right frameV frameK chartPart complementPart pseudoInverse
      (transpose_mulVec_dotProduct_of_flat hflat),
    blockSecondBilinear_vecMulVec_cross frameV frameK chartPart complementPart pseudoInverse
      (mulVec_dotProduct_of_flat hflat) (transpose_mulVec_dotProduct_of_flat hflat),
    blockSecondForm_eq_split frameV frameK chartPart complementPart hsymm dir]
  field_simp
  ring

/-- **THE FLAT FORM IS AT MOST ITS `E_A` PART PLUS ITS CROSS TERM.**  Under the hypotheses of
the pointwise `E_B` law (the tight block with `V` invertible and `w >= 0`), at every flat
direction `q(X) <= - |X a|^2 - 2 (K (X a))^T N (V (X^T b))`. -/
theorem blockSecondForm_le_cross_of_flat {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 ≤ weight atomIndex)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec)
    (hdet : IsUnit frameV.det)
    {dir : Matrix (Fin 3) (Fin 3) ℝ}
    (hflat : (frameKᵀ *ᵥ tightVec) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)) = 0) :
    blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse dir
      ≤ -((dir *ᵥ (frameVᵀ *ᵥ tightVec)) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)))
        - 2 * ((frameK *ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)))
            ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ (dirᵀ *ᵥ (frameKᵀ *ᵥ tightVec))))) := by
  rw [blockSecondForm_eq_split frameV frameK _ _ hsymm dir]
  have hA := hpsd.dotProduct_mulVec_nonneg (frameK *ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)))
  rw [star_trivial] at hA
  have hprobe : (dirᵀ *ᵥ (frameKᵀ *ᵥ tightVec)) ⬝ᵥ (frameVᵀ *ᵥ tightVec) = 0 :=
    transpose_mulVec_dotProduct_of_flat hflat
  have hB := loewner_lower_bound htight hunit hsymm hpsd hinverse hdet hprobe
  have hW := dotProduct_diagonal_mulVec_nonneg
    (probe := (frameVᵀ)⁻¹ *ᵥ (dirᵀ *ᵥ (frameKᵀ *ᵥ tightVec))) hweight0
  linarith

/-- **THE FLAT FORM IS AT MOST ITS CROSS TERM**: `q(X) <= - 2 (K (X a))^T N (V (X^T b))` at every
flat direction. So every positive value of a block form on its flat plane comes from the cross
block, and the multiplier-weighted trace over the common flat space is at most the cross sum. -/
theorem blockSecondForm_le_two_mul_cross_of_flat {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 ≤ weight atomIndex)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec)
    (hdet : IsUnit frameV.det)
    {dir : Matrix (Fin 3) (Fin 3) ℝ}
    (hflat : (frameKᵀ *ᵥ tightVec) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)) = 0) :
    blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse dir
      ≤ - 2 * ((frameK *ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)))
            ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ (dirᵀ *ᵥ (frameKᵀ *ᵥ tightVec))))) := by
  have hmain := blockSecondForm_le_cross_of_flat htight hunit hweight0 hsymm hpsd hinverse hdet
    hflat
  have hsq : 0 ≤ (dir *ᵥ (frameVᵀ *ᵥ tightVec)) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)) :=
    dotProduct_self_nonneg _
  linarith

end Gtz

