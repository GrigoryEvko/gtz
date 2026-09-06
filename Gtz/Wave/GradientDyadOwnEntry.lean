/-
# The own entry of the cross form at the gradient dyad

`Gtz/Wave/GradientSpanCrossLaw.lean` states the gradient-span inequality: over an orthonormal
family that spans the gradient dyads `g_T = b_T a_T^T`, the multiplier average of the cross
terms exceeds `8 sum_T mu_T Q_T`. This module reads the cross bilinear form of ONE block at
its OWN gradient dyad.

**The law.** For any `a, b` and the dyad `g = b a^T`, bilinearity gives
`crossBilin(g, g) = |a|^2 |b|^2 (K0 b)^T N (V0 a)` (`crossBilin_vecMulVec_self`). At a tight
block `(K0 b)^T N (V0 a) = - Q` (the landed nine-sum), so

    crossBilin(g_T, g_T) = - s_T (1 - s_T) Q_T,   crossTerm(g_T) = 8 s_T (1 - s_T) Q_T,

with `s_T = |a_T|^2` and `1 - s_T = |b_T|^2` (`crossBilin_gradientDyad_eq`,
`ebRowCrossTerm_gradientDyad_eq`). The own entry of the cross form of a block on its own
gradient dyad is nonnegative (`ebRowCrossTerm_gradientDyad_nonneg`).

**Why it matters.** The gradient-span trace of the averaged cross form splits into the
own-block diagonal `D = 8 sum_T mu_T Q_T Gamma^+_{TT} Gamma_{TT}` and a remainder `O`. This
module is the exact form of the own entry that `D` is made of. Measured at 596 stationary
data the identity holds with residual at most `9.3e-71`, `O >= 0` at 592 (the four failures sit
at the light-atom end of the `(1 - sqrt2)/6` curve, where `D` and `O` reach `±108` and cancel),
and `D` alone carries the gradient-span inequality at 292
(`scratchpad/fakecrux/logs/qcoord_owndiag.log`).
-/
import Mathlib
import Gtz.Wave.GradientSpanCrossLaw

namespace Gtz

open Matrix

/-- **THE CROSS BILINEAR FORM AT A DYAD**: for `g = d c^T`,
`crossBilin(g, g) = |c|^2 |d|^2 (K0 d)^T N (V0 c)`. -/
theorem crossBilin_vecMulVec_self (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ) :
    crossBilin frameV frameK inv chartPart complementPart
        (Matrix.vecMulVec complementPart chartPart) (Matrix.vecMulVec complementPart chartPart)
      = (chartPart ⬝ᵥ chartPart) * (complementPart ⬝ᵥ complementPart)
        * ((frameK *ᵥ complementPart) ⬝ᵥ (inv *ᵥ (frameV *ᵥ chartPart))) := by
  simp only [crossBilin, Matrix.transpose_vecMulVec, vecMulVec_mulVec_eq, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **THE OWN ENTRY AT A TIGHT BLOCK**: `crossBilin(g_T, g_T) = - |a|^2 |b|^2 Q_T`. -/
theorem crossBilin_gradientDyad_eq {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection chart weight value triple tightVec)
    {gap inv : Matrix (Fin 6) (Fin 6) ℝ} (hpi : IsEBRowPseudoInverse gap triple tightVec inv) :
    crossBilin frameV frameK inv (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec)
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
      = -(((frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec))
          * ((frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec))
          * ownGradientQuantity weight value inv tightVec) := by
  rw [crossBilin_vecMulVec_self, ← sum_crossBilin_single_eq,
    sum_crossBilin_single_tight_eq hunitV hchartV hunitK hcross htight hpi]
  ring

/-- **THE CROSS TERM AT THE GRADIENT DYAD**: `8 |a|^2 |b|^2 Q_T`. -/
theorem ebRowCrossTerm_gradientDyad_eq {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection chart weight value triple tightVec)
    {gap inv : Matrix (Fin 6) (Fin 6) ℝ} (hpi : IsEBRowPseudoInverse gap triple tightVec inv) :
    ebRowCrossTerm chart
        (frameK * Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec) * frameVᵀ
          - frameV * (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))ᵀ * frameKᵀ)
        inv tightVec
      = 8 * (((frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec))
          * ((frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec))
          * ownGradientQuantity weight value inv tightVec) := by
  rw [ebRowCrossTerm_eq_crossBilin _ hunitV hchartV hcross inv tightVec,
    crossBilin_gradientDyad_eq hunitV hchartV hunitK hcross htight hpi]
  ring

/-- **THE OWN ENTRY IS NONNEGATIVE.** -/
theorem ebRowCrossTerm_gradientDyad_nonneg {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection chart weight value triple tightVec)
    {gap inv : Matrix (Fin 6) (Fin 6) ℝ} (hpi : IsEBRowPseudoInverse gap triple tightVec inv) :
    0 ≤ ebRowCrossTerm chart
        (frameK * Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec) * frameVᵀ
          - frameV * (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))ᵀ * frameKᵀ)
        inv tightVec := by
  rw [ebRowCrossTerm_gradientDyad_eq hunitV hchartV hunitK hcross htight hpi]
  have hq := ownGradientQuantity_nonneg hpi weight value
  have ha := dotProduct_self_eq_sum_sq (frameVᵀ *ᵥ tightVec)
  have hb := dotProduct_self_eq_sum_sq (frameKᵀ *ᵥ tightVec)
  have ha' : 0 ≤ (frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec) := by
    rw [ha]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb' : 0 ≤ (frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec) := by
    rw [hb]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := mul_nonneg (mul_nonneg ha' hb') hq
  linarith

end Gtz

