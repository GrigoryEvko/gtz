/-
# No crux has a tight four-set in its argmax family (agent LA3, unwired)

This file gives kernel proofs of the theorems of agent CF2 (report cf2, sections 5, 7 and
8) that close the rung fourteen of the crux ladder.

Four vectors `z₁, z₂, z₃, z₄` of `ℝ³` make a tight four-set when the four triples of the set
are tight: `Gtz.IsTightGap (Gtz.lightTripleGap zᵢ zⱼ zₖ)` holds for each triple.  Put
`F = z₁ z₁ᵀ + z₂ z₂ᵀ + z₃ z₃ᵀ + z₄ z₄ᵀ - 1` (`Gtz.TightFour.fourFrameGap`) and `N = F⁻¹`.

## Tool A

* `Gtz.TightFour.posDef_fourFrameGap`: the matrix `F` is positive definite.
* `Gtz.TightFour.quad_inv_eq_one_of_tight`: each vector of the four-set has
  `zᵢᵀ N zᵢ = 1`.
* `Gtz.TightFour.trace_inv_fourFrameGap`: the trace of `N` is one.

## The real-only steps

* `Gtz.TightFour.triangle_neg` (the triangle law): the three readings `cᵢⱼ = zᵢᵀ N zⱼ` of
  three vectors of the set have a negative product.  The `3 × 3` matrix of the readings
  minus the identity has the determinant `2 cᵢⱼ cᵢₖ cⱼₖ = det N (1 - |zₗ|²)`, and the fourth
  vector has `|zₗ| > 1`.
* `Gtz.TightFour.exists_pair_flip` (the flip lemma of CF2): for each nonzero vector `e`,
  one pair `{i, j}` has `cᵢⱼ ((eᵀ N zᵢ) (eᵀ N zⱼ) - (eᵀ N e) cᵢⱼ) ≥ 0`.  If not, the four
  projections of the vectors on the plane `N`-orthogonal to `e`, with the signs of the
  triangle law, are pairwise obtuse (`Gtz.TightFour.false_of_obtuse_four`).
* `Gtz.TightFour.posDef_of_det_pos_of_add_atom`: a symmetric `3 × 3` matrix `B` with
  `B + a aᵀ` positive semidefinite and `det B > 0` is positive definite.

## Claim E and the trace identity

* `Gtz.TightFour.quad_inv_le_one_of_not_posDef` (CLAIM E of CF2): a vector `q` such that
  no gap of `q` and a pair of the set is positive definite has `qᵀ N q ≤ 1`.
* `Gtz.TightFour.sum_smul_quad_inv` (LEMMA W4 of CF2, the form with the trace): with
  weights `s` and `Σ s_c a_c a_cᵀ = 1`, the sum `Σ s_c a_cᵀ N a_c` is one.

## The crux form

At a crux with the chart value `v < 0`, the scaled atoms `a_c = √(t_c / (t_c + v)) g_c`
have the weights `s_c = t_c + v > 0` and `Σ s_c a_c a_cᵀ = 1`
(`Gtz.SixThreeCrux.sum_smul_atomMatrix_cruxScaledAtom`).  No triple has a positive
definite scaled gap (`Gtz.SixThreeCrux.not_posDef_cruxScaledGap`).  So CLAIM E gives
`a_cᵀ N a_c ≤ 1` at each label, and `1 = Σ s_c a_cᵀ N a_c ≤ Σ s_c = 1 + 6 v < 1`.  This is
`Gtz.SixThreeCrux.false_of_tightFourSet_mem_chartArgmaxFamily`.

## LEMMA N10254

`Gtz.false_of_n10254`: no six vectors make the ten triples
`123 124 126 145 146 156 234 236 245 345` tight (CF2, section 2).  The chain step
(`Gtz.SpectralChain.chain_step`) at each pair of the heavy triple `124` writes the next light
vector as a multiple of `(v vᵀ + t u uᵀ - 1) (w × x)`.  In the frame coordinates of the heavy
triple (`Gtz.SpectralChain.transfer`) the three steps make an eigenvector of a product of three
maps with a nonzero eigenvalue, and `Gtz.SpectralChain.false_of_spectral` shows that this
product has no such real eigenvector.  The crux form is
`Gtz.SixThreeCrux.false_of_n10254_mem_chartArgmaxFamily`.

## LEMMA N1037

`Gtz.false_of_n1037`: no six vectors make the ten triples
`123 124 126 135 136 145 146 234 235 245` tight (CF2, section 3).  The pair `a₁, a₂` has the
completions `a₃, a₄, a₆`.  Put `L = (a₁ a₁ᵀ + a₂ a₂ᵀ - 1)⁻¹` and `Lᵢⱼ = aᵢᵀ L aⱼ`.

* `Gtz.N1037.pair_apex`: the apex relations of `234`, `136` and `146` give the signs of
  `L₃₄`, `L₃₆` and `L₄₆` from the readings of `a₁` and `a₂`.
* `Gtz.N1037.sheet_neg` (the sheet law): `L₃₄ L₃₆ L₄₆ ≤ -1`.  With the apex relations, this
  gives `L₁₃ L₂₃ L₁₄ L₂₄ < 0`.
* `Gtz.N1037.det_neg_of_diamond` (STEP 1): the link of `a₂` holds the triangles `134` and
  `345`, so the gap of `a₁, a₂, a₅` has a negative determinant.
* `Gtz.N1037.lambda_sign` (LEMMA LAMBDA): `a₃` and `a₄` complete the three pairs of
  `a₁, a₂, a₅`, so `L₁₃ L₂₃ L₁₄ L₂₄ ≥ 0`.

The crux form is `Gtz.SixThreeCrux.false_of_n1037_mem_chartArgmaxFamily`.

## K4-CRUX and the rung fourteen

`Gtz.SixThreeCrux.false_of_k4Link_mem_chartArgmaxFamily` (CF3): a crux has no K4 link,
because each scaled atom has a square norm above one.

`Gtz.exists_tightFourSet_or_n10254_of_fourteen_le_card`: each family of fourteen triples or
more holds a tight four-set or an N10254 configuration.  So a crux has a maximum of thirteen
active blocks (`Gtz.SixThreeCrux.card_chartArgmaxFamily_le_thirteen`), and the rungs fourteen
to twenty are theorems (`Gtz.isSixThreeActiveCountExcluded_of_fourteen_le`).

## The field

The statements are real-only.  The real field enters in the triangle law (a real
determinant sign), in the flip lemma (a real plane and the signs of real readings) and in
`Gtz.TightFour.posDef_of_det_pos_of_add_atom` (a real Schur complement).  A 256-bit
numerical check of CF2 (not a kernel fact) finds fifteen complex first-order cruxes with a
tight four-set in the argmax family.

## Reused names

`Gtz.lightTripleGap`, `Gtz.IsTightGap`, `Gtz.cruxScaledAtom`,
`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`, `Gtz.LightAtom.quad_atom`,
`Gtz.LightAtom.quad_gap`, `Gtz.LightAtom.quad_nonneg`, `Gtz.LightAtom.mulVec_eq_zero_of_quad`,
`Gtz.LightAtom.dot_self_pos`, `Gtz.LightAtom.vec3_injective`, `Gtz.LightAtom.range_vec3`,
`Gtz.LinkConfig.one_le_of_isTightGap`, `Gtz.LinkConfig.dot_eq_zero_of_unit`,
`Gtz.LinkConfig.eq_zero_of_orthogonal_tight`, `Gtz.LinkConfig.eq_zero_of_orthogonal_frame`,
`Gtz.LinkConfig.exists_null_comb`, `Gtz.LinkConfig.ne_zero_of_mul_neg`,
`Gtz.LinkConfig.link_reading`, `Gtz.LinkConfig.link_triangle`, `Gtz.LinkConfig.hub_sign`,
`Gtz.LinkConfig.excess_pos_of_ne`, `Gtz.LinkConfig.exists_comb_linkForm_nonpos`,
`Gtz.LinkConfig.linkForm`, `Gtz.LinkConfig.linkExcess`, `Gtz.LinkConfig.linkForm_comm`,
`Gtz.LinkConfig.linkForm_comb2_right`, `Gtz.LinkConfig.linkForm_comb_self`,
`Gtz.LinkConfig.linkForm_self_eq`, `Gtz.LinkConfig.det_sym3`, `Gtz.LightAtom.gap_transpose`,
`Gtz.det_add_atomMatrix_fin_three`, `Gtz.posSemidef_adjugate`, `Gtz.dot_mulVec_comm`,
`Gtz.vecMulVec_mulVec_eq`, `Gtz.transpose_mul_self_eq_sum_rows`,
`Gtz.posSemidef_transpose_mul_sub_one_comm`, `Gtz.det_transpose_mul_sub_one_comm`,
`Gtz.SixThreeCrux.weight_add_value_pos`, `Gtz.SixThreeCrux.exists_multiplier_isChartStationaryData`,
`Gtz.lambdaMinMat_gap_submatrix_le_chartObjective`, `Gtz.lambdaMinMat_submatrix_eq_of_range_eq`,
`Gtz.exists_unit_eigenvector_lambdaMinMat` and `Gtz.mem_chartArgmaxFamily_iff` come from
the tree.
-/
import Mathlib
import Gtz.Wave.LinkConfigurations
import Gtz.LinAlg.AdjugatePosSemidef

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace TightFour

open LightAtom LinkConfig

/-! ## Matrix identities in dimension three -/

/-- The determinant of a form minus one atom: `det (F - g gᵀ) = det F - gᵀ adj(F) g`. -/
theorem det_sub_atom (form : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 3 → ℝ) :
    (form - atomMatrix g).det = form.det - g ⬝ᵥ (form.adjugate *ᵥ g) := by
  simp only [det_fin_three, adjugate_fin_three, atomMatrix, Matrix.sub_apply,
    Matrix.vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero,
    cons_val_one, head_cons, cons_val_two, tail_cons, of_apply]
  ring

/-- The determinant of the identity minus one atom is `1 - |g|²`. -/
theorem det_one_sub_atom (g : Fin 3 → ℝ) : (1 - atomMatrix g).det = 1 - g ⬝ᵥ g := by
  rw [det_sub_atom, det_one, adjugate_one, one_mulVec]

/-- **The square flip of a shifted product.**  For two `3 × 3` matrices,
`det (A B - 1) = det (B A - 1)`.  This is the Weinstein-Aronszajn identity. -/
theorem det_mul_sub_one_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * B - 1).det = (B * A - 1).det := by
  have hflip := Matrix.det_one_add_mul_comm (-A) B
  have hl : (1 : Matrix (Fin 3) (Fin 3) ℝ) + (-A) * B = -(A * B - 1) := by
    rw [Matrix.neg_mul]
    abel
  have hr : (1 : Matrix (Fin 3) (Fin 3) ℝ) + B * (-A) = -(B * A - 1) := by
    rw [Matrix.mul_neg]
    abel
  rw [hl, hr, Matrix.det_neg, Matrix.det_neg] at hflip
  have hunit : ((-1 : ℝ)) ^ (Fintype.card (Fin 3)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hunit hflip

/-- The trace of a matrix times an atom is the form of the matrix at the atom vector. -/
theorem trace_mul_atom (N : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 3 → ℝ) :
    (N * atomMatrix g).trace = g ⬝ᵥ (N *ᵥ g) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, atomMatrix, Matrix.vecMulVec_apply,
    mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The entries of a product `A N Bᵀ` are the `N`-readings of the rows of `A` and `B`. -/
theorem of_mul_mul_transpose_apply (a b : Fin 3 → Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ)
    (r s : Fin 3) :
    (Matrix.of a * (N * (Matrix.of b)ᵀ)) r s = a r ⬝ᵥ (N *ᵥ b s) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, mulVec,
    Fin.sum_univ_three]

/-- The bilinear form of a matrix at two combinations `α x - β e` and `γ y - δ e`. -/
theorem bilin_comb (N : Matrix (Fin 3) (Fin 3) ℝ) (x y e : Fin 3 → ℝ) (α β γ δ : ℝ) :
    (α • x - β • e) ⬝ᵥ (N *ᵥ (γ • y - δ • e))
      = α * γ * (x ⬝ᵥ (N *ᵥ y)) - α * δ * (x ⬝ᵥ (N *ᵥ e)) - β * γ * (e ⬝ᵥ (N *ᵥ y))
        + β * δ * (e ⬝ᵥ (N *ᵥ e)) := by
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- A tight triple stays tight when its three vectors change places. -/
theorem isTightGap_of_eq {a b c a' b' c' : Fin 3 → ℝ} (h : IsTightGap (lightTripleGap a b c))
    (e : lightTripleGap a b c = lightTripleGap a' b' c') :
    IsTightGap (lightTripleGap a' b' c') :=
  e ▸ h

/-! ## Tool A: the frame of a tight four-set -/

/-- The frame gap of four vectors: the sum of the four atoms minus the identity. -/
def fourFrameGap (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix z₁ + atomMatrix z₂ + atomMatrix z₃ + atomMatrix z₄ - 1

/-- The frame gap is symmetric. -/
theorem fourFrameGap_transpose (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) :
    (fourFrameGap z₁ z₂ z₃ z₄)ᵀ = fourFrameGap z₁ z₂ z₃ z₄ := by
  simp only [fourFrameGap, atomMatrix, transpose_sub, transpose_add, transpose_vecMulVec,
    transpose_one]

/-- The quadratic form of the frame gap. -/
theorem quad_fourFrameGap (z₁ z₂ z₃ z₄ x : Fin 3 → ℝ) :
    x ⬝ᵥ (fourFrameGap z₁ z₂ z₃ z₄ *ᵥ x)
      = (z₁ ⬝ᵥ x) ^ 2 + (z₂ ⬝ᵥ x) ^ 2 + (z₃ ⬝ᵥ x) ^ 2 + (z₄ ⬝ᵥ x) ^ 2 - x ⬝ᵥ x := by
  rw [fourFrameGap, sub_mulVec, add_mulVec, add_mulVec, add_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_add, dotProduct_add, quad_atom, quad_atom, quad_atom, quad_atom]

/-- **TOOL A, FIRST PART.**  The four triples of `z₁, z₂, z₃, z₄` have positive semidefinite
gaps.  Then the frame gap is positive definite.  The four gap forms have the sum
`3 Σ (zᵢ ⬝ x)² - 4 |x|² ≥ 0`, and this is more than `3` times the frame form minus `|x|²`. -/
theorem posDef_fourFrameGap {z₁ z₂ z₃ z₄ : Fin 3 → ℝ}
    (h₁₂₃ : (lightTripleGap z₁ z₂ z₃).PosSemidef) (h₁₂₄ : (lightTripleGap z₁ z₂ z₄).PosSemidef)
    (h₁₃₄ : (lightTripleGap z₁ z₃ z₄).PosSemidef) (h₂₃₄ : (lightTripleGap z₂ z₃ z₄).PosSemidef) :
    (fourFrameGap z₁ z₂ z₃ z₄).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, fourFrameGap_transpose]
  · rw [star_trivial, quad_fourFrameGap]
    have k₁ := quad_nonneg h₁₂₃ x
    have k₂ := quad_nonneg h₁₂₄ x
    have k₃ := quad_nonneg h₁₃₄ x
    have k₄ := quad_nonneg h₂₃₄ x
    rw [quad_gap] at k₁ k₂ k₃ k₄
    have hpos := dot_self_pos hx
    linarith

/-- The inverse reading of a matrix `F = G + g gᵀ` with `det G = 0` and `det F ≠ 0` is
`gᵀ F⁻¹ g = 1`.  The rank-one update gives `gᵀ adj(F) g = det F`. -/
theorem quad_inv_eq_one {F G : Matrix (Fin 3) (Fin 3) ℝ} {g : Fin 3 → ℝ}
    (hF : F = G + atomMatrix g) (hG : G.det = 0) (hdet : F.det ≠ 0) :
    g ⬝ᵥ (F⁻¹ *ᵥ g) = 1 := by
  have hsub : F - atomMatrix g = G := by
    rw [hF]
    abel
  have h := det_sub_atom F g
  rw [hsub, hG] at h
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    show g ⬝ᵥ (F.adjugate *ᵥ g) = F.det by linarith]
  exact inv_mul_cancel₀ hdet

/-- **TOOL A, SECOND PART.**  At a tight four-set each vector has the inverse reading one:
`zᵢᵀ F⁻¹ zᵢ = 1`.  The three other vectors give a singular gap, and `F` is that gap plus the
atom of `zᵢ`. -/
theorem quad_inv_eq_one_of_tight {z₁ z₂ z₃ z₄ : Fin 3 → ℝ}
    (h₁₂₃ : IsTightGap (lightTripleGap z₁ z₂ z₃)) (h₁₂₄ : IsTightGap (lightTripleGap z₁ z₂ z₄))
    (h₁₃₄ : IsTightGap (lightTripleGap z₁ z₃ z₄)) (h₂₃₄ : IsTightGap (lightTripleGap z₂ z₃ z₄)) :
    z₁ ⬝ᵥ ((fourFrameGap z₁ z₂ z₃ z₄)⁻¹ *ᵥ z₁) = 1 ∧ z₂ ⬝ᵥ ((fourFrameGap z₁ z₂ z₃ z₄)⁻¹ *ᵥ z₂) = 1 ∧
      z₃ ⬝ᵥ ((fourFrameGap z₁ z₂ z₃ z₄)⁻¹ *ᵥ z₃) = 1 ∧
      z₄ ⬝ᵥ ((fourFrameGap z₁ z₂ z₃ z₄)⁻¹ *ᵥ z₄) = 1 := by
  have hdet := (posDef_fourFrameGap h₁₂₃.1 h₁₂₄.1 h₁₃₄.1 h₂₃₄.1).det_pos.ne'
  refine ⟨quad_inv_eq_one ?_ h₂₃₄.2 hdet, quad_inv_eq_one ?_ h₁₃₄.2 hdet,
    quad_inv_eq_one ?_ h₁₂₄.2 hdet, quad_inv_eq_one ?_ h₁₂₃.2 hdet⟩ <;>
  · simp only [fourFrameGap, lightTripleGap]
    abel

/-- The trace of a matrix times the frame gap. -/
theorem trace_mul_fourFrameGap (N : Matrix (Fin 3) (Fin 3) ℝ) (z₁ z₂ z₃ z₄ : Fin 3 → ℝ) :
    (N * fourFrameGap z₁ z₂ z₃ z₄).trace = z₁ ⬝ᵥ (N *ᵥ z₁) + z₂ ⬝ᵥ (N *ᵥ z₂) + z₃ ⬝ᵥ (N *ᵥ z₃)
      + z₄ ⬝ᵥ (N *ᵥ z₄) - N.trace := by
  rw [fourFrameGap, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, trace_mul_atom,
    trace_mul_atom, trace_mul_atom, trace_mul_atom]

/-- **TOOL A, THE TRACE.**  At a tight four-set the inverse of the frame gap has the trace
one: `tr F⁻¹ = Σ zᵢᵀ F⁻¹ zᵢ - tr (F⁻¹ F) = 4 - 3`. -/
theorem trace_inv_fourFrameGap {z₁ z₂ z₃ z₄ : Fin 3 → ℝ}
    (h₁₂₃ : IsTightGap (lightTripleGap z₁ z₂ z₃)) (h₁₂₄ : IsTightGap (lightTripleGap z₁ z₂ z₄))
    (h₁₃₄ : IsTightGap (lightTripleGap z₁ z₃ z₄)) (h₂₃₄ : IsTightGap (lightTripleGap z₂ z₃ z₄)) :
    ((fourFrameGap z₁ z₂ z₃ z₄)⁻¹).trace = 1 := by
  have hpd := posDef_fourFrameGap h₁₂₃.1 h₁₂₄.1 h₁₃₄.1 h₂₃₄.1
  have hunit : IsUnit (fourFrameGap z₁ z₂ z₃ z₄).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  obtain ⟨u₁, u₂, u₃, u₄⟩ := quad_inv_eq_one_of_tight h₁₂₃ h₁₂₄ h₁₃₄ h₂₃₄
  have h := congrArg Matrix.trace (Matrix.nonsing_inv_mul (fourFrameGap z₁ z₂ z₃ z₄) hunit)
  rw [trace_mul_fourFrameGap, u₁, u₂, u₃, u₄, Matrix.trace_one, Fintype.card_fin] at h
  push_cast at h
  linarith

/-! ## The triangle law -/

/-- A vector in three tight triples of a tight four-set has a square norm above one.  If
the norm is one, the vector is orthogonal to the three other vectors, and the tight triple
of these three vectors leaves no such vector except zero. -/
theorem one_lt_dot_self {zl zi zj zk : Fin 3 → ℝ} (hij : IsTightGap (lightTripleGap zl zi zj))
    (hik : IsTightGap (lightTripleGap zl zi zk)) (hH : IsTightGap (lightTripleGap zi zj zk)) :
    1 < zl ⬝ᵥ zl := by
  rcases (one_le_of_isTightGap hij).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨e₁, e₂⟩ := dot_eq_zero_of_unit hij h.symm
    obtain ⟨-, e₃⟩ := dot_eq_zero_of_unit hik h.symm
    have h0 := eq_zero_of_orthogonal_tight hH e₁ e₂ e₃
    rw [h0, dotProduct_zero] at h
    exact one_ne_zero h

/-- **THE TRIANGLE LAW (CF2, section 8.1).**  The matrix `F` is the frame gap of
`zᵢ, zⱼ, zₖ, zₗ`, and `N F = 1` with `N` symmetric and `det N > 0`.  The three vectors
`zᵢ, zⱼ, zₖ` have the inverse reading one, and `|zₗ| > 1`.  Then the three readings have
a negative product: `cᵢⱼ cᵢₖ cⱼₖ < 0` with `cᵢⱼ = zᵢᵀ N zⱼ`.

The proof.  Put `R` for the matrix with the rows `zᵢ, zⱼ, zₖ`.  The matrix `R N Rᵀ - 1` has a
zero diagonal, and its determinant is `2 cᵢⱼ cᵢₖ cⱼₖ`.  The square flip gives
`det (N Rᵀ R - 1)`, and `N Rᵀ R - 1 = N (1 - zₗ zₗᵀ)`.  Its determinant is
`det N (1 - |zₗ|²) < 0`.  Real-only. -/
theorem triangle_neg {F N : Matrix (Fin 3) (Fin 3) ℝ} (hNF : N * F = 1) (hsym : Nᵀ = N)
    (hdetN : 0 < N.det) {zi zj zk zl : Fin 3 → ℝ}
    (hF : F = atomMatrix zi + atomMatrix zj + atomMatrix zk + atomMatrix zl - 1)
    (hi : zi ⬝ᵥ (N *ᵥ zi) = 1) (hj : zj ⬝ᵥ (N *ᵥ zj) = 1) (hk : zk ⬝ᵥ (N *ᵥ zk) = 1)
    (hl : 1 < zl ⬝ᵥ zl) :
    zi ⬝ᵥ (N *ᵥ zj) * (zi ⬝ᵥ (N *ᵥ zk)) * (zj ⬝ᵥ (N *ᵥ zk)) < 0 := by
  set R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![zi, zj, zk] with hR
  have hgram : R * N * Rᵀ - 1 = !![zi ⬝ᵥ (N *ᵥ zi) - 1, zi ⬝ᵥ (N *ᵥ zj), zi ⬝ᵥ (N *ᵥ zk);
      zj ⬝ᵥ (N *ᵥ zi), zj ⬝ᵥ (N *ᵥ zj) - 1, zj ⬝ᵥ (N *ᵥ zk);
      zk ⬝ᵥ (N *ᵥ zi), zk ⬝ᵥ (N *ᵥ zj), zk ⬝ᵥ (N *ᵥ zk) - 1] := by
    ext r s
    rw [Matrix.sub_apply, Matrix.mul_assoc, hR, of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;> simp
  have hRR : Rᵀ * R = atomMatrix zi + atomMatrix zj + atomMatrix zk := by
    rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three]
    rfl
  have hflip : (R * N * Rᵀ - 1).det = (N * Rᵀ * R - 1).det := by
    rw [Matrix.mul_assoc R N Rᵀ, det_mul_sub_one_comm R (N * Rᵀ)]
  have hNR : N * Rᵀ * R - 1 = N * (1 - atomMatrix zl) := by
    have hsum : Rᵀ * R = F + 1 - atomMatrix zl := by
      rw [hRR, hF]
      abel
    rw [Matrix.mul_assoc, hsum]
    simp only [Matrix.mul_sub, Matrix.mul_add, hNF, Matrix.mul_one]
    abel
  have hdet : (R * N * Rᵀ - 1).det = N.det * (1 - zl ⬝ᵥ zl) := by
    rw [hflip, hNR, Matrix.det_mul, det_one_sub_atom]
  have h2 : 2 * (zi ⬝ᵥ (N *ᵥ zj) * (zi ⬝ᵥ (N *ᵥ zk)) * (zj ⬝ᵥ (N *ᵥ zk)))
      = N.det * (1 - zl ⬝ᵥ zl) := by
    rw [← hdet, hgram, hi, hj, hk, dot_mulVec_comm hsym zj zi, dot_mulVec_comm hsym zk zi,
      dot_mulVec_comm hsym zk zj]
    simp [Matrix.det_fin_three]
    ring
  have hneg : N.det * (1 - zl ⬝ᵥ zl) < 0 := mul_neg_of_pos_of_neg hdetN (by linarith)
  linarith

/-! ## A determinant test for a positive definite form -/

/-- **A POSITIVE DETERMINANT AND A POSITIVE SEMIDEFINITE RANK-ONE LIFT GIVE A POSITIVE
DEFINITE FORM.**  The matrix `B` is symmetric, `B + a aᵀ` is positive semidefinite, and
`det B > 0`.  Then `B` is positive definite.

The proof.  Put `P = B + a aᵀ`, `w = adj(B) a` and `κ = a ⬝ w`.  The two rank-one updates of
the determinant give `κ = aᵀ adj(P) a`, and `adj(P)` is positive semidefinite.  So `κ ≥ 0`.
Let `u ≠ 0` have `uᵀ B u ≤ 0`.  If `a ⬝ u = 0`, then `uᵀ P u = 0`.  Then `P u = 0` and
`B u = 0`, against `det B ≠ 0`.  If not, the probe `v = κ u - (a ⬝ u) w` has `a ⬝ v = 0` and
`0 ≤ vᵀ B v = κ² uᵀ B u - κ det(B) (a ⬝ u)²`.  So `κ = 0`.  Then `wᵀ P w = 0`, and `B w = 0`.
But `B w = det(B) a`, and `a ≠ 0`.  Real-only. -/
theorem posDef_of_det_pos_of_add_atom {B : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Bᵀ = B)
    {a : Fin 3 → ℝ} (hP : (B + atomMatrix a).PosSemidef) (hdet : 0 < B.det) : B.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
  rw [star_trivial]
  by_contra hle
  push Not at hle
  have hquadP : ∀ x : Fin 3 → ℝ,
      x ⬝ᵥ ((B + atomMatrix a) *ᵥ x) = x ⬝ᵥ (B *ᵥ x) + (a ⬝ᵥ x) ^ 2 := fun x => by
    rw [add_mulVec, dotProduct_add, quad_atom]
  have hPmul : ∀ x : Fin 3 → ℝ, (B + atomMatrix a) *ᵥ x = B *ᵥ x + (a ⬝ᵥ x) • a :=
    fun x => by rw [add_mulVec, atomMatrix, vecMulVec_mulVec_eq]
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = B.adjugate *ᵥ a := ⟨_, rfl⟩
  have hκ : 0 ≤ a ⬝ᵥ w := by
    have h₁ := det_add_atomMatrix_fin_three B a
    have h₂ := det_sub_atom (B + atomMatrix a) a
    rw [add_sub_cancel_right] at h₂
    have h₃ := quad_nonneg (posSemidef_adjugate hP) a
    rw [hw]
    linarith
  have hBw : B *ᵥ w = B.det • a := by
    rw [hw, mulVec_mulVec, mul_adjugate, Matrix.smul_mulVec, one_mulVec]
  have hwBw : w ⬝ᵥ (B *ᵥ w) = B.det * (a ⬝ᵥ w) := by
    rw [hBw, dotProduct_smul, smul_eq_mul, dotProduct_comm w a]
  have huBw : u ⬝ᵥ (B *ᵥ w) = B.det * (a ⬝ᵥ u) := by
    rw [hBw, dotProduct_smul, smul_eq_mul, dotProduct_comm u a]
  by_cases hau : a ⬝ᵥ u = 0
  · have hzero : u ⬝ᵥ ((B + atomMatrix a) *ᵥ u) = 0 := by
      have h := quad_nonneg hP u
      rw [hquadP, hau] at h ⊢
      linarith
    have hPu := mulVec_eq_zero_of_quad hP hzero
    rw [hPmul, hau, zero_smul, add_zero] at hPu
    have hdu : B.det • u = 0 := by
      have h := congrArg (fun x => B.adjugate *ᵥ x) hPu
      simp only [mulVec_zero, mulVec_mulVec, adjugate_mul, Matrix.smul_mulVec,
        one_mulVec] at h
      exact h
    exact hu ((smul_eq_zero.mp hdu).resolve_left hdet.ne')
  · have hv : a ⬝ᵥ ((a ⬝ᵥ w) • u - (a ⬝ᵥ u) • w) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hvB : ((a ⬝ᵥ w) • u - (a ⬝ᵥ u) • w) ⬝ᵥ (B *ᵥ ((a ⬝ᵥ w) • u - (a ⬝ᵥ u) • w))
        = (a ⬝ᵥ w) ^ 2 * (u ⬝ᵥ (B *ᵥ u)) - B.det * (a ⬝ᵥ w) * (a ⬝ᵥ u) ^ 2 := by
      rw [bilin_comb, dot_mulVec_comm hsym w u, huBw, hwBw]
      ring
    have hPv := quad_nonneg hP ((a ⬝ᵥ w) • u - (a ⬝ᵥ u) • w)
    rw [hquadP, hv, hvB] at hPv
    have hsq : 0 < (a ⬝ᵥ u) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hau))
    have hD : 0 < B.det * (a ⬝ᵥ u) ^ 2 := mul_pos hdet hsq
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a ⬝ᵥ w)) hle
    have hκ0 : a ⬝ᵥ w = 0 := le_antisymm (by nlinarith) hκ
    have hzero : w ⬝ᵥ ((B + atomMatrix a) *ᵥ w) = 0 := by
      rw [hquadP, hwBw, hκ0]
      ring
    have hPw := mulVec_eq_zero_of_quad hP hzero
    rw [hPmul, hBw, hκ0, zero_smul, add_zero] at hPw
    have ha0 : a = 0 := (smul_eq_zero.mp hPw).resolve_left hdet.ne'
    rw [ha0, zero_dotProduct] at hau
    exact hau rfl

/-- **THE DETERMINANT OF A PAIR GAP IN THE FRAME (CF2, section 7.2).**  The matrix `F` has
the inverse `N` (`F N = 1`, `N` symmetric), and `x, y` have the inverse reading one.  Then
`det (F - x xᵀ - y yᵀ + q qᵀ) = det F (2 c πₓ π_y - c² (1 + E))` with `c = xᵀ N y`,
`πₓ = qᵀ N x`, `π_y = qᵀ N y` and `E = qᵀ N q`.  The proof writes the three atoms as `U V`
and uses the Weinstein-Aronszajn identity `det (1 + N U V) = det (1 + V N U)`. -/
theorem det_pair_gap {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    {x y q : Fin 3 → ℝ} (hx : x ⬝ᵥ (N *ᵥ x) = 1) (hy : y ⬝ᵥ (N *ᵥ y) = 1) :
    (F - atomMatrix x - atomMatrix y + atomMatrix q).det
      = F.det * (2 * (x ⬝ᵥ (N *ᵥ y)) * (q ⬝ᵥ (N *ᵥ x)) * (q ⬝ᵥ (N *ᵥ y))
          - (x ⬝ᵥ (N *ᵥ y)) ^ 2 * (1 + q ⬝ᵥ (N *ᵥ q))) := by
  have hUV : (Matrix.of ![-x, -y, q])ᵀ * Matrix.of ![x, y, q]
      = -atomMatrix x - atomMatrix y + atomMatrix q := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, atomMatrix, Matrix.vecMulVec_apply]
    ring
  have hfac : F - atomMatrix x - atomMatrix y + atomMatrix q
      = F * (1 + N * (Matrix.of ![-x, -y, q])ᵀ * Matrix.of ![x, y, q]) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hFN,
      Matrix.one_mul, hUV]
    abel
  have hVNU : 1 + Matrix.of ![x, y, q] * (N * (Matrix.of ![-x, -y, q])ᵀ)
      = !![1 - x ⬝ᵥ (N *ᵥ x), -(x ⬝ᵥ (N *ᵥ y)), x ⬝ᵥ (N *ᵥ q);
        -(y ⬝ᵥ (N *ᵥ x)), 1 - y ⬝ᵥ (N *ᵥ y), y ⬝ᵥ (N *ᵥ q);
        -(q ⬝ᵥ (N *ᵥ x)), -(q ⬝ᵥ (N *ᵥ y)), 1 + q ⬝ᵥ (N *ᵥ q)] := by
    ext r s
    rw [Matrix.add_apply, of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;> simp [Matrix.mulVec_neg, dotProduct_neg] <;> ring
  rw [hfac, Matrix.det_mul,
    Matrix.det_one_add_mul_comm (N * (Matrix.of ![-x, -y, q])ᵀ) (Matrix.of ![x, y, q]), hVNU,
    hx, hy, dot_mulVec_comm hsym y x, dot_mulVec_comm hsym x q, dot_mulVec_comm hsym y q]
  congr 1
  simp [Matrix.det_fin_three]
  ring

/-- The flip defect of a pair `x, y` at a vector `e`:
`(xᵀ N y) ((eᵀ N x) (eᵀ N y) - (eᵀ N e) (xᵀ N y))`.  It is not negative exactly when the
pair ratio `(eᵀ N x) (eᵀ N y) / (xᵀ N y)` is at least `eᵀ N e` (for `xᵀ N y ≠ 0`). -/
def flipDefect (N : Matrix (Fin 3) (Fin 3) ℝ) (e x y : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (N *ᵥ y) * (e ⬝ᵥ (N *ᵥ x) * (e ⬝ᵥ (N *ᵥ y)) - e ⬝ᵥ (N *ᵥ e) * (x ⬝ᵥ (N *ᵥ y)))

/-- The projection of `x` on the plane `N`-orthogonal to `e`, times `eᵀ N e`:
`(eᵀ N e) x - (eᵀ N x) e`. -/
def flipProj (N : Matrix (Fin 3) (Fin 3) ℝ) (e x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (e ⬝ᵥ (N *ᵥ e)) • x - (e ⬝ᵥ (N *ᵥ x)) • e

/-- **A PAIR WITH A NONNEGATIVE FLIP DEFECT GIVES A POSITIVE DEFINITE GAP.**  The frame `F`
of `zᵢ, zⱼ, zₖ, zₗ` has the inverse `N`, the pair `zᵢ, zⱼ` has the inverse reading one, and
the triple `zₖ, zₗ, zᵢ` is tight.  The vector `q` has `qᵀ N q > 1`, and the flip defect of
the pair `zᵢ, zⱼ` at `q` is not negative.  Then the gap of `zₖ, zₗ, q` is positive
definite.  Its determinant is `det F (2 c πᵢ πⱼ - c² (1 + E)) ≥ det F c² (E - 1) > 0`, and
the gap plus the atom of `zᵢ` is the tight gap of `zₖ, zₗ, zᵢ` plus the atom of `q`. -/
theorem posDef_pairGap {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    {zi zj zk zl q : Fin 3 → ℝ}
    (hF : F = atomMatrix zi + atomMatrix zj + atomMatrix zk + atomMatrix zl - 1)
    (hdetF : 0 < F.det) (hi : zi ⬝ᵥ (N *ᵥ zi) = 1) (hj : zj ⬝ᵥ (N *ᵥ zj) = 1)
    (htight : IsTightGap (lightTripleGap zk zl zi)) (hc : zi ⬝ᵥ (N *ᵥ zj) ≠ 0)
    (hE : 1 < q ⬝ᵥ (N *ᵥ q)) (hflip : 0 ≤ flipDefect N q zi zj) :
    (lightTripleGap zk zl q).PosDef := by
  have hK : lightTripleGap zk zl q = F - atomMatrix zi - atomMatrix zj + atomMatrix q := by
    rw [hF]
    simp only [lightTripleGap]
    abel
  have hdet : 0 < (lightTripleGap zk zl q).det := by
    rw [hK, det_pair_gap hFN hsym hi hj]
    apply mul_pos hdetF
    have hc2 : 0 < (zi ⬝ᵥ (N *ᵥ zj)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
    unfold flipDefect at hflip
    nlinarith
  refine posDef_of_det_pos_of_add_atom (gap_transpose zk zl q) (a := zi) ?_ hdet
  have h : lightTripleGap zk zl q + atomMatrix zi = lightTripleGap zk zl zi + atomMatrix q := by
    simp only [lightTripleGap]
    abel
  rw [h]
  exact htight.1.add (posSemidef_atomMatrix q)

/-! ## The flip lemma -/

/-- **NO NULL COMBINATION OF PAIRWISE OBTUSE READINGS.**  The reals `gᵢⱼ` are the readings of
four vectors under a positive semidefinite form: the diagonal entries are not negative, and
the six other entries are negative.  Three numbers `α` that are not all zero make a null
combination of the first three vectors, so the four readings of the combination are zero.
This is not possible.  If the nonzero `αᵢ` have one sign, the fourth reading is not zero.
If not, a sign class with one element gives a negative diagonal entry. -/
theorem false_of_obtuse_comb {α₁ α₂ α₃ g₁₁ g₂₂ g₃₃ g₁₂ g₁₃ g₂₃ g₁₄ g₂₄ g₃₄ : ℝ}
    (hα : α₁ ≠ 0 ∨ α₂ ≠ 0 ∨ α₃ ≠ 0) (d₁ : 0 ≤ g₁₁) (d₂ : 0 ≤ g₂₂) (d₃ : 0 ≤ g₃₃)
    (o₁₂ : g₁₂ < 0) (o₁₃ : g₁₃ < 0) (o₂₃ : g₂₃ < 0) (o₁₄ : g₁₄ < 0) (o₂₄ : g₂₄ < 0)
    (o₃₄ : g₃₄ < 0)
    (e₁ : α₁ * g₁₁ + α₂ * g₁₂ + α₃ * g₁₃ = 0) (e₂ : α₁ * g₁₂ + α₂ * g₂₂ + α₃ * g₂₃ = 0)
    (e₃ : α₁ * g₁₃ + α₂ * g₂₃ + α₃ * g₃₃ = 0) (e₄ : α₁ * g₁₄ + α₂ * g₂₄ + α₃ * g₃₄ = 0) :
    False := by
  rcases lt_trichotomy α₁ 0 with h₁ | rfl | h₁ <;>
  rcases lt_trichotomy α₂ 0 with h₂ | rfl | h₂ <;>
  rcases lt_trichotomy α₃ 0 with h₃ | rfl | h₃ <;>
  first
    | (simp at hα; done)
    | nlinarith

/-- **FOUR PAIRWISE OBTUSE VECTORS DO NOT FIT IN A PLANE.**  The form `N` is symmetric and
positive semidefinite.  The vectors `v₁, v₂, v₃` are orthogonal to the nonzero vector `n`,
and the six `N`-readings of the pairs of `v₁, v₂, v₃, v₄` are negative.  This is not
possible.  The three vectors orthogonal to `n` have a nontrivial null combination
(`Gtz.LinkConfig.exists_null_comb`), against `Gtz.TightFour.false_of_obtuse_comb`.
Real-only. -/
theorem false_of_obtuse_four {N : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Nᵀ = N)
    (hpsd : ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (N *ᵥ x)) {n v₁ v₂ v₃ v₄ : Fin 3 → ℝ} (hn : n ≠ 0)
    (h₁ : n ⬝ᵥ v₁ = 0) (h₂ : n ⬝ᵥ v₂ = 0) (h₃ : n ⬝ᵥ v₃ = 0)
    (o₁₂ : v₁ ⬝ᵥ (N *ᵥ v₂) < 0) (o₁₃ : v₁ ⬝ᵥ (N *ᵥ v₃) < 0) (o₂₃ : v₂ ⬝ᵥ (N *ᵥ v₃) < 0)
    (o₁₄ : v₁ ⬝ᵥ (N *ᵥ v₄) < 0) (o₂₄ : v₂ ⬝ᵥ (N *ᵥ v₄) < 0) (o₃₄ : v₃ ⬝ᵥ (N *ᵥ v₄) < 0) :
    False := by
  have hτ : v₁ ⬝ᵥ (v₂ ⨯₃ v₃) = 0 := by
    by_contra hτ
    exact hn (eq_zero_of_orthogonal_frame hτ h₁ h₂ h₃)
  obtain ⟨α₁, α₂, α₃, hα, hnull⟩ := exists_null_comb hτ
  have E : ∀ w : Fin 3 → ℝ, α₁ * (v₁ ⬝ᵥ (N *ᵥ w)) + α₂ * (v₂ ⬝ᵥ (N *ᵥ w))
      + α₃ * (v₃ ⬝ᵥ (N *ᵥ w)) = 0 := fun w => by
    have h := congrArg (fun z => z ⬝ᵥ (N *ᵥ w)) hnull
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
    exact h
  have e₁ := E v₁
  have e₂ := E v₂
  have e₃ := E v₃
  have e₄ := E v₄
  rw [dot_mulVec_comm hsym v₂ v₁, dot_mulVec_comm hsym v₃ v₁] at e₁
  rw [dot_mulVec_comm hsym v₃ v₂] at e₂
  exact false_of_obtuse_comb hα (hpsd v₁) (hpsd v₂) (hpsd v₃) o₁₂ o₁₃ o₂₃ o₁₄ o₂₄ o₃₄
    e₁ e₂ e₃ e₄

/-- A sign that makes a nonzero real negative. -/
theorem exists_sign_neg {c : ℝ} (hc : c ≠ 0) : ∃ s : ℝ, s * s = 1 ∧ s * c < 0 := by
  rcases lt_or_gt_of_ne hc with h | h
  · exact ⟨1, by norm_num, by linarith⟩
  · exact ⟨-1, by norm_num, by linarith⟩

/-- The sign rule for a pair through the first vector. -/
theorem sign_first {s c g : ℝ} (hs : s * c < 0) (hg : 0 < c * g) : s * g < 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hs
  have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  have h := mul_neg_of_neg_of_pos hs hg
  nlinarith

/-- The sign rule for a pair that does not contain the first vector: the triangle law of the
three readings transfers the signs. -/
theorem sign_pair {s t c₁ c₂ c g : ℝ} (hs : s * c₁ < 0) (ht : t * c₂ < 0)
    (htri : c₁ * c₂ * c < 0) (hg : 0 < c * g) : s * t * g < 0 := by
  obtain ⟨hc₁, hc₂, hc⟩ := ne_zero_of_mul_neg htri
  have h₁ : 0 < (s * c₁) * (t * c₂) := mul_pos_of_neg_of_neg hs ht
  have h₂ : (s * c₁) * (t * c₂) * (c₁ * c₂ * c) < 0 := mul_neg_of_pos_of_neg h₁ htri
  have hsq : 0 < (c₁ * c₂) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero hc₁ hc₂)))
  have h₃ : s * t * c < 0 := by nlinarith
  have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  have h₄ := mul_neg_of_neg_of_pos h₃ hg
  nlinarith

/-- **THE FLIP LEMMA (CF2, section 7.1).**  The form `N` is symmetric and positive definite,
and the readings `cᵢⱼ = bᵢᵀ N bⱼ` of four vectors obey the triangle law at the three
triangles through `b₁`.  Then for each nonzero vector `e` one of the six pairs has a flip
defect at `e` that is not negative.

The proof.  If all six flip defects are negative, the projections `rᵢ = E bᵢ - (eᵀ N bᵢ) e`
(`E = eᵀ N e`) are `N`-orthogonal to `e`, and `cᵢⱼ (rᵢᵀ N rⱼ) > 0`.  The signs `sⱼ` with
`sⱼ c₁ⱼ < 0` make the four vectors `r₁, s₂ r₂, s₃ r₃, s₄ r₄` pairwise obtuse, against
`Gtz.TightFour.false_of_obtuse_four`.  Real-only. -/
theorem exists_pair_flip {N : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Nᵀ = N)
    (hpos : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (N *ᵥ x)) {b₁ b₂ b₃ b₄ e : Fin 3 → ℝ}
    (he : e ≠ 0)
    (t₁₂₃ : b₁ ⬝ᵥ (N *ᵥ b₂) * (b₁ ⬝ᵥ (N *ᵥ b₃)) * (b₂ ⬝ᵥ (N *ᵥ b₃)) < 0)
    (t₁₂₄ : b₁ ⬝ᵥ (N *ᵥ b₂) * (b₁ ⬝ᵥ (N *ᵥ b₄)) * (b₂ ⬝ᵥ (N *ᵥ b₄)) < 0)
    (t₁₃₄ : b₁ ⬝ᵥ (N *ᵥ b₃) * (b₁ ⬝ᵥ (N *ᵥ b₄)) * (b₃ ⬝ᵥ (N *ᵥ b₄)) < 0) :
    0 ≤ flipDefect N e b₁ b₂ ∨ 0 ≤ flipDefect N e b₁ b₃ ∨ 0 ≤ flipDefect N e b₁ b₄ ∨
      0 ≤ flipDefect N e b₂ b₃ ∨ 0 ≤ flipDefect N e b₂ b₄ ∨ 0 ≤ flipDefect N e b₃ b₄ := by
  by_contra hall
  simp only [not_or, not_le] at hall
  obtain ⟨n₁₂, n₁₃, n₁₄, n₂₃, n₂₄, n₃₄⟩ := hall
  have hE : 0 < e ⬝ᵥ (N *ᵥ e) := hpos e he
  have hpsd : ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (N *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have hread : ∀ x y : Fin 3 → ℝ,
      x ⬝ᵥ (N *ᵥ y) * (flipProj N e x ⬝ᵥ (N *ᵥ flipProj N e y))
        = e ⬝ᵥ (N *ᵥ e) * (-flipDefect N e x y) := by
    intro x y
    rw [flipProj, flipProj, bilin_comb, dot_mulVec_comm hsym x e, flipDefect]
    ring
  have hpair : ∀ x y : Fin 3 → ℝ, flipDefect N e x y < 0 →
      0 < x ⬝ᵥ (N *ᵥ y) * (flipProj N e x ⬝ᵥ (N *ᵥ flipProj N e y)) := fun x y h => by
    rw [hread]
    exact mul_pos hE (neg_pos.mpr h)
  have horth : ∀ x : Fin 3 → ℝ, (N *ᵥ e) ⬝ᵥ flipProj N e x = 0 := by
    intro x
    rw [flipProj, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_comm (N *ᵥ e) x,
      dotProduct_comm (N *ᵥ e) e, ← dot_mulVec_comm hsym e x, smul_eq_mul, smul_eq_mul]
    ring
  have hn : N *ᵥ e ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hE
    exact lt_irrefl 0 hE
  obtain ⟨c₁₂, c₁₃, c₂₃⟩ := ne_zero_of_mul_neg t₁₂₃
  obtain ⟨-, c₁₄, c₂₄⟩ := ne_zero_of_mul_neg t₁₂₄
  obtain ⟨-, -, c₃₄⟩ := ne_zero_of_mul_neg t₁₃₄
  obtain ⟨s₂, -, hs₂⟩ := exists_sign_neg c₁₂
  obtain ⟨s₃, -, hs₃⟩ := exists_sign_neg c₁₃
  obtain ⟨s₄, -, hs₄⟩ := exists_sign_neg c₁₄
  have p₁₂ := hpair b₁ b₂ n₁₂
  have p₁₃ := hpair b₁ b₃ n₁₃
  have p₁₄ := hpair b₁ b₄ n₁₄
  have p₂₃ := hpair b₂ b₃ n₂₃
  have p₂₄ := hpair b₂ b₄ n₂₄
  have p₃₄ := hpair b₃ b₄ n₃₄
  refine false_of_obtuse_four hsym hpsd hn (v₁ := flipProj N e b₁)
    (v₂ := s₂ • flipProj N e b₂) (v₃ := s₃ • flipProj N e b₃) (v₄ := s₄ • flipProj N e b₄)
    (horth b₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dotProduct_smul, horth b₂, smul_zero]
  · rw [dotProduct_smul, horth b₃, smul_zero]
  · rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact sign_first hs₂ p₁₂
  · rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact sign_first hs₃ p₁₃
  · rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linarith [sign_pair hs₂ hs₃ t₁₂₃ p₂₃]
  · rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact sign_first hs₄ p₁₄
  · rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linarith [sign_pair hs₂ hs₄ t₁₂₄ p₂₄]
  · rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linarith [sign_pair hs₃ hs₄ t₁₃₄ p₃₄]

/-! ## Claim E -/

/-- **CLAIM E (CF2, section 7.2), THE VECTOR FORM.**  The vectors `z₁, z₂, z₃, z₄` make a
tight four-set, and no gap of `q` and a pair of the set is positive definite.  Then the
inverse reading of `q` is one or less: `qᵀ F⁻¹ q ≤ 1` with `F` the frame gap.

The proof.  Put `N = F⁻¹`.  Tool A gives `zᵢᵀ N zᵢ = 1`, and the triangle law
(`Gtz.TightFour.triangle_neg`) holds at each triangle of the set.  If `E = qᵀ N q > 1`, the
flip lemma (`Gtz.TightFour.exists_pair_flip`) gives a pair with a nonnegative flip defect at
`q`, and the gap of `q` and the complementary pair is positive definite
(`Gtz.TightFour.posDef_pairGap`).  Real-only. -/
theorem quad_inv_le_one_of_not_posDef {z₁ z₂ z₃ z₄ q : Fin 3 → ℝ}
    (h₁₂₃ : IsTightGap (lightTripleGap z₁ z₂ z₃)) (h₁₂₄ : IsTightGap (lightTripleGap z₁ z₂ z₄))
    (h₁₃₄ : IsTightGap (lightTripleGap z₁ z₃ z₄)) (h₂₃₄ : IsTightGap (lightTripleGap z₂ z₃ z₄))
    (p₁₂ : ¬ (lightTripleGap z₁ z₂ q).PosDef) (p₁₃ : ¬ (lightTripleGap z₁ z₃ q).PosDef)
    (p₁₄ : ¬ (lightTripleGap z₁ z₄ q).PosDef) (p₂₃ : ¬ (lightTripleGap z₂ z₃ q).PosDef)
    (p₂₄ : ¬ (lightTripleGap z₂ z₄ q).PosDef) (p₃₄ : ¬ (lightTripleGap z₃ z₄ q).PosDef) :
    q ⬝ᵥ ((fourFrameGap z₁ z₂ z₃ z₄)⁻¹ *ᵥ q) ≤ 1 := by
  have hpd := posDef_fourFrameGap h₁₂₃.1 h₁₂₄.1 h₁₃₄.1 h₂₃₄.1
  have hdetF := hpd.det_pos
  have hunit : IsUnit (fourFrameGap z₁ z₂ z₃ z₄).det := isUnit_iff_ne_zero.mpr hdetF.ne'
  have hFN := Matrix.mul_nonsing_inv (fourFrameGap z₁ z₂ z₃ z₄) hunit
  have hNF := Matrix.nonsing_inv_mul (fourFrameGap z₁ z₂ z₃ z₄) hunit
  have hNpd := hpd.inv
  have hsym : ((fourFrameGap z₁ z₂ z₃ z₄)⁻¹)ᵀ = (fourFrameGap z₁ z₂ z₃ z₄)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, fourFrameGap_transpose]
  have hpos : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((fourFrameGap z₁ z₂ z₃ z₄)⁻¹ *ᵥ x) :=
    fun x hx => by simpa using hNpd.dotProduct_mulVec_pos hx
  obtain ⟨u₁, u₂, u₃, u₄⟩ := quad_inv_eq_one_of_tight h₁₂₃ h₁₂₄ h₁₃₄ h₂₃₄
  set F := fourFrameGap z₁ z₂ z₃ z₄ with hFdef
  set N := F⁻¹ with hNdef
  have hF₁ : F = atomMatrix z₁ + atomMatrix z₂ + atomMatrix z₃ + atomMatrix z₄ - 1 := rfl
  -- the norms above one
  have l₄ : 1 < z₄ ⬝ᵥ z₄ := one_lt_dot_self (isTightGap_of_eq h₁₂₄ (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h₁₃₄ (by simp only [lightTripleGap]; abel)) h₁₂₃
  have l₃ : 1 < z₃ ⬝ᵥ z₃ := one_lt_dot_self (isTightGap_of_eq h₁₂₃ (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h₁₃₄ (by simp only [lightTripleGap]; abel)) h₁₂₄
  have l₂ : 1 < z₂ ⬝ᵥ z₂ := one_lt_dot_self (isTightGap_of_eq h₁₂₃ (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h₁₂₄ (by simp only [lightTripleGap]; abel)) h₁₃₄
  have hdetN : 0 < N.det := hNpd.det_pos
  -- the triangle law at the three triangles through `z₁`
  have t₁₂₃ := triangle_neg hNF hsym hdetN hF₁ u₁ u₂ u₃ l₄
  have t₁₂₄ := triangle_neg hNF hsym hdetN (zl := z₃)
    (by rw [hF₁]; abel) u₁ u₂ u₄ l₃
  have t₁₃₄ := triangle_neg hNF hsym hdetN (zl := z₂)
    (by rw [hF₁]; abel) u₁ u₃ u₄ l₂
  obtain ⟨c₁₂, c₁₃, c₂₃⟩ := ne_zero_of_mul_neg t₁₂₃
  obtain ⟨-, c₁₄, c₂₄⟩ := ne_zero_of_mul_neg t₁₂₄
  obtain ⟨-, -, c₃₄⟩ := ne_zero_of_mul_neg t₁₃₄
  by_contra hgt
  push Not at hgt
  have hq : q ≠ 0 := by
    rintro rfl
    rw [mulVec_zero, dotProduct_zero] at hgt
    linarith
  rcases exists_pair_flip hsym hpos hq t₁₂₃ t₁₂₄ t₁₃₄ with f | f | f | f | f | f
  · exact p₃₄ (posDef_pairGap hFN hsym (zk := z₃) (zl := z₄) hF₁ hdetF u₁ u₂
      (isTightGap_of_eq h₁₃₄ (by simp only [lightTripleGap]; abel)) c₁₂ hgt f)
  · exact p₂₄ (posDef_pairGap hFN hsym (zk := z₂) (zl := z₄) (by rw [hF₁]; abel) hdetF u₁ u₃
      (isTightGap_of_eq h₁₂₄ (by simp only [lightTripleGap]; abel)) c₁₃ hgt f)
  · exact p₂₃ (posDef_pairGap hFN hsym (zk := z₂) (zl := z₃) (by rw [hF₁]; abel) hdetF u₁ u₄
      (isTightGap_of_eq h₁₂₃ (by simp only [lightTripleGap]; abel)) c₁₄ hgt f)
  · exact p₁₄ (posDef_pairGap hFN hsym (zk := z₁) (zl := z₄) (by rw [hF₁]; abel) hdetF u₂ u₃
      (isTightGap_of_eq h₁₂₄ (by simp only [lightTripleGap]; abel)) c₂₃ hgt f)
  · exact p₁₃ (posDef_pairGap hFN hsym (zk := z₁) (zl := z₃) (by rw [hF₁]; abel) hdetF u₂ u₄
      (isTightGap_of_eq h₁₂₃ (by simp only [lightTripleGap]; abel)) c₂₄ hgt f)
  · exact p₁₂ (posDef_pairGap hFN hsym (zk := z₁) (zl := z₂) (by rw [hF₁]; abel) hdetF u₃ u₄
      h₁₂₃ c₃₄ hgt f)

/-- **LEMMA W4 (CF2, section 5.1), THE TRACE FORM.**  The weights `s` and the vectors `a` of
`ℝ³` obey the Parseval identity `Σ s_c a_c a_cᵀ = 1`.  Then for each matrix `N` the weighted
sum of the readings `a_cᵀ N a_c` is the trace of `N`. -/
theorem sum_smul_quad_eq_trace {ι : Type*} [Fintype ι] (s : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (hparseval : ∑ c, s c • atomMatrix (a c) = 1) (N : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ c, s c * (a c ⬝ᵥ (N *ᵥ a c)) = N.trace := by
  have h := congrArg (fun X => (N * X).trace) hparseval
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    trace_mul_atom, Matrix.mul_one, smul_eq_mul] at h
  exact h

end TightFour

/-! ## LEMMA N10254: the spectral chain -/

namespace SpectralChain

open LightAtom LinkConfig TightFour

/-- A function `2 b s + C s²` of a real `s` that is never negative has `b = 0`.  At
`s = -b / (C² + 1)` the value is `b² δ (C δ - 2) < 0` with `δ = 1 / (C² + 1)`. -/
theorem eq_zero_of_forall_nonneg {b C : ℝ} (h : ∀ s : ℝ, 0 ≤ 2 * b * s + C * s ^ 2) :
    b = 0 := by
  by_contra hb
  have hδpos : 0 < 1 / (C ^ 2 + 1) := by positivity
  have hCδ : C * (1 / (C ^ 2 + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (C - 1)]
  have hs := h (-b * (1 / (C ^ 2 + 1)))
  have hb2 : 0 < b ^ 2 := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))
  have hX : 0 < b ^ 2 * (1 / (C ^ 2 + 1)) := mul_pos hb2 hδpos
  have hY := mul_le_mul_of_nonneg_left hCδ hX.le
  nlinarith

/-- A quadratic form `A a² + 2 B a b + C b²` that is never negative has `B² ≤ A C`. -/
theorem sq_le_mul_of_forall_nonneg {A B C : ℝ} (h : ∀ a b : ℝ, 0 ≤ A * a ^ 2 + 2 * B * a * b + C * b ^ 2) :
    B ^ 2 ≤ A * C := by
  have hA : 0 ≤ A := by simpa using h 1 0
  rcases hA.lt_or_eq with hA | hA
  · have k := h (-B) A
    have k' : 0 ≤ A * (A * C - B ^ 2) := by nlinarith
    have := nonneg_of_mul_nonneg_right k' hA
    linarith
  · have hB : B = 0 := eq_zero_of_forall_nonneg (C := C) fun s => by
      have k := h 1 s
      rw [← hA] at k
      linarith
    rw [hB, ← hA]
    simp

/-- The determinant of the pair matrix `u uᵀ + v vᵀ - 1` is minus the `2 × 2` Gram minor. -/
theorem det_pair_atoms (au av : Fin 3 → ℝ) :
    (atomMatrix au + atomMatrix av - 1).det
      = -((au ⬝ᵥ au - 1) * (av ⬝ᵥ av - 1) - (au ⬝ᵥ av) ^ 2) := by
  simp [det_fin_three, atomMatrix, Matrix.vecMulVec_apply, dotProduct,
    Fin.sum_univ_three]
  ring

/-- **THE RANK-THREE UPDATE OF A DETERMINANT (Weinstein-Aronszajn).**  The matrix `F` has the
right inverse `N`.  Then the determinant of `F + Σ εᵢ pᵢ pᵢᵀ` is `det F` times the determinant
of the `3 × 3` matrix `1 + (εⱼ pᵢᵀ N pⱼ)`. -/
theorem det_add_three_atoms {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    (p₁ p₂ p₃ : Fin 3 → ℝ) (ε₁ ε₂ ε₃ : ℝ) :
    (F + ε₁ • atomMatrix p₁ + ε₂ • atomMatrix p₂ + ε₃ • atomMatrix p₃).det
      = F.det * (!![1 + ε₁ * (p₁ ⬝ᵥ (N *ᵥ p₁)), ε₂ * (p₁ ⬝ᵥ (N *ᵥ p₂)),
            ε₃ * (p₁ ⬝ᵥ (N *ᵥ p₃));
          ε₁ * (p₂ ⬝ᵥ (N *ᵥ p₁)), 1 + ε₂ * (p₂ ⬝ᵥ (N *ᵥ p₂)), ε₃ * (p₂ ⬝ᵥ (N *ᵥ p₃));
          ε₁ * (p₃ ⬝ᵥ (N *ᵥ p₁)), ε₂ * (p₃ ⬝ᵥ (N *ᵥ p₂)),
            1 + ε₃ * (p₃ ⬝ᵥ (N *ᵥ p₃))]).det := by
  have hUV : (Matrix.of ![ε₁ • p₁, ε₂ • p₂, ε₃ • p₃])ᵀ * Matrix.of ![p₁, p₂, p₃]
      = ε₁ • atomMatrix p₁ + ε₂ • atomMatrix p₂ + ε₃ • atomMatrix p₃ := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, atomMatrix, Matrix.vecMulVec_apply]
    ring
  have hfac : F + ε₁ • atomMatrix p₁ + ε₂ • atomMatrix p₂ + ε₃ • atomMatrix p₃
      = F * (1 + N * (Matrix.of ![ε₁ • p₁, ε₂ • p₂, ε₃ • p₃])ᵀ * Matrix.of ![p₁, p₂, p₃]) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hFN,
      Matrix.one_mul, hUV]
    abel
  have hVNU : 1 + Matrix.of ![p₁, p₂, p₃] * (N * (Matrix.of ![ε₁ • p₁, ε₂ • p₂, ε₃ • p₃])ᵀ)
      = !![1 + ε₁ * (p₁ ⬝ᵥ (N *ᵥ p₁)), ε₂ * (p₁ ⬝ᵥ (N *ᵥ p₂)), ε₃ * (p₁ ⬝ᵥ (N *ᵥ p₃));
          ε₁ * (p₂ ⬝ᵥ (N *ᵥ p₁)), 1 + ε₂ * (p₂ ⬝ᵥ (N *ᵥ p₂)), ε₃ * (p₂ ⬝ᵥ (N *ᵥ p₃));
          ε₁ * (p₃ ⬝ᵥ (N *ᵥ p₁)), ε₂ * (p₃ ⬝ᵥ (N *ᵥ p₂)),
            1 + ε₃ * (p₃ ⬝ᵥ (N *ᵥ p₃))] := by
    ext r s
    rw [Matrix.add_apply, of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;> simp [Matrix.mulVec_smul, dotProduct_smul]
  rw [hfac, Matrix.det_mul,
    Matrix.det_one_add_mul_comm (N * (Matrix.of ![ε₁ • p₁, ε₂ • p₂, ε₃ • p₃])ᵀ)
      (Matrix.of ![p₁, p₂, p₃]), hVNU]

/-- **A VECTOR ORTHOGONAL TO TWO INDEPENDENT VECTORS IS A MULTIPLE OF THEIR CROSS PRODUCT.** -/
theorem eq_smul_cross_of_orthogonal {m p q : Fin 3 → ℝ} (hpq : p ⨯₃ q ≠ 0)
    (hp : m ⬝ᵥ p = 0) (hq : m ⬝ᵥ q = 0) :
    m = ((m ⬝ᵥ (p ⨯₃ q)) / ((p ⨯₃ q) ⬝ᵥ (p ⨯₃ q))) • (p ⨯₃ q) := by
  have h := dual_cramer3 p q (p ⨯₃ q) m
  rw [hp, hq, zero_smul, zero_smul, zero_add, zero_add] at h
  have htri : p ⬝ᵥ (q ⨯₃ (p ⨯₃ q)) = (p ⨯₃ q) ⬝ᵥ (p ⨯₃ q) := by
    rw [triple_product_permutation, triple_product_permutation]
  rw [htri] at h
  have hn : (p ⨯₃ q) ⬝ᵥ (p ⨯₃ q) ≠ 0 := (dot_self_pos hpq).ne'
  rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- **STEP 0 OF CF2 (section 2): THE PAIR FORM IS POSITIVE DEFINITE.**  The pair `u, v` and
the third vector `w` make a tight triple, and `x`, `y` also complete the pair.  The triples
`u, w, x` and `v, w, y` are tight.  Then `|α u + β v|² > α² + β²` at each nonzero `(α, β)`.
If not, the Gram forms of the three completions make `ζ = α u + β v` orthogonal to `w, x, y`,
with `u ⬝ ζ = α` and `v ⬝ ζ = β`.  Then the gaps of `u, w, x` and `v, w, y` at `ζ` have the
values `-β²` and `-α²`. -/
theorem pair_form_pos {au av aw x y : Fin 3 → ℝ}
    (hH : IsTightGap (lightTripleGap au av aw)) (hx : IsTightGap (lightTripleGap au av x))
    (hy : IsTightGap (lightTripleGap au av y)) (hwx : IsTightGap (lightTripleGap au aw x))
    (hwy : IsTightGap (lightTripleGap av aw y)) {α β : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    α ^ 2 + β ^ 2 < α ^ 2 * (au ⬝ᵥ au) + 2 * α * β * (au ⬝ᵥ av) + β ^ 2 * (av ⬝ᵥ av) := by
  by_contra hle
  push Not at hle
  have gH := (gram_of_isTightGap hH).1
  have gx := (gram_of_isTightGap hx).1
  have gy := (gram_of_isTightGap hy).1
  have e0 : (au ⬝ᵥ au - 1) * α ^ 2 + (av ⬝ᵥ av - 1) * β ^ 2 + 2 * α * β * (au ⬝ᵥ av) = 0 := by
    have := gH α β 0
    nlinarith
  have hzw : α * (au ⬝ᵥ aw) + β * (av ⬝ᵥ aw) = 0 :=
    eq_zero_of_forall_nonneg (C := aw ⬝ᵥ aw - 1) fun s => by
      have := gH α β s
      nlinarith
  have hzx : α * (au ⬝ᵥ x) + β * (av ⬝ᵥ x) = 0 :=
    eq_zero_of_forall_nonneg (C := x ⬝ᵥ x - 1) fun s => by
      have := gx α β s
      nlinarith
  have hzy : α * (au ⬝ᵥ y) + β * (av ⬝ᵥ y) = 0 :=
    eq_zero_of_forall_nonneg (C := y ⬝ᵥ y - 1) fun s => by
      have := gy α β s
      nlinarith
  have hzu : (au ⬝ᵥ au - 1) * α + β * (au ⬝ᵥ av) = 0 :=
    eq_zero_of_forall_nonneg (C := au ⬝ᵥ au - 1) fun s => by
      have := gH (α + s) β 0
      nlinarith
  have hzv : α * (au ⬝ᵥ av) + (av ⬝ᵥ av - 1) * β = 0 :=
    eq_zero_of_forall_nonneg (C := av ⬝ᵥ av - 1) fun s => by
      have := gH α (β + s) 0
      nlinarith
  have hζ : ∀ v : Fin 3 → ℝ, v ⬝ᵥ (α • au + β • av) = α * (v ⬝ᵥ au) + β * (v ⬝ᵥ av) :=
    fun v => by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hu' : au ⬝ᵥ (α • au + β • av) = α := by
    rw [hζ]
    linarith
  have hv' : av ⬝ᵥ (α • au + β • av) = β := by
    rw [hζ, dotProduct_comm av au]
    linarith
  have hw' : aw ⬝ᵥ (α • au + β • av) = 0 := by
    rw [hζ, dotProduct_comm aw au, dotProduct_comm aw av]
    linarith
  have hx' : x ⬝ᵥ (α • au + β • av) = 0 := by
    rw [hζ, dotProduct_comm x au, dotProduct_comm x av]
    linarith
  have hy' : y ⬝ᵥ (α • au + β • av) = 0 := by
    rw [hζ, dotProduct_comm y au, dotProduct_comm y av]
    linarith
  have hζζ : (α • au + β • av) ⬝ᵥ (α • au + β • av) = α ^ 2 + β ^ 2 := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hu', hv', smul_eq_mul, smul_eq_mul]
    ring
  have k₁ := quad_nonneg hwx.1 (α • au + β • av)
  have k₂ := quad_nonneg hwy.1 (α • au + β • av)
  rw [quad_gap, hu', hw', hx', hζζ] at k₁
  rw [quad_gap, hv', hw', hy', hζζ] at k₂
  have hα : α ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
  have hβ : β ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
  rcases hαβ with h | h
  · exact h (pow_eq_zero_iff two_ne_zero |>.mp hα)
  · exact h (pow_eq_zero_iff two_ne_zero |>.mp hβ)

/-- **THE CHAIN STEP (CF2, section 2, STEPS 1 TO 3).**  The pair `u, v` has the three
completions `w, x, y` (the triples `u, v, w`, `u, v, x` and `u, v, y` are tight).  The triples
`u, w, x`, `v, w, y` and `v, x, y` are tight.  Then `y` is a nonzero multiple of
`(v vᵀ + t u uᵀ - 1) (w × x)` for a real `t`.

The proof.  Put `K = u uᵀ + v vᵀ - 1` and `L = K⁻¹` (STEP 0 gives `det K < 0`).  A completion
`z` has `zᵀ L z = -1`, and two completions have `(z₁ᵀ L z₂)² ≥ 1`.  The determinant of the gap
of `v, z₁, z₂` is `det K · p ((c - 1) p - 2 ξ η)` with `p = z₁ᵀ L z₂`, `ξ = uᵀ L z₁`,
`η = uᵀ L z₂` and `c = uᵀ L u > 1` (the apex identity).  So the vector
`B y = (c - 1) L y - 2 (uᵀ L y) L u` is orthogonal to `w` and to `x`, and `B y` is a multiple
of `w × x`.  The matrix `v vᵀ + t u uᵀ - 1` with `t = (c - 1) / (c + 1)` takes `B y` to
`(c - 1) y`.  Real-only: `p ≠ 0` comes from the real form of the gap of `u, v, z₁`. -/
theorem chain_step {au av aw x y : Fin 3 → ℝ}
    (hH : IsTightGap (lightTripleGap au av aw)) (hx : IsTightGap (lightTripleGap au av x))
    (hy : IsTightGap (lightTripleGap au av y)) (hwx : IsTightGap (lightTripleGap au aw x))
    (hwy : IsTightGap (lightTripleGap av aw y)) (hxy : IsTightGap (lightTripleGap av x y)) :
    ∃ s t : ℝ, s ≠ 0 ∧ y = s • ((atomMatrix av + t • atomMatrix au - 1) *ᵥ (aw ⨯₃ x)) := by
  have hpos := fun (α β : ℝ) (h : α ≠ 0 ∨ β ≠ 0) => pair_form_pos hH hx hy hwx hwy h
  have huu : 1 < au ⬝ᵥ au := by
    have := hpos 1 0 (Or.inl one_ne_zero)
    nlinarith
  have hdet2 : 0 < (au ⬝ᵥ au - 1) * (av ⬝ᵥ av - 1) - (au ⬝ᵥ av) ^ 2 := by
    have := hpos (au ⬝ᵥ av) (-(au ⬝ᵥ au - 1))
      (Or.inr (neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt huu))))
    nlinarith
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin 3) (Fin 3) ℝ, K = atomMatrix au + atomMatrix av - 1 :=
    ⟨_, rfl⟩
  have hdetK : K.det ≠ 0 := by
    rw [hK, det_pair_atoms]
    linarith
  have hunit : IsUnit K.det := isUnit_iff_ne_zero.mpr hdetK
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin 3) (Fin 3) ℝ, L = K⁻¹ := ⟨_, rfl⟩
  have hKL : K * L = 1 := by
    rw [hL]
    exact Matrix.mul_nonsing_inv K hunit
  have hKsym : Kᵀ = K := by
    rw [hK]
    simp only [atomMatrix, transpose_sub, transpose_add, transpose_vecMulVec, transpose_one]
  have hLsym : Lᵀ = L := by
    rw [hL, Matrix.transpose_nonsing_inv, hKsym]
  have hadj : K.adjugate = K.det • L := by
    rw [hL, Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hdetK, one_smul]
  have hgapK : ∀ z : Fin 3 → ℝ, lightTripleGap au av z = K + atomMatrix z := fun z => by
    rw [hK]
    simp only [lightTripleGap]
    abel
  -- a completion has the reading `-1`
  have hcomp : ∀ z : Fin 3 → ℝ, IsTightGap (lightTripleGap au av z) →
      z ⬝ᵥ (L *ᵥ z) = -1 := by
    intro z hz
    have h₁ := det_add_atomMatrix_fin_three K z
    rw [← hgapK, hz.2, hadj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h₁
    have h₂ : K.det * (1 + z ⬝ᵥ (L *ᵥ z)) = 0 := by linarith
    have h₃ := (mul_eq_zero.mp h₂).resolve_left hdetK
    linarith
  -- two completions have a reading of square one or more
  have hpair : ∀ z₁ z₂ : Fin 3 → ℝ, IsTightGap (lightTripleGap au av z₁) →
      IsTightGap (lightTripleGap au av z₂) → 1 ≤ (z₁ ⬝ᵥ (L *ᵥ z₂)) ^ 2 := by
    intro z₁ z₂ h₁ h₂
    have k := quad_nonneg h₁.1 (L *ᵥ z₂)
    rw [hgapK, add_mulVec, dotProduct_add, quad_atom, mulVec_mulVec, hKL, one_mulVec,
      dotProduct_comm (L *ᵥ z₂) z₂, hcomp z₂ h₂] at k
    linarith
  -- the apex relation
  have hapex : ∀ z₁ z₂ : Fin 3 → ℝ, IsTightGap (lightTripleGap au av z₁) →
      IsTightGap (lightTripleGap au av z₂) → IsTightGap (lightTripleGap av z₁ z₂) →
      (au ⬝ᵥ (L *ᵥ au) - 1) * (z₁ ⬝ᵥ (L *ᵥ z₂))
        = 2 * (au ⬝ᵥ (L *ᵥ z₁)) * (au ⬝ᵥ (L *ᵥ z₂)) := by
    intro z₁ z₂ h₁ h₂ h₁₂
    have hdet := det_add_three_atoms hKL au z₁ z₂ (-1) 1 1
    have hgap : K + (-1 : ℝ) • atomMatrix au + (1 : ℝ) • atomMatrix z₁
        + (1 : ℝ) • atomMatrix z₂ = lightTripleGap av z₁ z₂ := by
      rw [hK]
      simp only [lightTripleGap, one_smul, neg_one_smul]
      abel
    rw [hgap, h₁₂.2] at hdet
    have hM3 := (mul_eq_zero.mp hdet.symm).resolve_left hdetK
    rw [hcomp z₁ h₁, hcomp z₂ h₂, dot_mulVec_comm hLsym z₁ au, dot_mulVec_comm hLsym z₂ au,
      dot_mulVec_comm hLsym z₂ z₁, det_fin_three] at hM3
    simp only [of_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two,
      tail_cons] at hM3
    have hp := hpair z₁ z₂ h₁ h₂
    have hp0 : z₁ ⬝ᵥ (L *ᵥ z₂) ≠ 0 := by
      intro h0
      rw [h0] at hp
      norm_num at hp
    have key : (z₁ ⬝ᵥ (L *ᵥ z₂)) * ((au ⬝ᵥ (L *ᵥ au) - 1) * (z₁ ⬝ᵥ (L *ᵥ z₂))
        - 2 * (au ⬝ᵥ (L *ᵥ z₁)) * (au ⬝ᵥ (L *ᵥ z₂))) = 0 := by
      linear_combination hM3
    have := (mul_eq_zero.mp key).resolve_left hp0
    linarith
  -- the reading `c = uᵀ L u` is above one
  have hau : au ≠ 0 := by
    intro h0
    apply triple_ne_zero_of_heavy hH.1
    rw [h0, zero_dotProduct]
  have hc1 : 1 < au ⬝ᵥ (L *ᵥ au) := by
    have hKz : K *ᵥ (L *ᵥ au) = au := by rw [mulVec_mulVec, hKL, one_mulVec]
    have hz : L *ᵥ au = (au ⬝ᵥ (L *ᵥ au) - 1) • au + (av ⬝ᵥ (L *ᵥ au)) • av := by
      have h := hKz
      rw [hK, sub_mulVec, add_mulVec, atomMatrix, atomMatrix, vecMulVec_mulVec_eq,
        vecMulVec_mulVec_eq, one_mulVec] at h
      funext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = au ⬝ᵥ (L *ᵥ au) - 1 := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = av ⬝ᵥ (L *ᵥ au) := ⟨_, rfl⟩
    rw [← hα, ← hβ] at hz
    have hzz₁ : (L *ᵥ au) ⬝ᵥ (L *ᵥ au) = α * (α + 1) + β ^ 2 := by
      have hsplit : (L *ᵥ au) ⬝ᵥ (L *ᵥ au) = (L *ᵥ au) ⬝ᵥ (α • au + β • av) := by
        rw [← hz]
      rw [hsplit, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_comm (L *ᵥ au) au, dotProduct_comm (L *ᵥ au) av, ← hβ, smul_eq_mul,
        smul_eq_mul, show au ⬝ᵥ (L *ᵥ au) = α + 1 by linarith]
      ring
    have hzz₂ : (L *ᵥ au) ⬝ᵥ (L *ᵥ au)
        = α ^ 2 * (au ⬝ᵥ au) + 2 * α * β * (au ⬝ᵥ av) + β ^ 2 * (av ⬝ᵥ av) := by
      rw [hz]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_comm av au]
      ring
    by_cases hαβ : α ≠ 0 ∨ β ≠ 0
    · have := hpos α β hαβ
      nlinarith
    · push Not at hαβ
      obtain ⟨hα0, hβ0⟩ := hαβ
      rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hz
      rw [hz, mulVec_zero] at hKz
      exact absurd hKz.symm hau
  -- the vector `B y`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = au ⬝ᵥ (L *ᵥ au) := ⟨_, rfl⟩
  rw [← hc] at hc1 hapex
  obtain ⟨Bv, hBv⟩ : ∃ Bv : Fin 3 → ℝ,
      Bv = (c - 1) • (L *ᵥ y) - (2 * (au ⬝ᵥ (L *ᵥ y))) • (L *ᵥ au) := ⟨_, rfl⟩
  have hBw : Bv ⬝ᵥ aw = 0 := by
    have h := hapex aw y hH hy hwy
    rw [hBv, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (L *ᵥ y) aw, dotProduct_comm (L *ᵥ au) aw, dot_mulVec_comm hLsym aw au]
    linarith
  have hBx : Bv ⬝ᵥ x = 0 := by
    have h := hapex x y hx hy hxy
    rw [hBv, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (L *ᵥ y) x, dotProduct_comm (L *ᵥ au) x, dot_mulVec_comm hLsym x au]
    linarith
  have hcross : aw ⨯₃ x ≠ 0 := by
    intro h0
    apply triple_ne_zero_of_heavy hwx.1
    rw [h0, dotProduct_zero]
  have hBlam := eq_smul_cross_of_orthogonal hcross hBw hBx
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ,
      lam = (Bv ⬝ᵥ (aw ⨯₃ x)) / ((aw ⨯₃ x) ⬝ᵥ (aw ⨯₃ x)) := ⟨_, rfl⟩
  rw [← hlam] at hBlam
  -- the matrix `v vᵀ + t u uᵀ - 1` takes `B y` to `(c - 1) y`
  have hc1' : c + 1 ≠ 0 := by linarith
  have hN : (atomMatrix av + ((c - 1) / (c + 1)) • atomMatrix au - 1) *ᵥ Bv
      = (c - 1) • y := by
    have hsplit : atomMatrix av + ((c - 1) / (c + 1)) • atomMatrix au - 1
        = K - (1 - (c - 1) / (c + 1)) • atomMatrix au := by
      rw [hK, sub_smul, one_smul]
      abel
    have hKB : K *ᵥ Bv = (c - 1) • y - (2 * (au ⬝ᵥ (L *ᵥ y))) • au := by
      rw [hBv, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hKL,
        one_mulVec, one_mulVec]
    have hauB : au ⬝ᵥ Bv = (c - 1) * (au ⬝ᵥ (L *ᵥ y)) - 2 * (au ⬝ᵥ (L *ᵥ y)) * c := by
      rw [hBv, dotProduct_sub, dotProduct_smul, dotProduct_smul, ← hc, smul_eq_mul, smul_eq_mul]
    rw [hsplit, sub_mulVec, hKB, Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq, hauB]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hy0 : y ≠ 0 := by
    intro h0
    apply triple_ne_zero_of_heavy hy.1
    simp [h0]
  have hc0 : c - 1 ≠ 0 := (sub_pos.mpr hc1).ne'
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hBlam
    rw [hBlam, mulVec_zero] at hN
    exact hy0 ((smul_eq_zero.mp hN.symm).resolve_left hc0)
  refine ⟨lam / (c - 1), (c - 1) / (c + 1), div_ne_zero hlam0 hc0, ?_⟩
  rw [hBlam, mulVec_smul] at hN
  calc y = (c - 1)⁻¹ • ((c - 1) • y) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = (c - 1)⁻¹ • (lam • ((atomMatrix av + ((c - 1) / (c + 1)) • atomMatrix au - 1)
          *ᵥ (aw ⨯₃ x))) := by rw [hN]
    _ = (lam / (c - 1)) • ((atomMatrix av + ((c - 1) / (c + 1)) • atomMatrix au - 1)
          *ᵥ (aw ⨯₃ x)) := by rw [smul_smul, ← div_eq_inv_mul]

/-! ### The frame coordinates of the heavy triple -/

/-- The pair map in the frame coordinates: `e_v e_vᵀ + t e_u e_uᵀ - Q`. -/
def pairMap (Q : Matrix (Fin 3) (Fin 3) ℝ) (v u : Fin 3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix (Pi.single v 1) + t • atomMatrix (Pi.single u 1) - Q

/-- The cross product of two images is the transposed adjugate applied to the cross product:
`(H u) × (H v) = adj(H)ᵀ (u × v)`. -/
theorem cross_mulVec (H : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (H *ᵥ u) ⨯₃ (H *ᵥ v) = (H.adjugate)ᵀ *ᵥ (u ⨯₃ v) := by
  funext i
  fin_cases i <;>
    simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The congruence of an atom: `H (e eᵀ) Hᵀ = (H e) (H e)ᵀ`. -/
theorem mul_atom_mul_transpose (H : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → ℝ) :
    H * atomMatrix e * Hᵀ = atomMatrix (H *ᵥ e) := by
  ext i j
  simp [Matrix.mul_apply, atomMatrix, Matrix.vecMulVec_apply, mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

/-- **THE CHANGE TO THE FRAME COORDINATES.**  The matrix `H` has `H Q Hᵀ = 1`.  Then the
ambient pair map of the images of `e_v` and `e_u`, applied to the cross product of two images,
is `det H` times the image of the frame pair map applied to the cross product. -/
theorem transfer {H Q : Matrix (Fin 3) (Fin 3) ℝ} (hHQ : H * Q * Hᵀ = 1) (v u : Fin 3) (t : ℝ)
    (w y : Fin 3 → ℝ) :
    (atomMatrix (H *ᵥ Pi.single v 1) + t • atomMatrix (H *ᵥ Pi.single u 1) - 1)
        *ᵥ ((H *ᵥ w) ⨯₃ (H *ᵥ y))
      = H.det • (H *ᵥ (pairMap Q v u t *ᵥ (w ⨯₃ y))) := by
  have hN : atomMatrix (H *ᵥ Pi.single v 1) + t • atomMatrix (H *ᵥ Pi.single u 1) - 1
      = H * pairMap Q v u t * Hᵀ := by
    rw [pairMap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_atom_mul_transpose, mul_atom_mul_transpose, hHQ]
  have hHA : Hᵀ * (H.adjugate)ᵀ = H.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul,
      Matrix.transpose_one]
  have hstep : (H * pairMap Q v u t * Hᵀ) *ᵥ ((H.adjugate)ᵀ *ᵥ (w ⨯₃ y))
      = H *ᵥ (pairMap Q v u t *ᵥ ((Hᵀ * (H.adjugate)ᵀ) *ᵥ (w ⨯₃ y))) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hN, cross_mulVec, hstep, hHA, Matrix.smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul]

/-- **STEP 4 OF CF2: THE THREE PAIR MAPS HAVE NO REAL EIGENVECTOR WITH A NONZERO
EIGENVALUE.**  The symmetric matrix `Q` has `det (Q - 1) = 0`, and the minor
`(q₀₀ - 1)(q₂₂ - 1) - q₀₂²` is not negative.  Then for all reals `t_A, t_B, t_C` the map
`Λ = N_B [e₁]× N_A [e₀]× N_C [e₂]×` has no real eigenvector with a nonzero eigenvalue.

The proof.  Put `P = Q - 1` and `C = adj P`.  Then
`Λ y = -(α P e₀ + β (P e₂ + (1 - t_C) e₂))` with `α = C₀₀ y₀ + C₀₁ y₁` and `β = C₀₂ y₀`.  With
`C P = det(P) 1 = 0`, an eigenvector gives `μ (α, β) = C₀₂ J (α, β)` with
`J² = -C₁₁ 1`.  So `(μ² + C₀₂² C₁₁) (α, β) = 0`, and `μ² + C₀₂² C₁₁ > 0`.  Then `α = β = 0`
and `μ y = 0`.  Real-only: a real `μ ≠ 0` has `μ² > 0`. -/
theorem false_of_spectral {q00 q01 q02 q11 q12 q22 tA tB tC μ : ℝ} {y : Fin 3 → ℝ}
    (hdet : (q00 - 1) * ((q11 - 1) * (q22 - 1) - q12 ^ 2) - q01 * (q01 * (q22 - 1) - q12 * q02)
      + q02 * (q01 * q12 - (q11 - 1) * q02) = 0)
    (hminor : q02 ^ 2 ≤ (q00 - 1) * (q22 - 1)) (hμ : μ ≠ 0) (hy : y ≠ 0)
    (heig : pairMap !![q00, q01, q02; q01, q11, q12; q02, q12, q22] 0 2 tC *ᵥ
        (Pi.single 1 1 ⨯₃ (pairMap !![q00, q01, q02; q01, q11, q12; q02, q12, q22] 2 1 tB *ᵥ
          (Pi.single 0 1 ⨯₃ (pairMap !![q00, q01, q02; q01, q11, q12; q02, q12, q22] 1 0 tA *ᵥ
            (Pi.single 2 1 ⨯₃ y))))) = μ • y) : False := by
  obtain ⟨al, hal⟩ : ∃ al : ℝ,
      al = ((q11 - 1) * (q22 - 1) - q12 ^ 2) * y 0 + (q02 * q12 - q01 * (q22 - 1)) * y 1 :=
    ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : ℝ, be = (q01 * q12 - q02 * (q11 - 1)) * y 0 := ⟨_, rfl⟩
  have hid : pairMap !![q00, q01, q02; q01, q11, q12; q02, q12, q22] 0 2 tC *ᵥ
        (Pi.single 1 1 ⨯₃ (pairMap !![q00, q01, q02; q01, q11, q12; q02, q12, q22] 2 1 tB *ᵥ
          (Pi.single 0 1 ⨯₃ (pairMap !![q00, q01, q02; q01, q11, q12; q02, q12, q22] 1 0 tA *ᵥ
            (Pi.single 2 1 ⨯₃ y)))))
      = -(al • ![q00 - 1, q01, q02] + be • ![q02, q12, q22 - tC]) := by
    rw [hal, hbe]
    funext i
    fin_cases i <;>
      simp [pairMap, cross_apply, mulVec, dotProduct, Fin.sum_univ_three, atomMatrix,
        Matrix.vecMulVec_apply, Pi.single_apply] <;> ring
  rw [hid] at heig
  have h0 := congrFun heig 0
  have h1 := congrFun heig 1
  have h2 := congrFun heig 2
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero,
    cons_val_one, head_cons, cons_val_two, tail_cons] at h0 h1 h2
  subst hal hbe
  have G1 : μ * (((q11 - 1) * (q22 - 1) - q12 ^ 2) * y 0 + (q02 * q12 - q01 * (q22 - 1)) * y 1)
      - (q01 * q12 - q02 * (q11 - 1)) * (q02 * (((q11 - 1) * (q22 - 1) - q12 ^ 2) * y 0
        + (q02 * q12 - q01 * (q22 - 1)) * y 1)
        + (q22 - 1) * ((q01 * q12 - q02 * (q11 - 1)) * y 0)) = 0 := by
    linear_combination (-((q11 - 1) * (q22 - 1) - q12 ^ 2)) * h0
      + (-(q02 * q12 - q01 * (q22 - 1))) * h1
      + (-(((q11 - 1) * (q22 - 1) - q12 ^ 2) * y 0 + (q02 * q12 - q01 * (q22 - 1)) * y 1)) * hdet
  have G2 : μ * ((q01 * q12 - q02 * (q11 - 1)) * y 0)
      + (q01 * q12 - q02 * (q11 - 1)) * ((q00 - 1) * (((q11 - 1) * (q22 - 1) - q12 ^ 2) * y 0
        + (q02 * q12 - q01 * (q22 - 1)) * y 1)
        + q02 * ((q01 * q12 - q02 * (q11 - 1)) * y 0)) = 0 := by
    linear_combination (-(q01 * q12 - q02 * (q11 - 1))) * h0
  have hpos : 0 < μ ^ 2 + (q01 * q12 - q02 * (q11 - 1)) ^ 2 * ((q00 - 1) * (q22 - 1) - q02 ^ 2) := by
    have hμ2 : 0 < μ ^ 2 := lt_of_le_of_ne (sq_nonneg μ) (Ne.symm (pow_ne_zero 2 hμ))
    have hC : 0 ≤ (q01 * q12 - q02 * (q11 - 1)) ^ 2 * ((q00 - 1) * (q22 - 1) - q02 ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have T : (μ ^ 2 + (q01 * q12 - q02 * (q11 - 1)) ^ 2 * ((q00 - 1) * (q22 - 1) - q02 ^ 2))
      * (((q11 - 1) * (q22 - 1) - q12 ^ 2) * y 0 + (q02 * q12 - q01 * (q22 - 1)) * y 1) = 0 := by
    linear_combination (μ + (q01 * q12 - q02 * (q11 - 1)) * q02) * G1
      + ((q01 * q12 - q02 * (q11 - 1)) * (q22 - 1)) * G2
  have T2 : (μ ^ 2 + (q01 * q12 - q02 * (q11 - 1)) ^ 2 * ((q00 - 1) * (q22 - 1) - q02 ^ 2))
      * ((q01 * q12 - q02 * (q11 - 1)) * y 0) = 0 := by
    linear_combination (μ - (q01 * q12 - q02 * (q11 - 1)) * q02) * G2
      - ((q01 * q12 - q02 * (q11 - 1)) * (q00 - 1)) * G1
  have hα0 := (mul_eq_zero.mp T).resolve_left hpos.ne'
  have hβ0 := (mul_eq_zero.mp T2).resolve_left hpos.ne'
  have y0 : μ * y 0 = 0 := by linear_combination -h0 - (q00 - 1) * hα0 - q02 * hβ0
  have y1 : μ * y 1 = 0 := by linear_combination -h1 - q01 * hα0 - q12 * hβ0
  have y2 : μ * y 2 = 0 := by linear_combination -h2 - q02 * hα0 - (q22 - tC) * hβ0
  apply hy
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp y0).resolve_left hμ
  · exact (mul_eq_zero.mp y1).resolve_left hμ
  · exact (mul_eq_zero.mp y2).resolve_left hμ

/-- The transposed matrix moves across the dot product: `(Hᵀ v) ⬝ u = v ⬝ (H u)`. -/
theorem transpose_mulVec_dotProduct (H : Matrix (Fin 3) (Fin 3) ℝ) (v u : Fin 3 → ℝ) :
    (Hᵀ *ᵥ v) ⬝ᵥ u = v ⬝ᵥ (H *ᵥ u) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

end SpectralChain

open LightAtom TightFour SpectralChain

/-- **LEMMA N10254 (CF2, section 2).**  No six vectors `a₁, …, a₆` of `ℝ³` make the ten
triples `123 124 126 145 146 156 234 236 245 345` tight.

The proof.  Put `A = a₂`, `B = a₄`, `C = a₁` (the heavy triple `124`) and `q_A = a₃`,
`q_B = a₅`, `q_C = a₆`.  The chain step (`Gtz.SpectralChain.chain_step`) at the three pairs of
the heavy triple gives `q_B ∝ N_C (a_C × q_A)`, `q_C ∝ N_A (a_A × q_B)` and
`q_A ∝ N_B (a_B × q_C)`.  In the frame coordinates `H⁻¹ x` of the heavy triple
(`Gtz.SpectralChain.transfer`) the vector `H⁻¹ q_A` is an eigenvector of the map `Λ` with a
nonzero eigenvalue.  This is against `Gtz.SpectralChain.false_of_spectral`, because
`P = (Hᵀ H)⁻¹ - 1` is singular and negative semidefinite.  Real-only. -/
theorem false_of_n10254 {a₁ a₂ a₃ a₄ a₅ a₆ : Fin 3 → ℝ}
    (h123 : IsTightGap (lightTripleGap a₁ a₂ a₃)) (h124 : IsTightGap (lightTripleGap a₁ a₂ a₄))
    (h126 : IsTightGap (lightTripleGap a₁ a₂ a₆)) (h145 : IsTightGap (lightTripleGap a₁ a₄ a₅))
    (h146 : IsTightGap (lightTripleGap a₁ a₄ a₆)) (h156 : IsTightGap (lightTripleGap a₁ a₅ a₆))
    (h234 : IsTightGap (lightTripleGap a₂ a₃ a₄)) (h236 : IsTightGap (lightTripleGap a₂ a₃ a₆))
    (h245 : IsTightGap (lightTripleGap a₂ a₄ a₅)) (h345 : IsTightGap (lightTripleGap a₃ a₄ a₅)) :
    False := by
  -- the three chain steps
  obtain ⟨s₁, tA, hs₁, hB⟩ := chain_step (au := a₂) (av := a₄) (aw := a₁) (x := a₃) (y := a₅)
    (isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h234 (by simp only [lightTripleGap]; abel)) h245
    (isTightGap_of_eq h123 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h145 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h345 (by simp only [lightTripleGap]; abel))
  obtain ⟨s₂, tB, hs₂, hC⟩ := chain_step (au := a₄) (av := a₁) (aw := a₂) (x := a₅) (y := a₆)
    (isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h145 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h146 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h245 (by simp only [lightTripleGap]; abel)) h126 h156
  obtain ⟨s₃, tC, hs₃, hA⟩ := chain_step (au := a₁) (av := a₂) (aw := a₄) (x := a₆) (y := a₃)
    h124 h126 h123 h146
    (isTightGap_of_eq h234 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h236 (by simp only [lightTripleGap]; abel))
  -- the frame of the heavy triple
  have hheavy : IsTightGap (lightTripleGap a₂ a₄ a₁) :=
    isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel)
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin 3) (Fin 3) ℝ, H = (Matrix.of ![a₂, a₄, a₁])ᵀ := ⟨_, rfl⟩
  have he0 : H *ᵥ Pi.single 0 1 = a₂ := by
    rw [hH]
    funext j
    simp [mulVec, dotProduct, Pi.single_apply]
  have he1 : H *ᵥ Pi.single 1 1 = a₄ := by
    rw [hH]
    funext j
    simp [mulVec, dotProduct, Pi.single_apply]
  have he2 : H *ᵥ Pi.single 2 1 = a₁ := by
    rw [hH]
    funext j
    simp [mulVec, dotProduct, Pi.single_apply]
  have hdetH : H.det ≠ 0 := by
    have h := triple_ne_zero_of_heavy hheavy.1
    rw [triple_product_eq_det] at h
    rw [hH, det_transpose]
    exact h
  have hunitH : IsUnit H.det := isUnit_iff_ne_zero.mpr hdetH
  have hunitHt : IsUnit Hᵀ.det := by rwa [det_transpose]
  have hGunit : IsUnit (Hᵀ * H).det := by
    rw [det_mul, det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hdetH hdetH)
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q = (Hᵀ * H)⁻¹ := ⟨_, rfl⟩
  have hHQ : H * Q * Hᵀ = 1 := by
    rw [hQ, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv H hunitH,
      Matrix.one_mul, Matrix.nonsing_inv_mul Hᵀ hunitHt]
  have hQH : Hᵀ * H * Q = 1 := by
    rw [hQ]
    exact Matrix.mul_nonsing_inv _ hGunit
  have hinv : ∀ v : Fin 3 → ℝ, H⁻¹ *ᵥ (H *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul H hunitH, one_mulVec]
  have hback : ∀ v : Fin 3 → ℝ, H *ᵥ (H⁻¹ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv H hunitH, one_mulVec]
  -- the frame coordinates of the three light vectors
  obtain ⟨yA, hyA⟩ : ∃ y : Fin 3 → ℝ, y = H⁻¹ *ᵥ a₃ := ⟨_, rfl⟩
  obtain ⟨yB, hyB⟩ : ∃ y : Fin 3 → ℝ, y = H⁻¹ *ᵥ a₅ := ⟨_, rfl⟩
  obtain ⟨yC, hyC⟩ : ∃ y : Fin 3 → ℝ, y = H⁻¹ *ᵥ a₆ := ⟨_, rfl⟩
  have hHyA : H *ᵥ yA = a₃ := by rw [hyA, hback]
  have hHyB : H *ᵥ yB = a₅ := by rw [hyB, hback]
  have hHyC : H *ᵥ yC = a₆ := by rw [hyC, hback]
  -- the chain in the frame coordinates
  rw [← he1, ← he0, ← he2, ← hHyA, ← hHyB, transfer hHQ] at hB
  rw [← he2, ← he1, ← he0, ← hHyB, ← hHyC, transfer hHQ] at hC
  rw [← he0, ← he2, ← he1, ← hHyC, ← hHyA, transfer hHQ] at hA
  have hB' : yB = (s₁ * H.det) • (pairMap Q 1 0 tA *ᵥ (Pi.single 2 1 ⨯₃ yA)) := by
    have h := congrArg (fun v => H⁻¹ *ᵥ v) hB
    simp only [hinv, mulVec_smul, smul_smul] at h
    exact h
  have hC' : yC = (s₂ * H.det) • (pairMap Q 2 1 tB *ᵥ (Pi.single 0 1 ⨯₃ yB)) := by
    have h := congrArg (fun v => H⁻¹ *ᵥ v) hC
    simp only [hinv, mulVec_smul, smul_smul] at h
    exact h
  have hA' : yA = (s₃ * H.det) • (pairMap Q 0 2 tC *ᵥ (Pi.single 1 1 ⨯₃ yC)) := by
    have h := congrArg (fun v => H⁻¹ *ᵥ v) hA
    simp only [hinv, mulVec_smul, smul_smul] at h
    exact h
  have hcomp : yA = (s₃ * H.det * (s₂ * H.det * (s₁ * H.det))) •
      (pairMap Q 0 2 tC *ᵥ (Pi.single 1 1 ⨯₃ (pairMap Q 2 1 tB *ᵥ
        (Pi.single 0 1 ⨯₃ (pairMap Q 1 0 tA *ᵥ (Pi.single 2 1 ⨯₃ yA)))))) := by
    calc yA = (s₃ * H.det) • (pairMap Q 0 2 tC *ᵥ (Pi.single 1 1 ⨯₃ yC)) := hA'
      _ = (s₃ * H.det) • (pairMap Q 0 2 tC *ᵥ (Pi.single 1 1 ⨯₃ ((s₂ * H.det) •
          (pairMap Q 2 1 tB *ᵥ (Pi.single 0 1 ⨯₃ yB))))) := by rw [hC']
      _ = (s₃ * H.det) • (pairMap Q 0 2 tC *ᵥ (Pi.single 1 1 ⨯₃ ((s₂ * H.det) •
          (pairMap Q 2 1 tB *ᵥ (Pi.single 0 1 ⨯₃ ((s₁ * H.det) •
            (pairMap Q 1 0 tA *ᵥ (Pi.single 2 1 ⨯₃ yA)))))))) := by rw [hB']
      _ = _ := by simp only [map_smul, mulVec_smul, smul_smul, mul_assoc]
  have hk : s₃ * H.det * (s₂ * H.det * (s₁ * H.det)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs₃ hdetH) (mul_ne_zero (mul_ne_zero hs₂ hdetH)
      (mul_ne_zero hs₁ hdetH))
  have heig : pairMap Q 0 2 tC *ᵥ (Pi.single 1 1 ⨯₃ (pairMap Q 2 1 tB *ᵥ
        (Pi.single 0 1 ⨯₃ (pairMap Q 1 0 tA *ᵥ (Pi.single 2 1 ⨯₃ yA)))))
      = (s₃ * H.det * (s₂ * H.det * (s₁ * H.det)))⁻¹ • yA := by
    conv_rhs => rw [hcomp]
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
  -- the entries of the symmetric matrix `Q`
  have hQsym : Qᵀ = Q := by
    rw [hQ, Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h10 : Q 1 0 = Q 0 1 := by simpa using congrFun (congrFun hQsym 0) 1
  have h20 : Q 2 0 = Q 0 2 := by simpa using congrFun (congrFun hQsym 0) 2
  have h21 : Q 2 1 = Q 1 2 := by simpa using congrFun (congrFun hQsym 1) 2
  obtain ⟨q00, hq00⟩ : ∃ r : ℝ, Q 0 0 = r := ⟨_, rfl⟩
  obtain ⟨q01, hq01⟩ : ∃ r : ℝ, Q 0 1 = r := ⟨_, rfl⟩
  obtain ⟨q02, hq02⟩ : ∃ r : ℝ, Q 0 2 = r := ⟨_, rfl⟩
  obtain ⟨q11, hq11⟩ : ∃ r : ℝ, Q 1 1 = r := ⟨_, rfl⟩
  obtain ⟨q12, hq12⟩ : ∃ r : ℝ, Q 1 2 = r := ⟨_, rfl⟩
  obtain ⟨q22, hq22⟩ : ∃ r : ℝ, Q 2 2 = r := ⟨_, rfl⟩
  have hQlit : Q = !![q00, q01, q02; q01, q11, q12; q02, q12, q22] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq02, hq11, hq12, hq22, h10, h20, h21]
  -- the determinant of `Q - 1` is zero
  have hHH : H * Hᵀ - 1 = lightTripleGap a₂ a₄ a₁ := by
    rw [hH, Matrix.transpose_transpose, transpose_mul_self_eq_sum_rows, Fin.sum_univ_three,
      lightTripleGap]
    rfl
  have hdetP : (Q - 1).det = 0 := by
    have h1 : Q - 1 = Q * (1 - Hᵀ * H) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hQ, Matrix.nonsing_inv_mul _ hGunit]
    have h3 : (Hᵀ * H - 1).det = 0 := by
      rw [det_transpose_mul_sub_one_comm H, hHH]
      exact hheavy.2
    have h2 : (1 - Hᵀ * H : Matrix (Fin 3) (Fin 3) ℝ) = -(Hᵀ * H - 1) := by abel
    rw [h1, Matrix.det_mul, h2, Matrix.det_neg, h3, mul_zero, mul_zero]
  have hdet : (q00 - 1) * ((q11 - 1) * (q22 - 1) - q12 ^ 2) - q01 * (q01 * (q22 - 1) - q12 * q02)
      + q02 * (q01 * q12 - (q11 - 1) * q02) = 0 := by
    calc (q00 - 1) * ((q11 - 1) * (q22 - 1) - q12 ^ 2) - q01 * (q01 * (q22 - 1) - q12 * q02)
        + q02 * (q01 * q12 - (q11 - 1) * q02) = (Q - 1).det := by
          rw [hQlit]
          simp [Matrix.det_fin_three]
          ring
      _ = 0 := hdetP
  -- the matrix `1 - Q` is positive semidefinite
  have hpsd : ∀ z : Fin 3 → ℝ, 0 ≤ z ⬝ᵥ ((1 - Q) *ᵥ z) := by
    intro z
    obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, v = H *ᵥ (Q *ᵥ z) := ⟨_, rfl⟩
    have hz : Hᵀ *ᵥ v = z := by
      rw [hv, mulVec_mulVec, mulVec_mulVec, hQH, one_mulVec]
    have e1 : (Hᵀ *ᵥ v) ⬝ᵥ (Hᵀ *ᵥ v) = v ⬝ᵥ ((H * Hᵀ) *ᵥ v) := by
      rw [transpose_mulVec_dotProduct, mulVec_mulVec]
    have e2 : (Hᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ z) = v ⬝ᵥ v := by
      rw [transpose_mulVec_dotProduct, ← hv]
    rw [hz] at e1 e2
    have k := quad_nonneg hheavy.1 v
    rw [← hHH, sub_mulVec, one_mulVec, dotProduct_sub] at k
    rw [sub_mulVec, one_mulVec, dotProduct_sub, e1, e2]
    exact k
  have hminor : q02 ^ 2 ≤ (q00 - 1) * (q22 - 1) := by
    have h := sq_le_mul_of_forall_nonneg (A := 1 - q00) (B := -q02) (C := 1 - q22) fun a b => by
      have k := hpsd ![a, 0, b]
      rw [hQlit] at k
      simp [mulVec, dotProduct, Fin.sum_univ_three] at k
      nlinarith
    nlinarith
  -- the light vector `q_A` is not zero
  have hyA0 : yA ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hHyA
    apply triple_ne_zero_of_heavy h123.1
    rw [← hHyA]
    simp
  rw [hQlit] at heig
  exact false_of_spectral hdet hminor (inv_ne_zero hk) hyA0 heig

/-! ## LEMMA N1037: the apex signs, the sheet and LEMMA LAMBDA -/

namespace N1037

open LightAtom LinkConfig TightFour SpectralChain

/-! ### Determinants of rank-one updates -/

/-- A matrix with a right inverse has a nonzero determinant. -/
theorem det_ne_zero_of_mul_eq_one {K L : Matrix (Fin 3) (Fin 3) ℝ} (h : K * L = 1) :
    K.det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det h
  rw [det_mul, h0, zero_mul, det_one] at h1
  exact zero_ne_one h1

/-- **The determinant of one added atom.**  The matrix `F` has the right inverse `N`.  Then
`det (F + z zᵀ) = det F (1 + zᵀ N z)`. -/
theorem det_add_atom_of_mul {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    (z : Fin 3 → ℝ) : (F + atomMatrix z).det = F.det * (1 + z ⬝ᵥ (N *ᵥ z)) := by
  have h := det_add_three_atoms hFN z 0 0 1 0 0
  have e : F + (1 : ℝ) • atomMatrix z + (0 : ℝ) • atomMatrix 0 + (0 : ℝ) • atomMatrix 0
      = F + atomMatrix z := by
    simp only [one_smul, zero_smul, add_zero]
  rw [e] at h
  rw [h]
  congr 1
  rw [det_fin_three]
  simp only [of_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
  ring

/-- **The determinant of one removed atom.**  `det (F - p pᵀ) = det F (1 - pᵀ N p)`. -/
theorem det_sub_atom_of_mul {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    (p : Fin 3 → ℝ) : (F - atomMatrix p).det = F.det * (1 - p ⬝ᵥ (N *ᵥ p)) := by
  have h := det_add_three_atoms hFN p 0 0 (-1) 0 0
  have e : F + (-1 : ℝ) • atomMatrix p + (0 : ℝ) • atomMatrix 0 + (0 : ℝ) • atomMatrix 0
      = F - atomMatrix p := by
    simp only [neg_one_smul, zero_smul, add_zero]
    abel
  rw [e] at h
  rw [h]
  congr 1
  rw [det_fin_three]
  simp only [of_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
  ring

/-- **The determinant of one replaced atom.**  The matrix `F` has the symmetric right
inverse `N`.  Then `det (F - p pᵀ + x xᵀ) = det F ((1 - pᵀ N p) (1 + xᵀ N x) + (pᵀ N x)²)`. -/
theorem det_sub_add_atom {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (p x : Fin 3 → ℝ) :
    (F - atomMatrix p + atomMatrix x).det
      = F.det * ((1 - p ⬝ᵥ (N *ᵥ p)) * (1 + x ⬝ᵥ (N *ᵥ x)) + (p ⬝ᵥ (N *ᵥ x)) ^ 2) := by
  have h := det_add_three_atoms hFN p x 0 (-1) 1 0
  have e : F + (-1 : ℝ) • atomMatrix p + (1 : ℝ) • atomMatrix x + (0 : ℝ) • atomMatrix 0
      = F - atomMatrix p + atomMatrix x := by
    simp only [neg_one_smul, one_smul, zero_smul, add_zero]
    abel
  rw [e] at h
  rw [h]
  congr 1
  rw [det_fin_three, dot_mulVec_comm hsym x p]
  simp only [of_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
  ring

/-- **The determinant of two removed atoms.**  The matrix `F` has the symmetric right inverse
`N`.  Then `det (F - p pᵀ - q qᵀ) = det F ((1 - pᵀ N p) (1 - qᵀ N q) - (pᵀ N q)²)`.  This is
the Jacobi identity for a `2 × 2` minor of `N`. -/
theorem det_sub_two_atoms {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (p q : Fin 3 → ℝ) :
    (F - atomMatrix p - atomMatrix q).det
      = F.det * ((1 - p ⬝ᵥ (N *ᵥ p)) * (1 - q ⬝ᵥ (N *ᵥ q)) - (p ⬝ᵥ (N *ᵥ q)) ^ 2) := by
  have h := det_add_three_atoms hFN p q 0 (-1) (-1) 0
  have e : F + (-1 : ℝ) • atomMatrix p + (-1 : ℝ) • atomMatrix q + (0 : ℝ) • atomMatrix 0
      = F - atomMatrix p - atomMatrix q := by
    simp only [neg_one_smul, zero_smul, add_zero]
    abel
  rw [e] at h
  rw [h]
  congr 1
  rw [det_fin_three, dot_mulVec_comm hsym q p]
  simp only [of_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
  ring

/-- The determinant of one atom minus the identity is `|a|² - 1`. -/
theorem det_atom_sub_one (a : Fin 3 → ℝ) : (atomMatrix a - 1).det = a ⬝ᵥ a - 1 := by
  simp [det_fin_three, atomMatrix, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
  ring

/-! ### The geometry of a pair with three completions -/

/-- **The inverse of the pair matrix.**  The pair form of `u, v` is positive definite.  Then
`K = u uᵀ + v vᵀ - 1` has a negative determinant and a symmetric inverse `L`, and `|u|, |v| > 1`. -/
theorem pair_setup {au av : Fin 3 → ℝ}
    (hpos : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      α ^ 2 + β ^ 2 < α ^ 2 * (au ⬝ᵥ au) + 2 * α * β * (au ⬝ᵥ av) + β ^ 2 * (av ⬝ᵥ av)) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ, Lᵀ = L ∧ (atomMatrix au + atomMatrix av - 1) * L = 1 ∧
      (atomMatrix au + atomMatrix av - 1).det < 0 ∧ 1 < au ⬝ᵥ au ∧ 1 < av ⬝ᵥ av := by
  have huu : 1 < au ⬝ᵥ au := by
    have := hpos 1 0 (Or.inl one_ne_zero)
    nlinarith
  have hvv : 1 < av ⬝ᵥ av := by
    have := hpos 0 1 (Or.inr one_ne_zero)
    nlinarith
  have hdet2 : 0 < (au ⬝ᵥ au - 1) * (av ⬝ᵥ av - 1) - (au ⬝ᵥ av) ^ 2 := by
    have := hpos (au ⬝ᵥ av) (-(au ⬝ᵥ au - 1))
      (Or.inr (neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt huu))))
    nlinarith
  have hdetK : (atomMatrix au + atomMatrix av - 1).det < 0 := by
    rw [det_pair_atoms]
    linarith
  have hunit : IsUnit (atomMatrix au + atomMatrix av - 1).det :=
    isUnit_iff_ne_zero.mpr hdetK.ne
  have hKsym : (atomMatrix au + atomMatrix av - 1)ᵀ = atomMatrix au + atomMatrix av - 1 := by
    simp only [atomMatrix, transpose_sub, transpose_add, transpose_vecMulVec, transpose_one]
  refine ⟨(atomMatrix au + atomMatrix av - 1)⁻¹, ?_, Matrix.mul_nonsing_inv _ hunit, hdetK,
    huu, hvv⟩
  rw [Matrix.transpose_nonsing_inv, hKsym]

/-- A completion `z` of the pair `u, v` has the reading `zᵀ L z = -1`. -/
theorem pair_comp {au av z : Fin 3 → ℝ} {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hKL : (atomMatrix au + atomMatrix av - 1) * L = 1)
    (hz : (lightTripleGap au av z).det = 0) : z ⬝ᵥ (L *ᵥ z) = -1 := by
  have hdetK := det_ne_zero_of_mul_eq_one hKL
  have h := det_add_atom_of_mul hKL z
  have e : atomMatrix au + atomMatrix av - 1 + atomMatrix z = lightTripleGap au av z := by
    simp only [lightTripleGap]
    abel
  rw [e, hz] at h
  have h₃ := (mul_eq_zero.mp h.symm).resolve_left hdetK
  linarith

/-- Two completions of the pair have a reading of square one or more. -/
theorem pair_sq {au av z₁ z₂ : Fin 3 → ℝ} {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hKL : (atomMatrix au + atomMatrix av - 1) * L = 1)
    (h₁ : IsTightGap (lightTripleGap au av z₁)) (h₂ : IsTightGap (lightTripleGap au av z₂)) :
    1 ≤ (z₁ ⬝ᵥ (L *ᵥ z₂)) ^ 2 := by
  have k := quad_nonneg h₁.1 (L *ᵥ z₂)
  have e : lightTripleGap au av z₁ = atomMatrix au + atomMatrix av - 1 + atomMatrix z₁ := by
    simp only [lightTripleGap]
    abel
  rw [e, add_mulVec, dotProduct_add, quad_atom, mulVec_mulVec, hKL, one_mulVec,
    dotProduct_comm (L *ᵥ z₂) z₂, pair_comp hKL h₂.2] at k
  linarith

/-- **THE APEX RELATION.**  The completions `z₁, z₂` of the pair `u, v` make the tight triple
`v, z₁, z₂` (the apex `v`).  Then `(uᵀ L u - 1) (z₁ᵀ L z₂) = 2 (uᵀ L z₁) (uᵀ L z₂)`. -/
theorem pair_apex {au av z₁ z₂ : Fin 3 → ℝ} {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hKL : (atomMatrix au + atomMatrix av - 1) * L = 1) (hLsym : Lᵀ = L)
    (h₁ : IsTightGap (lightTripleGap au av z₁)) (h₂ : IsTightGap (lightTripleGap au av z₂))
    (h₁₂ : IsTightGap (lightTripleGap av z₁ z₂)) :
    (au ⬝ᵥ (L *ᵥ au) - 1) * (z₁ ⬝ᵥ (L *ᵥ z₂))
      = 2 * (au ⬝ᵥ (L *ᵥ z₁)) * (au ⬝ᵥ (L *ᵥ z₂)) := by
  have hdetK := det_ne_zero_of_mul_eq_one hKL
  have hdet := det_add_three_atoms hKL au z₁ z₂ (-1) 1 1
  have hgap : atomMatrix au + atomMatrix av - 1 + (-1 : ℝ) • atomMatrix au
      + (1 : ℝ) • atomMatrix z₁ + (1 : ℝ) • atomMatrix z₂ = lightTripleGap av z₁ z₂ := by
    simp only [lightTripleGap, one_smul, neg_one_smul]
    abel
  rw [hgap, h₁₂.2] at hdet
  have hM3 := (mul_eq_zero.mp hdet.symm).resolve_left hdetK
  rw [pair_comp hKL h₁.2, pair_comp hKL h₂.2, dot_mulVec_comm hLsym z₁ au,
    dot_mulVec_comm hLsym z₂ au, dot_mulVec_comm hLsym z₂ z₁, det_fin_three] at hM3
  simp only [of_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two,
    tail_cons] at hM3
  have hp := pair_sq hKL h₁ h₂
  have hp0 : z₁ ⬝ᵥ (L *ᵥ z₂) ≠ 0 := by
    intro h0
    rw [h0] at hp
    norm_num at hp
  have key : (z₁ ⬝ᵥ (L *ᵥ z₂)) * ((au ⬝ᵥ (L *ᵥ au) - 1) * (z₁ ⬝ᵥ (L *ᵥ z₂))
      - 2 * (au ⬝ᵥ (L *ᵥ z₁)) * (au ⬝ᵥ (L *ᵥ z₂))) = 0 := by
    linear_combination hM3
  have := (mul_eq_zero.mp key).resolve_left hp0
  linarith

/-- **The reading of `u` is above one.**  With a positive definite pair form,
`uᵀ L u > 1`. -/
theorem one_lt_pair_reading {au av : Fin 3 → ℝ} {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hKL : (atomMatrix au + atomMatrix av - 1) * L = 1)
    (hpos : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      α ^ 2 + β ^ 2 < α ^ 2 * (au ⬝ᵥ au) + 2 * α * β * (au ⬝ᵥ av) + β ^ 2 * (av ⬝ᵥ av)) :
    1 < au ⬝ᵥ (L *ᵥ au) := by
  have huu : 1 < au ⬝ᵥ au := by
    have := hpos 1 0 (Or.inl one_ne_zero)
    nlinarith
  have hau : au ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at huu
    linarith
  have hKz : (atomMatrix au + atomMatrix av - 1) *ᵥ (L *ᵥ au) = au := by
    rw [mulVec_mulVec, hKL, one_mulVec]
  have hz : L *ᵥ au = (au ⬝ᵥ (L *ᵥ au) - 1) • au + (av ⬝ᵥ (L *ᵥ au)) • av := by
    have h := hKz
    rw [sub_mulVec, add_mulVec, atomMatrix, atomMatrix, vecMulVec_mulVec_eq,
      vecMulVec_mulVec_eq, one_mulVec] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = au ⬝ᵥ (L *ᵥ au) - 1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = av ⬝ᵥ (L *ᵥ au) := ⟨_, rfl⟩
  rw [← hα, ← hβ] at hz
  have hzz₁ : (L *ᵥ au) ⬝ᵥ (L *ᵥ au) = α * (α + 1) + β ^ 2 := by
    have hsplit : (L *ᵥ au) ⬝ᵥ (L *ᵥ au) = (L *ᵥ au) ⬝ᵥ (α • au + β • av) := by
      rw [← hz]
    rw [hsplit, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_comm (L *ᵥ au) au, dotProduct_comm (L *ᵥ au) av, ← hβ, smul_eq_mul,
      smul_eq_mul, show au ⬝ᵥ (L *ᵥ au) = α + 1 by linarith]
    ring
  have hzz₂ : (L *ᵥ au) ⬝ᵥ (L *ᵥ au)
      = α ^ 2 * (au ⬝ᵥ au) + 2 * α * β * (au ⬝ᵥ av) + β ^ 2 * (av ⬝ᵥ av) := by
    rw [hz]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm av au]
    ring
  by_cases hαβ : α ≠ 0 ∨ β ≠ 0
  · have := hpos α β hαβ
    nlinarith
  · push Not at hαβ
    obtain ⟨hα0, hβ0⟩ := hαβ
    rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hz
    rw [hz, mulVec_zero] at hKz
    exact absurd hKz.symm hau

/-- **THE SHEET LAW.**  The symmetric matrix `L` has a negative determinant, and three vectors
have the readings `zᵢᵀ L zᵢ = -1` and `(zᵢᵀ L zⱼ)² ≥ 1`.  Then the product of the three cross
readings is `-1` or less.  The Gram matrix of the three vectors for `L` has the determinant
`det L · det Z² ≤ 0`, and this determinant is `-1 + p² + q² + r² + 2 p q r`. -/
theorem sheet_neg {L : Matrix (Fin 3) (Fin 3) ℝ} (hLsym : Lᵀ = L) (hdetL : L.det < 0)
    {z₁ z₂ z₃ : Fin 3 → ℝ} (h₁ : z₁ ⬝ᵥ (L *ᵥ z₁) = -1) (h₂ : z₂ ⬝ᵥ (L *ᵥ z₂) = -1)
    (h₃ : z₃ ⬝ᵥ (L *ᵥ z₃) = -1) (h₁₂ : 1 ≤ (z₁ ⬝ᵥ (L *ᵥ z₂)) ^ 2)
    (h₁₃ : 1 ≤ (z₁ ⬝ᵥ (L *ᵥ z₃)) ^ 2) (h₂₃ : 1 ≤ (z₂ ⬝ᵥ (L *ᵥ z₃)) ^ 2) :
    (z₁ ⬝ᵥ (L *ᵥ z₂)) * (z₁ ⬝ᵥ (L *ᵥ z₃)) * (z₂ ⬝ᵥ (L *ᵥ z₃)) ≤ -1 := by
  have e₂₁ := dot_mulVec_comm hLsym z₂ z₁
  have e₃₁ := dot_mulVec_comm hLsym z₃ z₁
  have e₃₂ := dot_mulVec_comm hLsym z₃ z₂
  have hG : Matrix.of ![z₁, z₂, z₃] * (L * (Matrix.of ![z₁, z₂, z₃])ᵀ)
      = !![-1, z₁ ⬝ᵥ (L *ᵥ z₂), z₁ ⬝ᵥ (L *ᵥ z₃);
          z₁ ⬝ᵥ (L *ᵥ z₂), -1, z₂ ⬝ᵥ (L *ᵥ z₃);
          z₁ ⬝ᵥ (L *ᵥ z₃), z₂ ⬝ᵥ (L *ᵥ z₃), -1] := by
    ext r s
    rw [of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;> simp [h₁, h₂, h₃, e₂₁, e₃₁, e₃₂]
  have hdet := congrArg Matrix.det hG
  rw [det_mul, det_mul, det_transpose, det_sym3] at hdet
  nlinarith [mul_nonneg (neg_nonneg.mpr hdetL.le) (sq_nonneg (Matrix.of ![z₁, z₂, z₃]).det)]

/-! ### STEP 1: the diamond in the link of a center -/

/-- The pivot `|z|² - 1` times the determinant of the gap of `z, x, y` is the link
determinant `αₓ α_y - β²`. -/
theorem sigma_mul_det_gap (z x y : Fin 3 → ℝ) :
    (z ⬝ᵥ z - 1) * (lightTripleGap z x y).det
      = linkExcess z x * linkExcess z y - linkForm z x y ^ 2 := by
  set rows : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![z, x, y] with hrows
  have hsum : rowsᵀ * rows - 1 = lightTripleGap z x y := by
    rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three, lightTripleGap]
    rfl
  have hentry : rows * rowsᵀ - 1 = !![z ⬝ᵥ z - 1, z ⬝ᵥ x, z ⬝ᵥ y; z ⬝ᵥ x, x ⬝ᵥ x - 1, x ⬝ᵥ y;
      z ⬝ᵥ y, x ⬝ᵥ y, y ⬝ᵥ y - 1] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply']
    fin_cases i <;> fin_cases j <;> simp [hrows] <;>
      first
        | rfl
        | exact dotProduct_comm x z
        | exact dotProduct_comm y z
        | exact dotProduct_comm y x
  rw [← hsum, det_transpose_mul_sub_one_comm, hentry, det_sym3]
  simp only [linkExcess, linkForm]
  ring

/-- The link form of a difference `a v - b w` with itself. -/
theorem linkForm_sub_self (z v w : Fin 3 → ℝ) (a b : ℝ) :
    linkForm z (a • v - b • w) (a • v - b • w)
      = a ^ 2 * linkForm z v v - 2 * a * b * linkForm z v w + b ^ 2 * linkForm z w w := by
  simp only [linkForm, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm w v]
  ring

/-- **STEP 1 OF CF2, section 3 (the diamond).**  The center `z` has `|z| > 1`.  The link of
`z` holds the two triangles `w₁ w₃ w₄` and `w₃ w₄ w₅` with the common edge `w₃ w₄`.  Then the
gap of `z, w₁, w₅` has a negative determinant.  The hub signs at `w₃` give
`β₁₄ β₃₅ = β₁₃ β₄₅`.  So `d = β₁₄ w₃ - β₁₃ w₄` is link-orthogonal to `w₁` and `w₅`, with a
positive link form.  The link form has a negative direction
(`Gtz.LinkConfig.exists_comb_linkForm_nonpos`), so it is not positive on the span of `w₁, w₅`.
This gives `β₁₅² > α₁ α₅`.  Real-only. -/
theorem det_neg_of_diamond {z w₁ w₃ w₄ w₅ : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z)
    (h₁₃ : IsTightGap (lightTripleGap z w₁ w₃)) (h₁₄ : IsTightGap (lightTripleGap z w₁ w₄))
    (h₃₄ : IsTightGap (lightTripleGap z w₃ w₄)) (h₃₅ : IsTightGap (lightTripleGap z w₃ w₅))
    (h₄₅ : IsTightGap (lightTripleGap z w₄ w₅)) :
    (lightTripleGap z w₁ w₅).det < 0 := by
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  obtain ⟨ha₁, ha₃, r₁₃⟩ := link_reading hz h₁₃
  obtain ⟨-, ha₄, r₁₄⟩ := link_reading hz h₁₄
  obtain ⟨-, -, r₃₄⟩ := link_reading hz h₃₄
  obtain ⟨-, ha₅, r₃₅⟩ := link_reading hz h₃₅
  obtain ⟨-, -, r₄₅⟩ := link_reading hz h₄₅
  have t₁ := link_triangle hz h₁₃ h₁₄ h₃₄
  have t₂ := link_triangle hz h₃₄ h₃₅ h₄₅
  obtain ⟨n₁₃, n₁₄, -⟩ := ne_zero_of_mul_neg t₁
  obtain ⟨p₁, p₃⟩ := excess_pos_of_ne ha₁ ha₃ r₁₃ n₁₃
  have s₁ := hub_sign p₃ ((mul_comm _ _).trans r₁₃) r₃₄ r₁₄ (lt_of_eq_of_lt (by ring) t₁)
  have s₂ := hub_sign p₃ r₃₄ r₃₅ r₄₅ t₂
  have hcross : linkForm z w₁ w₄ * linkForm z w₃ w₅ = linkForm z w₁ w₃ * linkForm z w₄ w₅ := by
    have h : linkExcess z w₃ * (linkForm z w₁ w₄ * linkForm z w₃ w₅
        - linkForm z w₁ w₃ * linkForm z w₄ w₅) = 0 := by
      linear_combination linkForm z w₃ w₅ * s₁ - linkForm z w₁ w₃ * s₂
    have := (mul_eq_zero.mp h).resolve_left p₃.ne'
    linarith
  have f₁ : linkForm z w₁ (linkForm z w₁ w₄ • w₃ - linkForm z w₁ w₃ • w₄) = 0 := by
    rw [linkForm_comb2_right]
    ring
  have f₅ : linkForm z w₅ (linkForm z w₁ w₄ • w₃ - linkForm z w₁ w₃ • w₄) = 0 := by
    rw [linkForm_comb2_right, linkForm_comm z w₅ w₃, linkForm_comm z w₅ w₄]
    linarith
  have fd : 0 < linkForm z (linkForm z w₁ w₄ • w₃ - linkForm z w₁ w₃ • w₄)
      (linkForm z w₁ w₄ • w₃ - linkForm z w₁ w₃ • w₄) := by
    rw [linkForm_sub_self, linkForm_self_eq z w₃, linkForm_self_eq z w₄]
    have hb : 0 < linkForm z w₁ w₄ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 n₁₄))
    have e : linkForm z w₁ w₄ ^ 2 * (linkExcess z w₃ + (z ⬝ᵥ z - 1))
        - 2 * linkForm z w₁ w₄ * linkForm z w₁ w₃ * linkForm z w₃ w₄
        + linkForm z w₁ w₃ ^ 2 * (linkExcess z w₄ + (z ⬝ᵥ z - 1))
        = linkForm z w₁ w₄ ^ 2 * (3 * linkExcess z w₃ + (z ⬝ᵥ z - 1))
          + linkForm z w₁ w₃ ^ 2 * (linkExcess z w₄ + (z ⬝ᵥ z - 1)) := by
      linear_combination (-2 * linkForm z w₁ w₄) * s₁
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos hb (by linarith))
      (mul_nonneg (sq_nonneg _) (by linarith))
  by_contra hge
  push Not at hge
  have hd := sigma_mul_det_gap z w₁ w₅
  have hge' : 0 ≤ linkExcess z w₁ * linkExcess z w₅ - linkForm z w₁ w₅ ^ 2 := by
    rw [← hd]
    exact mul_nonneg hσ.le hge
  obtain ⟨c₁, c₂, c₃, hc, hneg⟩ :=
    exists_comb_linkForm_nonpos hz w₁ w₅ (linkForm z w₁ w₄ • w₃ - linkForm z w₁ w₃ • w₄)
  rw [linkForm_comb_self, f₁, f₅, linkForm_self_eq z w₁, linkForm_self_eq z w₅] at hneg
  have hQ : 0 ≤ linkExcess z w₁ * c₁ ^ 2 + 2 * linkForm z w₁ w₅ * c₁ * c₂
      + linkExcess z w₅ * c₂ ^ 2 := by
    have h : linkExcess z w₁ * (linkExcess z w₁ * c₁ ^ 2 + 2 * linkForm z w₁ w₅ * c₁ * c₂
        + linkExcess z w₅ * c₂ ^ 2)
        = (linkExcess z w₁ * c₁ + linkForm z w₁ w₅ * c₂) ^ 2
          + c₂ ^ 2 * (linkExcess z w₁ * linkExcess z w₅ - linkForm z w₁ w₅ ^ 2) := by
      ring
    have h' : 0 ≤ linkExcess z w₁ * (linkExcess z w₁ * c₁ ^ 2
        + 2 * linkForm z w₁ w₅ * c₁ * c₂ + linkExcess z w₅ * c₂ ^ 2) := by
      rw [h]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hge')
    exact nonneg_of_mul_nonneg_right h' p₁
  have hD := mul_nonneg fd.le (sq_nonneg c₃)
  rcases hc with h | h | h
  · have hc₁ := lt_of_le_of_ne (sq_nonneg c₁) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [mul_pos hσ hc₁, mul_nonneg hσ.le (sq_nonneg c₂)]
  · have hc₂ := lt_of_le_of_ne (sq_nonneg c₂) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [mul_pos hσ hc₂, mul_nonneg hσ.le (sq_nonneg c₁)]
  · have hc₃ := lt_of_le_of_ne (sq_nonneg c₃) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [mul_pos fd hc₃, mul_nonneg hσ.le (sq_nonneg c₁),
      mul_nonneg hσ.le (sq_nonneg c₂)]

/-! ### STEP 2: LEMMA LAMBDA -/

/-- **THE SHERMAN-MORRISON READING.**  The matrix `A` has the symmetric inverse `N`, and
`A - p pᵀ` has the symmetric inverse `L`.  Then
`(1 - pᵀ N p) aᵀ L x = (1 - pᵀ N p) aᵀ N x + (aᵀ N p) (pᵀ N x)`. -/
theorem sherman_morrison {A N L : Matrix (Fin 3) (Fin 3) ℝ} (hAN : A * N = 1) (hNsym : Nᵀ = N)
    (p : Fin 3 → ℝ) (hKL : (A - atomMatrix p) * L = 1) (hLsym : Lᵀ = L) (a x : Fin 3 → ℝ) :
    (1 - p ⬝ᵥ (N *ᵥ p)) * (a ⬝ᵥ (L *ᵥ x))
      = (1 - p ⬝ᵥ (N *ᵥ p)) * (a ⬝ᵥ (N *ᵥ x)) + (a ⬝ᵥ (N *ᵥ p)) * (p ⬝ᵥ (N *ᵥ x)) := by
  have hLK : L * (A - atomMatrix p) = 1 := mul_eq_one_comm.mp hKL
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ,
      u = (1 - p ⬝ᵥ (N *ᵥ p)) • (N *ᵥ a) + (p ⬝ᵥ (N *ᵥ a)) • (N *ᵥ p) := ⟨_, rfl⟩
  have hAu : A *ᵥ u = (1 - p ⬝ᵥ (N *ᵥ p)) • a + (p ⬝ᵥ (N *ᵥ a)) • p := by
    rw [hu, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hAN,
      one_mulVec, one_mulVec]
  have hpu : p ⬝ᵥ u = p ⬝ᵥ (N *ᵥ a) := by
    rw [hu, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hKu : (A - atomMatrix p) *ᵥ u = (1 - p ⬝ᵥ (N *ᵥ p)) • a := by
    rw [sub_mulVec, hAu, atomMatrix, vecMulVec_mulVec_eq, hpu]
    abel
  have hLu : L *ᵥ ((1 - p ⬝ᵥ (N *ᵥ p)) • a) = u := by
    rw [← hKu, mulVec_mulVec, hLK, one_mulVec]
  have key : x ⬝ᵥ (L *ᵥ ((1 - p ⬝ᵥ (N *ᵥ p)) • a)) = x ⬝ᵥ u := by rw [hLu]
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, dot_mulVec_comm hLsym x a, hu,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dot_mulVec_comm hNsym x a, dot_mulVec_comm hNsym x p, dot_mulVec_comm hNsym p a] at key
  linarith

/-- The real algebra of LEMMA LAMBDA.  The readings obey the three completion relations
`ρᵢ e + mᵢ² = 0`, the two Jacobi relations `nⱼ = D (ρᵢ ρ₅ - Wᵢ²)` with `D < 0 < nⱼ`, and the
two Sherman-Morrison relations.  Then `ℓ₁ ℓ₂ = 0`, or `ℓ₁ ℓ₂` has the sign of `W₁ W₂`. -/
theorem lambda_algebra {D ρ₁ ρ₂ ρ₅ e m₁ m₂ m₅ W₁ W₂ ℓ₁ ℓ₂ n₁ n₂ : ℝ} (hD : D < 0)
    (hρ₅ : 0 < ρ₅) (q₅ : ρ₅ * e + m₅ ^ 2 = 0) (q₁ : ρ₁ * e + m₁ ^ 2 = 0)
    (q₂ : ρ₂ * e + m₂ ^ 2 = 0) (j₁ : n₂ = D * (ρ₁ * ρ₅ - W₁ ^ 2)) (hn₂ : 0 < n₂)
    (j₂ : n₁ = D * (ρ₂ * ρ₅ - W₂ ^ 2)) (hn₁ : 0 < n₁)
    (s₁ : ρ₅ * ℓ₁ = ρ₅ * m₁ + W₁ * m₅) (s₂ : ρ₅ * ℓ₂ = ρ₅ * m₂ + W₂ * m₅) :
    ℓ₁ * ℓ₂ = 0 ∨ 0 < W₁ * W₂ * (ℓ₁ * ℓ₂) := by
  have hE : e ≤ 0 := by nlinarith [sq_nonneg m₅]
  rcases hE.lt_or_eq with hE | hE
  · have hW₁ : ρ₁ * ρ₅ - W₁ ^ 2 < 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul_of_nonpos_left h hD.le]
    have hW₂ : ρ₂ * ρ₅ - W₂ ^ 2 < 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul_of_nonpos_left h hD.le]
    have hX₁ : 0 < (W₁ * m₅) * (ρ₅ * ℓ₁) := by
      have hd : 0 < (W₁ * m₅) ^ 2 - (ρ₅ * m₁) ^ 2 := by
        have h : (W₁ * m₅) ^ 2 - (ρ₅ * m₁) ^ 2 = ρ₅ * (-e) * (W₁ ^ 2 - ρ₁ * ρ₅) := by
          linear_combination W₁ ^ 2 * q₅ - ρ₅ ^ 2 * q₁
        rw [h]
        exact mul_pos (mul_pos hρ₅ (by linarith)) (by linarith)
      have h2 : 2 * (W₁ * m₅) * (ρ₅ * ℓ₁) = (ρ₅ * ℓ₁) ^ 2 + ((W₁ * m₅) ^ 2 - (ρ₅ * m₁) ^ 2) := by
        linear_combination (-(ρ₅ * ℓ₁ - W₁ * m₅ + ρ₅ * m₁)) * s₁
      nlinarith [sq_nonneg (ρ₅ * ℓ₁)]
    have hX₂ : 0 < (W₂ * m₅) * (ρ₅ * ℓ₂) := by
      have hd : 0 < (W₂ * m₅) ^ 2 - (ρ₅ * m₂) ^ 2 := by
        have h : (W₂ * m₅) ^ 2 - (ρ₅ * m₂) ^ 2 = ρ₅ * (-e) * (W₂ ^ 2 - ρ₂ * ρ₅) := by
          linear_combination W₂ ^ 2 * q₅ - ρ₅ ^ 2 * q₂
        rw [h]
        exact mul_pos (mul_pos hρ₅ (by linarith)) (by linarith)
      have h2 : 2 * (W₂ * m₅) * (ρ₅ * ℓ₂) = (ρ₅ * ℓ₂) ^ 2 + ((W₂ * m₅) ^ 2 - (ρ₅ * m₂) ^ 2) := by
        linear_combination (-(ρ₅ * ℓ₂ - W₂ * m₅ + ρ₅ * m₂)) * s₂
      nlinarith [sq_nonneg (ρ₅ * ℓ₂)]
    right
    have hprod := mul_pos hX₁ hX₂
    have e' : (W₁ * m₅) * (ρ₅ * ℓ₁) * ((W₂ * m₅) * (ρ₅ * ℓ₂))
        = (m₅ * ρ₅) ^ 2 * (W₁ * W₂ * (ℓ₁ * ℓ₂)) := by ring
    rw [e'] at hprod
    exact pos_of_mul_pos_right hprod (sq_nonneg _)
  · left
    rw [hE, mul_zero, zero_add] at q₅ q₁
    have hm₅ : m₅ = 0 := pow_eq_zero_iff two_ne_zero |>.mp q₅
    have hm₁ : m₁ = 0 := pow_eq_zero_iff two_ne_zero |>.mp q₁
    have hℓ₁ : ℓ₁ = 0 := by
      have h : ρ₅ * ℓ₁ = 0 := by rw [s₁, hm₁, hm₅]; ring
      exact (mul_eq_zero.mp h).resolve_left hρ₅.ne'
    rw [hℓ₁, zero_mul]

/-- **LEMMA LAMBDA (CF2, section 3, STEP 2).**  The gap `A` of `a₁, a₂, a₅` has a negative
determinant, with the inverse `N`.  The pair matrix `K = A - a₅ a₅ᵀ` of `a₁, a₂` has a
negative determinant, with the inverse `L`.  The vector `x` completes the three pairs of
`a₁, a₂, a₅`.  Then `(a₁ᵀ L x) (a₂ᵀ L x)` is zero or has the sign of `W₁₅ W₂₅`, with
`Wᵢ₅ = aᵢᵀ N a₅`.  So the sign is the same for each such `x`.  Real-only. -/
theorem lambda_sign {a₁ a₂ a₅ x : Fin 3 → ℝ} {N L : Matrix (Fin 3) (Fin 3) ℝ}
    (hAN : lightTripleGap a₁ a₂ a₅ * N = 1) (hNsym : Nᵀ = N)
    (hKL : (atomMatrix a₁ + atomMatrix a₂ - 1) * L = 1) (hLsym : Lᵀ = L)
    (hdetA : (lightTripleGap a₁ a₂ a₅).det < 0)
    (hdetK : (atomMatrix a₁ + atomMatrix a₂ - 1).det < 0)
    (h₁ : 1 < a₁ ⬝ᵥ a₁) (h₂ : 1 < a₂ ⬝ᵥ a₂)
    (hx₁₂ : (lightTripleGap a₁ a₂ x).det = 0) (hx₁₅ : (lightTripleGap a₁ a₅ x).det = 0)
    (hx₂₅ : (lightTripleGap a₂ a₅ x).det = 0) :
    (a₁ ⬝ᵥ (L *ᵥ x)) * (a₂ ⬝ᵥ (L *ᵥ x)) = 0 ∨
      0 < (a₁ ⬝ᵥ (N *ᵥ a₅)) * (a₂ ⬝ᵥ (N *ᵥ a₅)) * ((a₁ ⬝ᵥ (L *ᵥ x)) * (a₂ ⬝ᵥ (L *ᵥ x))) := by
  have eK : lightTripleGap a₁ a₂ a₅ - atomMatrix a₅ = atomMatrix a₁ + atomMatrix a₂ - 1 := by
    simp only [lightTripleGap]
    abel
  have hKL' : (lightTripleGap a₁ a₂ a₅ - atomMatrix a₅) * L = 1 := by
    rw [eK]
    exact hKL
  -- the three completions
  have c₅ := det_sub_add_atom hAN hNsym a₅ x
  have c₁ := det_sub_add_atom hAN hNsym a₁ x
  have c₂ := det_sub_add_atom hAN hNsym a₂ x
  rw [show lightTripleGap a₁ a₂ a₅ - atomMatrix a₅ + atomMatrix x = lightTripleGap a₁ a₂ x by
    simp only [lightTripleGap]; abel, hx₁₂] at c₅
  rw [show lightTripleGap a₁ a₂ a₅ - atomMatrix a₁ + atomMatrix x = lightTripleGap a₂ a₅ x by
    simp only [lightTripleGap]; abel, hx₂₅] at c₁
  rw [show lightTripleGap a₁ a₂ a₅ - atomMatrix a₂ + atomMatrix x = lightTripleGap a₁ a₅ x by
    simp only [lightTripleGap]; abel, hx₁₅] at c₂
  have q₅ := (mul_eq_zero.mp c₅.symm).resolve_left hdetA.ne
  have q₁ := (mul_eq_zero.mp c₁.symm).resolve_left hdetA.ne
  have q₂ := (mul_eq_zero.mp c₂.symm).resolve_left hdetA.ne
  -- the pivot of `a₅`
  have dK := det_sub_atom_of_mul hAN a₅
  rw [eK] at dK
  have hρ₅ : 0 < 1 - a₅ ⬝ᵥ (N *ᵥ a₅) := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonpos_left h hdetA.le]
  -- the Jacobi relations
  have j₁ := det_sub_two_atoms hAN hNsym a₁ a₅
  rw [show lightTripleGap a₁ a₂ a₅ - atomMatrix a₁ - atomMatrix a₅ = atomMatrix a₂ - 1 by
    simp only [lightTripleGap]; abel, det_atom_sub_one] at j₁
  have j₂ := det_sub_two_atoms hAN hNsym a₂ a₅
  rw [show lightTripleGap a₁ a₂ a₅ - atomMatrix a₂ - atomMatrix a₅ = atomMatrix a₁ - 1 by
    simp only [lightTripleGap]; abel, det_atom_sub_one] at j₂
  -- the Sherman-Morrison relations
  have s₁ := sherman_morrison hAN hNsym a₅ hKL' hLsym a₁ x
  have s₂ := sherman_morrison hAN hNsym a₅ hKL' hLsym a₂ x
  exact lambda_algebra hdetA hρ₅ q₅ q₁ q₂ j₁ (by linarith) j₂ (by linarith) s₁ s₂

end N1037

open N1037 in
/-- **LEMMA N1037 (CF2, section 3).**  No six vectors `a₁, …, a₆` of `ℝ³` make the ten
triples `123 124 126 135 136 145 146 234 235 245` tight.

The proof.  The pair `a₁, a₂` has the completions `a₃, a₄, a₆`, and its pair form is positive
definite (STEP 0).  Put `L = (a₁ a₁ᵀ + a₂ a₂ᵀ - 1)⁻¹` and `Lᵢⱼ = aᵢᵀ L aⱼ`.  The apex relations
of the tight triples `234`, `136` and `146` give
`(L₁₁ - 1) L₃₄ = 2 L₁₃ L₁₄`, `(L₂₂ - 1) L₃₆ = 2 L₂₃ L₂₆` and `(L₂₂ - 1) L₄₆ = 2 L₂₄ L₂₆`,
with `L₁₁, L₂₂ > 1`.  The sheet law gives `L₃₄ L₃₆ L₄₆ ≤ -1`.  So `L₁₃ L₂₃ L₁₄ L₂₄ < 0`.
The diamond of the link of `a₂` gives a negative determinant of the gap of `a₁, a₂, a₅`
(STEP 1), and LEMMA LAMBDA at `a₃` and `a₄` gives `L₁₃ L₂₃ L₁₄ L₂₄ ≥ 0`.  Real-only. -/
theorem false_of_n1037 {a₁ a₂ a₃ a₄ a₅ a₆ : Fin 3 → ℝ}
    (h123 : IsTightGap (lightTripleGap a₁ a₂ a₃)) (h124 : IsTightGap (lightTripleGap a₁ a₂ a₄))
    (h126 : IsTightGap (lightTripleGap a₁ a₂ a₆)) (h135 : IsTightGap (lightTripleGap a₁ a₃ a₅))
    (h136 : IsTightGap (lightTripleGap a₁ a₃ a₆)) (h145 : IsTightGap (lightTripleGap a₁ a₄ a₅))
    (h146 : IsTightGap (lightTripleGap a₁ a₄ a₆)) (h234 : IsTightGap (lightTripleGap a₂ a₃ a₄))
    (h235 : IsTightGap (lightTripleGap a₂ a₃ a₅)) (h245 : IsTightGap (lightTripleGap a₂ a₄ a₅)) :
    False := by
  -- STEP 0 at the pair `a₁, a₂`
  have hpos := fun (α β : ℝ) (h : α ≠ 0 ∨ β ≠ 0) =>
    SpectralChain.pair_form_pos (au := a₁) (av := a₂) (aw := a₃) (x := a₆) (y := a₄)
      h123 h126 h124 h136 h234 h
  have hpos' : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      α ^ 2 + β ^ 2 < α ^ 2 * (a₂ ⬝ᵥ a₂) + 2 * α * β * (a₂ ⬝ᵥ a₁) + β ^ 2 * (a₁ ⬝ᵥ a₁) :=
    fun α β h => by
      have := hpos β α h.symm
      rw [dotProduct_comm a₂ a₁]
      linarith
  obtain ⟨L, hLsym, hKL, hdetK, h₁, h₂⟩ := pair_setup hpos
  have hKL' : (atomMatrix a₂ + atomMatrix a₁ - 1) * L = 1 := by
    rw [add_comm (atomMatrix a₂)]
    exact hKL
  have hc₁ := one_lt_pair_reading hKL hpos
  have hc₂ := one_lt_pair_reading hKL' hpos'
  have t213 : IsTightGap (lightTripleGap a₂ a₁ a₃) :=
    TightFour.isTightGap_of_eq h123 (by simp only [lightTripleGap]; abel)
  have t214 : IsTightGap (lightTripleGap a₂ a₁ a₄) :=
    TightFour.isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel)
  have t216 : IsTightGap (lightTripleGap a₂ a₁ a₆) :=
    TightFour.isTightGap_of_eq h126 (by simp only [lightTripleGap]; abel)
  -- the apex relations
  have e34 := pair_apex hKL hLsym h123 h124 h234
  have e36 := pair_apex hKL' hLsym t213 t216 h136
  have e46 := pair_apex hKL' hLsym t214 t216 h146
  -- the sheet law
  have hdetL : L.det < 0 := by
    have h := congrArg Matrix.det hKL
    rw [det_mul, det_one] at h
    by_contra hL
    push Not at hL
    nlinarith [mul_le_mul_of_nonpos_left hL hdetK.le]
  have hsheet := sheet_neg hLsym hdetL (pair_comp hKL h123.2) (pair_comp hKL h124.2)
    (pair_comp hKL h126.2) (pair_sq hKL h123 h124) (pair_sq hKL h123 h126)
    (pair_sq hKL h124 h126)
  -- STEP 1: the diamond in the link of `a₂`
  have hdia := det_neg_of_diamond (z := a₂) (w₁ := a₁) (w₃ := a₃) (w₄ := a₄) (w₅ := a₅) h₂
    t213 t214 h234 h235 h245
  have hdetA : (lightTripleGap a₁ a₂ a₅).det < 0 := by
    have e : lightTripleGap a₂ a₁ a₅ = lightTripleGap a₁ a₂ a₅ := by
      simp only [lightTripleGap]
      abel
    rwa [e] at hdia
  have hunitA : IsUnit (lightTripleGap a₁ a₂ a₅).det := isUnit_iff_ne_zero.mpr hdetA.ne
  have hAN : lightTripleGap a₁ a₂ a₅ * (lightTripleGap a₁ a₂ a₅)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunitA
  have hNsym : ((lightTripleGap a₁ a₂ a₅)⁻¹)ᵀ = (lightTripleGap a₁ a₂ a₅)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gap_transpose]
  -- STEP 2: LEMMA LAMBDA at `a₃` and `a₄`
  have l₃ := lambda_sign hAN hNsym hKL hLsym hdetA hdetK h₁ h₂ h123.2
    (TightFour.isTightGap_of_eq h135 (by simp only [lightTripleGap]; abel)).2
    (TightFour.isTightGap_of_eq h235 (by simp only [lightTripleGap]; abel)).2
  have l₄ := lambda_sign hAN hNsym hKL hLsym hdetA hdetK h₁ h₂ h124.2
    (TightFour.isTightGap_of_eq h145 (by simp only [lightTripleGap]; abel)).2
    (TightFour.isTightGap_of_eq h245 (by simp only [lightTripleGap]; abel)).2
  have hS : 0 ≤ ((a₁ ⬝ᵥ (L *ᵥ a₃)) * (a₂ ⬝ᵥ (L *ᵥ a₃)))
      * ((a₁ ⬝ᵥ (L *ᵥ a₄)) * (a₂ ⬝ᵥ (L *ᵥ a₄))) := by
    rcases l₃ with h | h
    · rw [h, zero_mul]
    rcases l₄ with h' | h'
    · rw [h', mul_zero]
    have hp := mul_pos h h'
    have e : (a₁ ⬝ᵥ ((lightTripleGap a₁ a₂ a₅)⁻¹ *ᵥ a₅))
          * (a₂ ⬝ᵥ ((lightTripleGap a₁ a₂ a₅)⁻¹ *ᵥ a₅))
          * ((a₁ ⬝ᵥ (L *ᵥ a₃)) * (a₂ ⬝ᵥ (L *ᵥ a₃)))
        * ((a₁ ⬝ᵥ ((lightTripleGap a₁ a₂ a₅)⁻¹ *ᵥ a₅))
          * (a₂ ⬝ᵥ ((lightTripleGap a₁ a₂ a₅)⁻¹ *ᵥ a₅))
          * ((a₁ ⬝ᵥ (L *ᵥ a₄)) * (a₂ ⬝ᵥ (L *ᵥ a₄))))
        = ((a₁ ⬝ᵥ ((lightTripleGap a₁ a₂ a₅)⁻¹ *ᵥ a₅))
          * (a₂ ⬝ᵥ ((lightTripleGap a₁ a₂ a₅)⁻¹ *ᵥ a₅))) ^ 2
          * (((a₁ ⬝ᵥ (L *ᵥ a₃)) * (a₂ ⬝ᵥ (L *ᵥ a₃)))
            * ((a₁ ⬝ᵥ (L *ᵥ a₄)) * (a₂ ⬝ᵥ (L *ᵥ a₄)))) := by ring
    rw [e] at hp
    exact (pos_of_mul_pos_right hp (sq_nonneg _)).le
  -- the contradiction
  have hprod : ((a₁ ⬝ᵥ (L *ᵥ a₁) - 1) * (a₃ ⬝ᵥ (L *ᵥ a₄)))
      * ((a₂ ⬝ᵥ (L *ᵥ a₂) - 1) * (a₃ ⬝ᵥ (L *ᵥ a₆)))
      * ((a₂ ⬝ᵥ (L *ᵥ a₂) - 1) * (a₄ ⬝ᵥ (L *ᵥ a₆)))
      = (2 * (a₁ ⬝ᵥ (L *ᵥ a₃)) * (a₁ ⬝ᵥ (L *ᵥ a₄)))
        * (2 * (a₂ ⬝ᵥ (L *ᵥ a₃)) * (a₂ ⬝ᵥ (L *ᵥ a₆)))
        * (2 * (a₂ ⬝ᵥ (L *ᵥ a₄)) * (a₂ ⬝ᵥ (L *ᵥ a₆))) := by
    rw [e34, e36, e46]
  have hk : 0 < (a₁ ⬝ᵥ (L *ᵥ a₁) - 1) * (a₂ ⬝ᵥ (L *ᵥ a₂) - 1) ^ 2 :=
    mul_pos (sub_pos.mpr hc₁) (pow_pos (sub_pos.mpr hc₂) 2)
  have hL : ((a₁ ⬝ᵥ (L *ᵥ a₁) - 1) * (a₃ ⬝ᵥ (L *ᵥ a₄)))
      * ((a₂ ⬝ᵥ (L *ᵥ a₂) - 1) * (a₃ ⬝ᵥ (L *ᵥ a₆)))
      * ((a₂ ⬝ᵥ (L *ᵥ a₂) - 1) * (a₄ ⬝ᵥ (L *ᵥ a₆)))
      = ((a₁ ⬝ᵥ (L *ᵥ a₁) - 1) * (a₂ ⬝ᵥ (L *ᵥ a₂) - 1) ^ 2)
        * ((a₃ ⬝ᵥ (L *ᵥ a₄)) * (a₃ ⬝ᵥ (L *ᵥ a₆)) * (a₄ ⬝ᵥ (L *ᵥ a₆))) := by ring
  have hR : (2 * (a₁ ⬝ᵥ (L *ᵥ a₃)) * (a₁ ⬝ᵥ (L *ᵥ a₄)))
        * (2 * (a₂ ⬝ᵥ (L *ᵥ a₃)) * (a₂ ⬝ᵥ (L *ᵥ a₆)))
        * (2 * (a₂ ⬝ᵥ (L *ᵥ a₄)) * (a₂ ⬝ᵥ (L *ᵥ a₆)))
      = 8 * (a₂ ⬝ᵥ (L *ᵥ a₆)) ^ 2 * (((a₁ ⬝ᵥ (L *ᵥ a₃)) * (a₂ ⬝ᵥ (L *ᵥ a₃)))
        * ((a₁ ⬝ᵥ (L *ᵥ a₄)) * (a₂ ⬝ᵥ (L *ᵥ a₄)))) := by ring
  rw [hL, hR] at hprod
  have hRnn : 0 ≤ 8 * (a₂ ⬝ᵥ (L *ᵥ a₆)) ^ 2 * (((a₁ ⬝ᵥ (L *ᵥ a₃)) * (a₂ ⬝ᵥ (L *ᵥ a₃)))
        * ((a₁ ⬝ᵥ (L *ᵥ a₄)) * (a₂ ⬝ᵥ (L *ᵥ a₄)))) :=
    mul_nonneg (by positivity) hS
  have hneg := mul_le_mul_of_nonneg_left hsheet hk.le
  linarith

open TightFour

/-! ## The crux form -/

/-- **NO TRIPLE OF A CRUX HAS A POSITIVE DEFINITE SCALED GAP.**  Each triple `C` of distinct
labels has the block value `λ_min(W[C]) ≤ v` (`Gtz.lambdaMinMat_gap_submatrix_le_chartObjective`).
A unit eigenvector `u` of the block gives `uᵀ (W[C] - v 1) u ≤ 0`.  The congruence by
`diag (1 / √(t_c + v))` of `Gtz.SixThreeCrux.isTightGap_cruxScaledAtom` takes the block
`W[C] - v 1` to the Gram gap of the scaled atoms.  The square transpose flip and the probe
`diag (√(t_c + v)) u` then show that the scaled gap is not positive definite. -/
theorem SixThreeCrux.not_posDef_cruxScaledGap (crux : SixThreeCrux) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (lightTripleGap (cruxScaledAtom crux x) (cruxScaledAtom crux y)
      (cruxScaledAtom crux z)).PosDef := by
  intro hPD
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hpos : ∀ atomIndex, 0 < crux.design.weight atomIndex
      + chartObjective (chartPointOfDesign crux.design) :=
    fun atomIndex => crux.weight_add_value_pos hdata atomIndex
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hceil := lambdaMinMat_gap_submatrix_le_chartObjective (chartPointOfDesign crux.design)
    hcard
  rw [chartGapRaw_chartConfig] at hceil
  have hinj := LightAtom.vec3_injective hxy hxz hyz
  have hrange : Set.range (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hcard)
      = Set.range (![x, y, z] : Fin 3 → Fin 6) := by
    rw [Finset.range_orderEmbOfFin, LightAtom.range_vec3]
  have hvalue : lambdaMinMat ((chartPointGap (chartPointOfDesign crux.design)).submatrix
      ![x, y, z] ![x, y, z]) ≤ chartObjective (chartPointOfDesign crux.design) := by
    rw [← lambdaMinMat_submatrix_eq_of_range_eq _ _ _
      (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hcard).injective hinj hrange]
    exact hceil
  have hsym : ((chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
      ![x, y, z])ᵀ = (chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
      ![x, y, z] := by
    rw [Matrix.transpose_submatrix, chartPointGap_transpose]
  have hherm : ((chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
      ![x, y, z]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
  obtain ⟨eigenVec, hunit, heigen⟩ := exists_unit_eigenvector_lambdaMinMat _ hherm
  have hchart : (chartPointOfDesign crux.design).chart = projectionOfDesign crux.design := rfl
  have hweight : (chartPointOfDesign crux.design).weight = crux.design.weight := rfl
  set value := chartObjective (chartPointOfDesign crux.design) with hvalueDef
  set rows : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i coord => cruxScaledAtom crux (![x, y, z] i) coord with hrows
  set scale : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal fun i => (Real.sqrt (crux.design.weight (![x, y, z] i) + value))⁻¹
    with hscale
  have hcongr : rows * rowsᵀ - 1
      = scale * ((chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
          ![x, y, z] - value • 1) * scaleᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hscale, Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hσ := Real.mul_self_sqrt (hpos (![x, y, z] i)).le
    have hσne : Real.sqrt (crux.design.weight (![x, y, z] i) + value) ≠ 0 :=
      (Real.sqrt_pos.mpr (hpos (![x, y, z] i))).ne'
    have hu := mul_inv_cancel₀ hσne
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.transpose_apply, hrows,
        Matrix.of_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, chartPointGap,
        hchart, hweight, Matrix.diagonal_apply_eq, projectionOfDesign_apply,
        cruxScaledAtom, Pi.smul_apply, dotProduct, Fin.sum_univ_three]
      rw [← hvalueDef]
      linear_combination (Real.sqrt (crux.design.weight (![x, y, z] i) + value)
          * (Real.sqrt (crux.design.weight (![x, y, z] i) + value))⁻¹ + 1) * hu
        - (Real.sqrt (crux.design.weight (![x, y, z] i) + value))⁻¹ ^ 2 * hσ
    · have hpick : ![x, y, z] i ≠ ![x, y, z] j := fun h => hij (hinj h)
      simp only [Matrix.sub_apply, Matrix.transpose_apply, hrows,
        Matrix.of_apply, Matrix.one_apply_ne hij,
        Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, chartPointGap,
        hchart, hweight, Matrix.diagonal_apply_ne _ hpick, projectionOfDesign_apply,
        cruxScaledAtom, Pi.smul_apply, dotProduct, Fin.sum_univ_three]
      rw [← hvalueDef]
      ring
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hcongr
  have hsum : rowsᵀ * rows - 1
      = lightTripleGap (cruxScaledAtom crux x) (cruxScaledAtom crux y)
          (cruxScaledAtom crux z) := by
    rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three, lightTripleGap]
    rfl
  have hKpsd : (rows * rowsᵀ - 1).PosSemidef := by
    apply (posSemidef_transpose_mul_sub_one_comm rows).mp
    rw [hsum]
    exact hPD.posSemidef
  have hKdet : (rows * rowsᵀ - 1).det ≠ 0 := by
    rw [← det_transpose_mul_sub_one_comm, hsum]
    exact hPD.det_pos.ne'
  have hKpd : (rows * rowsᵀ - 1).PosDef := hKpsd.posDef_iff_det_ne_zero.mpr hKdet
  obtain ⟨probe, hprobe⟩ : ∃ probe : Fin 3 → ℝ, probe
      = fun i => Real.sqrt (crux.design.weight (![x, y, z] i) + value) * eigenVec i :=
    ⟨_, rfl⟩
  have hback : scaleᵀ *ᵥ probe = eigenVec := by
    rw [hscale, Matrix.diagonal_transpose]
    funext i
    rw [mulVec_diagonal, hprobe]
    have hσne : Real.sqrt (crux.design.weight (![x, y, z] i) + value) ≠ 0 :=
      (Real.sqrt_pos.mpr (hpos (![x, y, z] i))).ne'
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hσne, one_mul]
  have hprobe0 : probe ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hback
    rw [← hback, dotProduct_zero] at hunit
    exact zero_ne_one hunit
  have hform : probe ⬝ᵥ ((rows * rowsᵀ - 1) *ᵥ probe)
      = eigenVec ⬝ᵥ (((chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
          ![x, y, z] - value • 1) *ᵥ eigenVec) := by
    rw [hcongr, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hback]
  have heig : (chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z] ![x, y, z]
      *ᵥ eigenVec = lambdaMinMat ((chartPointGap (chartPointOfDesign crux.design)).submatrix
        ![x, y, z] ![x, y, z]) • eigenVec := funext fun i => by
    rw [heigen i, Pi.smul_apply, smul_eq_mul]
  have hlow : eigenVec ⬝ᵥ (((chartPointGap (chartPointOfDesign crux.design)).submatrix
      ![x, y, z] ![x, y, z] - value • 1) *ᵥ eigenVec) ≤ 0 := by
    rw [sub_mulVec, heig, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, hunit, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    linarith
  have hposForm := hKpd.dotProduct_mulVec_pos hprobe0
  rw [star_trivial, hform] at hposForm
  linarith

/-- **THE SCALED PARSEVAL IDENTITY AT A CRUX.**  The weights `s_c = t_c + v` and the scaled
atoms `a_c = √(t_c / (t_c + v)) g_c` have `Σ s_c a_c a_cᵀ = Σ t_c g_c g_cᵀ = 1`. -/
theorem SixThreeCrux.sum_smul_atomMatrix_cruxScaledAtom (crux : SixThreeCrux) :
    ∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) •
      atomMatrix (cruxScaledAtom crux c) = 1 := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  rw [← crux.design.isParseval]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp := crux.weight_add_value_pos hdata c
  have ht := crux.design.weight_pos c
  have key : (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      * (Real.sqrt (crux.design.weight c)
          / Real.sqrt (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
        * (Real.sqrt (crux.design.weight c)
          / Real.sqrt (crux.design.weight c
            + chartObjective (chartPointOfDesign crux.design))))
      = crux.design.weight c := by
    rw [div_mul_div_comm, Real.mul_self_sqrt ht.le, Real.mul_self_sqrt hp.le]
    field_simp
  rw [cruxScaledAtom, atomMatrix, atomMatrix, smul_vecMulVec, vecMulVec_smul, smul_smul,
    smul_smul, mul_assoc, key]

/-- The shifted weights of a crux have the sum `1 + 6 v`. -/
theorem SixThreeCrux.sum_weight_add_value (crux : SixThreeCrux) :
    ∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      = 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
  rw [Finset.sum_add_distrib, crux.design.weight_sum_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **THEOREM T4 (CF2, section 7.3): NO CRUX HAS A TIGHT FOUR-SET IN ITS ARGMAX FAMILY.**  The
four triples of the labels `w, x, y, z` are not all in the argmax family of a crux.

The proof.  The four triples are tight for the scaled atoms
(`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`).  Put `N` for the inverse of the frame gap of
the four scaled atoms.  Each label `c` has `a_cᵀ N a_c ≤ 1`: Tool A gives the value one on the
four-set, and CLAIM E (`Gtz.TightFour.quad_inv_le_one_of_not_posDef`) with
`Gtz.SixThreeCrux.not_posDef_cruxScaledGap` gives the bound at the two other labels.  The
scaled Parseval identity and the trace of `N` give `Σ s_c a_cᵀ N a_c = 1`.  So
`1 ≤ Σ s_c = 1 + 6 v`, against `v < 0` (`Gtz.SixThreeCrux.hasNegativeChartValue`).
Real-only. -/
theorem SixThreeCrux.false_of_tightFourSet_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {w x y z : Fin 6} (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z)
    (hwxy : ({w, x, y} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hwxz : ({w, x, z} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hwyz : ({w, y, z} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hxyz : ({x, y, z} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have t₁₂₃ := crux.isTightGap_cruxScaledAtom hwx hwy hxy hwxy
  have t₁₂₄ := crux.isTightGap_cruxScaledAtom hwx hwz hxz hwxz
  have t₁₃₄ := crux.isTightGap_cruxScaledAtom hwy hwz hyz hwyz
  have t₂₃₄ := crux.isTightGap_cruxScaledAtom hxy hxz hyz hxyz
  obtain ⟨u₁, u₂, u₃, u₄⟩ := quad_inv_eq_one_of_tight t₁₂₃ t₁₂₄ t₁₃₄ t₂₃₄
  have htrace := trace_inv_fourFrameGap t₁₂₃ t₁₂₄ t₁₃₄ t₂₃₄
  have hle : ∀ c : Fin 6, cruxScaledAtom crux c ⬝ᵥ
      ((fourFrameGap (cruxScaledAtom crux w) (cruxScaledAtom crux x) (cruxScaledAtom crux y)
        (cruxScaledAtom crux z))⁻¹ *ᵥ cruxScaledAtom crux c) ≤ 1 := by
    intro c
    by_cases hc : c = w ∨ c = x ∨ c = y ∨ c = z
    · rcases hc with rfl | rfl | rfl | rfl
      · exact u₁.le
      · exact u₂.le
      · exact u₃.le
      · exact u₄.le
    · push Not at hc
      obtain ⟨hcw, hcx, hcy, hcz⟩ := hc
      exact quad_inv_le_one_of_not_posDef t₁₂₃ t₁₂₄ t₁₃₄ t₂₃₄
        (crux.not_posDef_cruxScaledGap hwx (Ne.symm hcw) (Ne.symm hcx))
        (crux.not_posDef_cruxScaledGap hwy (Ne.symm hcw) (Ne.symm hcy))
        (crux.not_posDef_cruxScaledGap hwz (Ne.symm hcw) (Ne.symm hcz))
        (crux.not_posDef_cruxScaledGap hxy (Ne.symm hcx) (Ne.symm hcy))
        (crux.not_posDef_cruxScaledGap hxz (Ne.symm hcx) (Ne.symm hcz))
        (crux.not_posDef_cruxScaledGap hyz (Ne.symm hcy) (Ne.symm hcz))
  have hsum := sum_smul_quad_eq_trace _ _ crux.sum_smul_atomMatrix_cruxScaledAtom
    (fourFrameGap (cruxScaledAtom crux w) (cruxScaledAtom crux x) (cruxScaledAtom crux y)
      (cruxScaledAtom crux z))⁻¹
  rw [htrace] at hsum
  have hbound : ∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      * (cruxScaledAtom crux c ⬝ᵥ
        ((fourFrameGap (cruxScaledAtom crux w) (cruxScaledAtom crux x) (cruxScaledAtom crux y)
          (cruxScaledAtom crux z))⁻¹ *ᵥ cruxScaledAtom crux c))
      ≤ ∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) :=
    Finset.sum_le_sum fun c _ =>
      mul_le_of_le_one_right (crux.weight_add_value_pos hdata c).le (hle c)
  rw [hsum, crux.sum_weight_add_value] at hbound
  have hneg := crux.hasNegativeChartValue
  linarith

/-! ## The crux form of LEMMA N10254 and of K4LINK -/

/-- An N10254 configuration in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the ten triples `123 124 126 145 146 156 234 236 245 345` of the labels in the
family. -/
def IsN10254Configuration (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) :
    Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₃} ∈ family ∧ {b₁, b₂, b₄} ∈ family ∧ {b₁, b₂, b₆} ∈ family ∧
    {b₁, b₄, b₅} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧ {b₁, b₅, b₆} ∈ family ∧
    {b₂, b₃, b₄} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧ {b₂, b₄, b₅} ∈ family ∧
    {b₃, b₄, b₅} ∈ family

/-- **NO CRUX HAS AN N10254 CONFIGURATION IN ITS ARGMAX FAMILY.**  The ten argmax triples are
tight for the scaled atoms (`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`), against
`Gtz.false_of_n10254`.  The proof uses only the tightness of the argmax triples.
Real-only. -/
theorem SixThreeCrux.false_of_n10254_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsN10254Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m123, m124, m126, m145, m146, m156, m234, m236, m245, m345⟩ := hconfig
  have d : ∀ i j : Fin 6, i ≠ j →
      (![b₁, b₂, b₃, b₄, b₅, b₆] : Fin 6 → Fin 6) i ≠ ![b₁, b₂, b₃, b₄, b₅, b₆] j :=
    fun i j h => hinj.ne h
  have d12 : b₁ ≠ b₂ := d 0 1 (by decide)
  have d13 : b₁ ≠ b₃ := d 0 2 (by decide)
  have d14 : b₁ ≠ b₄ := d 0 3 (by decide)
  have d15 : b₁ ≠ b₅ := d 0 4 (by decide)
  have d16 : b₁ ≠ b₆ := d 0 5 (by decide)
  have d23 : b₂ ≠ b₃ := d 1 2 (by decide)
  have d24 : b₂ ≠ b₄ := d 1 3 (by decide)
  have d26 : b₂ ≠ b₆ := d 1 5 (by decide)
  have d34 : b₃ ≠ b₄ := d 2 3 (by decide)
  have d35 : b₃ ≠ b₅ := d 2 4 (by decide)
  have d36 : b₃ ≠ b₆ := d 2 5 (by decide)
  have d45 : b₄ ≠ b₅ := d 3 4 (by decide)
  have d46 : b₄ ≠ b₆ := d 3 5 (by decide)
  have d56 : b₅ ≠ b₆ := d 4 5 (by decide)
  have d25 : b₂ ≠ b₅ := d 1 4 (by decide)
  exact false_of_n10254 (crux.isTightGap_cruxScaledAtom d12 d13 d23 m123)
    (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
    (crux.isTightGap_cruxScaledAtom d12 d16 d26 m126)
    (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145)
    (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146)
    (crux.isTightGap_cruxScaledAtom d15 d16 d56 m156)
    (crux.isTightGap_cruxScaledAtom d23 d24 d34 m234)
    (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
    (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245)
    (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)

/-- An N1037 configuration in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the ten triples `123 124 126 135 136 145 146 234 235 245` of the labels in the
family. -/
def IsN1037Configuration (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) :
    Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₃} ∈ family ∧ {b₁, b₂, b₄} ∈ family ∧ {b₁, b₂, b₆} ∈ family ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧
    {b₁, b₄, b₆} ∈ family ∧ {b₂, b₃, b₄} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧
    {b₂, b₄, b₅} ∈ family

/-- **NO CRUX HAS AN N1037 CONFIGURATION IN ITS ARGMAX FAMILY.**  The ten argmax triples are
tight for the scaled atoms (`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`), against
`Gtz.false_of_n1037`.  The proof uses only the tightness of the argmax triples.
Real-only. -/
theorem SixThreeCrux.false_of_n1037_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsN1037Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m123, m124, m126, m135, m136, m145, m146, m234, m235, m245⟩ := hconfig
  have d : ∀ i j : Fin 6, i ≠ j →
      (![b₁, b₂, b₃, b₄, b₅, b₆] : Fin 6 → Fin 6) i ≠ ![b₁, b₂, b₃, b₄, b₅, b₆] j :=
    fun i j h => hinj.ne h
  have d12 : b₁ ≠ b₂ := d 0 1 (by decide)
  have d13 : b₁ ≠ b₃ := d 0 2 (by decide)
  have d14 : b₁ ≠ b₄ := d 0 3 (by decide)
  have d15 : b₁ ≠ b₅ := d 0 4 (by decide)
  have d16 : b₁ ≠ b₆ := d 0 5 (by decide)
  have d23 : b₂ ≠ b₃ := d 1 2 (by decide)
  have d24 : b₂ ≠ b₄ := d 1 3 (by decide)
  have d25 : b₂ ≠ b₅ := d 1 4 (by decide)
  have d26 : b₂ ≠ b₆ := d 1 5 (by decide)
  have d34 : b₃ ≠ b₄ := d 2 3 (by decide)
  have d35 : b₃ ≠ b₅ := d 2 4 (by decide)
  have d36 : b₃ ≠ b₆ := d 2 5 (by decide)
  have d45 : b₄ ≠ b₅ := d 3 4 (by decide)
  have d46 : b₄ ≠ b₆ := d 3 5 (by decide)
  exact false_of_n1037 (crux.isTightGap_cruxScaledAtom d12 d13 d23 m123)
    (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
    (crux.isTightGap_cruxScaledAtom d12 d16 d26 m126)
    (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
    (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136)
    (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145)
    (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146)
    (crux.isTightGap_cruxScaledAtom d23 d24 d34 m234)
    (crux.isTightGap_cruxScaledAtom d23 d25 d35 m235)
    (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245)

/-- **A SCALED ATOM OF A CRUX HAS A SQUARE NORM ABOVE ONE (CF3, ledger XVI.82).**  The square
norm is `(t_z / (t_z + v)) |g_z|²`.  The factor `t_z / (t_z + v)` is above one because
`v < 0` and `t_z + v > 0`, and `|g_z|² > 1` because the crux is all-heavy
(`Gtz.SixThreeCrux.isAllHeavy`). -/
theorem SixThreeCrux.one_lt_cruxScaledAtom_dot (crux : SixThreeCrux) (z : Fin 6) :
    1 < cruxScaledAtom crux z ⬝ᵥ cruxScaledAtom crux z := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hp := crux.weight_add_value_pos hdata z
  have ht := crux.design.weight_pos z
  have hv := crux.hasNegativeChartValue
  have hlev := crux.isAllHeavy z
  rw [leverageOf_eq_dotProduct] at hlev
  have hκ : Real.sqrt (crux.design.weight z)
        / Real.sqrt (crux.design.weight z + chartObjective (chartPointOfDesign crux.design))
      * (Real.sqrt (crux.design.weight z)
        / Real.sqrt (crux.design.weight z + chartObjective (chartPointOfDesign crux.design)))
      = crux.design.weight z
        / (crux.design.weight z + chartObjective (chartPointOfDesign crux.design)) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt ht.le, Real.mul_self_sqrt hp.le]
  have hratio : 1 < crux.design.weight z
      / (crux.design.weight z + chartObjective (chartPointOfDesign crux.design)) := by
    rw [one_lt_div hp]
    linarith
  rw [cruxScaledAtom, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    hκ]
  nlinarith [mul_pos (sub_pos.mpr hratio) (sub_pos.mpr hlev)]

/-- **NO CRUX HAS A K4 LINK IN ITS ARGMAX FAMILY (CF3, ledger XVI.82).**  The six triples
`z + p` (`p` a pair of `w₁, w₂, w₃, w₄`) are not all in the argmax family of a crux.  The
scaled atom of `z` has a square norm above one
(`Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`), and the six triples are tight for the scaled
atoms, against `Gtz.LinkConfig.false_of_k4Link`.  Real-only. -/
theorem SixThreeCrux.false_of_k4Link_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {z w₁ w₂ w₃ w₄ : Fin 6} (hz₁ : z ≠ w₁) (hz₂ : z ≠ w₂) (hz₃ : z ≠ w₃) (hz₄ : z ≠ w₄)
    (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃) (h₁₄ : w₁ ≠ w₄) (h₂₃ : w₂ ≠ w₃) (h₂₄ : w₂ ≠ w₄)
    (h₃₄ : w₃ ≠ w₄)
    (m₁₂ : ({z, w₁, w₂} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₁₃ : ({z, w₁, w₃} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₁₄ : ({z, w₁, w₄} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₂₃ : ({z, w₂, w₃} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₂₄ : ({z, w₂, w₄} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₃₄ : ({z, w₃, w₄} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False :=
  LinkConfig.false_of_k4Link (crux.one_lt_cruxScaledAtom_dot z)
    (crux.isTightGap_cruxScaledAtom hz₁ hz₂ h₁₂ m₁₂)
    (crux.isTightGap_cruxScaledAtom hz₁ hz₃ h₁₃ m₁₃)
    (crux.isTightGap_cruxScaledAtom hz₁ hz₄ h₁₄ m₁₄)
    (crux.isTightGap_cruxScaledAtom hz₂ hz₃ h₂₃ m₂₃)
    (crux.isTightGap_cruxScaledAtom hz₂ hz₄ h₂₄ m₂₄)
    (crux.isTightGap_cruxScaledAtom hz₃ hz₄ h₃₄ m₃₄)

/-! ## The rung fourteen: the count lemma -/

/-- A tight four-set in a family of triples of `Fin 6`: four distinct labels, and the four
triples of the labels in the family. -/
def IsTightFourSet (family : Finset (Finset (Fin 6))) (w x y z : Fin 6) : Prop :=
  w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    {w, x, y} ∈ family ∧ {w, x, z} ∈ family ∧ {w, y, z} ∈ family ∧ {x, y, z} ∈ family

/-- The crux form of THEOREM T4 for a tight four-set configuration. -/
theorem SixThreeCrux.false_of_isTightFourSet (crux : SixThreeCrux) {w x y z : Fin 6}
    (h : IsTightFourSet (chartArgmaxFamily (chartPointOfDesign crux.design)) w x y z) : False := by
  obtain ⟨hwx, hwy, hwz, hxy, hxz, hyz, m₁, m₂, m₃, m₄⟩ := h
  exact crux.false_of_tightFourSet_mem_chartArgmaxFamily hwx hwy hwz hxy hxz hyz m₁ m₂ m₃ m₄

namespace RungFourteen

/-- Six distinct labels give an injective vector of labels. -/
theorem injective_of_distinct6 {a b c d e f : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    Function.Injective (![a, b, c, d, e, f] : Fin 6 → Fin 6) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The triples of a family that avoid the labels have the count sum `3 |M|`: each triple
avoids three labels. -/
theorem avoid_sum (M : Finset (Finset (Fin 6))) (hM : ∀ T ∈ M, T.card = 3) :
    ∑ t : Fin 6, (M.filter fun T => t ∉ T).card = 3 * M.card := by
  have hcompl : ∀ T ∈ M, (Finset.univ.filter fun w : Fin 6 => w ∉ T).card = 3 := by
    intro T hT
    have hset : (Finset.univ.filter fun w : Fin 6 => w ∉ T) = Tᶜ := by
      ext w
      simp
    rw [hset, Finset.card_compl, Fintype.card_fin, hM T hT]
  have hswap : ∑ w : Fin 6, (M.filter fun T => w ∉ T).card
      = ∑ T ∈ M, (Finset.univ.filter fun w : Fin 6 => w ∉ T).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_congr rfl hcompl, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **THREE TRIPLES OR MORE AVOID EACH LABEL.**  The family `M` of missing triples covers each
label `s ≠ t` by a triple that avoids `t` and `s`.  Each such triple avoids exactly two of
the five labels `s ≠ t`, so two triples cover four labels or less. -/
theorem avoid_ge_three (M : Finset (Finset (Fin 6))) (hM : ∀ T ∈ M, T.card = 3) (t : Fin 6)
    (hcov : ∀ s, s ≠ t → ∃ R ∈ M, t ∉ R ∧ s ∉ R) :
    3 ≤ (M.filter fun T => t ∉ T).card := by
  have hsub : Finset.univ.erase t ⊆
      (M.filter fun T => t ∉ T).biUnion fun R => (Finset.univ.erase t) \ R := by
    intro s hs
    obtain ⟨R, hR, htR, hsR⟩ := hcov s (Finset.ne_of_mem_erase hs)
    exact Finset.mem_biUnion.mpr ⟨R, Finset.mem_filter.mpr ⟨hR, htR⟩,
      Finset.mem_sdiff.mpr ⟨hs, hsR⟩⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ R ∈ M.filter (fun T => t ∉ T), ((Finset.univ.erase t) \ R).card = 2 := by
    intro R hR
    obtain ⟨hRM, htR⟩ := Finset.mem_filter.mp hR
    have hsubR : R ⊆ Finset.univ.erase t := fun a ha =>
      Finset.mem_erase.mpr ⟨fun h => htR (h ▸ ha), Finset.mem_univ a⟩
    rw [Finset.card_sdiff_of_subset hsubR, Finset.card_erase_of_mem (Finset.mem_univ t),
      Finset.card_univ, Fintype.card_fin, hM R hRM]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- **THREE TRIPLES OR LESS AVOID EACH LABEL.**  The count sum is `3 |M| ≤ 18`, and each of the
five other labels has three avoiding triples or more. -/
theorem avoid_le_three (M : Finset (Finset (Fin 6))) (hM : ∀ T ∈ M, T.card = 3)
    (hcard : M.card ≤ 6) (hcov : ∀ t s : Fin 6, s ≠ t → ∃ R ∈ M, t ∉ R ∧ s ∉ R) (t : Fin 6) :
    (M.filter fun T => t ∉ T).card ≤ 3 := by
  have hsum := avoid_sum M hM
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hsum
  have hrest : ∑ _s ∈ Finset.univ.erase t, 3
      ≤ ∑ s ∈ Finset.univ.erase t, (M.filter fun T => s ∉ T).card :=
    Finset.sum_le_sum fun s _ => avoid_ge_three M hM s (hcov s)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hrest
  omega

/-- **THE THIRD TRIPLE.**  Three triples or less of `M` avoid the label `t`, and each label
`s ≠ t` is avoided together with `t` by a triple of `M`.  The labels `t, x, y, z, u, w` are
distinct, and `{z, u, w}` and `{y, u, w}` are in `M`.  Then `{x, y, z}` is in `M`, and each
triple of `M` that avoids `t` is one of the three.  The triples that avoid `t` and `u`, and
`t` and `w`, are the same triple, because a fourth triple that avoids `t` is not possible. -/
theorem third_triple (M : Finset (Finset (Fin 6))) {t x y z u w : Fin 6}
    (hinj : Function.Injective (![t, x, y, z, u, w] : Fin 6 → Fin 6))
    (hM : ∀ T ∈ M, T.card = 3) (hle : (M.filter fun T => t ∉ T).card ≤ 3)
    (hcov : ∀ s, s ≠ t → ∃ R ∈ M, t ∉ R ∧ s ∉ R)
    (h₁ : ({z, u, w} : Finset (Fin 6)) ∈ M) (h₂ : ({y, u, w} : Finset (Fin 6)) ∈ M) :
    ({x, y, z} : Finset (Fin 6)) ∈ M ∧
      ∀ R ∈ M, t ∉ R → R = {z, u, w} ∨ R = {y, u, w} ∨ R = {x, y, z} := by
  have d : ∀ i j : Fin 6, i ≠ j →
      (![t, x, y, z, u, w] : Fin 6 → Fin 6) i ≠ ![t, x, y, z, u, w] j :=
    fun i j h => hinj.ne h
  have htx : t ≠ x := d 0 1 (by decide)
  have hty : t ≠ y := d 0 2 (by decide)
  have htz : t ≠ z := d 0 3 (by decide)
  have htu : t ≠ u := d 0 4 (by decide)
  have htw : t ≠ w := d 0 5 (by decide)
  have hxy : x ≠ y := d 1 2 (by decide)
  have hxz : x ≠ z := d 1 3 (by decide)
  have hxu : x ≠ u := d 1 4 (by decide)
  have hxw : x ≠ w := d 1 5 (by decide)
  have hyz : y ≠ z := d 2 3 (by decide)
  have hyu : y ≠ u := d 2 4 (by decide)
  have hyw : y ≠ w := d 2 5 (by decide)
  have hzu : z ≠ u := d 3 4 (by decide)
  have hzw : z ≠ w := d 3 5 (by decide)
  have huw : u ≠ w := d 4 5 (by decide)
  obtain ⟨R, hR, htR, huR⟩ := hcov u (Ne.symm htu)
  obtain ⟨R', hR', htR', hwR'⟩ := hcov w (Ne.symm htw)
  have hA : ∀ S ∈ M, t ∉ S → S ∈ M.filter fun T => t ∉ T :=
    fun S hS htS => Finset.mem_filter.mpr ⟨hS, htS⟩
  have ht₁ : t ∉ ({z, u, w} : Finset (Fin 6)) := by simp [htz, htu, htw]
  have ht₂ : t ∉ ({y, u, w} : Finset (Fin 6)) := by simp [hty, htu, htw]
  have hne₁₂ : ({z, u, w} : Finset (Fin 6)) ≠ {y, u, w} := by
    intro h
    have hz : z ∈ ({y, u, w} : Finset (Fin 6)) := by
      rw [← h]
      simp
    simp [Ne.symm hyz, hzu, hzw] at hz
  have hRne₁ : R ≠ {z, u, w} := by
    rintro rfl
    simp at huR
  have hRne₂ : R ≠ {y, u, w} := by
    rintro rfl
    simp at huR
  have hR'ne₁ : R' ≠ {z, u, w} := by
    rintro rfl
    simp at hwR'
  have hR'ne₂ : R' ≠ {y, u, w} := by
    rintro rfl
    simp at hwR'
  have hfour : ∀ S S' : Finset (Fin 6), S ∈ M → t ∉ S → S' ∈ M → t ∉ S' →
      S ≠ {z, u, w} → S ≠ {y, u, w} → S' ≠ {z, u, w} → S' ≠ {y, u, w} → S = S' := by
    intro S S' hS htS hS' htS' e₁ e₂ e₃ e₄
    by_contra hSS'
    have hsub : ({{z, u, w}, {y, u, w}, S, S'} : Finset (Finset (Fin 6)))
        ⊆ M.filter fun T => t ∉ T := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · exact hA _ h₁ ht₁
      · exact hA _ h₂ ht₂
      · exact hA _ hS htS
      · exact hA _ hS' htS'
    have hA4 : ({z, u, w} : Finset (Fin 6)) ∉ ({{y, u, w}, S, S'} : Finset (Finset (Fin 6))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne₁₂, Ne.symm e₁, Ne.symm e₃⟩
    have hB4 : ({y, u, w} : Finset (Fin 6)) ∉ ({S, S'} : Finset (Finset (Fin 6))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm e₂, Ne.symm e₄⟩
    have hcard4 : ({{z, u, w}, {y, u, w}, S, S'} : Finset (Finset (Fin 6))).card = 4 := by
      rw [Finset.card_insert_of_notMem hA4, Finset.card_insert_of_notMem hB4,
        Finset.card_pair hSS']
    have := Finset.card_le_card hsub
    omega
  have hRR' : R = R' := hfour R R' hR htR hR' htR' hRne₁ hRne₂ hR'ne₁ hR'ne₂
  rw [← hRR'] at hwR'
  have hRsub : R ⊆ {x, y, z} := by
    intro a ha
    have hat : a ≠ t := fun h => htR (h ▸ ha)
    have hau : a ≠ u := fun h => huR (h ▸ ha)
    have haw : a ≠ w := fun h => hwR' (h ▸ ha)
    rcases LinkConfig.eq_of_distinct6 htx hty htz htu htw hxy hxz hxu hxw hyz hyu hyw hzu hzw
      huw a with h | h | h | h | h | h
    · exact absurd h hat
    · simp [h]
    · simp [h]
    · simp [h]
    · exact absurd h hau
    · exact absurd h haw
  have hRxyz : R = {x, y, z} :=
    Finset.eq_of_subset_of_card_le hRsub (by rw [hM R hR]; exact Finset.card_le_three)
  refine ⟨hRxyz ▸ hR, fun S hS htS => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨e₁, e₂, e₃⟩ := hcon
  exact e₃ ((hfour S R hS htS hR htR e₁ e₂ hRne₁ hRne₂).trans hRxyz)

/-- **TWO MISSING TRIPLES WITH A SHARED HOLE.**  Two distinct triples `R, R'` of `M` avoid the
two labels `t` and `x`.  Then they are `{y, u, w}` and `{z, u, w}` for the four other labels
`y, z, u, w`. -/
theorem start_of_shared_hole (M : Finset (Finset (Fin 6))) {R R' : Finset (Fin 6)}
    (hR : R ∈ M) (hR' : R' ∈ M) (hRR' : R ≠ R') (hcR : R.card = 3) (hcR' : R'.card = 3)
    {t x : Fin 6} (htx : t ≠ x) (htR : t ∉ R) (htR' : t ∉ R') (hxR : x ∉ R) (hxR' : x ∉ R') :
    ∃ y z u w : Fin 6, Function.Injective (![t, x, y, z, u, w] : Fin 6 → Fin 6) ∧
      ({z, u, w} : Finset (Fin 6)) ∈ M ∧ ({y, u, w} : Finset (Fin 6)) ∈ M := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin 6), Q = (Finset.univ.erase t).erase x := ⟨_, rfl⟩
  have hmemQ : ∀ a, a ∈ Q ↔ a ≠ t ∧ a ≠ x := fun a => by
    rw [hQ, Finset.mem_erase, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    exact and_comm
  have hQcard : Q.card = 4 := by
    rw [hQ, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm htx, Finset.mem_univ x⟩),
      Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
  have hsub : ∀ S : Finset (Fin 6), t ∉ S → x ∉ S → S ⊆ Q := fun S htS hxS a ha =>
    (hmemQ a).mpr ⟨fun h => htS (h ▸ ha), fun h => hxS (h ▸ ha)⟩
  have hRQ := hsub R htR hxR
  have hR'Q := hsub R' htR' hxR'
  have hone : ∀ S : Finset (Fin 6), S ⊆ Q → S.card = 3 → ∃ e, e ∈ Q ∧ S = Q.erase e := by
    intro S hSQ hS
    have hcard : (Q \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hSQ, hQcard, hS]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    have heQ : e ∈ Q \ S := by
      rw [he]
      exact Finset.mem_singleton_self e
    obtain ⟨heQ', heS⟩ := Finset.mem_sdiff.mp heQ
    refine ⟨e, heQ', Finset.eq_of_subset_of_card_le (fun a ha => Finset.mem_erase.mpr
      ⟨fun h => heS (h ▸ ha), hSQ ha⟩) ?_⟩
    rw [Finset.card_erase_of_mem heQ', hQcard, hS]
  obtain ⟨y, hyQ, hRy⟩ := hone R hRQ hcR
  obtain ⟨z, hzQ, hR'z⟩ := hone R' hR'Q hcR'
  have hyz : y ≠ z := by
    intro h
    apply hRR'
    rw [hRy, hR'z, h]
  have hzR : z ∈ Q.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyz, hzQ⟩
  have hcard2 : ((Q.erase y).erase z).card = 2 := by
    rw [Finset.card_erase_of_mem hzR, Finset.card_erase_of_mem hyQ, hQcard]
  obtain ⟨u, w, huw, hUW⟩ := Finset.card_eq_two.mp hcard2
  have huQ : u ∈ (Q.erase y).erase z := by
    rw [hUW]
    simp
  have hwQ : w ∈ (Q.erase y).erase z := by
    rw [hUW]
    simp
  simp only [Finset.mem_erase] at huQ hwQ
  obtain ⟨huz, huy, huQ'⟩ := huQ
  obtain ⟨hwz, hwy, hwQ'⟩ := hwQ
  obtain ⟨hyt, hyx⟩ := (hmemQ y).mp hyQ
  obtain ⟨hzt, hzx⟩ := (hmemQ z).mp hzQ
  obtain ⟨hut, hux⟩ := (hmemQ u).mp huQ'
  obtain ⟨hwt, hwx⟩ := (hmemQ w).mp hwQ'
  refine ⟨y, z, u, w, injective_of_distinct6 htx (Ne.symm hyt) (Ne.symm hzt) (Ne.symm hut)
    (Ne.symm hwt) (Ne.symm hyx) (Ne.symm hzx) (Ne.symm hux) (Ne.symm hwx) hyz (Ne.symm huy)
    (Ne.symm hwy) (Ne.symm huz) (Ne.symm hwz) huw, ?_, ?_⟩
  · have e : Q.erase y = insert z ((Q.erase y).erase z) := (Finset.insert_erase hzR).symm
    rw [hUW] at e
    rw [← e, ← hRy]
    exact hR
  · have hyR' : y ∈ Q.erase z := Finset.mem_erase.mpr ⟨hyz, hyQ⟩
    have e : Q.erase z = insert y ((Q.erase z).erase y) := (Finset.insert_erase hyR').symm
    rw [Finset.erase_right_comm, hUW] at e
    rw [← e, ← hR'z]
    exact hR'

/-- **A START: TWO MISSING TRIPLES WITH TWO COMMON LABELS.**  Three triples or more of `M`
avoid the label `t`.  Their holes in the five other labels are three pairs, and three
disjoint pairs do not fit in five labels.  So two of the triples avoid one more common label
`x`, and `Gtz.RungFourteen.start_of_shared_hole` gives the labels. -/
theorem exists_start (M : Finset (Finset (Fin 6))) (hM : ∀ T ∈ M, T.card = 3) (t : Fin 6)
    (h3 : 3 ≤ (M.filter fun T => t ∉ T).card) :
    ∃ x y z u w : Fin 6, Function.Injective (![t, x, y, z, u, w] : Fin 6 → Fin 6) ∧
      ({z, u, w} : Finset (Fin 6)) ∈ M ∧ ({y, u, w} : Finset (Fin 6)) ∈ M := by
  obtain ⟨R₁, h₁, R₂, h₂, R₃, h₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (M.filter fun T => t ∉ T).card)
  obtain ⟨hR₁, ht₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hR₂, ht₂⟩ := Finset.mem_filter.mp h₂
  obtain ⟨hR₃, ht₃⟩ := Finset.mem_filter.mp h₃
  have hsubS : ∀ S : Finset (Fin 6), t ∉ S → S ⊆ Finset.univ.erase t := fun S htS a ha =>
    Finset.mem_erase.mpr ⟨fun h => htS (h ▸ ha), Finset.mem_univ a⟩
  have hhole : ∀ S ∈ M, t ∉ S → ((Finset.univ.erase t) \ S).card = 2 := fun S hS htS => by
    rw [Finset.card_sdiff_of_subset (hsubS S htS), Finset.card_erase_of_mem (Finset.mem_univ t),
      Finset.card_univ, Fintype.card_fin, hM S hS]
  have hpick : ∀ S S' : Finset (Fin 6), S ∈ M → S' ∈ M → S ≠ S' → t ∉ S → t ∉ S' →
      (((Finset.univ.erase t) \ S) ∩ ((Finset.univ.erase t) \ S')).Nonempty →
      ∃ x y z u w : Fin 6, Function.Injective (![t, x, y, z, u, w] : Fin 6 → Fin 6) ∧
        ({z, u, w} : Finset (Fin 6)) ∈ M ∧ ({y, u, w} : Finset (Fin 6)) ∈ M := by
    intro S S' hS hS' hSS' htS htS' ⟨x, hx⟩
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
      and_true] at hx
    obtain ⟨⟨hxt, hxS⟩, -, hxS'⟩ := hx
    obtain ⟨y, z, u, w, hinj, hm₁, hm₂⟩ := start_of_shared_hole M hS hS' hSS' (hM S hS)
      (hM S' hS') (Ne.symm hxt) htS htS' hxS hxS'
    exact ⟨x, y, z, u, w, hinj, hm₁, hm₂⟩
  by_cases c12 : (((Finset.univ.erase t) \ R₁) ∩ ((Finset.univ.erase t) \ R₂)).Nonempty
  · exact hpick R₁ R₂ hR₁ hR₂ h12 ht₁ ht₂ c12
  by_cases c13 : (((Finset.univ.erase t) \ R₁) ∩ ((Finset.univ.erase t) \ R₃)).Nonempty
  · exact hpick R₁ R₃ hR₁ hR₃ h13 ht₁ ht₃ c13
  by_cases c23 : (((Finset.univ.erase t) \ R₂) ∩ ((Finset.univ.erase t) \ R₃)).Nonempty
  · exact hpick R₂ R₃ hR₂ hR₃ h23 ht₂ ht₃ c23
  exfalso
  rw [Finset.not_nonempty_iff_eq_empty] at c12 c13 c23
  have u12 := Finset.card_union_add_card_inter ((Finset.univ.erase t) \ R₁)
    ((Finset.univ.erase t) \ R₂)
  rw [c12, Finset.card_empty, hhole R₁ hR₁ ht₁, hhole R₂ hR₂ ht₂] at u12
  have u123 := Finset.card_union_add_card_inter
    (((Finset.univ.erase t) \ R₁) ∪ ((Finset.univ.erase t) \ R₂)) ((Finset.univ.erase t) \ R₃)
  rw [Finset.union_inter_distrib_right, c13, c23, Finset.empty_union, Finset.card_empty,
    hhole R₃ hR₃ ht₃] at u123
  have hsub : ((Finset.univ.erase t) \ R₁) ∪ ((Finset.univ.erase t) \ R₂)
      ∪ ((Finset.univ.erase t) \ R₃) ⊆ Finset.univ.erase t := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_sdiff] at ha
    rcases ha with (h | h) | h <;> exact h.1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- The covering of the pairs by the missing triples: if no four-set has its four triples in the
family, then for two labels `t ≠ s` some missing triple avoids `t` and `s`. -/
theorem cover_of_not_tight (family : Finset (Finset (Fin 6)))
    (hT : ∀ w x y z : Fin 6, ¬ IsTightFourSet family w x y z) {t s : Fin 6} (hst : s ≠ t) :
    ∃ R : Finset (Fin 6), R.card = 3 ∧ R ∉ family ∧ t ∉ R ∧ s ∉ R := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin 6), Q = (Finset.univ.erase t).erase s := ⟨_, rfl⟩
  have hmemQ : ∀ a, a ∈ Q ↔ a ≠ t ∧ a ≠ s := fun a => by
    rw [hQ, Finset.mem_erase, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    exact and_comm
  have hQcard : Q.card = 3 + 1 := by
    rw [hQ, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩),
      Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, Q', haQ', hQQ', hQ'card⟩ := Finset.card_eq_succ.mp hQcard
  obtain ⟨b, c, d, hbc, hbd, hcd, hQ'eq⟩ := Finset.card_eq_three.mp hQ'card
  rw [hQ'eq] at haQ' hQQ'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haQ'
  obtain ⟨hab, hac, had⟩ := haQ'
  have hin : ∀ e, e = a ∨ e = b ∨ e = c ∨ e = d → e ≠ t ∧ e ≠ s := fun e he => by
    rw [← hmemQ, ← hQQ']
    rcases he with rfl | rfl | rfl | rfl <;> simp
  have hpick : ∀ R : Finset (Fin 6), R ∉ family → (∀ e ∈ R, e = a ∨ e = b ∨ e = c ∨ e = d) →
      R.card = 3 → ∃ R : Finset (Fin 6), R.card = 3 ∧ R ∉ family ∧ t ∉ R ∧ s ∉ R :=
    fun R hR hRsub hRc => ⟨R, hRc, hR, fun h => (hin t (hRsub t h)).1 rfl,
      fun h => (hin s (hRsub s h)).2 rfl⟩
  have h4 := hT a b c d
  simp only [IsTightFourSet, not_and] at h4
  have h4' := h4 hab hac had hbc hbd hcd
  have hsub3 : ∀ p q r : Fin 6, (p = a ∨ p = b ∨ p = c ∨ p = d) →
      (q = a ∨ q = b ∨ q = c ∨ q = d) → (r = a ∨ r = b ∨ r = c ∨ r = d) →
      ∀ e ∈ ({p, q, r} : Finset (Fin 6)), e = a ∨ e = b ∨ e = c ∨ e = d := by
    intro p q r hp hq hr e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  by_cases m₁ : ({a, b, c} : Finset (Fin 6)) ∈ family
  · by_cases m₂ : ({a, b, d} : Finset (Fin 6)) ∈ family
    · by_cases m₃ : ({a, c, d} : Finset (Fin 6)) ∈ family
      · exact hpick {b, c, d} (h4' m₁ m₂ m₃)
          (hsub3 b c d (by tauto) (by tauto) (by tauto))
          (Finset.card_eq_three.mpr ⟨b, c, d, hbc, hbd, hcd, rfl⟩)
      · exact hpick {a, c, d} m₃ (hsub3 a c d (by tauto) (by tauto) (by tauto))
          (Finset.card_eq_three.mpr ⟨a, c, d, hac, had, hcd, rfl⟩)
    · exact hpick {a, b, d} m₂ (hsub3 a b d (by tauto) (by tauto) (by tauto))
        (Finset.card_eq_three.mpr ⟨a, b, d, hab, had, hbd, rfl⟩)
  · exact hpick {a, b, c} m₁ (hsub3 a b c (by tauto) (by tauto) (by tauto))
      (Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)

end RungFourteen

open RungFourteen

/-- **FOURTEEN TRIPLES HOLD A TIGHT FOUR-SET OR AN N10254 CONFIGURATION.**  Each family of
fourteen or more triples of `Fin 6` contains a tight four-set or an N10254 configuration.

The proof.  If no four-set is tight, the set `M` of the six missing triples or less meets each
four-set.  Then three triples of `M` avoid each label (`Gtz.RungFourteen.avoid_ge_three` and
`Gtz.RungFourteen.avoid_le_three`).  Two missing triples share two labels
(`Gtz.RungFourteen.exists_start`), and four applications of
`Gtz.RungFourteen.third_triple` give the six missing triples of the Turán system
`{z u w, y u w, x y z, v y z, w v x, u v x}`.  The ten triples of the labels
`v, y, x, u, z, w` in the order `123 124 126 145 146 156 234 236 245 345` are not among them.
An exhaustive count by script (not a kernel fact) shows that, up to a relabel, this Turán
family is the only family of fourteen triples with no tight four-set. -/
theorem exists_tightFourSet_or_n10254_of_fourteen_le_card (family : Finset (Finset (Fin 6)))
    (hfamily : ∀ T ∈ family, T.card = 3) (hcard : 14 ≤ family.card) :
    (∃ w x y z : Fin 6, IsTightFourSet family w x y z) ∨
      (∃ b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6, IsN10254Configuration family b₁ b₂ b₃ b₄ b₅ b₆) := by
  by_cases hT : ∃ w x y z : Fin 6, IsTightFourSet family w x y z
  · exact Or.inl hT
  right
  push Not at hT
  have hsub : family ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) :=
    fun T hT => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hfamily T hT⟩
  have hallCard : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).card = 20 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rfl
  obtain ⟨M, hMdef⟩ : ∃ M : Finset (Finset (Fin 6)),
      M = Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) \ family := ⟨_, rfl⟩
  have hMcard : M.card ≤ 6 := by
    rw [hMdef, Finset.card_sdiff_of_subset hsub, hallCard]
    omega
  have hM3 : ∀ T ∈ M, T.card = 3 := fun T hT => by
    rw [hMdef] at hT
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hT).1).2
  have hmem : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ family → T ∈ M := fun T hT hTF => by
    rw [hMdef]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩, hTF⟩
  have hin : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ M → T ∈ family := fun T hT hTM => by
    by_contra hTF
    exact hTM (hmem T hT hTF)
  have hcov : ∀ t s : Fin 6, s ≠ t → ∃ R ∈ M, t ∉ R ∧ s ∉ R := by
    intro t s hst
    obtain ⟨R, hRc, hRF, htR, hsR⟩ := cover_of_not_tight family hT hst
    exact ⟨R, hmem R hRc hRF, htR, hsR⟩
  have hup := avoid_le_three M hM3 hMcard hcov
  obtain ⟨x, y, z, u, w, hσ, h₁, h₂⟩ :=
    exists_start M hM3 0 (avoid_ge_three M hM3 0 (hcov 0))
  -- the four applications of the third triple
  obtain ⟨m₃, Av⟩ := third_triple M hσ hM3 (hup 0) (hcov 0) h₁ h₂
  have hσx : Function.Injective (![x, 0, y, z, u, w] : Fin 6 → Fin 6) := by
    have e : (![x, 0, y, z, u, w] : Fin 6 → Fin 6) = ![0, x, y, z, u, w] ∘ ![1, 0, 2, 3, 4, 5] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact hσ.comp (by decide)
  obtain ⟨m₄, Ax⟩ := third_triple M hσx hM3 (hup x) (hcov x) h₁ h₂
  have hσu : Function.Injective (![u, w, 0, x, y, z] : Fin 6 → Fin 6) := by
    have e : (![u, w, 0, x, y, z] : Fin 6 → Fin 6) = ![0, x, y, z, u, w] ∘ ![4, 5, 0, 1, 2, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact hσ.comp (by decide)
  obtain ⟨m₅, Au⟩ := third_triple M hσu hM3 (hup u) (hcov u) m₃ m₄
  have hσw : Function.Injective (![w, u, 0, x, y, z] : Fin 6 → Fin 6) := by
    have e : (![w, u, 0, x, y, z] : Fin 6 → Fin 6) = ![0, x, y, z, u, w] ∘ ![5, 4, 0, 1, 2, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact hσ.comp (by decide)
  obtain ⟨m₆, Aw⟩ := third_triple M hσw hM3 (hup w) (hcov w) m₃ m₄
  -- the frame labels
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin 6 → Fin 6, σ = ![0, x, y, z, u, w] := ⟨_, rfl⟩
  rw [← hσdef] at hσ
  have himg : ∀ i j k : Fin 6, ({σ i, σ j, σ k} : Finset (Fin 6))
      = Finset.image σ {i, j, k} := by
    intro i j k
    simp [Finset.image_insert, Finset.image_singleton]
  have key : ∀ A B : Finset (Fin 6), Finset.image σ A = Finset.image σ B → A = B :=
    fun A B h => Finset.image_injective hσ h
  have e0 : σ 0 = 0 := by rw [hσdef]; rfl
  have e1 : σ 1 = x := by rw [hσdef]; rfl
  have e2 : σ 2 = y := by rw [hσdef]; rfl
  have e3 : σ 3 = z := by rw [hσdef]; rfl
  have e4 : σ 4 = u := by rw [hσdef]; rfl
  have e5 : σ 5 = w := by rw [hσdef]; rfl
  -- each missing triple is one of the six
  have hS6 : ∀ T ∈ M, T = Finset.image σ {3, 4, 5} ∨ T = Finset.image σ {2, 4, 5} ∨
      T = Finset.image σ {1, 2, 3} ∨ T = Finset.image σ {0, 2, 3} ∨
      T = Finset.image σ {5, 0, 1} ∨ T = Finset.image σ {4, 0, 1} := by
    intro T hT
    have i345 : ({z, u, w} : Finset (Fin 6)) = Finset.image σ {3, 4, 5} := by
      rw [← himg, e3, e4, e5]
    have i245 : ({y, u, w} : Finset (Fin 6)) = Finset.image σ {2, 4, 5} := by
      rw [← himg, e2, e4, e5]
    have i123 : ({x, y, z} : Finset (Fin 6)) = Finset.image σ {1, 2, 3} := by
      rw [← himg, e1, e2, e3]
    have i023 : ({0, y, z} : Finset (Fin 6)) = Finset.image σ {0, 2, 3} := by
      rw [← himg, e0, e2, e3]
    have i501 : ({w, 0, x} : Finset (Fin 6)) = Finset.image σ {5, 0, 1} := by
      rw [← himg, e5, e0, e1]
    have i401 : ({u, 0, x} : Finset (Fin 6)) = Finset.image σ {4, 0, 1} := by
      rw [← himg, e4, e0, e1]
    by_cases hv : (0 : Fin 6) ∈ T
    · by_cases hx : x ∈ T
      · by_cases hu : u ∈ T
        · by_cases hw : w ∈ T
          · exfalso
            have hsub4 : Finset.image σ {0, 1, 4, 5} ⊆ T := by
              intro a ha
              simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ha
              obtain ⟨i, hi, rfl⟩ := ha
              rcases hi with rfl | rfl | rfl | rfl
              · rwa [e0]
              · rwa [e1]
              · rwa [e4]
              · rwa [e5]
            have := Finset.card_le_card hsub4
            rw [Finset.card_image_of_injective _ hσ, hM3 T hT] at this
            exact absurd this (by decide)
          · rcases Aw T hT hw with h | h | h
            · exact Or.inr (Or.inr (Or.inl (h.trans i123)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans i023))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.trans i401)))))
        · rcases Au T hT hu with h | h | h
          · exact Or.inr (Or.inr (Or.inl (h.trans i123)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans i023))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans i501)))))
      · rcases Ax T hT hx with h | h | h
        · exact Or.inl (h.trans i345)
        · exact Or.inr (Or.inl (h.trans i245))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans i023))))
    · rcases Av T hT hv with h | h | h
      · exact Or.inl (h.trans i345)
      · exact Or.inr (Or.inl (h.trans i245))
      · exact Or.inr (Or.inr (Or.inl (h.trans i123)))
  -- the ten triples of the configuration are in the family
  have hfam : ∀ B : Finset (Fin 6), B.card = 3 → B ≠ {3, 4, 5} → B ≠ {2, 4, 5} →
      B ≠ {1, 2, 3} → B ≠ {0, 2, 3} → B ≠ {5, 0, 1} → B ≠ {4, 0, 1} →
      Finset.image σ B ∈ family := by
    intro B hB n₁ n₂ n₃ n₄ n₅ n₆
    refine hin _ (by rw [Finset.card_image_of_injective _ hσ, hB]) fun hBM => ?_
    rcases hS6 _ hBM with h | h | h | h | h | h
    · exact n₁ (key _ _ h)
    · exact n₂ (key _ _ h)
    · exact n₃ (key _ _ h)
    · exact n₄ (key _ _ h)
    · exact n₅ (key _ _ h)
    · exact n₆ (key _ _ h)
  have hconf : Function.Injective (![σ 0, σ 2, σ 1, σ 4, σ 3, σ 5] : Fin 6 → Fin 6) := by
    have e : (![σ 0, σ 2, σ 1, σ 4, σ 3, σ 5] : Fin 6 → Fin 6) = σ ∘ ![0, 2, 1, 4, 3, 5] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact hσ.comp (by decide)
  refine ⟨σ 0, σ 2, σ 1, σ 4, σ 3, σ 5, hconf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [himg] <;> exact hfam _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

/-! ## The rungs fourteen to twenty -/

/-- **A MAXIMUM OF THIRTEEN ACTIVE BLOCKS AT A CRUX.**  A crux with fourteen or more argmax
triples holds a tight four-set or an N10254 configuration in its argmax family
(`Gtz.exists_tightFourSet_or_n10254_of_fourteen_le_card`).  No crux holds one
(`Gtz.SixThreeCrux.false_of_isTightFourSet`,
`Gtz.SixThreeCrux.false_of_n10254_mem_chartArgmaxFamily`).  Real-only. -/
theorem SixThreeCrux.card_chartArgmaxFamily_le_thirteen (crux : SixThreeCrux) :
    (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 13 := by
  by_contra hmany
  have hfamily : ∀ T ∈ chartArgmaxFamily (chartPointOfDesign crux.design), T.card = 3 :=
    fun T hT => ((mem_chartArgmaxFamily_iff _ T).mp hT).1
  rcases exists_tightFourSet_or_n10254_of_fourteen_le_card _ hfamily (by omega) with
    ⟨w, x, y, z, h⟩ | ⟨b₁, b₂, b₃, b₄, b₅, b₆, h⟩
  · exact crux.false_of_isTightFourSet h
  · exact crux.false_of_n10254_mem_chartArgmaxFamily h

/-- **THE RUNGS FOURTEEN TO TWENTY OF THE INDEX LADDER.**  No `(6,3)` counterexample has
fourteen or more active blocks.  The remaining counts of the ladder are `5` to `13`.
Real-only. -/
theorem isSixThreeActiveCountExcluded_of_fourteen_le (count : ℕ) (hcount : 14 ≤ count) :
    IsSixThreeActiveCountExcluded count := by
  intro crux hequal
  have hceiling := crux.card_chartArgmaxFamily_le_thirteen
  omega

end Gtz
