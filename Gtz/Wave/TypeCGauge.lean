/-
# The gauge tools of the frame of the type C (agent LA22)

## What this module does

The classes 12.E, 12.F and their children have a pivot form with one free place: three pivot
atoms `h₁, h₂, h₃`, three light atoms, and eight tight triples of two pivot atoms and one
light atom.  The readings are the structure `Gtz.Pivot.TwinBase`.  In this structure the free
light atom is the first light atom.  This module has the tools that the pivot forms of
Theorem E11 and of Theorem F11 share (CF22, sections 2.3 and 3.2).

## The contents

1. **The exchange of two pivot atoms** (`twinBase_swap`).  The readings of the pivot atoms in
   the sequence `h₁, h₃, h₂`.
2. **The free place** (`free_sq_lt`).  The free triple is not positive semidefinite.  Then the
   reading at the free place has a square above `β₁ τ`.
3. **Lemma T** (`tau_free_pos`, CF8 2.6, CF15 step (1d)).  The number `τ` of the free light
   atom is positive.  The proof uses the pair gap of `h₁` and the free light atom.
4. **The update of the inverse by one atom** (`exists_update_inverse`).  The matrix
   `F + t y yᵀ` with `t (yᵀ N y) = -(1 + t)` has the inverse `N + (N y) (N y)ᵀ`.
5. **The determinant of a matching triple at `β₁ = 0`** (`det_of_beta_zero`, the determinant of
   CF15 step (1e) (iv), and `det_gap_of_beta_zero`, the same determinant in a gauge).  The proof
   is the update of the inverse and the rank-three determinant of the kernel.  There is no
   `4 × 4` determinant.
6. **The determinant of a matching triple at `τ = 0`** (`det_of_tau_zero`, the determinant of
   CF12 3.0 (P2), and `det_gap_of_tau_zero`, the same determinant in a gauge).  This is the image
   of item 5 under the exchange of the two sides.
7. **Two tools for the twin steps** (`eq_zero_of_orthogonal_psd`, `false_of_twin_light`).  A
   vector that is orthogonal to the three atoms of a positive semidefinite gap is zero.  A
   nonzero combination of `h₂, h₃` with the reading zero at `h₁, x₁, x₃` gives a common quadric
   if the weight of `x₂` is not zero.
8. **A matching triple in a gauge with four signs** (`det_matching_gauge`, `matching_signed`).
   The determinant of a matching triple in a gauge with the cross readings `-1, 1, 1, ε`, and
   the minor rule (M1) of CF12 3.1 for a tight matching triple with three signs.
9. **The identity `N F N = N` in the readings** (`reading_of_frame`).

## Field status

The identities 1, 4, 5, 6, 9 and `det_matching_gauge` are blind to the field.  The statements
2, 3, 7 and `matching_signed` use the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.TwinEleven

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace TypeCGauge

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The exchange of two pivot atoms -/

/-- **The readings after the exchange of the pivot atoms `h₂` and `h₃`.**  The gap of the pivot
atoms does not change, so the inverse `N` is the same matrix. -/
theorem twinBase_swap {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (b : TwinBase h1 h2 h3 x1 x2 x3 N) : TwinBase h1 h3 h2 x1 x2 x3 N := by
  have e : lightTripleGap h1 h3 h2 = lightTripleGap h1 h2 h3 := by
    simp only [lightTripleGap]
    abel
  have r23 : (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) < (h3 ⬝ᵥ (N *ᵥ h2)) ^ 2 := by
    rw [dot_mulVec_comm b.hsym h3 h2, mul_comm]
    exact b.root23
  exact ⟨by rw [e]; exact b.hFN, by rw [e]; exact b.hNF, b.hsym, by rw [e]; exact b.hdet, b.hβ3,
    b.hβ2, r23, b.root21, b.root31, b.q12, b.q13, b.q31, b.q32, b.q33, b.q21, b.q22, b.q23,
    b.rev23, b.rev31, b.rev21⟩

/-! ## The free place -/

/-- **The reading at the free place (CF15 step 2, CF22 step E11.1 (P4)).**  The free triple
`h₂ h₃ x₁` is not positive semidefinite, and each pair of it is in a tight triple.  Then its
determinant is negative, and the reading at the free place has a square above `β₁ τ₁`. -/
theorem free_sq_lt {h1 h2 h3 x1 x2 x3 y : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (b : TwinBase h1 h2 h3 x1 x2 x3 N) (t121 : IsTightGap (lightTripleGap h1 h2 x1))
    (t131 : IsTightGap (lightTripleGap h1 h3 x1)) (t23 : IsTightGap (lightTripleGap h2 h3 y))
    (hfree : ¬ (lightTripleGap h2 h3 x1).PosSemidef) :
    (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) < (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 := by
  have hd := N1037.det_sub_add_atom b.hFN b.hsym h1 x1
  rw [gap_replace_first] at hd
  have hneg := (not_posSemidef_iff_det_neg_of_covered t23
    (isTightGap_of_eq t121 (show lightTripleGap h1 h2 x1 = lightTripleGap h2 x1 h1 by
      simp only [lightTripleGap]; abel))
    (isTightGap_of_eq t131 (show lightTripleGap h1 h3 x1 = lightTripleGap h3 x1 h1 by
      simp only [lightTripleGap]; abel))).mp hfree
  rw [hd] at hneg
  have hp := pos_of_neg_mul_neg b.hdet hneg
  have e : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1))
      = -((1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 + x1 ⬝ᵥ (N *ᵥ x1))) := by ring
  rw [e]
  linarith only [hp]

/-! ## Lemma T: the free light atom -/

/-- **LEMMA T (CF8 2.6, CF15 step (1d)): THE NUMBER `τ` OF THE FREE LIGHT ATOM IS POSITIVE.**  The
free light atom `x₁` has the squares `β₂ τ₁` and `β₃ τ₁` of two readings.  The pair `h₁, x₁` has
the two completions `h₂` and `y`, and the gap of `h₁, h₂, y` is positive semidefinite.

The proof.  The number `τ₁` is not negative, because `β₂ > 0`.  If `τ₁ = 0`, the vector
`z = N x₁` is orthogonal to `h₂` and `h₃`.  Then `F z = x₁` gives `z = (h₁ ⬝ z) h₁ - x₁`, and
the pair gap of `h₁, x₁` is zero, against `Gtz.Light9.pairGap_pos`. -/
theorem tau_free_pos {h1 h2 h3 x1 x2 x3 y : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (b : TwinBase h1 h2 h3 x1 x2 x3 N) (hh1 : 1 < h1 ⬝ᵥ h1)
    (t112 : IsTightGap (lightTripleGap h1 x1 h2)) (t11y : IsTightGap (lightTripleGap h1 x1 y))
    (t12y : (lightTripleGap h1 h2 y).PosSemidef) : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1) := by
  have hΔ := pairGap_pos hh1 t112 t11y t12y
  rcases lt_trichotomy (-1 - x1 ⬝ᵥ (N *ᵥ x1)) 0 with h | h | h
  · exfalso
    have hp := mul_neg_of_pos_of_neg b.hβ2 h
    rw [← b.q21] at hp
    exact absurd hp (not_lt.mpr (sq_nonneg _))
  · exfalso
    have e2 := b.q21
    have e3 := b.q31
    rw [h, mul_zero] at e2 e3
    have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
    have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
    have hz : lightTripleGap h1 h2 h3 *ᵥ (N *ᵥ x1) = x1 := by
      rw [mulVec_mulVec, b.hFN, one_mulVec]
    rw [gap_mulVec, z2, z3, zero_smul, zero_smul, add_zero, add_zero] at hz
    have E1 := congrArg (fun w : Fin 3 → ℝ => h1 ⬝ᵥ w) hz
    have E2 := congrArg (fun w : Fin 3 → ℝ => x1 ⬝ᵥ w) hz
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at E1 E2
    rw [dotProduct_comm x1 h1] at E2
    have hX : x1 ⬝ᵥ (N *ᵥ x1) = -1 := by linarith only [h]
    have e0 : (h1 ⬝ᵥ h1 - 1) * (x1 ⬝ᵥ x1 - 1) - (h1 ⬝ᵥ x1) ^ 2 = 0 := by
      linear_combination (-(h1 ⬝ᵥ h1 - 1)) * E2 - (h1 ⬝ᵥ h1 - 1) * hX + (h1 ⬝ᵥ x1) * E1
    rw [e0] at hΔ
    exact lt_irrefl _ hΔ
  · exact h

/-! ## The update of the inverse by one atom -/

/-- **THE UPDATE OF THE INVERSE BY ONE ATOM (Sherman and Morrison, with no division).**  The
matrix `F` is symmetric with the symmetric inverse `N`, and `t (yᵀ N y) = -(1 + t)` with
`t ≠ 0`.  Then `F + t y yᵀ` has the determinant `-t det F` and a symmetric inverse `N'` with the
readings `aᵀ N' b = aᵀ N b + (aᵀ N y) (yᵀ N b)`.

For a light atom `x` with `τ = -1 - xᵀ N x > 0` and a scale factor `μ² τ = 1` the hypothesis
holds with `y = μ x` and `t = τ`.  Blind to the field. -/
theorem exists_update_inverse {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hFsym : Fᵀ = F) (hdet : F.det ≠ 0) {y : Fin 3 → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hyy : t * (y ⬝ᵥ (N *ᵥ y)) = -(1 + t)) :
    ∃ N' : Matrix (Fin 3) (Fin 3) ℝ, (F + t • atomMatrix y) * N' = 1 ∧ N'ᵀ = N' ∧
      (F + t • atomMatrix y).det = -(t * F.det) ∧
      ∀ a b : Fin 3 → ℝ, a ⬝ᵥ (N' *ᵥ b)
        = a ⬝ᵥ (N *ᵥ b) + (a ⬝ᵥ (N *ᵥ y)) * (y ⬝ᵥ (N *ᵥ b)) := by
  have hd : (F + t • atomMatrix y).det = -(t * F.det) := by
    have h := det_three_readings hFN hsym y 0 0 t 0 0
    have e : F + t • atomMatrix y + (0 : ℝ) • atomMatrix 0 + (0 : ℝ) • atomMatrix 0
        = F + t • atomMatrix y := by
      simp only [zero_smul, add_zero]
    rw [e] at h
    rw [h]
    linear_combination F.det * hyy
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G = F + t • atomMatrix y := ⟨_, rfl⟩
  rw [← hG] at hd ⊢
  have hunit : IsUnit G.det := by
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero ht hdet))
  have hGsym : Gᵀ = G := by
    rw [hG, transpose_add, transpose_smul, hFsym, atomMatrix, transpose_vecMulVec]
  refine ⟨G⁻¹, Matrix.mul_nonsing_inv _ hunit, ?_, hd, ?_⟩
  · rw [Matrix.transpose_nonsing_inv, hGsym]
  · intro a b
    have f1 : F *ᵥ (N *ᵥ b) = b := by rw [mulVec_mulVec, hFN, one_mulVec]
    have f2 : F *ᵥ (N *ᵥ y) = y := by rw [mulVec_mulVec, hFN, one_mulVec]
    have f3 : atomMatrix y *ᵥ (N *ᵥ b) = (y ⬝ᵥ (N *ᵥ b)) • y := by
      rw [atomMatrix, vecMulVec_mulVec_eq]
    have f4 : atomMatrix y *ᵥ (N *ᵥ y) = (y ⬝ᵥ (N *ᵥ y)) • y := by
      rw [atomMatrix, vecMulVec_mulVec_eq]
    have hv : G *ᵥ (N *ᵥ b + (y ⬝ᵥ (N *ᵥ b)) • (N *ᵥ y)) = b := by
      rw [hG]
      simp only [add_mulVec, mulVec_add, mulVec_smul, Matrix.smul_mulVec, f1, f2, f3, f4]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (y ⬝ᵥ (N *ᵥ b) * y i) * hyy
    have h1 : G⁻¹ *ᵥ (G *ᵥ (N *ᵥ b + (y ⬝ᵥ (N *ᵥ b)) • (N *ᵥ y)))
        = N *ᵥ b + (y ⬝ᵥ (N *ᵥ b)) • (N *ᵥ y) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec]
    rw [hv] at h1
    rw [h1, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring

/-! ## The determinant of a matching triple at `β₁ = 0` -/

/-- **THE DETERMINANT OF A MATCHING TRIPLE AT `β₁ = 0` (CF15 step (1e) (iv)).**  The form `F` is
symmetric with the symmetric inverse `N`.  The vector `p` has `pᵀ N p = 1` (the pivot atom with
`β = 0`) and the reading zero with `y`.  The vectors `q, x, y` are a scaled pivot atom and two
scaled light atoms: `b_q (qᵀ N q) = 1 - b_q`, `t (xᵀ N x) = -(1 + t)` for `x` and for `y`, and
the cross reading of `q` and `y` has the square one.  Then

    det (F - p pᵀ - b_q q qᵀ + t_x x xᵀ + t_y y yᵀ)
      = -det F · t_y b_q t_x · l ((1 - K²) l + 2 f (c_x + c_y K))

with `l = pᵀ N q`, `f = pᵀ N x`, `c_x = qᵀ N x`, `c_y = qᵀ N y`, `K = xᵀ N y`.

The proof.  The matrix `F + t_y y yᵀ` has the inverse `N' = N + (N y) (N y)ᵀ`
(`exists_update_inverse`).  The readings of `N'` are `pᵀ N' p = 1`, `b_q (qᵀ N' q) = 1`,
`pᵀ N' q = l`, `pᵀ N' x = f`, `qᵀ N' x = c_x + c_y K`, `xᵀ N' x = xᵀ N x + K²`.  The rank-three
determinant `Gtz.Light9.det_three_readings` gives the result.  Blind to the field. -/
theorem det_of_beta_zero {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hFsym : Fᵀ = F) (hdet : F.det ≠ 0) {p q x y : Fin 3 → ℝ} {bq tx ty l f cx cy K : ℝ}
    (hty : ty ≠ 0) (hpp : p ⬝ᵥ (N *ᵥ p) = 1) (hpy : p ⬝ᵥ (N *ᵥ y) = 0)
    (hqq : bq * (q ⬝ᵥ (N *ᵥ q)) = 1 - bq) (hxx : tx * (x ⬝ᵥ (N *ᵥ x)) = -(1 + tx))
    (hyy : ty * (y ⬝ᵥ (N *ᵥ y)) = -(1 + ty)) (hpq : p ⬝ᵥ (N *ᵥ q) = l)
    (hpx : p ⬝ᵥ (N *ᵥ x) = f) (hqx : q ⬝ᵥ (N *ᵥ x) = cx) (hqy : q ⬝ᵥ (N *ᵥ y) = cy)
    (hcy : cy ^ 2 = 1) (hxy : x ⬝ᵥ (N *ᵥ y) = K) :
    (F + (-1 : ℝ) • atomMatrix p + (-bq) • atomMatrix q + tx • atomMatrix x
        + ty • atomMatrix y).det
      = -(F.det * (ty * bq * tx * (l * ((1 - K ^ 2) * l + 2 * f * (cx + cy * K))))) := by
  obtain ⟨N', hGN, hN'sym, hGdet, hread⟩ := exists_update_inverse hFN hsym hFsym hdet hty hyy
  have sw := fun a b : Fin 3 → ℝ => dot_mulVec_comm hsym a b
  have rpp : p ⬝ᵥ (N' *ᵥ p) = 1 := by rw [hread, hpp, hpy, zero_mul, add_zero]
  have rqq : q ⬝ᵥ (N' *ᵥ q) = q ⬝ᵥ (N *ᵥ q) + cy * cy := by rw [hread, sw y q, hqy]
  have rxx : x ⬝ᵥ (N' *ᵥ x) = x ⬝ᵥ (N *ᵥ x) + K * K := by rw [hread, sw y x, hxy]
  have rqx : q ⬝ᵥ (N' *ᵥ x) = cx + cy * K := by rw [hread, hqx, hqy, sw y x, hxy]
  have rpx : p ⬝ᵥ (N' *ᵥ x) = f := by rw [hread, hpx, hpy, zero_mul, add_zero]
  have rpq : p ⬝ᵥ (N' *ᵥ q) = l := by rw [hread, hpq, hpy, zero_mul, add_zero]
  have e : F + (-1 : ℝ) • atomMatrix p + (-bq) • atomMatrix q + tx • atomMatrix x
        + ty • atomMatrix y
      = F + ty • atomMatrix y + (-1 : ℝ) • atomMatrix p + (-bq) • atomMatrix q
        + tx • atomMatrix x := by
    abel
  rw [e, det_three_readings hGN hN'sym p q x (-1) (-bq) tx, hGdet, rpp, rqq, rxx, rqx, rpx, rpq]
  linear_combination (ty * F.det * tx * f ^ 2) * hqq + (ty * F.det * tx * f ^ 2 * bq) * hcy
    + (ty * F.det * bq * l ^ 2) * hxx

/-- **THE DETERMINANT OF A MATCHING TRIPLE AT `β₁ = 0`, IN A GAUGE (CF15 step (1e) (iv)).**  The
pivot atom `p` has `pᵀ N p = 1` and the reading zero with the light atom `y`.  The pivot atom
`h` and the light atoms `x, y` have scale factors `κ² β = 1`, `μ² τ = 1`, and the scaled cross
readings of `h` are `c_x` and `c_y = ±1`.  Then the gap `F - p pᵀ - h hᵀ + x xᵀ + y yᵀ` has the
determinant `-det F · τ_y β τ_x · l ((1 - K²) l + 2 f (c_x + c_y K))` with the scaled readings
`l = κ pᵀ N h`, `f = μ_x pᵀ N x`, `K = μ_x μ_y xᵀ N y`. -/
theorem det_gap_of_beta_zero {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hFsym : Fᵀ = F) (hdet : F.det ≠ 0) {p hj x y : Fin 3 → ℝ} {κ μx μy cx cy : ℝ}
    (hκ : κ * κ * (1 - hj ⬝ᵥ (N *ᵥ hj)) = 1) (hμx : μx * μx * (-1 - x ⬝ᵥ (N *ᵥ x)) = 1)
    (hμy : μy * μy * (-1 - y ⬝ᵥ (N *ᵥ y)) = 1) (hpp : p ⬝ᵥ (N *ᵥ p) = 1)
    (hpy : p ⬝ᵥ (N *ᵥ y) = 0) (hcx : κ * μx * (hj ⬝ᵥ (N *ᵥ x)) = cx)
    (hcy : κ * μy * (hj ⬝ᵥ (N *ᵥ y)) = cy) (hcy2 : cy ^ 2 = 1) :
    (F - atomMatrix p - atomMatrix hj + atomMatrix x + atomMatrix y).det
      = -(F.det * ((-1 - y ⬝ᵥ (N *ᵥ y)) * (1 - hj ⬝ᵥ (N *ᵥ hj)) * (-1 - x ⬝ᵥ (N *ᵥ x))
        * (κ * (p ⬝ᵥ (N *ᵥ hj)) * ((1 - (μx * μy * (x ⬝ᵥ (N *ᵥ y))) ^ 2)
            * (κ * (p ⬝ᵥ (N *ᵥ hj)))
          + 2 * (μx * (p ⬝ᵥ (N *ᵥ x))) * (cx + cy * (μx * μy * (x ⬝ᵥ (N *ᵥ y)))))))) := by
  have h := det_of_beta_zero hFN hsym hFsym hdet (p := p) (q := κ • hj) (x := μx • x)
    (y := μy • y) (bq := 1 - hj ⬝ᵥ (N *ᵥ hj)) (tx := -1 - x ⬝ᵥ (N *ᵥ x))
    (ty := -1 - y ⬝ᵥ (N *ᵥ y)) (l := κ * (p ⬝ᵥ (N *ᵥ hj))) (f := μx * (p ⬝ᵥ (N *ᵥ x)))
    (cx := cx) (cy := cy) (K := μx * μy * (x ⬝ᵥ (N *ᵥ y)))
    (Frame.pos_of_scale hμy).ne' hpp
    (by rw [mulVec_smul, dotProduct_smul, hpy, smul_zero])
    (by rw [smul_reading]; exact Frame.beta_lam hκ)
    (by rw [smul_reading]; exact Frame.tau_nu hμx)
    (by rw [smul_reading]; exact Frame.tau_nu hμy)
    (by rw [mulVec_smul, dotProduct_smul, smul_eq_mul])
    (by rw [mulVec_smul, dotProduct_smul, smul_eq_mul])
    (by rw [smul_reading]; exact hcx)
    (by rw [smul_reading]; exact hcy)
    hcy2 (smul_reading N μx μy x y)
  have em : F + (-1 : ℝ) • atomMatrix p + (-(1 - hj ⬝ᵥ (N *ᵥ hj))) • atomMatrix (κ • hj)
        + (-1 - x ⬝ᵥ (N *ᵥ x)) • atomMatrix (μx • x)
        + (-1 - y ⬝ᵥ (N *ᵥ y)) • atomMatrix (μy • y)
      = F - atomMatrix p - atomMatrix hj + atomMatrix x + atomMatrix y := by
    simp only [neg_smul, one_smul, Frame.smul_atom_scale hκ, Frame.smul_atom_scale hμx,
      Frame.smul_atom_scale hμy]
    abel
  rw [em] at h
  exact h

/-! ## The determinant of a matching triple at `τ = 0` -/

/-- **THE DETERMINANT OF A MATCHING TRIPLE AT `τ = 0` (CF12 3.0 (P2)).**  The form `F` is symmetric
with the symmetric inverse `N`.  The vector `p` has `pᵀ N p = -1` (the light atom with `τ = 0`)
and the reading zero with `y`.  The vector `y` is a scaled pivot atom with
`b_y (yᵀ N y) = 1 - b_y`, the vector `q` is a scaled light atom with `t_q (qᵀ N q) = -(1 + t_q)`,
and the cross reading of `q` and `y` has the square one.  The vector `x` is not scaled.  Then

    det (F + p pᵀ - b_y y yᵀ + t_q q qᵀ - x xᵀ)
      = -det F · b_y t_q · k ((1 - xᵀ N x - l²) k + 2 g (n + c_q l))

with `k = pᵀ N q`, `g = pᵀ N x`, `l = xᵀ N y`, `n = qᵀ N x`, `c_q = qᵀ N y`.  This is the image
of `det_of_beta_zero` under the exchange of the two sides.  Blind to the field. -/
theorem det_of_tau_zero {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hFsym : Fᵀ = F) (hdet : F.det ≠ 0) {p q x y : Fin 3 → ℝ} {bY tq k g l cq n : ℝ}
    (hbY : bY ≠ 0) (hpp : p ⬝ᵥ (N *ᵥ p) = -1) (hpy : p ⬝ᵥ (N *ᵥ y) = 0)
    (hyy : bY * (y ⬝ᵥ (N *ᵥ y)) = 1 - bY) (hqq : tq * (q ⬝ᵥ (N *ᵥ q)) = -(1 + tq))
    (hqy : q ⬝ᵥ (N *ᵥ y) = cq) (hcq : cq ^ 2 = 1) (hpq : p ⬝ᵥ (N *ᵥ q) = k)
    (hpx : p ⬝ᵥ (N *ᵥ x) = g) (hxy : x ⬝ᵥ (N *ᵥ y) = l) (hqx : q ⬝ᵥ (N *ᵥ x) = n) :
    (F + atomMatrix p + (-bY) • atomMatrix y + tq • atomMatrix q
        + (-1 : ℝ) • atomMatrix x).det
      = -(F.det * (bY * tq * (k * ((1 - x ⬝ᵥ (N *ᵥ x) - l ^ 2) * k + 2 * g * (n + cq * l)))))
    := by
  obtain ⟨N', hGN, hN'sym, hGdet, hread⟩ := exists_update_inverse hFN hsym hFsym hdet
    (t := -bY) (y := y) (neg_ne_zero.mpr hbY) (by linear_combination -hyy)
  have sw := fun a b : Fin 3 → ℝ => dot_mulVec_comm hsym a b
  have rpp : p ⬝ᵥ (N' *ᵥ p) = -1 := by rw [hread, hpp, hpy, zero_mul, add_zero]
  have rqq : q ⬝ᵥ (N' *ᵥ q) = q ⬝ᵥ (N *ᵥ q) + cq * cq := by rw [hread, sw y q, hqy]
  have rxx : x ⬝ᵥ (N' *ᵥ x) = x ⬝ᵥ (N *ᵥ x) + l * l := by rw [hread, sw y x, hxy]
  have rqx : q ⬝ᵥ (N' *ᵥ x) = n + cq * l := by rw [hread, hqx, hqy, sw y x, hxy]
  have rpx : p ⬝ᵥ (N' *ᵥ x) = g := by rw [hread, hpx, hpy, zero_mul, add_zero]
  have rpq : p ⬝ᵥ (N' *ᵥ q) = k := by rw [hread, hpq, hpy, zero_mul, add_zero]
  have e : F + atomMatrix p + (-bY) • atomMatrix y + tq • atomMatrix q
        + (-1 : ℝ) • atomMatrix x
      = F + (-bY) • atomMatrix y + (1 : ℝ) • atomMatrix p + tq • atomMatrix q
        + (-1 : ℝ) • atomMatrix x := by
    rw [one_smul]
    abel
  rw [e, det_three_readings hGN hN'sym p q x 1 tq (-1), hGdet, rpp, rqq, rxx, rqx, rpx, rpq]
  linear_combination (bY * F.det * g ^ 2) * hqq + (bY * F.det * g ^ 2 * tq) * hcq

/-- **THE DETERMINANT OF A MATCHING TRIPLE AT `τ = 0`, IN A GAUGE (CF12 3.0 (P2)).**  The light atom
`p` has `pᵀ N p = -1` and the reading zero with the pivot atom `h`.  The pivot atom `h` and the
light atom `q` have scale factors `κ² β = 1`, `μ² τ = 1`, and their scaled cross reading is
`c = ±1`.  Then the gap `F - x xᵀ - h hᵀ + q qᵀ + p pᵀ` has the determinant
`-det F · β τ · k ((1 - xᵀ N x - l²) k + 2 g (n + c l))` with `k = μ pᵀ N q`, `g = pᵀ N x`,
`l = κ xᵀ N h`, `n = μ qᵀ N x`. -/
theorem det_gap_of_tau_zero {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hFsym : Fᵀ = F) (hdet : F.det ≠ 0) {p hj q x : Fin 3 → ℝ} {κ μ c : ℝ}
    (hκ : κ * κ * (1 - hj ⬝ᵥ (N *ᵥ hj)) = 1) (hμ : μ * μ * (-1 - q ⬝ᵥ (N *ᵥ q)) = 1)
    (hpp : p ⬝ᵥ (N *ᵥ p) = -1) (hpy : p ⬝ᵥ (N *ᵥ hj) = 0)
    (hc : κ * μ * (hj ⬝ᵥ (N *ᵥ q)) = c) (hc2 : c ^ 2 = 1) :
    (F - atomMatrix x - atomMatrix hj + atomMatrix q + atomMatrix p).det
      = -(F.det * ((1 - hj ⬝ᵥ (N *ᵥ hj)) * (-1 - q ⬝ᵥ (N *ᵥ q))
        * (μ * (p ⬝ᵥ (N *ᵥ q)) * ((1 - x ⬝ᵥ (N *ᵥ x) - (κ * (x ⬝ᵥ (N *ᵥ hj))) ^ 2)
            * (μ * (p ⬝ᵥ (N *ᵥ q)))
          + 2 * (p ⬝ᵥ (N *ᵥ x)) * (μ * (q ⬝ᵥ (N *ᵥ x)) + c * (κ * (x ⬝ᵥ (N *ᵥ hj)))))))) := by
  have h := det_of_tau_zero hFN hsym hFsym hdet (p := p) (q := μ • q) (x := x) (y := κ • hj)
    (bY := 1 - hj ⬝ᵥ (N *ᵥ hj)) (tq := -1 - q ⬝ᵥ (N *ᵥ q)) (k := μ * (p ⬝ᵥ (N *ᵥ q)))
    (g := p ⬝ᵥ (N *ᵥ x)) (l := κ * (x ⬝ᵥ (N *ᵥ hj))) (cq := c) (n := μ * (q ⬝ᵥ (N *ᵥ x)))
    (Frame.pos_of_scale hκ).ne' hpp
    (by rw [mulVec_smul, dotProduct_smul, hpy, smul_zero])
    (by rw [smul_reading]; exact Frame.beta_lam hκ)
    (by rw [smul_reading]; exact Frame.tau_nu hμ)
    (by rw [smul_reading, dot_mulVec_comm hsym q hj]; linear_combination hc)
    hc2
    (by rw [mulVec_smul, dotProduct_smul, smul_eq_mul])
    rfl
    (by rw [mulVec_smul, dotProduct_smul, smul_eq_mul])
    (by rw [smul_dotProduct, smul_eq_mul])
  have em : F + atomMatrix p + (-(1 - hj ⬝ᵥ (N *ᵥ hj))) • atomMatrix (κ • hj)
        + (-1 - q ⬝ᵥ (N *ᵥ q)) • atomMatrix (μ • q) + (-1 : ℝ) • atomMatrix x
      = F - atomMatrix x - atomMatrix hj + atomMatrix q + atomMatrix p := by
    simp only [neg_smul, one_smul, Frame.smul_atom_scale hκ, Frame.smul_atom_scale hμ]
    abel
  rw [em] at h
  exact h

/-! ## Two tools for the twin steps -/

/-- A vector that is orthogonal to the three atoms of a positive semidefinite gap is zero. -/
theorem eq_zero_of_orthogonal_psd {a b c m : Fin 3 → ℝ}
    (hpsd : (lightTripleGap a b c).PosSemidef) (ha : a ⬝ᵥ m = 0) (hb : b ⬝ᵥ m = 0)
    (hc : c ⬝ᵥ m = 0) : m = 0 := by
  have k := quad_nonneg hpsd m
  rw [quad_gap, ha, hb, hc] at k
  by_contra hne
  have hpos := dot_self_pos hne
  linarith only [k, hpos]

/-- **THE TWIN CASE WITH A LIGHT WEIGHT (CF12 3.0 (P2), CF12 3.3 (ii), the twin identity L8 of
CF22).**  A nonzero combination `p = c₂ h₂ + c₃ h₃` has the reading zero at `h₁`, `x₁` and `x₃`.
Put `u = N p` and `l = h₂ × h₃`.  Then `uᵀ F l = p ⬝ l = 0` gives `l ⬝ u = 0`, and the Parseval
identity gives `r₂ (x₂ ⬝ l) (x₂ ⬝ u) = 0`.  The weight `r₂` is not zero, so the quadric
`u lᵀ + l uᵀ` is zero at the six atoms.  This is `Gtz.Pivot.false_of_twin` with the pivot atom
`h₁` in the place of the light atom `x₂`. -/
theorem false_of_twin_light {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 : ℝ} (hFN : lightTripleGap h1 h2 h3 * N = 1) (hsym : Nᵀ = N)
    (hc23 : h2 ⨯₃ h3 ≠ 0)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) (hr2 : r2 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    {c2 c3 : ℝ} (hc : c2 ≠ 0 ∨ c3 ≠ 0)
    (eh : c2 * (h2 ⬝ᵥ (N *ᵥ h1)) + c3 * (h3 ⬝ᵥ (N *ᵥ h1)) = 0)
    (e1 : c2 * (h2 ⬝ᵥ (N *ᵥ x1)) + c3 * (h3 ⬝ᵥ (N *ᵥ x1)) = 0)
    (e3 : c2 * (h2 ⬝ᵥ (N *ᵥ x3)) + c3 * (h3 ⬝ᵥ (N *ᵥ x3)) = 0) : False := by
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ, p = c2 • h2 + c3 • h3 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, u = N *ᵥ p := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin 3 → ℝ, l = h2 ⨯₃ h3 := ⟨_, rfl⟩
  have hl0 : l ≠ 0 := by rw [hl]; exact hc23
  have hp0 : p ≠ 0 := by
    intro h0
    rw [hp] at h0
    obtain ⟨z2, z3⟩ := comb_eq_zero_of_cross_ne hc23 h0
    rcases hc with h | h
    · exact h z2
    · exact h z3
  have hFu : lightTripleGap h1 h2 h3 *ᵥ u = p := by rw [hu, mulVec_mulVec, hFN, one_mulVec]
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hFu
    exact hp0 hFu.symm
  have hl2 : h2 ⬝ᵥ l = 0 := by rw [hl]; exact dot_self_cross h2 h3
  have hl3 : h3 ⬝ᵥ l = 0 := by rw [hl]; exact dot_cross_self h2 h3
  have hux : ∀ x : Fin 3 → ℝ, c2 * (h2 ⬝ᵥ (N *ᵥ x)) + c3 * (h3 ⬝ᵥ (N *ᵥ x)) = 0 →
      x ⬝ᵥ u = 0 := by
    intro x hx
    rw [hu, dot_mulVec_comm hsym x p, hp, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    exact hx
  have hu1 := hux x1 e1
  have hu3 := hux x3 e3
  have huh := hux h1 eh
  have hpl : p ⬝ᵥ l = 0 := by
    rw [hp, add_dotProduct, smul_dotProduct, smul_dotProduct, hl2, hl3]
    simp
  have hF : l ⬝ᵥ (lightTripleGap h1 h2 h3 *ᵥ u)
      = (h1 ⬝ᵥ l) * (h1 ⬝ᵥ u) + (h2 ⬝ᵥ l) * (h2 ⬝ᵥ u) + (h3 ⬝ᵥ l) * (h3 ⬝ᵥ u) - l ⬝ᵥ u := by
    rw [lightTripleGap, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_add, dot_atomMatrix_mulVec, dot_atomMatrix_mulVec,
      dot_atomMatrix_mulVec]
  rw [hFu, dotProduct_comm l p, hpl, hl2, hl3, huh] at hF
  have hlu : l ⬝ᵥ u = 0 := by linarith only [hF]
  have P := parseval_dot hpars l u
  have hx2 : (x2 ⬝ᵥ l) * (x2 ⬝ᵥ u) = 0 := by
    have e : r2 * ((x2 ⬝ᵥ l) * (x2 ⬝ᵥ u)) = 0 := by
      linear_combination P - (s1 * (h1 ⬝ᵥ l)) * huh - (s2 * (h2 ⬝ᵥ u)) * hl2
        - (s3 * (h3 ⬝ᵥ u)) * hl3 - (r1 * (x1 ⬝ᵥ l)) * hu1 - (r3 * (x3 ⬝ᵥ l)) * hu3 + hlu
    exact (mul_eq_zero.mp e).resolve_left hr2
  have hS := hquad (vecMulVec u l + vecMulVec l u)
    (by rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm])
    (by rw [quad_rank_two, dotProduct_comm u h1, huh]; ring)
    (by rw [quad_rank_two, dotProduct_comm l h2, hl2]; ring)
    (by rw [quad_rank_two, dotProduct_comm l h3, hl3]; ring)
    (by rw [quad_rank_two, dotProduct_comm u x1, hu1]; ring)
    (by rw [quad_rank_two, dotProduct_comm u x2, dotProduct_comm l x2]
        linear_combination 2 * hx2)
    (by rw [quad_rank_two, dotProduct_comm u x3, hu3]; ring)
  have q2 := quad_rank_two u l (u + l)
  rw [hS, zero_mulVec, dotProduct_zero, dotProduct_add, dotProduct_add, dotProduct_comm u l,
    hlu] at q2
  nlinarith [mul_pos (dot_self_pos hu0) (dot_self_pos hl0)]

/-! ## A matching triple in a gauge with four signs -/

/-- **THE DETERMINANT OF A MATCHING TRIPLE IN A GAUGE (CF6 2.5, CF13 step (0g)).**  The form `F` has
the symmetric inverse `N`.  Two pivot atoms and two light atoms have scale factors with
`κ² β = 1` and `μ² τ = 1`, and the scaled cross readings are `-1, 1, 1, ε`.  Then the gap of the
third pivot atom and the two light atoms has the determinant
`det F · β β τ τ · (K - 1) (Λ - 1) ((K + 1) (Λ + 1) - 2 (1 - ε))`.  This is the first step of
the proof of `Gtz.Pivot.matching_relation`, as a statement.  Blind to the field. -/
theorem det_matching_gauge {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    {hi hj xi xj : Fin 3 → ℝ} {κi κj μi μj ε : ℝ}
    (hκi : κi * κi * (1 - hi ⬝ᵥ (N *ᵥ hi)) = 1) (hκj : κj * κj * (1 - hj ⬝ᵥ (N *ᵥ hj)) = 1)
    (hμi : μi * μi * (-1 - xi ⬝ᵥ (N *ᵥ xi)) = 1) (hμj : μj * μj * (-1 - xj ⬝ᵥ (N *ᵥ xj)) = 1)
    (e11 : κi * μi * (hi ⬝ᵥ (N *ᵥ xi)) = -1) (e12 : κi * μj * (hi ⬝ᵥ (N *ᵥ xj)) = 1)
    (e21 : κj * μi * (hj ⬝ᵥ (N *ᵥ xi)) = 1) (e22 : κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) = ε) :
    (F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj).det
      = F.det * ((1 - hi ⬝ᵥ (N *ᵥ hi)) * (1 - hj ⬝ᵥ (N *ᵥ hj)) * (-1 - xi ⬝ᵥ (N *ᵥ xi))
        * (-1 - xj ⬝ᵥ (N *ᵥ xj))
        * ((μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) - 1) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) - 1)
          * ((μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) + 1) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) + 1)
            - 2 * (1 - ε)))) := by
  have d := det_matching hFN (ci := κi • hi) (cj := κj • hj) (wi := μi • xi) (wj := μj • xj)
    (βi := 1 - hi ⬝ᵥ (N *ᵥ hi)) (βj := 1 - hj ⬝ᵥ (N *ᵥ hj))
    (τi := -1 - xi ⬝ᵥ (N *ᵥ xi)) (τj := -1 - xj ⬝ᵥ (N *ᵥ xj))
    (l := κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) (κ := μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) (ε := ε)
    (by rw [smul_reading]; exact Frame.beta_lam hκi)
    (by rw [smul_reading]; exact Frame.beta_lam hκj)
    (by rw [smul_reading]; exact Frame.tau_nu hμi)
    (by rw [smul_reading]; exact Frame.tau_nu hμj)
    (by rw [smul_reading])
    (by rw [smul_reading, dot_mulVec_comm hsym hj hi]; ring)
    (by rw [smul_reading])
    (by rw [smul_reading, dot_mulVec_comm hsym xj xi]; ring)
    (by rw [smul_reading]; exact e11)
    (by rw [smul_reading, dot_mulVec_comm hsym xi hi]; linear_combination e11)
    (by rw [smul_reading]; exact e12)
    (by rw [smul_reading, dot_mulVec_comm hsym xj hi]; linear_combination e12)
    (by rw [smul_reading]; exact e21)
    (by rw [smul_reading, dot_mulVec_comm hsym xi hj]; linear_combination e21)
    (by rw [smul_reading]; exact e22)
    (by rw [smul_reading, dot_mulVec_comm hsym xj hj]; linear_combination e22)
  have em : F + (-(1 - hi ⬝ᵥ (N *ᵥ hi))) • atomMatrix (κi • hi)
        + (-(1 - hj ⬝ᵥ (N *ᵥ hj))) • atomMatrix (κj • hj)
        + (-1 - xi ⬝ᵥ (N *ᵥ xi)) • atomMatrix (μi • xi)
        + (-1 - xj ⬝ᵥ (N *ᵥ xj)) • atomMatrix (μj • xj)
      = F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj := by
    simp only [neg_smul, Frame.smul_atom_scale hκi, Frame.smul_atom_scale hκj,
      Frame.smul_atom_scale hμi, Frame.smul_atom_scale hμj]
    abel
  rw [em] at d
  exact d

/-- **A TIGHT MATCHING TRIPLE IN A GAUGE WITH FOUR SIGNS (the minor rule (M1) of CF12 3.1).**  Two
pivot atoms and two light atoms have scale factors, and the scaled cross readings are
`p, q, r, s` with `p² = q² = r² = 1`.  The scaled readings `K` and `Λ` of the two pairs have
squares above one, and the gap of the third pivot atom and the two light atoms has the
determinant zero.  Then `(1 - p q K) (1 - p r Λ) = 2 (1 + p q r s)`.

The proof is `det_matching_gauge` after the sign changes `κⱼ → -p r κⱼ`, `μᵢ → -p μᵢ`,
`μⱼ → q μⱼ` of the scale factors. -/
theorem matching_signed {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det ≠ 0) {hi hj xi xj : Fin 3 → ℝ} {κi κj μi μj p q r s : ℝ}
    (hκi : κi * κi * (1 - hi ⬝ᵥ (N *ᵥ hi)) = 1) (hκj : κj * κj * (1 - hj ⬝ᵥ (N *ᵥ hj)) = 1)
    (hμi : μi * μi * (-1 - xi ⬝ᵥ (N *ᵥ xi)) = 1) (hμj : μj * μj * (-1 - xj ⬝ᵥ (N *ᵥ xj)) = 1)
    (e11 : κi * μi * (hi ⬝ᵥ (N *ᵥ xi)) = p) (e12 : κi * μj * (hi ⬝ᵥ (N *ᵥ xj)) = q)
    (e21 : κj * μi * (hj ⬝ᵥ (N *ᵥ xi)) = r) (e22 : κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) = s)
    (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) (hr : r ^ 2 = 1)
    (hK : 1 < (μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) ^ 2)
    (hΛ : 1 < (κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) ^ 2)
    (h0 : (F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj).det = 0) :
    (1 - p * q * (μi * μj * (xi ⬝ᵥ (N *ᵥ xj))))
        * (1 - p * r * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj)))) = 2 * (1 + p * q * r * s) := by
  have d := det_matching_gauge hFN hsym (hi := hi) (hj := hj) (xi := xi) (xj := xj) (κi := κi)
    (κj := -(p * r) * κj) (μi := -p * μi) (μj := q * μj) (ε := -(p * q * r) * s) hκi
    (by linear_combination (p ^ 2 * r ^ 2) * hκj + r ^ 2 * hp + hr)
    (by linear_combination (p ^ 2) * hμi + hp) (by linear_combination (q ^ 2) * hμj + hq)
    (by linear_combination (-p) * e11 - hp) (by linear_combination q * e12 + hq)
    (by linear_combination (p ^ 2 * r) * e21 + r ^ 2 * hp + hr)
    (by linear_combination (-(p * q * r)) * e22)
  rw [h0] at d
  have h1 := (mul_eq_zero.mp d.symm).resolve_left hdet
  have hpos := mul_pos (mul_pos (mul_pos (Frame.pos_of_scale hκi) (Frame.pos_of_scale hκj))
    (Frame.pos_of_scale hμi)) (Frame.pos_of_scale hμj)
  have h2 := (mul_eq_zero.mp h1).resolve_left hpos.ne'
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) := ⟨_, rfl⟩
  rw [← hKd] at hK
  rw [← hLd] at hΛ
  rw [← hKd, ← hLd]
  have e2 : (-(p * q) * K - 1) * (-(p * r) * L - 1)
      * ((-(p * q) * K + 1) * (-(p * r) * L + 1) - 2 * (1 + p * q * r * s)) = 0 := by
    rw [hKd, hLd]
    linear_combination h2
  have nK : -(p * q) * K - 1 ≠ 0 := by
    intro h
    have e : K ^ 2 = 1 := by
      linear_combination (-(p * q) * K + 1) * h - K ^ 2 * (q ^ 2 * hp + hq)
    linarith only [hK, e]
  have nL : -(p * r) * L - 1 ≠ 0 := by
    intro h
    have e : L ^ 2 = 1 := by
      linear_combination (-(p * r) * L + 1) * h - L ^ 2 * (r ^ 2 * hp + hr)
    linarith only [hΛ, e]
  have h3 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero nK nL)
  linear_combination h3

/-! ## The identity `N F N = N` in the readings -/

/-- **THE IDENTITY `N F N = N` IN THE READINGS (the Parseval line of CF15 step (1e) (v), the twin
identity L8 of CF22).**  The form `F = Σ tₑ yₑ yₑᵀ` of six vectors has the right inverse `N`.
Then `Σ tₑ (yₑᵀ N p) (yₑᵀ N q) = qᵀ N p` for each two vectors `p, q`.  Blind to the field. -/
theorem reading_of_frame {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    {y1 y2 y3 y4 y5 y6 : Fin 3 → ℝ} {t1 t2 t3 t4 t5 t6 : ℝ}
    (hF : F = t1 • atomMatrix y1 + t2 • atomMatrix y2 + t3 • atomMatrix y3 + t4 • atomMatrix y4
      + t5 • atomMatrix y5 + t6 • atomMatrix y6) (p q : Fin 3 → ℝ) :
    t1 * ((y1 ⬝ᵥ (N *ᵥ p)) * (y1 ⬝ᵥ (N *ᵥ q))) + t2 * ((y2 ⬝ᵥ (N *ᵥ p)) * (y2 ⬝ᵥ (N *ᵥ q)))
        + t3 * ((y3 ⬝ᵥ (N *ᵥ p)) * (y3 ⬝ᵥ (N *ᵥ q)))
        + t4 * ((y4 ⬝ᵥ (N *ᵥ p)) * (y4 ⬝ᵥ (N *ᵥ q)))
        + t5 * ((y5 ⬝ᵥ (N *ᵥ p)) * (y5 ⬝ᵥ (N *ᵥ q)))
        + t6 * ((y6 ⬝ᵥ (N *ᵥ p)) * (y6 ⬝ᵥ (N *ᵥ q))) = q ⬝ᵥ (N *ᵥ p) := by
  have hd : (N *ᵥ p) ⬝ᵥ (F *ᵥ (N *ᵥ q)) = (N *ᵥ p) ⬝ᵥ q := by
    rw [mulVec_mulVec, hFN, one_mulVec]
  rw [hF] at hd
  simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dot_atomMatrix_mulVec] at hd
  rw [dotProduct_comm (N *ᵥ p) q] at hd
  linear_combination hd

end TypeCGauge

end Gtz
