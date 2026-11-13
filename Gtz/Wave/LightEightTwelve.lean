/-
# The classes 12.C and 12.H of twelve tight triples: Theorem C12 and Theorem H12 (agent LA11)

## What this module does

The module gives kernel proofs of two theorems of agent CF8 (verified by agent VF3) about six
vectors of `ℝ³` with twelve tight triples.  The six vectors have a Parseval identity with weights
in `(0, 1)`, and each vector has a square norm above one.

* **Theorem C12** (`Gtz.one_lt_sum_of_c12`).  The twelve triples
  `124 125 134 135 136 146 156 235 236 245 246 345` are tight, the gaps of 145 and 456 are not
  positive semidefinite, and the gaps of 256 and 346 are not positive definite.  Then the weight
  sum is above one.
* **The crux form of C12** (`Gtz.SixThreeCrux.false_of_c12_mem_chartArgmaxFamily`).  No crux has
  the twelve triples of the class 12.C in its argmax family.
* **Theorem H12** (`Gtz.one_lt_sum_of_h12`).  The twelve triples
  `123 124 125 134 135 146 156 236 245 256 345 346` are tight, and the gaps of 145 and 456 are not
  positive semidefinite.  Then the weight sum is above one.
* **The crux form of H12** (`Gtz.SixThreeCrux.false_of_h12_mem_chartArgmaxFamily`).  No crux has
  the twelve triples of the class 12.H in its argmax family.

In the two theorems the atoms `1, 4, 5` are linearly independent.  This hypothesis is redundant
(`Gtz.linearIndependent_of_c12`, `Gtz.linearIndependent_of_h12`).

## The method

The model is `Gtz.Light9.one_lt_weight_sum_of_basis` of the module `Gtz.Wave.LightNineMatching`.
The pivot triple `H` has the gap `F` with a negative determinant and the inverse `N`.  The
readings of `N` at the scaled atoms are a symmetric `6 × 6` matrix of rank three.  Eight of the
nine cross readings are `±1`, and one cross reading `e` is free with `e² > 1`.

1. **The generic lemmas** (`Gtz.Light8`).  The two completions for a general cross block
   (`Gtz.Light8.completions_general`), the determinant of a block with four free cross readings
   (`Gtz.Light8.det_block`), the quadratic of a 4-cycle of bilinear relations
   (`Gtz.Light8.cycle_core`), the weight of one place (`Gtz.Light8.place_weight`), Lemma T
   (`Gtz.Light8.pairGap_eq_zero_of_tau_eq_zero`) and the coplanar pivot
   (`Gtz.Light8.coplanar_pivot`).

2. **The algebraic core of the class 12.C** (`Gtz.C12`).  The nine completion equations
   (`Gtz.C12.IsCompletion`), the light triple (`Gtz.C12.lightDet_eq_zero`, with no determinant of
   size six), the three sheets (`Gtz.C12.lightDet_stratum`), and for each sheet the six place
   quadratics, the discriminant identities and the certificate `F² < 16 DD` with positive
   coefficients (`Gtz.C12.SheetS`, `Gtz.C12.SheetS1`, `Gtz.C12.SheetS3`).

3. **The geometry of the class 12.C** (`Gtz.C12.one_lt_weight_sum_of_basis`,
   `Gtz.C12.triple_ne_zero`), the forms with six labels and the crux form.

4. **The algebraic core of the class 12.H** (`Gtz.H12`).  The nine completion equations
   (`Gtz.H12.IsCompletion`), the six place quadratics, the certificate in three chambers (609, 730
   and 745 monomials) and the sheet with negative parameters (`Gtz.H12.SheetH`).

5. **The geometry of the class 12.H** (`Gtz.H12.one_lt_weight_sum_of_basis`,
   `Gtz.H12.triple_ne_zero`), the forms with six labels and the crux form.  The two pair lemmas
   P45 and P16 of CF8 have short proofs with no weight (`Gtz.Light8.sign_relation`,
   `Gtz.Light8.triple_eq_zero_of_readings`): a zero `β` puts the pivot triple in one plane, and a
   zero `τ` puts the light triple in one plane.

## The sequence of the atoms

The module uses the sequences of VF3.  For the class 12.C the heavy atoms `h₁, h₂, h₃` are the
atoms `4, 1, 5` of CF8, and the light atoms `x₁, x₂, x₃` are the atoms `3, 2, 6`.  For the class
12.H the heavy atoms are the atoms `5, 1, 4`, and the light atoms are the atoms `3, 6, 2`.  Then
`Gtz.Light9.exists_gauge` applies with no change.  The free cross reading is at the place
`(h₂, x₃)` for the class 12.C and at the place `(h₂, x₂)` for the class 12.H.

## Field status

The statements are real-only: the sign vectors of the cross readings, the reverse Cauchy-Schwarz
inequality of the readings and the sign patterns use the order of `ℝ`.

## Sources

CF8: `scratchpad/fakecrux/logs/fresh/forks/cf8_report.txt` (sections 2, 3, 4).  VF3:
`scratchpad/fakecrux/logs/fresh/forks/vf3_report.txt` (sections 6, 9).  The polynomials come from
the scripts `scratchpad/fakecrux/fresh/la11_*.py`.
-/
import Mathlib
import Gtz.Wave.ComplementPatterns
import Gtz.Wave.LightNineMatching

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace Light8

open LightAtom LinkConfig TightFour SpectralChain Light9

/-! ## Scalar lemmas of the place quadratics -/

/-- **The quadratic of a 4-cycle of bilinear relations.**  The relations of `(x, z)`, `(y, z)`,
`(y, w)` and `(x, w)` are bilinear.  The first two relations give one relation of `(x, y)` that is
affine in `y`, and the last two relations give a second one.  The two relations give one
quadratic equation for `x`.  The proof uses multiplications only. -/
theorem cycle_core (p1 q1 r1 s1 p2 q2 r2 s2 p3 q3 r3 s3 p4 q4 r4 s4 x y z w : ℝ)
    (h1 : p1 * x * z + q1 * x + r1 * z + s1 = 0) (h2 : p2 * y * z + q2 * y + r2 * z + s2 = 0)
    (h3 : p3 * y * w + q3 * y + r3 * w + s3 = 0) (h4 : p4 * x * w + q4 * x + r4 * w + s4 = 0) :
    ((p1 * x + r1) * q2 - p2 * (q1 * x + s1)) * ((p4 * x + r4) * s3 - r3 * (q4 * x + s4))
      - ((p4 * x + r4) * q3 - p3 * (q4 * x + s4)) * ((p1 * x + r1) * s2 - r2 * (q1 * x + s1))
      = 0 := by
  linear_combination ((p1 * x + r1) * q2 - p2 * (q1 * x + s1)) * (p4 * x + r4) * h3
    - ((p1 * x + r1) * q2 - p2 * (q1 * x + s1)) * (p3 * y + r3) * h4
    - ((p4 * x + r4) * q3 - p3 * (q4 * x + s4)) * (p1 * x + r1) * h2
    + ((p4 * x + r4) * q3 - p3 * (q4 * x + s4)) * (p2 * y + r2) * h1

/-- **The weight of one place.**  The numbers `lo < hi` are the two roots of `a t² + b t + c`
with `a > 0`, and `P² (b² - 4 a c) = Q² D` with `σ² = D` for positive numbers `P`, `Q`, `σ`.
Then the weight `w = (-lo - 1) / (hi - lo)` has `2 Q σ w = Q σ - P (2 a - b)`.  So the weight is
`1/2 - P (2 a - b) / (2 Q σ)`. -/
theorem place_weight {a b c lo hi P Q D σ : ℝ} (ha : 0 < a) (hlt : lo < hi)
    (hlo : a * lo ^ 2 + b * lo + c = 0) (hhi : a * hi ^ 2 + b * hi + c = 0) (hP : 0 < P)
    (hQ : 0 < Q) (hdisc : P ^ 2 * (b ^ 2 - 4 * a * c) = Q ^ 2 * D) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 = D) :
    2 * Q * σ * ((-lo - 1) / (hi - lo)) = Q * σ - P * (2 * a - b) := by
  have hd : 0 < hi - lo := sub_pos.mpr hlt
  have hsum : a * (hi + lo) = -b := by
    have e : (hi - lo) * (a * (hi + lo) + b) = 0 := by linear_combination hhi - hlo
    have e' := (mul_eq_zero.mp e).resolve_left hd.ne'
    linarith
  have hc : c = a * hi * lo := by linear_combination hlo - lo * hsum
  have hδ : 0 < a * (hi - lo) := mul_pos ha hd
  have hsq : (P * (a * (hi - lo))) ^ 2 = (Q * σ) ^ 2 := by
    have e : (a * (hi - lo)) ^ 2 = b ^ 2 - 4 * a * c := by
      rw [hc]
      linear_combination (a * (hi + lo) - b) * hsum
    calc (P * (a * (hi - lo))) ^ 2 = P ^ 2 * (b ^ 2 - 4 * a * c) := by rw [mul_pow, e]
      _ = (Q * σ) ^ 2 := by rw [hdisc, mul_pow, hσ2]
  have hroot : P * (a * (hi - lo)) = Q * σ := by
    have e : (P * (a * (hi - lo)) - Q * σ) * (P * (a * (hi - lo)) + Q * σ) = 0 := by
      linear_combination hsq
    have hpos : 0 < P * (a * (hi - lo)) + Q * σ :=
      add_pos (mul_pos hP hδ) (mul_pos hQ hσ)
    have e' := (mul_eq_zero.mp e).resolve_right hpos.ne'
    linarith
  have key : a * ((-lo - 1) * (2 * Q * σ) + (hi - lo) * (P * (2 * a - b))
      - 1 / 2 * ((hi - lo) * (2 * Q * σ))) = 0 := by
    linear_combination (2 * a * (lo + 1) + a * (hi - lo)) * hroot
      - (P * (a * (hi - lo))) * hsum
  have key' := (mul_eq_zero.mp key).resolve_left ha.ne'
  rw [← mul_div_assoc, div_eq_iff hd.ne']
  linear_combination key'

/-- **The sign of the first coefficient.**  The two roots `lo < -1 < hi` of `a t² + b t + c` are on
the two sides of `-1`, and the value `a - b + c` at `-1` is negative.  Then `a > 0`. -/
theorem lead_pos_of_straddle {a b c lo hi : ℝ} (hlo1 : lo < -1) (hhi1 : -1 < hi)
    (hlo : a * lo ^ 2 + b * lo + c = 0) (hhi : a * hi ^ 2 + b * hi + c = 0)
    (hneg : a - b + c < 0) : 0 < a := by
  have hd : 0 < hi - lo := by linarith
  have hsum : a * (hi + lo) = -b := by
    have e : (hi - lo) * (a * (hi + lo) + b) = 0 := by linear_combination hhi - hlo
    have e' := (mul_eq_zero.mp e).resolve_left hd.ne'
    linarith
  have hc : c = a * hi * lo := by linear_combination hlo - lo * hsum
  have hval : a - b + c = a * ((1 + lo) * (1 + hi)) := by
    rw [hc]
    linear_combination (-1 : ℝ) * hsum
  have hprod : (1 + lo) * (1 + hi) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [hval] at hneg
  by_contra hc'
  push Not at hc'
  nlinarith [mul_nonneg (neg_nonneg.mpr hc') (neg_nonneg.mpr hprod.le)]

/-- **Cramer's rule for a null vector of a `3 × 3` matrix.**  A vector `v` is in the kernel of
the matrix with the rows `(t11, t12, t13)`, `(t21, t22, t23)`, `(t31, t32, t33)`.  Then the
determinant times each entry of `v` is zero. -/
theorem det3_mul_eq_zero {t11 t12 t13 t21 t22 t23 t31 t32 t33 v1 v2 v3 : ℝ}
    (h1 : t11 * v1 + t12 * v2 + t13 * v3 = 0) (h2 : t21 * v1 + t22 * v2 + t23 * v3 = 0)
    (h3 : t31 * v1 + t32 * v2 + t33 * v3 = 0) :
    (t11 * (t22 * t33 - t23 * t32) - t12 * (t21 * t33 - t23 * t31)
        + t13 * (t21 * t32 - t22 * t31)) * v1 = 0 ∧
      (t11 * (t22 * t33 - t23 * t32) - t12 * (t21 * t33 - t23 * t31)
        + t13 * (t21 * t32 - t22 * t31)) * v2 = 0 ∧
      (t11 * (t22 * t33 - t23 * t32) - t12 * (t21 * t33 - t23 * t31)
        + t13 * (t21 * t32 - t22 * t31)) * v3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (t22 * t33 - t23 * t32) * h1 - (t12 * t33 - t13 * t32) * h2
      + (t12 * t23 - t13 * t22) * h3
  · linear_combination -(t21 * t33 - t23 * t31) * h1 + (t11 * t33 - t13 * t31) * h2
      - (t11 * t23 - t13 * t21) * h3
  · linear_combination (t21 * t32 - t22 * t31) * h1 - (t11 * t32 - t12 * t31) * h2
      + (t11 * t22 - t12 * t21) * h3

/-! ## The two completions for a general cross block -/

/-- **THE TWO COMPLETIONS FOR A GENERAL CROSS BLOCK (CF8, Lemma Q).**  The symmetric matrix `N`
is a left inverse of `F`.  The rows of `C` are a basis, the rows of `W` have the cross readings
`C N Wᵀ = G`, and `F = Cᵀ Π C - Wᵀ Y W` with invertible diagonal matrices `Π` and `Y`.  The
matrix `Gc` is the cofactor matrix of `G`: `G Gcᵀ = Gcᵀ G = δ` with `δ ≠ 0`.  Put `Λ = C N Cᵀ` and
`K = W N Wᵀ`.  Then `Λ Gc K = δ G` and `(Λ - Π⁻¹) Gc (K + Y⁻¹) = δ G`.

The proof is the proof of `Gtz.Light9.completions` with the cross block as a parameter.  Write
`W = αᵀ C`.  Then `Λ α = G` and `K = Gᵀ α`.  The identity `N F N = N` on the rows of `C` is
`Λ Π Λ - G Y Gᵀ = Λ`, the matrix `Λ` has an inverse, and `Π Λ - α Y Gᵀ = 1`. -/
theorem completions_general {F N C W G Gc : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ} {π y : Fin 3 → ℝ}
    (hNF : N * F = 1) (hsym : Nᵀ = N) (hC : C.det ≠ 0) (hcross : C * (N * Wᵀ) = G)
    (hG1 : G * Gcᵀ = δ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hG2 : Gcᵀ * G = δ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hδ : δ ≠ 0)
    (hF : F = Cᵀ * Matrix.diagonal π * C - Wᵀ * Matrix.diagonal y * W)
    (hπ : ∀ i, π i ≠ 0) (hy : ∀ j, y j ≠ 0) :
    C * (N * Cᵀ) * Gc * (W * (N * Wᵀ)) = δ • G ∧
      (C * (N * Cᵀ) - Matrix.diagonal fun i => (π i)⁻¹) * Gc
        * (W * (N * Wᵀ) + Matrix.diagonal fun j => (y j)⁻¹) = δ • G := by
  have hCunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  obtain ⟨α, hα⟩ : ∃ α : Matrix (Fin 3) (Fin 3) ℝ, α = (W * C⁻¹)ᵀ := ⟨_, rfl⟩
  have hW : W = αᵀ * C := by
    rw [hα, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hCunit,
      Matrix.mul_one]
  have hWt : Wᵀ = Cᵀ * α := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Matrix (Fin 3) (Fin 3) ℝ, Λ = C * (N * Cᵀ) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin 3) (Fin 3) ℝ, K = W * (N * Wᵀ) := ⟨_, rfl⟩
  rw [← hΛ, ← hK]
  have hKsym : Kᵀ = K := by
    rw [hK, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
      Matrix.mul_assoc]
  have hΛα : Λ * α = G := by
    rw [hΛ, Matrix.mul_assoc, Matrix.mul_assoc, ← hWt, hcross]
  have hKα : K = Gᵀ * α := by
    have h1 : K = αᵀ * G := by
      rw [hK, ← hcross, ← Matrix.mul_assoc αᵀ C (N * Wᵀ), ← hW]
    rw [← hKsym, h1, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGcG : Gc * Gᵀ = δ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h := congrArg Matrix.transpose hG1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.transpose_one] at h
    exact h
  have hGGc : Gᵀ * Gc = δ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h := congrArg Matrix.transpose hG2
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.transpose_one] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [hKα, Matrix.mul_assoc Λ Gc, ← Matrix.mul_assoc Gc Gᵀ α, hGcG, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hΛα]
  · obtain ⟨Pm, hPm⟩ : ∃ Pm : Matrix (Fin 3) (Fin 3) ℝ, Pm = Matrix.diagonal π := ⟨_, rfl⟩
    obtain ⟨Ym, hYm⟩ : ∃ Ym : Matrix (Fin 3) (Fin 3) ℝ, Ym = Matrix.diagonal y := ⟨_, rfl⟩
    obtain ⟨Pinv, hPinv⟩ : ∃ Pinv : Matrix (Fin 3) (Fin 3) ℝ,
        Pinv = Matrix.diagonal fun i => (π i)⁻¹ := ⟨_, rfl⟩
    obtain ⟨Yinv, hYinv⟩ : ∃ Yinv : Matrix (Fin 3) (Fin 3) ℝ,
        Yinv = Matrix.diagonal fun j => (y j)⁻¹ := ⟨_, rfl⟩
    rw [← hPinv, ← hYinv]
    rw [← hPm, ← hYm] at hF
    have hPP : Pm * Pinv = 1 := by
      rw [hPm, hPinv, Matrix.diagonal_mul_diagonal]
      have e : (fun i => π i * (π i)⁻¹) = fun _ => (1 : ℝ) :=
        funext fun i => mul_inv_cancel₀ (hπ i)
      rw [e, Matrix.diagonal_one]
    have hPP' : Pinv * Pm = 1 := by
      rw [hPm, hPinv, Matrix.diagonal_mul_diagonal]
      have e : (fun i => (π i)⁻¹ * π i) = fun _ => (1 : ℝ) :=
        funext fun i => inv_mul_cancel₀ (hπ i)
      rw [e, Matrix.diagonal_one]
    have hYY : Ym * Yinv = 1 := by
      rw [hYm, hYinv, Matrix.diagonal_mul_diagonal]
      have e : (fun j => y j * (y j)⁻¹) = fun _ => (1 : ℝ) :=
        funext fun j => mul_inv_cancel₀ (hy j)
      rw [e, Matrix.diagonal_one]
    have hYY' : Yinv * Ym = 1 := by
      rw [hYm, hYinv, Matrix.diagonal_mul_diagonal]
      have e : (fun j => (y j)⁻¹ * y j) = fun _ => (1 : ℝ) :=
        funext fun j => inv_mul_cancel₀ (hy j)
      rw [e, Matrix.diagonal_one]
    have hcross' : W * (N * Cᵀ) = Gᵀ := by
      have h := congrArg Matrix.transpose hcross
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
        Matrix.mul_assoc] at h
      exact h
    have hstar : Λ * Pm * Λ - G * Ym * Gᵀ = Λ := by
      calc Λ * Pm * Λ - G * Ym * Gᵀ
          = C * (N * Cᵀ) * Pm * (C * (N * Cᵀ)) - C * (N * Wᵀ) * Ym * (W * (N * Cᵀ)) := by
            rw [hΛ, hcross, hcross']
        _ = C * (N * (Cᵀ * Pm * C - Wᵀ * Ym * W)) * (N * Cᵀ) := by noncomm_ring
        _ = Λ := by rw [← hF, hNF, Matrix.mul_one, hΛ]
    obtain ⟨Λi, hΛi⟩ : ∃ Λi : Matrix (Fin 3) (Fin 3) ℝ, Λi = δ⁻¹ • (α * Gcᵀ) := ⟨_, rfl⟩
    have hΛΛi : Λ * Λi = 1 := by
      rw [hΛi, Matrix.mul_smul, ← Matrix.mul_assoc, hΛα, hG1, smul_smul, inv_mul_cancel₀ hδ,
        one_smul]
    have hΛiΛ : Λi * Λ = 1 := mul_eq_one_comm.mp hΛΛi
    have hsharp : Pm * Λ - α * Ym * Gᵀ = 1 := by
      have e : Λ * (Pm * Λ - α * Ym * Gᵀ - 1) = 0 := by
        have e' : Λ * (Pm * Λ - α * Ym * Gᵀ - 1)
            = Λ * Pm * Λ - Λ * α * Ym * Gᵀ - Λ := by noncomm_ring
        rw [e', hΛα, hstar, sub_self]
      have h0 : Pm * Λ - α * Ym * Gᵀ - 1 = 0 := by
        calc Pm * Λ - α * Ym * Gᵀ - 1
            = Λi * Λ * (Pm * Λ - α * Ym * Gᵀ - 1) := by rw [hΛiΛ, Matrix.one_mul]
          _ = Λi * (Λ * (Pm * Λ - α * Ym * Gᵀ - 1)) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [e, Matrix.mul_zero]
      exact sub_eq_zero.mp h0
    have cancel : ∀ M M' : Matrix (Fin 3) (Fin 3) ℝ, Pm * M * Ym = Pm * M' * Ym → M = M' := by
      intro M M' h
      have e : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, Pinv * (Pm * X * Ym) * Yinv = X := fun X => by
        have e' : Pinv * (Pm * X * Ym) * Yinv = Pinv * Pm * X * (Ym * Yinv) := by noncomm_ring
        rw [e', hPP', hYY, Matrix.one_mul, Matrix.mul_one]
      rw [← e M, h, e M']
    apply cancel
    have e1 : Pm * ((Λ - Pinv) * Gc * (K + Yinv)) * Ym
        = (Pm * Λ - Pm * Pinv) * Gc * (K * Ym + Yinv * Ym) := by noncomm_ring
    have e2 : Pm * Λ - 1 = α * Ym * Gᵀ := by
      rw [← hsharp]
      noncomm_ring
    have e3 : Pm * G = α + α * Ym * K := by
      calc Pm * G = Pm * Λ * α := by rw [Matrix.mul_assoc, hΛα]
        _ = (1 + α * Ym * Gᵀ) * α := by
            rw [← e2]
            noncomm_ring
        _ = α + α * Ym * (Gᵀ * α) := by noncomm_ring
        _ = α + α * Ym * K := by rw [← hKα]
    rw [e1, hPP, hYY', e2, Matrix.mul_assoc (α * Ym) Gᵀ Gc, hGGc, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, e3]
    congr 1
    noncomm_ring

/-! ## The determinant of a block with four free cross readings -/

set_option maxRecDepth 20000 in
/-- **THE DETERMINANT OF A TRIPLE WITH ONE HEAVY ATOM IN THE PIVOT FORM (CF8, minor E1).**  The
form `F` has the right inverse `N`.  Two vectors `cᵢ, cⱼ` and two vectors `wᵢ, wⱼ` have the
readings of the pivot form: the diagonal readings with `β λ = 1 - β` and `τ ν = -(1 + τ)`, the
readings `l` and `κ` of the two pairs, and four cross readings `p, q, r, s`.  Then the
determinant of `F - βᵢ cᵢ cᵢᵀ - βⱼ cⱼ cⱼᵀ + τᵢ wᵢ wᵢᵀ + τⱼ wⱼ wⱼᵀ` is `det F βᵢ βⱼ τᵢ τⱼ` times
one polynomial in `l, κ, p, q, r, s`.  This is `Gtz.Light9.det_matching` with free cross
readings. -/
theorem det_block {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    {ci cj wi wj : Fin 3 → ℝ} {βi βj τi τj l κ p q r s : ℝ}
    (hii : βi * (ci ⬝ᵥ (N *ᵥ ci)) = 1 - βi) (hjj : βj * (cj ⬝ᵥ (N *ᵥ cj)) = 1 - βj)
    (hwi : τi * (wi ⬝ᵥ (N *ᵥ wi)) = -(1 + τi)) (hwj : τj * (wj ⬝ᵥ (N *ᵥ wj)) = -(1 + τj))
    (hij : ci ⬝ᵥ (N *ᵥ cj) = l) (hji : cj ⬝ᵥ (N *ᵥ ci) = l)
    (hκ : wi ⬝ᵥ (N *ᵥ wj) = κ) (hκ' : wj ⬝ᵥ (N *ᵥ wi) = κ)
    (e11 : ci ⬝ᵥ (N *ᵥ wi) = p) (e11' : wi ⬝ᵥ (N *ᵥ ci) = p)
    (e12 : ci ⬝ᵥ (N *ᵥ wj) = q) (e12' : wj ⬝ᵥ (N *ᵥ ci) = q)
    (e21 : cj ⬝ᵥ (N *ᵥ wi) = r) (e21' : wi ⬝ᵥ (N *ᵥ cj) = r)
    (e22 : cj ⬝ᵥ (N *ᵥ wj) = s) (e22' : wj ⬝ᵥ (N *ᵥ cj) = s) :
    (F + (-βi) • atomMatrix ci + (-βj) • atomMatrix cj + τi • atomMatrix wi
        + τj • atomMatrix wj).det
      = F.det * (βi * βj * τi * τj
        * (κ ^ 2 * l ^ 2 - κ ^ 2 - l ^ 2 - 2 * κ * l * (p * s + q * r) - 2 * κ * (p * q + r * s)
          - 2 * l * (p * r + q * s) + (p * s - q * r) ^ 2 - p ^ 2 - q ^ 2 - r ^ 2 - s ^ 2
          + 1)) := by
  have h : (F + (-βi) • atomMatrix ci + (-βj) • atomMatrix cj + τi • atomMatrix wi
        + τj • atomMatrix wj).det
      = F.det * (1 + Matrix.of ![ci, cj, wi, wj]
        * (N * (Matrix.of fun r => (![-βi, -βj, τi, τj] : Fin 4 → ℝ) r
          • (![ci, cj, wi, wj] : Fin 4 → Fin 3 → ℝ) r)ᵀ)).det :=
    det_add_four_atoms hFN ![ci, cj, wi, wj] ![-βi, -βj, τi, τj]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 4) (Fin 4) ℝ, M = 1 + Matrix.of ![ci, cj, wi, wj]
      * (N * (Matrix.of fun r => (![-βi, -βj, τi, τj] : Fin 4 → ℝ) r
        • (![ci, cj, wi, wj] : Fin 4 → Fin 3 → ℝ) r)ᵀ) := ⟨_, rfl⟩
  have hent : ∀ a b : Fin 4, M a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b
      + (![-βi, -βj, τi, τj] : Fin 4 → ℝ) b
        * ((![ci, cj, wi, wj] : Fin 4 → Fin 3 → ℝ) a
          ⬝ᵥ (N *ᵥ (![ci, cj, wi, wj] : Fin 4 → Fin 3 → ℝ) b)) := fun a b => by
    rw [hM, Matrix.add_apply, of4_mul_mul_transpose_apply, mulVec_smul, dotProduct_smul,
      smul_eq_mul]
  have m00 : M 0 0 = βi := by
    rw [hent]
    simp
    linarith [hii]
  have m01 : M 0 1 = -βj * l := by
    rw [hent]
    simp [hij]
  have m02 : M 0 2 = τi * p := by
    rw [hent]
    simp [e11]
  have m03 : M 0 3 = τj * q := by
    rw [hent]
    simp [e12]
  have m10 : M 1 0 = -βi * l := by
    rw [hent]
    simp [hji]
  have m11 : M 1 1 = βj := by
    rw [hent]
    simp
    linarith [hjj]
  have m12 : M 1 2 = τi * r := by
    rw [hent]
    simp [e21]
  have m13 : M 1 3 = τj * s := by
    rw [hent]
    simp [e22]
  have m20 : M 2 0 = -βi * p := by
    rw [hent]
    simp [e11']
  have m21 : M 2 1 = -βj * r := by
    rw [hent]
    simp [e21']
  have m22 : M 2 2 = -τi := by
    rw [hent]
    simp
    linarith [hwi]
  have m23 : M 2 3 = τj * κ := by
    rw [hent]
    simp [hκ]
  have m30 : M 3 0 = -βi * q := by
    rw [hent]
    simp [e12']
  have m31 : M 3 1 = -βj * s := by
    rw [hent]
    simp [e22']
  have m32 : M 3 2 = τi * κ := by
    rw [hent]
    simp [hκ']
  have m33 : M 3 3 = -τj := by
    rw [hent]
    simp
    linarith [hwj]
  rw [h, ← hM, det_fin_four, m00, m01, m02, m03, m10, m11, m12, m13, m20, m21, m22, m23, m30,
    m31, m32, m33]
  ring

/-! ## A light atom with a zero reading: Lemma T of CF8 -/

/-- **LEMMA T (CF8, section 2.6).**  The form `F` of `h₁, h₂, h₃` has the right inverse `N`.  A
vector `x` has `xᵀ N x = -1`, and its readings against `h₁` and `h₃` are zero.  Then the pair gap of
`h₂` and `x` is singular: `(|h₂|² - 1) (|x|² - 1) - (h₂ ⬝ x)² = 0`.  The vector `z = N x` is
orthogonal to `h₁` and `h₃`, and `F z = x` gives `z = (h₂ ⬝ z) h₂ - x`. -/
theorem pairGap_eq_zero_of_tau_eq_zero {F N : Matrix (Fin 3) (Fin 3) ℝ} {h1 h2 h3 x : Fin 3 → ℝ}
    (hFdef : F = atomMatrix h1 + atomMatrix h2 + atomMatrix h3 - 1) (hFN : F * N = 1)
    (z1 : h1 ⬝ᵥ (N *ᵥ x) = 0) (z3 : h3 ⬝ᵥ (N *ᵥ x) = 0) (hτ : x ⬝ᵥ (N *ᵥ x) = -1) :
    (h2 ⬝ᵥ h2 - 1) * (x ⬝ᵥ x - 1) - (h2 ⬝ᵥ x) ^ 2 = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℝ, z = N *ᵥ x := ⟨_, rfl⟩
  rw [← hz] at z1 z3 hτ
  have hFz : F *ᵥ z = x := by rw [hz, mulVec_mulVec, hFN, one_mulVec]
  rw [hFdef, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, atomMatrix, atomMatrix, atomMatrix,
    vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq] at hFz
  simp only [z1, z3, zero_smul, zero_add, add_zero] at hFz
  have e2 := congrArg (fun v => h2 ⬝ᵥ v) hFz
  have ex := congrArg (fun v => x ⬝ᵥ v) hFz
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at e2 ex
  rw [dotProduct_comm x h2, hτ] at ex
  linear_combination (h2 ⬝ᵥ x) * e2 - (h2 ⬝ᵥ h2 - 1) * ex

/-! ## The coplanar pivot: Lemma A8 of CF8 -/

/-- The gap of a triple is not positive semidefinite if the three vectors are orthogonal to one
nonzero vector.  The gap has the value `-|n|²` at this vector. -/
theorem not_posSemidef_of_common_normal {p q r n : Fin 3 → ℝ} (hn : n ≠ 0) (hp : p ⬝ᵥ n = 0)
    (hq : q ⬝ᵥ n = 0) (hr : r ⬝ᵥ n = 0) : ¬ (lightTripleGap p q r).PosSemidef := by
  intro hpsd
  have k := quad_nonneg hpsd n
  rw [quad_gap, hp, hq, hr] at k
  have hnn := dot_self_pos hn
  linarith

/-- The gap of three vectors in one plane is not positive semidefinite. -/
theorem not_posSemidef_of_triple_eq_zero {p q r : Fin 3 → ℝ} (h : p ⬝ᵥ (q ⨯₃ r) = 0) :
    ¬ (lightTripleGap p q r).PosSemidef := by
  rw [triple_product_eq_det] at h
  obtain ⟨l, hl0, hl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hl1 : p ⬝ᵥ l = 0 := by
    have h' := congrFun hl 0
    simpa [mulVec] using h'
  have hl2 : q ⬝ᵥ l = 0 := by
    have h' := congrFun hl 1
    simpa [mulVec] using h'
  have hl3 : r ⬝ᵥ l = 0 := by
    have h' := congrFun hl 2
    simpa [mulVec] using h'
  exact not_posSemidef_of_common_normal hl0 hl1 hl2 hl3

set_option maxHeartbeats 4000000 in
/-- **THE COPLANAR PIVOT (CF8, Lemma A8, with the step of VF3, section 9).**  The three heavy
atoms `h₁, h₂, h₃` are in one plane with the normal `n = h₂ × h₃`.  The three pair gaps are
positive, the gap of the heavy atoms is not positive semidefinite, and two light atoms `x₁, x₂`
have the six tight triples `hᵢ, hⱼ, x`.  The five atoms have a square norm above one.  The
Parseval identity holds with a sixth atom `y` of nonzero weight.  Then `y` is in the plane of the
heavy atoms, or `y` is in the plane of `x₁, x₂`.

The proof.  The readings of `x₁` and `x₂` have one sign class
(`Gtz.Light9.parallel_of_sign_classes`), and `x₂` is a combination of `x₁` and `n`.  So `n` is
orthogonal to `x₁ × x₂`.  The Parseval identity as a bilinear form at `n` and `x₁ × x₂` has one
term that is not zero: the term of `y`.  Real-only. -/
theorem coplanar_pivot {h1 h2 h3 x1 x2 y : Fin 3 → ℝ} {s1 s2 s3 u1 u2 u3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + u1 • atomMatrix x1
      + u2 • atomMatrix x2 + u3 • atomMatrix y = 1) (hu3 : u3 ≠ 0)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3) (hxx1 : 1 < x1 ⬝ᵥ x1)
    (hxx2 : 1 < x2 ⬝ᵥ x2) (hdep : h1 ⬝ᵥ (h2 ⨯₃ h3) = 0)
    (Δ12 : 0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2)
    (Δ13 : 0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2)
    (Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2)
    (t12a : IsTightGap (lightTripleGap h1 h2 x1)) (t12b : IsTightGap (lightTripleGap h1 h2 x2))
    (t13a : IsTightGap (lightTripleGap h1 h3 x1)) (t13b : IsTightGap (lightTripleGap h1 h3 x2))
    (t23a : IsTightGap (lightTripleGap h2 h3 x1)) (t23b : IsTightGap (lightTripleGap h2 h3 x2))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef) :
    y ⬝ᵥ (h2 ⨯₃ h3) = 0 ∨ y ⬝ᵥ (x1 ⨯₃ x2) = 0 := by
  -- the form of the three heavy atoms and its inverse
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin 3) (Fin 3) ℝ, F = lightTripleGap h1 h2 h3 := ⟨_, rfl⟩
  have hFdef : F = atomMatrix h1 + atomMatrix h2 + atomMatrix h3 - 1 := hF
  have hdet : F.det < 0 := by
    rw [hF]
    exact (not_posSemidef_iff_det_neg_of_covered t12a t13a t23a).mp hH
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hdet.ne
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 3) (Fin 3) ℝ, N = F⁻¹ := ⟨_, rfl⟩
  have hFN : F * N = 1 := by
    rw [hN]
    exact Matrix.mul_nonsing_inv F hunit
  have hNF : N * F = 1 := by
    rw [hN]
    exact Matrix.nonsing_inv_mul F hunit
  have hsym : Nᵀ = N := by
    rw [hN, Matrix.transpose_nonsing_inv, hF, gap_transpose]
  -- the normal of the plane
  have c23 := cross_ne_zero_of_pairGap hh2 hh3 Δ23
  have c12 := cross_ne_zero_of_pairGap hh1 hh2 Δ12
  have c13 := cross_ne_zero_of_pairGap hh1 hh3 Δ13
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = h2 ⨯₃ h3 := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact c23
  have hn1 : h1 ⬝ᵥ n = 0 := by
    rw [hn]
    exact hdep
  have hn2 : h2 ⬝ᵥ n = 0 := by
    rw [hn]
    exact dot_self_cross h2 h3
  have hn3 : h3 ⬝ᵥ n = 0 := by
    rw [hn]
    exact dot_cross_self h2 h3
  have hFn : F *ᵥ n = -n := by
    rw [hFdef, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, atomMatrix, atomMatrix, atomMatrix,
      vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, hn1, hn2, hn3]
    simp
  have hNn : N *ᵥ n = -n := by
    have h := congrArg (fun v => N *ᵥ v) hFn
    simp only [mulVec_mulVec, hNF, one_mulVec, mulVec_neg] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  -- the numbers β
  obtain ⟨β1, hβ1⟩ : ∃ β : ℝ, β = 1 - h1 ⬝ᵥ (N *ᵥ h1) := ⟨_, rfl⟩
  obtain ⟨β2, hβ2⟩ : ∃ β : ℝ, β = 1 - h2 ⬝ᵥ (N *ᵥ h2) := ⟨_, rfl⟩
  obtain ⟨β3, hβ3⟩ : ∃ β : ℝ, β = 1 - h3 ⬝ᵥ (N *ᵥ h3) := ⟨_, rfl⟩
  have hβ1pos : 0 < β1 := by
    have e := N1037.det_sub_atom_of_mul hFN h1
    have e' : F - atomMatrix h1 = atomMatrix h2 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ1] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ2pos : 0 < β2 := by
    have e := N1037.det_sub_atom_of_mul hFN h2
    have e' : F - atomMatrix h2 = atomMatrix h1 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ2] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ3pos : 0 < β3 := by
    have e := N1037.det_sub_atom_of_mul hFN h3
    have e' : F - atomMatrix h3 = atomMatrix h1 + atomMatrix h2 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ3] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  -- the numbers τ and the squares of the cross readings
  obtain ⟨τ1, hτ1⟩ : ∃ τ : ℝ, τ = -1 - x1 ⬝ᵥ (N *ᵥ x1) := ⟨_, rfl⟩
  obtain ⟨τ2, hτ2⟩ : ∃ τ : ℝ, τ = -1 - x2 ⬝ᵥ (N *ᵥ x2) := ⟨_, rfl⟩
  have cross : ∀ {p x : Fin 3 → ℝ}, (F - atomMatrix p + atomMatrix x).det = 0 →
      (p ⬝ᵥ (N *ᵥ x)) ^ 2 = (1 - p ⬝ᵥ (N *ᵥ p)) * (-1 - x ⬝ᵥ (N *ᵥ x)) := fun {p x} h0 => by
    have e := N1037.det_sub_add_atom hFN hsym p x
    rw [h0] at e
    have e' := (mul_eq_zero.mp e.symm).resolve_left hdet.ne
    linear_combination e'
  have n11 : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β1 * τ1 := by
    rw [hβ1, hτ1]
    exact cross (by rw [hF, gap_replace_first]; exact t23a.2)
  have n12 : (h1 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β1 * τ2 := by
    rw [hβ1, hτ2]
    exact cross (by rw [hF, gap_replace_first]; exact t23b.2)
  have n21 : (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β2 * τ1 := by
    rw [hβ2, hτ1]
    exact cross (by rw [hF, gap_replace_second]; exact t13a.2)
  have n22 : (h2 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β2 * τ2 := by
    rw [hβ2, hτ2]
    exact cross (by rw [hF, gap_replace_second]; exact t13b.2)
  have n31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β3 * τ1 := by
    rw [hβ3, hτ1]
    exact cross (by rw [hF, gap_replace_third]; exact t12a.2)
  have n32 : (h3 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β3 * τ2 := by
    rw [hβ3, hτ2]
    exact cross (by rw [hF, gap_replace_third]; exact t12b.2)
  -- a vector with zero readings is a multiple of the normal
  have hspan : ∀ d : Fin 3 → ℝ, h2 ⬝ᵥ (N *ᵥ d) = 0 → h3 ⬝ᵥ (N *ᵥ d) = 0 →
      ∃ c : ℝ, d = c • n := by
    intro d e2 e3
    have hNd := eq_smul_cross_of_orthogonal c23 (m := N *ᵥ d)
      (by rw [dotProduct_comm]; exact e2) (by rw [dotProduct_comm]; exact e3)
    rw [← hn] at hNd
    refine ⟨-((N *ᵥ d) ⬝ᵥ n / (n ⬝ᵥ n)), ?_⟩
    have h := congrArg (fun v => F *ᵥ v) hNd
    simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_smul, hFn] at h
    rw [neg_smul, ← smul_neg]
    exact h
  have hτpos : ∀ {x : Fin 3 → ℝ} {τ : ℝ}, 1 < x ⬝ᵥ x → τ = -1 - x ⬝ᵥ (N *ᵥ x) →
      (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ → (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ →
      (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ → 0 < τ := by
    intro x τ hx hτ e1 e2 e3
    have hnn : 0 ≤ τ := by
      by_contra hc
      push Not at hc
      linarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ x)), mul_pos hβ1pos (neg_pos.mpr hc)]
    rcases hnn.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      rw [← hzero, mul_zero] at e2 e3
      have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
      obtain ⟨c, hc⟩ := hspan x z2 z3
      have hxN : x ⬝ᵥ (N *ᵥ x) = -(x ⬝ᵥ x) := by
        have e : N *ᵥ x = -x := by
          rw [hc, mulVec_smul, hNn, smul_neg]
        rw [e, dotProduct_neg]
      rw [hxN] at hτ
      linarith
  have hτ1pos : 0 < τ1 := hτpos hxx1 hτ1 n11 n21 n31
  have hτ2pos : 0 < τ2 := hτpos hxx2 hτ2 n12 n22 n32
  -- a null combination of the heavy atoms
  obtain ⟨v1, v2, v3, hv, hcomb⟩ := exists_null_comb hdep
  have hv1 : v1 ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hcomb
    obtain ⟨e2, e3⟩ := comb_eq_zero_of_cross_ne c23 hcomb
    rcases hv with h | h | h
    · exact h rfl
    · exact h e2
    · exact h e3
  have hv2 : v2 ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hcomb
    obtain ⟨e1, e3⟩ := comb_eq_zero_of_cross_ne c13 hcomb
    rcases hv with h | h | h
    · exact h e1
    · exact h rfl
    · exact h e3
  have hv3 : v3 ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hcomb
    obtain ⟨e1, e2⟩ := comb_eq_zero_of_cross_ne c12 hcomb
    rcases hv with h | h | h
    · exact h e1
    · exact h e2
    · exact h rfl
  have hvx : ∀ x : Fin 3 → ℝ, v1 * (h1 ⬝ᵥ (N *ᵥ x)) + v2 * (h2 ⬝ᵥ (N *ᵥ x))
      + v3 * (h3 ⬝ᵥ (N *ᵥ x)) = 0 := by
    intro x
    have h := congrArg (fun w => w ⬝ᵥ (N *ᵥ x)) hcomb
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
    exact h
  -- the light atom x₂ is a combination of x₁ and the normal
  have hna1 : h1 ⬝ᵥ (N *ᵥ x1) ≠ 0 := by
    intro h0
    rw [h0] at n11
    nlinarith [mul_pos hβ1pos hτ1pos]
  obtain ⟨p2, p3⟩ := parallel_of_sign_classes hv1 hv2 hv3 hβ1pos hβ2pos hβ3pos hτ1pos hτ2pos n11
    n21 n31 n12 n22 n32 (hvx x1) (hvx x2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = h1 ⬝ᵥ (N *ᵥ x2) / (h1 ⬝ᵥ (N *ᵥ x1)) := ⟨_, rfl⟩
  have hρ1 : ρ * (h1 ⬝ᵥ (N *ᵥ x1)) = h1 ⬝ᵥ (N *ᵥ x2) := by
    rw [hρ]
    field_simp
  have r2 : h2 ⬝ᵥ (N *ᵥ (x2 - ρ • x1)) = 0 := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e : (h2 ⬝ᵥ (N *ᵥ x2) - ρ * (h2 ⬝ᵥ (N *ᵥ x1))) * (h1 ⬝ᵥ (N *ᵥ x1)) = 0 := by
      linear_combination p2 - (h2 ⬝ᵥ (N *ᵥ x1)) * hρ1
    exact (mul_eq_zero.mp e).resolve_right hna1
  have r3 : h3 ⬝ᵥ (N *ᵥ (x2 - ρ • x1)) = 0 := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e : (h3 ⬝ᵥ (N *ᵥ x2) - ρ * (h3 ⬝ᵥ (N *ᵥ x1))) * (h1 ⬝ᵥ (N *ᵥ x1)) = 0 := by
      linear_combination p3 - (h3 ⬝ᵥ (N *ᵥ x1)) * hρ1
    exact (mul_eq_zero.mp e).resolve_right hna1
  obtain ⟨γ, hγ⟩ := hspan _ r2 r3
  have hx2 : x2 = ρ • x1 + γ • n := by
    rw [← hγ]
    abel
  -- the normal is orthogonal to x₁ × x₂
  have hnq : n ⬝ᵥ (x1 ⨯₃ (ρ • x1 + γ • n)) = 0 := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
    ring
  rw [← hx2] at hnq
  -- the Parseval identity as a bilinear form at n and x₁ × x₂
  have hbil := congrArg (fun M => n ⬝ᵥ (M *ᵥ (x1 ⨯₃ x2))) hpars
  simp only [add_mulVec, Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hbil
  have e1 : n ⬝ᵥ h1 = 0 := by rw [dotProduct_comm]; exact hn1
  have e2 : n ⬝ᵥ h2 = 0 := by rw [dotProduct_comm]; exact hn2
  have e3 : n ⬝ᵥ h3 = 0 := by rw [dotProduct_comm]; exact hn3
  have f1 : x1 ⬝ᵥ (x1 ⨯₃ x2) = 0 := dot_self_cross x1 x2
  have f2 : x2 ⬝ᵥ (x1 ⨯₃ x2) = 0 := dot_cross_self x1 x2
  have key : u3 * ((y ⬝ᵥ (x1 ⨯₃ x2)) * (n ⬝ᵥ y)) = 0 := by
    linear_combination hbil - s1 * (h1 ⬝ᵥ (x1 ⨯₃ x2)) * e1 - s2 * (h2 ⬝ᵥ (x1 ⨯₃ x2)) * e2
      - s3 * (h3 ⬝ᵥ (x1 ⨯₃ x2)) * e3 - u1 * (n ⬝ᵥ x1) * f1 - u2 * (n ⬝ᵥ x2) * f2 + hnq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hu3) with hq | hy
  · exact Or.inr hq
  · left
    rw [← hn, dotProduct_comm]
    exact hy

/-- The triple product changes its sign when the first two vectors change places. -/
theorem triple_swap (u v w : Fin 3 → ℝ) : u ⬝ᵥ (v ⨯₃ w) = -(v ⬝ᵥ (u ⨯₃ w)) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, head_cons,
    cons_val_two, tail_cons]
  ring

end Light8

namespace Light8

open LightAtom LinkConfig TightFour SpectralChain Light9

/-! ## The sign relation of a tight block and the two pair lemmas of the class 12.H -/

/-- **The sign product of a tight block.**  Four cross readings `p, q, r, s` have the square one,
the readings `k, l` of the two pairs have squares above one, and the polynomial of
`Gtz.Light8.det_block` is zero.  Then `p s = q r`.  If `p s = -q r`, the polynomial is
`(k² - 1) (l² - 1)`, which is positive. -/
theorem block_sign {k l p q r s : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) (hr : r ^ 2 = 1)
    (hs : s ^ 2 = 1) (hk : 1 < k ^ 2) (hl : 1 < l ^ 2)
    (h : k ^ 2 * l ^ 2 - k ^ 2 - l ^ 2 - 2 * k * l * (p * s + q * r) - 2 * k * (p * q + r * s)
      - 2 * l * (p * r + q * s) + (p * s - q * r) ^ 2 - p ^ 2 - q ^ 2 - r ^ 2 - s ^ 2 + 1 = 0) :
    p * s = q * r := by
  have hcases : (p * s - q * r) * (p * s + q * r) = 0 := by
    linear_combination s ^ 2 * hp + hs - r ^ 2 * hq - hr
  rcases mul_eq_zero.mp hcases with h1 | h0
  · linarith
  · exfalso
    have hp0 : p ≠ 0 := by
      rintro rfl
      norm_num at hp
    have e1 : p * q + r * s = 0 := by
      have e : p * (p * q + r * s) = 0 := by linear_combination q * hp + r * h0 - q * hr
      exact (mul_eq_zero.mp e).resolve_left hp0
    have e2 : p * r + q * s = 0 := by
      have e : p * (p * r + q * s) = 0 := by linear_combination r * hp + q * h0 - r * hq
      exact (mul_eq_zero.mp e).resolve_left hp0
    have e3 : (p * s - q * r) ^ 2 = 4 := by
      linear_combination (p * s + q * r - 4 * p * s) * h0 + 4 * s ^ 2 * hp + 4 * hs
    have hprod : (k ^ 2 - 1) * (l ^ 2 - 1) = 0 := by
      linear_combination h + 2 * k * l * h0 + 2 * k * e1 + 2 * l * e2 - e3 + hp + hq + hr + hs
    have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hl)
    linarith

/-- A positive number `β` has a nonzero scale factor `κ` with `κ² β = 1`. -/
theorem exists_scale {β : ℝ} (hβ : 0 < β) : ∃ κ : ℝ, κ ≠ 0 ∧ κ * κ * β = 1 := by
  have hsqrt := Real.mul_self_sqrt hβ.le
  have hsne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hκs : (Real.sqrt β)⁻¹ * Real.sqrt β = 1 := inv_mul_cancel₀ hsne
  refine ⟨(Real.sqrt β)⁻¹, inv_ne_zero hsne, ?_⟩
  linear_combination (-(Real.sqrt β)⁻¹ * (Real.sqrt β)⁻¹) * hsqrt
    + ((Real.sqrt β)⁻¹ * Real.sqrt β + 1) * hκs

set_option maxHeartbeats 1600000 in
/-- **THE SIGN RELATION OF A TIGHT BLOCK (CF8, section 2.8, relation SG).**  The form `F` has a
negative determinant and the symmetric inverse `N`.  Two heavy vectors `h₁, h₃` and two light
vectors `x₁, x₃` have positive numbers `β = 1 - hᵀ N h` and `τ = -1 - xᵀ N x`, the four cross
readings have the squares `βᵢ τⱼ`, the two root steps hold, and the gap
`F - h₁ h₁ᵀ - h₃ h₃ᵀ + x₁ x₁ᵀ + x₃ x₃ᵀ` has the determinant zero.  Then the block of the four
cross readings is singular: `N(h₁, x₁) N(h₃, x₃) = N(h₁, x₃) N(h₃, x₁)`.  The proof scales the
four vectors and uses `Gtz.Light8.det_block` and `Gtz.Light8.block_sign`.  Real-only. -/
theorem sign_relation {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {h1 h3 x1 x3 : Fin 3 → ℝ} {β1 β3 τ1 τ3 : ℝ}
    (hβ1 : β1 = 1 - h1 ⬝ᵥ (N *ᵥ h1)) (hβ3 : β3 = 1 - h3 ⬝ᵥ (N *ᵥ h3))
    (hτ1 : τ1 = -1 - x1 ⬝ᵥ (N *ᵥ x1)) (hτ3 : τ3 = -1 - x3 ⬝ᵥ (N *ᵥ x3))
    (hβ1pos : 0 < β1) (hβ3pos : 0 < β3) (hτ1pos : 0 < τ1) (hτ3pos : 0 < τ3)
    (n11 : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β1 * τ1) (n13 : (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β1 * τ3)
    (n31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β3 * τ1) (n33 : (h3 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β3 * τ3)
    (root : β1 * β3 < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2)
    (rev : x1 ⬝ᵥ (N *ᵥ x1) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x1 ⬝ᵥ (N *ᵥ x3)) ^ 2)
    (hgap : (F - atomMatrix h1 - atomMatrix h3 + atomMatrix x1 + atomMatrix x3).det = 0) :
    h1 ⬝ᵥ (N *ᵥ x1) * (h3 ⬝ᵥ (N *ᵥ x3)) = h1 ⬝ᵥ (N *ᵥ x3) * (h3 ⬝ᵥ (N *ᵥ x1)) := by
  obtain ⟨κ1, hκ1ne, hκ1⟩ := exists_scale hβ1pos
  obtain ⟨κ3, hκ3ne, hκ3⟩ := exists_scale hβ3pos
  obtain ⟨μ1, hμ1ne, hμ1⟩ := exists_scale hτ1pos
  obtain ⟨μ3, hμ3ne, hμ3⟩ := exists_scale hτ3pos
  have sw := fun a b : Fin 3 → ℝ => dot_mulVec_comm hsym a b
  obtain ⟨c1, hc1⟩ : ∃ c : Fin 3 → ℝ, c = κ1 • h1 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : Fin 3 → ℝ, c = κ3 • h3 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w : Fin 3 → ℝ, w = μ1 • x1 := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w : Fin 3 → ℝ, w = μ3 • x3 := ⟨_, rfl⟩
  have ha1 : β1 • atomMatrix c1 = atomMatrix h1 := by
    rw [hc1, Light9.atomMatrix_smul, smul_smul,
      show β1 * (κ1 * κ1) = 1 by linear_combination hκ1, one_smul]
  have ha3 : β3 • atomMatrix c3 = atomMatrix h3 := by
    rw [hc3, Light9.atomMatrix_smul, smul_smul,
      show β3 * (κ3 * κ3) = 1 by linear_combination hκ3, one_smul]
  have hb1 : τ1 • atomMatrix w1 = atomMatrix x1 := by
    rw [hw1, Light9.atomMatrix_smul, smul_smul,
      show τ1 * (μ1 * μ1) = 1 by linear_combination hμ1, one_smul]
  have hb3 : τ3 • atomMatrix w3 = atomMatrix x3 := by
    rw [hw3, Light9.atomMatrix_smul, smul_smul,
      show τ3 * (μ3 * μ3) = 1 by linear_combination hμ3, one_smul]
  have hlam1 : β1 * (c1 ⬝ᵥ (N *ᵥ c1)) = 1 - β1 := by
    rw [hc1, smul_reading]
    linear_combination (h1 ⬝ᵥ (N *ᵥ h1)) * hκ1 + hβ1
  have hlam3 : β3 * (c3 ⬝ᵥ (N *ᵥ c3)) = 1 - β3 := by
    rw [hc3, smul_reading]
    linear_combination (h3 ⬝ᵥ (N *ᵥ h3)) * hκ3 + hβ3
  have hnu1 : τ1 * (w1 ⬝ᵥ (N *ᵥ w1)) = -(1 + τ1) := by
    rw [hw1, smul_reading]
    linear_combination (x1 ⬝ᵥ (N *ᵥ x1)) * hμ1 + hτ1
  have hnu3 : τ3 * (w3 ⬝ᵥ (N *ᵥ w3)) = -(1 + τ3) := by
    rw [hw3, smul_reading]
    linear_combination (x3 ⬝ᵥ (N *ᵥ x3)) * hμ3 + hτ3
  have e11 : c1 ⬝ᵥ (N *ᵥ w1) = κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) := by rw [hc1, hw1, smul_reading]
  have e13 : c1 ⬝ᵥ (N *ᵥ w3) = κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) := by rw [hc1, hw3, smul_reading]
  have e31 : c3 ⬝ᵥ (N *ᵥ w1) = κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) := by rw [hc3, hw1, smul_reading]
  have e33 : c3 ⬝ᵥ (N *ᵥ w3) = κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) := by rw [hc3, hw3, smul_reading]
  have hl : 1 < (c1 ⬝ᵥ (N *ᵥ c3)) ^ 2 := by
    rw [hc1, hc3, smul_reading]
    exact one_lt_sq_scaled hκ1 hκ3 hκ1ne hκ3ne root
  have hk : 1 < (w1 ⬝ᵥ (N *ᵥ w3)) ^ 2 := by
    rw [hw1, hw3, smul_reading]
    exact one_lt_sq_scaled hμ1 hμ3 hμ1ne hμ3ne (prod_lt_of_rev hτ1 hτ3 hτ1pos hτ3pos rev)
  have gap : F + (-β1) • atomMatrix c1 + (-β3) • atomMatrix c3 + τ1 • atomMatrix w1
      + τ3 • atomMatrix w3 = F - atomMatrix h1 - atomMatrix h3 + atomMatrix x1 + atomMatrix x3 := by
    rw [neg_smul, neg_smul, ha1, ha3, hb1, hb3]
    abel
  have hblock := det_block hFN hlam1 hlam3 hnu1 hnu3 rfl (sw c3 c1) rfl (sw w3 w1) e11
    ((sw w1 c1).trans e11) e13 ((sw w3 c1).trans e13) e31 ((sw w1 c3).trans e31) e33
    ((sw w3 c3).trans e33)
  rw [gap, hgap] at hblock
  have hpos : β1 * β3 * τ1 * τ3 ≠ 0 := by positivity
  have hpoly := (mul_eq_zero.mp
    ((mul_eq_zero.mp hblock.symm).resolve_left hdet.ne)).resolve_left hpos
  have hsign := block_sign (sq_cross_eq_one hκ1 hμ1 n11) (sq_cross_eq_one hκ1 hμ3 n13)
    (sq_cross_eq_one hκ3 hμ1 n31) (sq_cross_eq_one hκ3 hμ3 n33) hk hl hpoly
  have hscale : κ1 * κ3 * μ1 * μ3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hκ1ne hκ3ne) hμ1ne) hμ3ne
  have e : κ1 * κ3 * μ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x1) * (h3 ⬝ᵥ (N *ᵥ x3))
      - h1 ⬝ᵥ (N *ᵥ x3) * (h3 ⬝ᵥ (N *ᵥ x1))) = 0 := by
    linear_combination hsign
  have h0 := (mul_eq_zero.mp e).resolve_left hscale
  linarith

/-- **TWO VECTORS WITH READINGS ZERO AGAINST A PAIR ARE PARALLEL.**  The form `F` has the right
inverse `N`.  The vector `p₂ ≠ 0` and the combination `a₁ p₁ + a₃ p₃` with `a₁ ≠ 0` have readings
zero against two vectors `y₁, y₃` that are not parallel.  Then `N p₂` and `N (a₁ p₁ + a₃ p₃)` are
multiples of `y₁ × y₃`, the two vectors are parallel, and `p₁, p₂, p₃` are in one plane. -/
theorem triple_eq_zero_of_readings {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    {p1 p2 p3 y1 y3 : Fin 3 → ℝ} {a1 a3 : ℝ} (hy : y1 ⨯₃ y3 ≠ 0) (ha1 : a1 ≠ 0) (hp2 : p2 ≠ 0)
    (h2a : y1 ⬝ᵥ (N *ᵥ p2) = 0) (h2b : y3 ⬝ᵥ (N *ᵥ p2) = 0)
    (hqa : y1 ⬝ᵥ (N *ᵥ (a1 • p1 + a3 • p3)) = 0)
    (hqb : y3 ⬝ᵥ (N *ᵥ (a1 • p1 + a3 • p3)) = 0) : p1 ⬝ᵥ (p2 ⨯₃ p3) = 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, N *ᵥ p2 = γ • (y1 ⨯₃ y3) :=
    ⟨_, eq_smul_cross_of_orthogonal hy (by rw [dotProduct_comm]; exact h2a)
      (by rw [dotProduct_comm]; exact h2b)⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, N *ᵥ (a1 • p1 + a3 • p3) = α • (y1 ⨯₃ y3) :=
    ⟨_, eq_smul_cross_of_orthogonal hy (by rw [dotProduct_comm]; exact hqa)
      (by rw [dotProduct_comm]; exact hqb)⟩
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hγ
    apply hp2
    have h := congrArg (fun v => F *ᵥ v) hγ
    simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h
    exact h
  have hN : N *ᵥ (γ • (a1 • p1 + a3 • p3) - α • p2) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hα, hγ, smul_smul, smul_smul, mul_comm γ α,
      sub_self]
  have hrel : γ • (a1 • p1 + a3 • p3) - α • p2 = 0 := by
    have h := congrArg (fun v => F *ᵥ v) hN
    simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h
    exact h
  have h := congrArg (fun v => v ⬝ᵥ (p2 ⨯₃ p3)) hrel
  simp only [sub_dotProduct, smul_dotProduct, add_dotProduct, smul_eq_mul, zero_dotProduct] at h
  have f2 : p2 ⬝ᵥ (p2 ⨯₃ p3) = 0 := dot_self_cross p2 p3
  have f3 : p3 ⬝ᵥ (p2 ⨯₃ p3) = 0 := dot_cross_self p2 p3
  have key : γ * a1 * (p1 ⬝ᵥ (p2 ⨯₃ p3)) = 0 := by
    linear_combination h - γ * a3 * f3 + α * f2
  exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero hγ0 ha1)

end Light8

namespace C12

/-- The cross block of the class 12.C.  The free reading `e` is at the place (2, 3). -/
def crossC (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 1; 1, -1, e; 1, 1, -1]

/-- The cofactor matrix of the cross block of the class 12.C. -/
def cofC (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![-e + 1, e + 1, 2; 2, 0, 2; e + 1, e + 1, 0]

/-- The cross block times the transpose of its cofactor matrix is the determinant `2*e + 2`. -/
theorem crossC_mul_cofC_transpose (e : ℝ) :
    crossC e * (cofC e)ᵀ = (2*e + 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossC, cofC, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The transpose of the cofactor matrix times the cross block is the determinant `2*e + 2`. -/
theorem cofC_transpose_mul_crossC (e : ℝ) :
    (cofC e)ᵀ * crossC e = (2*e + 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossC, cofC, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **The nine completion equations.**  The symmetric matrices `X` and `Z` have the entries
`l₃, l₂, l₁` and `m₃, m₂, m₁` off the diagonal and the diagonals `x` and `z`.  The equations are the
nine entries of `X cof(G) Z = det(G) G` for the cross block `G` of the class 12.C.  The entry
`(i, j)` is a bilinear relation of `xᵢ` and `zⱼ`. -/
def IsCompletion (l1 l2 l3 m1 m2 m3 e x1 x2 x3 z1 z2 z3 : ℝ) : Prop :=
  (-e + 1) * x1 * z1 + (2*m2 + m3*e + m3) * x1 + (l2*e + l2 + 2*l3) * z1 + (l2*m3*e + l2*m3
      + 2*l3*m2 + 2*e + 2) = 0 ∧
  (e + 1) * x1 * z2 + (2*m1 - m3*e + m3) * x1 + (l2*e + l2) * z2 + (l2*m3*e + l2*m3 + 2*l3*m1
      + 2*l3*m3 - 2*e - 2) = 0 ∧
  (2) * x1 * z3 + (m1*e + m1 - m2*e + m2) * x1 + (2*l3) * z3 + (l2*m1*e + l2*m1 + l2*m2*e + l2*m2
      + 2*l3*m2 - 2*e - 2) = 0 ∧
  (2) * x2 * z1 + (2*m2) * x2 + (l1*e + l1 - l3*e + l3) * z1 + (l1*m3*e + l1*m3 + 2*l3*m2
      + l3*m3*e + l3*m3 - 2*e - 2) = 0 ∧
  (0) * x2 * z2 + (2*m1 + 2*m3) * x2 + (l1*e + l1 + l3*e + l3) * z2 + (l1*m3*e + l1*m3 + 2*l3*m1
      - l3*m3*e + l3*m3 + 2*e + 2) = 0 ∧
  (2) * x2 * z3 + (2*m2) * x2 + (2*l3) * z3 + (l1*m1*e + l1*m1 + l1*m2*e + l1*m2 + l3*m1*e + l3*m1
      - l3*m2*e + l3*m2 - 2*e^2 - 2*e) = 0 ∧
  (e + 1) * x3 * z1 + (m3*e + m3) * x3 + (2*l1 - l2*e + l2) * z1 + (2*l1*m2 + 2*l2*m2 + l2*m3*e
      + l2*m3 - 2*e - 2) = 0 ∧
  (e + 1) * x3 * z2 + (m3*e + m3) * x3 + (l2*e + l2) * z2 + (2*l1*m1 + 2*l1*m3 + 2*l2*m1 - l2*m3*e
      + l2*m3 - 2*e - 2) = 0 ∧
  (0) * x3 * z3 + (m1*e + m1 + m2*e + m2) * x3 + (2*l1 + 2*l2) * z3 + (2*l1*m2 + l2*m1*e + l2*m1
      - l2*m2*e + l2*m2 + 2*e + 2) = 0

/-- **The scalar form of a completion.**  The matrix identity `X cof(G) Z = det(G) G` gives the nine
completion equations. -/
theorem isCompletion_of_matrix {l1 l2 l3 m1 m2 m3 e x1 x2 x3 z1 z2 z3 : ℝ}
    (h : !![x1, l3, l2; l3, x2, l1; l2, l1, x3] * cofC e
        * !![z1, m3, m2; m3, z2, m1; m2, m1, z3] = (2*e + 2) • crossC e) :
    IsCompletion l1 l2 l3 m1 m2 m3 e x1 x2 x3 z1 z2 z3 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h12 := congrFun (congrFun h 1) 2
  have h20 := congrFun (congrFun h 2) 0
  have h21 := congrFun (congrFun h 2) 1
  have h22 := congrFun (congrFun h 2) 2
  simp [crossC, cofC, Matrix.mul_apply, Fin.sum_univ_three] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h00
  · linear_combination h01
  · linear_combination h02
  · linear_combination h10
  · linear_combination h11
  · linear_combination h12
  · linear_combination h20
  · linear_combination h21
  · linear_combination h22

/-- The determinant of the `3 × 3` matrix `T = det(G) Gᵀ - Z₋ adj(G) X₋` of the light triple.  The
matrices `X₋` and `Z₋` have the diagonal `-1`. -/
def lightDet (l1 l2 l3 m1 m2 m3 e : ℝ) : ℝ :=
  (-l2*m3*e - l2*m3 + l2*e + l2 - 2*l3*m2 + 2*l3 + 2*m2 + m3*e + m3 - e - 3) * ((-l1*m3*e - l1*m3
      + l1*e + l1 - 2*l3*m1 + l3*m3*e - l3*m3 + l3*e + l3 + 2*m1 + 2*m3 - 2*e - 2) * (-2*l1*m2
      + 2*l1 - l2*m1*e - l2*m1 + l2*m2*e - l2*m2 + 2*l2 + m1*e + m1 + m2*e + m2 - 2*e - 2)
      - (-2*l1*m1 - 2*l1*m3 - 2*l2*m1 + l2*m3*e - l2*m3 + l2*e + l2 + m3*e + m3 + e
      + 1) * (-l1*m1*e - l1*m1 - l1*m2*e - l1*m2 - l3*m1*e - l3*m1 + l3*m2*e - l3*m2 + 2*l3 + 2*m2
      + 2*e^2 + 2*e - 2))
    - (-l1*m3*e - l1*m3 + l1*e + l1 - 2*l3*m2 - l3*m3*e - l3*m3 - l3*e + l3 + 2*m2
      + 2*e) * ((-l2*m3*e - l2*m3 + l2*e + l2 - 2*l3*m1 - 2*l3*m3 + 2*m1 - m3*e + m3 + e
      + 1) * (-2*l1*m2 + 2*l1 - l2*m1*e - l2*m1 + l2*m2*e - l2*m2 + 2*l2 + m1*e + m1 + m2*e + m2
      - 2*e - 2) - (-2*l1*m1 - 2*l1*m3 - 2*l2*m1 + l2*m3*e - l2*m3 + l2*e + l2 + m3*e + m3 + e
      + 1) * (-l2*m1*e - l2*m1 - l2*m2*e - l2*m2 - 2*l3*m2 + 2*l3 + m1*e + m1 - m2*e + m2 + 2*e))
    + (-2*l1*m2 + 2*l1 - 2*l2*m2 - l2*m3*e - l2*m3 - l2*e + l2 + m3*e + m3 + e + 1) * ((-l2*m3*e
      - l2*m3 + l2*e + l2 - 2*l3*m1 - 2*l3*m3 + 2*m1 - m3*e + m3 + e + 1) * (-l1*m1*e - l1*m1
      - l1*m2*e - l1*m2 - l3*m1*e - l3*m1 + l3*m2*e - l3*m2 + 2*l3 + 2*m2 + 2*e^2 + 2*e - 2)
      - (-l1*m3*e - l1*m3 + l1*e + l1 - 2*l3*m1 + l3*m3*e - l3*m3 + l3*e + l3 + 2*m1 + 2*m3 - 2*e
      - 2) * (-l2*m1*e - l2*m1 - l2*m2*e - l2*m2 - 2*l3*m2 + 2*l3 + m1*e + m1 - m2*e + m2 + 2*e))

/-- **THE LIGHT TRIPLE IN THE PIVOT FORM.**  The six numbers `aᵢ = βᵢ (cᵢ ⬝ u)` and
`bⱼ = τⱼ (wⱼ ⬝ u)` of a null vector `u` of the gap of the light triple satisfy six linear equations:
the matrix of the readings with the diagonal `-1` has a null vector.  The three equations of the
heavy rows give `b`, and the three other equations give `T a = 0`.  If `a ≠ 0`, the determinant of
`T` is zero.  No determinant of size six is necessary. -/
theorem lightDet_eq_zero {l1 l2 l3 m1 m2 m3 e a1 a2 a3 b1 b2 b3 : ℝ}
    (h1 : l2*a3 + l3*a2 - a1 + b1 - b2 - b3 = 0)
    (h2 : l1*a3 + l3*a1 - e*b3 - a2 - b1 + b2 = 0)
    (h3 : l1*a2 + l2*a1 - a3 - b1 - b2 + b3 = 0)
    (k1 : -m2*b3 - m3*b2 - a1 + a2 + a3 + b1 = 0)
    (k2 : -m1*b3 - m3*b1 + a1 - a2 + a3 + b2 = 0)
    (k3 : -m1*b2 - m2*b1 + e*a2 + a1 - a3 + b3 = 0)
    (hne : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) : lightDet l1 l2 l3 m1 m2 m3 e = 0 := by
  have t1 : (-l2*m3*e - l2*m3 + l2*e + l2 - 2*l3*m2 + 2*l3 + 2*m2 + m3*e + m3 - e - 3) * a1
      + (-l1*m3*e - l1*m3 + l1*e + l1 - 2*l3*m2 - l3*m3*e - l3*m3 - l3*e + l3 + 2*m2 + 2*e) * a2
      + (-2*l1*m2 + 2*l1 - 2*l2*m2 - l2*m3*e - l2*m3 - l2*e + l2 + m3*e + m3 + e + 1) * a3 = 0 := by
    linear_combination (2*e + 2) * k1 - (2*m2 + m3*e + m3 + e - 1) * h1 - (2*m2 - 2) * h2 - (m3*e
      + m3 - e - 1) * h3
  have t2 : (-l2*m3*e - l2*m3 + l2*e + l2 - 2*l3*m1 - 2*l3*m3 + 2*m1 - m3*e + m3 + e + 1) * a1
      + (-l1*m3*e - l1*m3 + l1*e + l1 - 2*l3*m1 + l3*m3*e - l3*m3 + l3*e + l3 + 2*m1 + 2*m3 - 2*e
      - 2) * a2 + (-2*l1*m1 - 2*l1*m3 - 2*l2*m1 + l2*m3*e - l2*m3 + l2*e + l2 + m3*e + m3 + e
      + 1) * a3 = 0 := by
    linear_combination (2*e + 2) * k2 - (2*m1 - m3*e + m3 - e - 1) * h1 - (2*m1 + 2*m3) * h2
      - (m3*e + m3 - e - 1) * h3
  have t3 : (-l2*m1*e - l2*m1 - l2*m2*e - l2*m2 - 2*l3*m2 + 2*l3 + m1*e + m1 - m2*e + m2
      + 2*e) * a1 + (-l1*m1*e - l1*m1 - l1*m2*e - l1*m2 - l3*m1*e - l3*m1 + l3*m2*e - l3*m2 + 2*l3
      + 2*m2 + 2*e^2 + 2*e - 2) * a2 + (-2*l1*m2 + 2*l1 - l2*m1*e - l2*m1 + l2*m2*e - l2*m2 + 2*l2
      + m1*e + m1 + m2*e + m2 - 2*e - 2) * a3 = 0 := by
    linear_combination (2*e + 2) * k3 - (m1*e + m1 - m2*e + m2 - 2) * h1 - (2*m2 - 2) * h2 - (m1*e
      + m1 + m2*e + m2) * h3
  obtain ⟨d1, d2, d3⟩ := Light8.det3_mul_eq_zero t1 t2 t3
  unfold lightDet
  rcases hne with h | h | h
  · exact (mul_eq_zero.mp d1).resolve_right h
  · exact (mul_eq_zero.mp d2).resolve_right h
  · exact (mul_eq_zero.mp d3).resolve_right h

/-- **THE THREE SHEETS OF THE CLASS 12.C (CF8, identity E3).**  On the stratum `A₁ B₁ = m`,
`A₂ B₂ = 1`, `A₃ B₃ = 1`, `e = 2 m - 1` with `Bₖ = rₖ`, the determinant of the light triple is a
product.  Its factors `r₁ - r₂`, `r₂ - r₃` and `r₁ - m r₃` are the three sheets. -/
theorem lightDet_stratum {r1 r2 r3 m : ℝ} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0) :
    lightDet (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 / r3) (-1 - 2 * r1)
        (-1 - 2 * r2) (-1 - 2 * r3) (2 * m - 1)
        * (r1 * r2 ^ 2 * r3)
      = 1024 * m ^ 2 * (m - 1) * (r1 - r2) * (r2 + 1) * (r2 - r3) * (r3 + 1) * (r1 - m * r3) := by
  unfold lightDet
  field_simp
  ring

namespace SheetS

/-- The nine completion equations on the sheet `r₃ = r₂`, without denominators. -/
def IsPolyCompletion (r1 r2 m x1 x2 x3 z1 z2 z3 : ℝ) : Prop :=
  (-r2*m + r2) * x1 * z1 + (-2*r2^2*m - 2*r2^2 - r2*m - r2) * x1 + (-r2*m - r2 - 2*m - 2) * z1
      + (2*r2^2*m + 2*r2^2 + 7*r2*m + 5*r2 + 2*m + 2) = 0 ∧
  (r2*m) * x1 * z2 + (-2*r1*r2 + 2*r2^2*m - 2*r2^2 + r2*m - 2*r2) * x1 + (-r2*m - 2*m) * z2
      + (2*r1*r2 + 4*r1 + 2*r2^2*m + 2*r2^2 + 3*r2*m + 6*r2 + 2*m + 4) = 0 ∧
  (r2) * x1 * z3 + (-2*r1*r2*m + 2*r2^2*m - 2*r2^2 - r2) * x1 + (-r2 - 2) * z3 + (2*r1*r2*m
      + 4*r1*m + 2*r2^2*m + 2*r2^2 + 4*r2*m + 5*r2 + 4*m + 2) = 0 ∧
  (r1*r2) * x2 * z1 + (-2*r1*r2^2 - r1*r2) * x2 + (-r1*r2 + 2*r1*m - 2*r1 - 2*r2*m^2) * z1
      + (4*r1*r2^2*m + 2*r1*r2^2 + 4*r1*r2*m + 5*r1*r2 + 2*r1*m + 2*r1 + 4*r2^2*m^2
      + 2*r2*m^2) = 0 ∧
  (0) * x2 * z2 + (-r1^2*r2 - r1*r2^2 - r1*r2) * x2 + (-r1*r2*m - r1*m - r2*m^2) * z2 + (r1^2*r2
      + 2*r1^2 + r1*r2^2 - r1*r2*m + 3*r1*r2 - r1*m + 2*r1 + 2*r2^2*m^2 + r2*m^2) = 0 ∧
  (r1*r2) * x2 * z3 + (-2*r1*r2^2 - r1*r2) * x2 + (-r1*r2 - 2*r1) * z3 + (4*r1^2*r2*m + 4*r1^2*m
      + 2*r1*r2^2 + 5*r1*r2 + 2*r1 + 4*r2^2*m^2 + 4*r2*m^2) = 0 ∧
  (r1*r2*m) * x3 * z1 + (-2*r1*r2^2*m - r1*r2*m) * x3 + (r1*r2*m - 2*r1*r2 + 2*r1*m - 2*r1
      - 2*r2*m) * z1 + (2*r1*r2^2*m + 4*r1*r2^2 + 3*r1*r2*m + 6*r1*r2 + 2*r1*m + 2*r1 + 4*r2^2*m
      + 2*r2*m) = 0 ∧
  (r1*r2*m) * x3 * z2 + (-2*r1*r2^2*m - r1*r2*m) * x3 + (-r1*r2*m - 2*r1*m) * z2 + (4*r1^2*r2
      + 4*r1^2 - 2*r1*r2^2*m + 4*r1*r2^2 - 3*r1*r2*m + 8*r1*r2 - 2*r1*m + 4*r1 + 4*r2^2*m
      + 4*r2*m) = 0 ∧
  (0) * x3 * z3 + (-r1^2*r2*m - r1*r2^2*m - r1*r2*m) * x3 + (-r1*r2 - r1 - r2*m) * z3 + (r1^2*r2*m
      + 2*r1^2*m - r1*r2^2*m + 2*r1*r2^2 - r1*r2*m + 3*r1*r2 + r1 + 2*r2^2*m + r2*m) = 0

/-- A completion on the sheet `r₃ = r₂` satisfies the equations without denominators. -/
theorem isPolyCompletion {r1 r2 m x1 x2 x3 z1 z2 z3 : ℝ}
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (h : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 / r2)
      (-1 - 2 * r1) (-1 - 2 * r2) (-1 - 2 * r2) (2 * m - 1)
      x1 x2 x3 z1 z2 z3) :
    IsPolyCompletion r1 r2 m x1 x2 x3 z1 z2 z3 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) (r2 / 2) * e11
    field_simp
    ring
  · linear_combination (norm := skip) (r2 / 2) * e12
    field_simp
    ring
  · linear_combination (norm := skip) (r2 / 2) * e13
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 2) * e21
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 4) * e22
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 2) * e23
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 2) * e31
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 2) * e32
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 4) * e33
    field_simp
    ring

/-- The first coefficient of the quadratic of the place `h1` on the sheet `r₃ = r₂`. -/
def ah1 (r1 r2 m : ℝ) : ℝ :=
  r1^2*r2^4*m + r1^2*r2^4 + r1^2*r2^3 - r1*r2^5*m + r1*r2^5 + 2*r1*r2^4*m^2 + 2*r1*r2^4
    + r1*r2^3*m^2 + r1*r2^3 - 2*r2^5*m^2 + 2*r2^5*m - r2^4*m^2 + 3*r2^4*m + r2^3*m

/-- The middle coefficient of the quadratic of the place `h1` on the sheet `r₃ = r₂`. -/
def bh1 (r1 r2 m : ℝ) : ℝ :=
  2*r1^2*r2^3*m + 6*r1^2*r2^2*m + 2*r1^2*r2^2 + 2*r1^2*r2*m + 2*r1^2*r2 - 2*r1*r2^5*m
    - 2*r1*r2^4*m^2 - 6*r1*r2^4*m - 6*r1*r2^3*m^2 - 8*r1*r2^3*m + 2*r1*r2^3 - 2*r1*r2^2*m^2
    - 2*r1*r2^2*m + 4*r1*r2^2 + 2*r1*r2 - 2*r2^5*m^2 - 2*r2^5*m - 4*r2^4*m^2 - 8*r2^4*m
    - 6*r2^3*m^2 - 8*r2^3*m - 2*r2^2*m^2 - 2*r2^2*m

/-- The last coefficient of the quadratic of the place `h1` on the sheet `r₃ = r₂`. -/
def ch1 (r1 r2 m : ℝ) : ℝ :=
  -r1^2*r2^4*m - r1^2*r2^4 - 6*r1^2*r2^3*m - 5*r1^2*r2^3 - 14*r1^2*r2^2*m - 10*r1^2*r2^2
    - 14*r1^2*r2*m - 10*r1^2*r2 - 4*r1^2*m - 4*r1^2 - r1*r2^5*m - r1*r2^5 - 6*r1*r2^4*m
    - 6*r1*r2^4 + r1*r2^3*m^2 - 16*r1*r2^3*m - 15*r1*r2^3 + 2*r1*r2^2*m^2 - 22*r1*r2^2*m
    - 20*r1*r2^2 - 16*r1*r2*m - 14*r1*r2 - 4*r1*m - 4*r1 + r2^4*m^2 + r2^4*m + 2*r2^3*m^2
    + 3*r2^3*m + 2*r2^2*m^2 + 2*r2^2*m

/-- **The quadratic of the place `h1` on the sheet `r₃ = r₂`.**  The diagonal entry `x1` of a
completion is a root.  The 4-cycle of the places `h1`, `x1`, `h2`, `x2` gives it. -/
theorem place_h1 {r1 r2 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 0 < m)
    (h : IsPolyCompletion r1 r2 m x1 x2 x3 z1 z2 z3) :
    ah1 r1 r2 m * x1 ^ 2 + bh1 r1 r2 m * x1 + ch1 r1 r2 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 z1 z2 e11 e21 e22 e12
  have hk : (4 * r1 * r2 * m^2)
      * (ah1 r1 r2 m * x1 ^ 2 + bh1 r1 r2 m * x1 + ch1 r1 r2 m) = 0 := by
    unfold ah1 bh1 ch1
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h1` on the sheet `r₃ = r₂` is positive if the triple 256 is
not above the level: `T₂₅₆ = 1 + r₁ + r₂ - m r₂ ≥ 0`.  The coefficient is a sum of products of
`T₂₅₆`, `m - 1` and positive terms. -/
theorem ah1_pos {r1 r2 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 1 ≤ m)
    (hT : 0 ≤ 1 + r1 + r2 - m * r2) : 0 < ah1 r1 r2 m := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 1 + r1 + r2 - m * r2 := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = m - 1 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    exact hT
  have ht0 : 0 ≤ t := by
    rw [htdef]
    linarith
  have hm0 : 0 < m := by linarith
  have e : ah1 r1 r2 m = r2 ^ 3 * ((2 * r2 + 1) * m * T
      + r1 * (m * ((2 * r2 + 1) * t + r2) + m * r1 * r2 + (r2 + 1) * T)) := by
    rw [hTdef, htdef]
    unfold ah1
    ring
  rw [e]
  positivity

/-- The first coefficient of the quadratic of the place `h2` on the sheet `r₃ = r₂`. -/
def ah2 (r1 r2 _m : ℝ) : ℝ :=
  r2 * r1^2 * (r1 + r2 + 1)

/-- The middle coefficient of the quadratic of the place `h2` on the sheet `r₃ = r₂`. -/
def bh2 (r1 r2 m : ℝ) : ℝ :=
  -2*r1^3*r2*m - 2*r1^3*m - 2*r1^3 - 2*r1^2*r2*m^2 + 2*r1^2*r2*m - 2*r1^2*r2 - 2*r1^2
    - 2*r1*r2^2*m^2 + 2*r1*r2^2*m - 2*r1*r2*m^2 + 2*r1*r2*m

/-- The last coefficient of the quadratic of the place `h2` on the sheet `r₃ = r₂`. -/
def ch2 (r1 r2 m : ℝ) : ℝ :=
  -2*r1^3*r2*m - r1^3*r2 - 2*r1^3*m - 2*r1^3 - r1^2*r2^2 - 2*r1^2*r2*m^2 - 2*r1^2*r2*m - 3*r1^2*r2
    - 4*r1^2*m - 2*r1^2 - 2*r1*r2^2*m^2 - 2*r1*r2^2*m - 2*r1*r2*m^2 - 6*r1*r2*m - 4*r1*m
    - 4*r2^2*m^3 - 4*r2*m^3

/-- **The quadratic of the place `h2` on the sheet `r₃ = r₂`.**  The diagonal entry `x2` of a
completion is a root.  The 4-cycle of the places `h2`, `x1`, `h1`, `x2` gives it. -/
theorem place_h2 {r1 r2 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : 0 < r2) (hm : 0 < m)
    (h : IsPolyCompletion r1 r2 m x1 x2 x3 z1 z2 z3) :
    ah2 r1 r2 m * x2 ^ 2 + bh2 r1 r2 m * x2 + ch2 r1 r2 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x2 x1 z1 z2 e21 e11 e12 e22
  have hk : (4 * m^2 * r2^2 * (r2 + 1)^2)
      * (ah2 r1 r2 m * x2 ^ 2 + bh2 r1 r2 m * x2 + ch2 r1 r2 m) = 0 := by
    unfold ah2 bh2 ch2
    linear_combination hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h2` on the sheet `r₃ = r₂` is positive. -/
theorem ah2_pos {r1 r2 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) :
    0 < ah2 r1 r2 m := by
  unfold ah2
  positivity

/-- The first coefficient of the quadratic of the place `h3` on the sheet `r₃ = r₂`. -/
def ah3 (r1 r2 m : ℝ) : ℝ :=
  m * r2 * r1^2 * (r1 + r2 + 1)

/-- The middle coefficient of the quadratic of the place `h3` on the sheet `r₃ = r₂`. -/
def bh3 (r1 r2 m : ℝ) : ℝ :=
  -2*r1^3*r2 - 2*r1^3*m - 2*r1^3 + 2*r1^2*r2^2*m - 2*r1^2*r2^2 + 2*r1^2*r2*m^2 - 4*r1^2*r2
    - 2*r1^2 + 2*r1*r2^2*m^2 - 2*r1*r2^2*m + 2*r1*r2*m^2 - 2*r1*r2*m

/-- The last coefficient of the quadratic of the place `h3` on the sheet `r₃ = r₂`. -/
def ch3 (r1 r2 m : ℝ) : ℝ :=
  -r1^3*r2*m - 2*r1^3*r2 - 2*r1^3*m - 2*r1^3 + r1^2*r2^2*m - 2*r1^2*r2^2 - 2*r1^2*r2*m^2
    - r1^2*r2*m - 4*r1^2*r2 - 4*r1^2*m^2 - 2*r1^2 + 2*r1*r2^2*m^2 - 6*r1*r2^2*m + 2*r1*r2*m^2
    - 10*r1*r2*m - 4*r1*m - 4*r2^2*m^2 - 4*r2*m^2

/-- **The quadratic of the place `h3` on the sheet `r₃ = r₂`.**  The diagonal entry `x3` of a
completion is a root.  The 4-cycle of the places `h3`, `x1`, `h1`, `x2` gives it. -/
theorem place_h3 {r1 r2 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : 0 < r2) (hm : 0 < m)
    (h : IsPolyCompletion r1 r2 m x1 x2 x3 z1 z2 z3) :
    ah3 r1 r2 m * x3 ^ 2 + bh3 r1 r2 m * x3 + ch3 r1 r2 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x3 x1 z1 z2 e31 e11 e12 e32
  have hk : (8 * m^2 * r2^2 * (r2 + 1)^2)
      * (ah3 r1 r2 m * x3 ^ 2 + bh3 r1 r2 m * x3 + ch3 r1 r2 m) = 0 := by
    unfold ah3 bh3 ch3
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h3` on the sheet `r₃ = r₂` is positive. -/
theorem ah3_pos {r1 r2 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 0 < m) :
    0 < ah3 r1 r2 m := by
  unfold ah3
  positivity

/-- The first coefficient of the quadratic of the place `x1` on the sheet `r₃ = r₂`. -/
def ax1 (r1 r2 m : ℝ) : ℝ :=
  r1^2*r2^2 - r1^2*r2*m + 3*r1^2*r2 - 2*r1^2*m + 2*r1^2 + r1*r2^2*m^2 + r1*r2^2 + 2*r1*r2*m^2
    + 2*r1*r2 - r1*m + r1 + r2^2*m + r2*m^2 + r2*m

/-- The middle coefficient of the quadratic of the place `x1` on the sheet `r₃ = r₂`. -/
def bx1 (r1 r2 m : ℝ) : ℝ :=
  -2*r1^2*r2^3*m - 2*r1^2*r2^3 - 6*r1^2*r2^2*m - 8*r1^2*r2^2 - 4*r1^2*r2*m - 8*r1^2*r2 - 2*r1^2*m
    - 2*r1^2 + 2*r1*r2^4 - 2*r1*r2^3*m^2 - 2*r1*r2^3*m + 4*r1*r2^3 - 6*r1*r2^2*m^2 - 8*r1*r2^2*m
    + 2*r1*r2^2 - 2*r1*r2*m^2 - 6*r1*r2*m - 2*r1*m + 2*r2^4*m^2 + 2*r2^4*m + 6*r2^3*m^2 + 2*r2^3*m
    + 2*r2^2*m^2

/-- The last coefficient of the quadratic of the place `x1` on the sheet `r₃ = r₂`. -/
def cx1 (r1 r2 m : ℝ) : ℝ :=
  2*r1^2*r2^3*m + 2*r1^2*r2^3 + 2*r1^2*r2^2*m + 3*r1^2*r2^2 + r1^2*r2*m + r1^2*r2 - 4*r1*r2^5*m
    - 4*r1*r2^5 - 16*r1*r2^4*m - 14*r1*r2^4 + 2*r1*r2^3*m^2 - 22*r1*r2^3*m - 20*r1*r2^3
    + r1*r2^2*m^2 - 16*r1*r2^2*m - 15*r1*r2^2 - 6*r1*r2*m - 6*r1*r2 - r1*m - r1 - 4*r2^5*m^2
    - 4*r2^5*m - 14*r2^4*m^2 - 10*r2^4*m - 14*r2^3*m^2 - 10*r2^3*m - 6*r2^2*m^2 - 5*r2^2*m
    - r2*m^2 - r2*m

/-- **The quadratic of the place `x1` on the sheet `r₃ = r₂`.**  The diagonal entry `z1` of a
completion is a root.  The 4-cycle of the places `x1`, `h1`, `x2`, `h2` gives it. -/
theorem place_x1 {r1 r2 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 0 < m)
    (h : IsPolyCompletion r1 r2 m x1 x2 x3 z1 z2 z3) :
    ax1 r1 r2 m * z1 ^ 2 + bx1 r1 r2 m * z1 + cx1 r1 r2 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (-r2*m + r2) * z1 * x1 + (-r2*m - r2 - 2*m - 2) * z1 + (-2*r2^2*m - 2*r2^2 - r2*m
      - r2) * x1 + (2*r2^2*m + 2*r2^2 + 7*r2*m + 5*r2 + 2*m + 2) = 0 := by
    linear_combination e11
  have f2 : (r2*m) * z2 * x1 + (-r2*m - 2*m) * z2 + (-2*r1*r2 + 2*r2^2*m - 2*r2^2 + r2*m
      - 2*r2) * x1 + (2*r1*r2 + 4*r1 + 2*r2^2*m + 2*r2^2 + 3*r2*m + 6*r2 + 2*m + 4) = 0 := by
    linear_combination e12
  have f3 : (0) * z2 * x2 + (-r1*r2*m - r1*m - r2*m^2) * z2 + (-r1^2*r2 - r1*r2^2 - r1*r2) * x2
      + (r1^2*r2 + 2*r1^2 + r1*r2^2 - r1*r2*m + 3*r1*r2 - r1*m + 2*r1 + 2*r2^2*m^2
      + r2*m^2) = 0 := by
    linear_combination e22
  have f4 : (r1*r2) * z1 * x2 + (-r1*r2 + 2*r1*m - 2*r1 - 2*r2*m^2) * z1 + (-2*r1*r2^2
      - r1*r2) * x2 + (4*r1*r2^2*m + 2*r1*r2^2 + 4*r1*r2*m + 5*r1*r2 + 2*r1*m + 2*r1 + 4*r2^2*m^2
      + 2*r2*m^2) = 0 := by
    linear_combination e21
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z1 z2 x1 x2 f1 f2 f3 f4
  have hk : (4 * r1 * m^2 * r2^2)
      * (ax1 r1 r2 m * z1 ^ 2 + bx1 r1 r2 m * z1 + cx1 r1 r2 m) = 0 := by
    unfold ax1 bx1 cx1
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x1` on the sheet `r₃ = r₂` is positive if the triple 346 is
not above the level: `T₃₄₆ = r₁ r₂ + m r₂ - m r₁ + r₁ ≥ 0`.  The coefficient is a sum of products of
`T₃₄₆`, `m - 1` and positive terms. -/
theorem ax1_pos {r1 r2 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 1 ≤ m)
    (hT : 0 ≤ r1 * r2 + m * r2 - m * r1 + r1) : 0 < ax1 r1 r2 m := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = r1 * r2 + m * r2 - m * r1 + r1 := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = m - 1 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    exact hT
  have ht0 : 0 ≤ t := by
    rw [htdef]
    linarith
  have hm0 : 0 < m := by linarith
  have e : ax1 r1 r2 m = (r1 * r2 + 2 * r1 + 1) * T
      + r2 * (r1 * (r2 + 2) * m * t + m ^ 2 + r1 * (r2 + 1) + m * r2) := by
    rw [hTdef, htdef]
    unfold ax1
    ring
  rw [e]
  positivity

/-- The first coefficient of the quadratic of the place `x2` on the sheet `r₃ = r₂`. -/
def ax2 (r1 r2 m : ℝ) : ℝ :=
  m * (r1*r2 + r1 + r2*m)

/-- The middle coefficient of the quadratic of the place `x2` on the sheet `r₃ = r₂`. -/
def bx2 (r1 r2 m : ℝ) : ℝ :=
  2*r1^2*r2*m - 2*r1^2*r2 + 2*r1^2*m - 2*r1^2 - 2*r1*r2^2 + 2*r1*r2*m^2 - 4*r1*r2 + 2*r1*m - 2*r1
    - 2*r2^2*m^2 - 2*r2^2*m - 2*r2*m

/-- The last coefficient of the quadratic of the place `x2` on the sheet `r₃ = r₂`. -/
def cx2 (r1 r2 m : ℝ) : ℝ :=
  -4*r1^3*r2 - 4*r1^3 - 4*r1^2*r2^2 + 2*r1^2*r2*m - 10*r1^2*r2 + 2*r1^2*m - 6*r1^2 - 4*r1*r2^2*m^2
    - 2*r1*r2^2 - 2*r1*r2*m^2 - r1*r2*m - 4*r1*r2 + r1*m - 2*r1 - 2*r2^2*m^2 - 2*r2^2*m - r2*m^2
    - 2*r2*m

/-- **The quadratic of the place `x2` on the sheet `r₃ = r₂`.**  The diagonal entry `z2` of a
completion is a root.  The 4-cycle of the places `x2`, `h1`, `x1`, `h2` gives it. -/
theorem place_x2 {r1 r2 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 0 < m)
    (h : IsPolyCompletion r1 r2 m x1 x2 x3 z1 z2 z3) :
    ax2 r1 r2 m * z2 ^ 2 + bx2 r1 r2 m * z2 + cx2 r1 r2 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r2*m) * z2 * x1 + (-r2*m - 2*m) * z2 + (-2*r1*r2 + 2*r2^2*m - 2*r2^2 + r2*m
      - 2*r2) * x1 + (2*r1*r2 + 4*r1 + 2*r2^2*m + 2*r2^2 + 3*r2*m + 6*r2 + 2*m + 4) = 0 := by
    linear_combination e12
  have f2 : (-r2*m + r2) * z1 * x1 + (-r2*m - r2 - 2*m - 2) * z1 + (-2*r2^2*m - 2*r2^2 - r2*m
      - r2) * x1 + (2*r2^2*m + 2*r2^2 + 7*r2*m + 5*r2 + 2*m + 2) = 0 := by
    linear_combination e11
  have f3 : (r1*r2) * z1 * x2 + (-r1*r2 + 2*r1*m - 2*r1 - 2*r2*m^2) * z1 + (-2*r1*r2^2
      - r1*r2) * x2 + (4*r1*r2^2*m + 2*r1*r2^2 + 4*r1*r2*m + 5*r1*r2 + 2*r1*m + 2*r1 + 4*r2^2*m^2
      + 2*r2*m^2) = 0 := by
    linear_combination e21
  have f4 : (0) * z2 * x2 + (-r1*r2*m - r1*m - r2*m^2) * z2 + (-r1^2*r2 - r1*r2^2 - r1*r2) * x2
      + (r1^2*r2 + 2*r1^2 + r1*r2^2 - r1*r2*m + 3*r1*r2 - r1*m + 2*r1 + 2*r2^2*m^2
      + r2*m^2) = 0 := by
    linear_combination e22
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z2 z1 x1 x2 f1 f2 f3 f4
  have hk : (4 * r1 * m^2 * r2^2 * (r2 + 1)^2)
      * (ax2 r1 r2 m * z2 ^ 2 + bx2 r1 r2 m * z2 + cx2 r1 r2 m) = 0 := by
    unfold ax2 bx2 cx2
    linear_combination hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x2` on the sheet `r₃ = r₂` is positive. -/
theorem ax2_pos {r1 r2 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 0 < m) :
    0 < ax2 r1 r2 m := by
  unfold ax2
  positivity

/-- The first coefficient of the quadratic of the place `x3` on the sheet `r₃ = r₂`. -/
def ax3 (r1 r2 m : ℝ) : ℝ :=
  (r1*r2 + r1 + r2*m)

/-- The middle coefficient of the quadratic of the place `x3` on the sheet `r₃ = r₂`. -/
def bx3 (r1 r2 m : ℝ) : ℝ :=
  -2*r1^2*r2*m + 2*r1^2*r2 - 2*r1^2*m + 2*r1^2 - 2*r1*r2^2 - 2*r1*r2*m^2 + 2*r1*r2*m - 2*r1*r2
    - 2*r2^2*m^2 - 2*r2^2*m - 2*r2*m^2

/-- The last coefficient of the quadratic of the place `x3` on the sheet `r₃ = r₂`. -/
def cx3 (r1 r2 m : ℝ) : ℝ :=
  -4*r1^3*r2*m - 4*r1^3*m - 4*r1^2*r2^2 - 2*r1^2*r2*m - 6*r1^2*r2 - 2*r1^2*m - 2*r1^2
    - 4*r1*r2^2*m - 2*r1*r2^2 - 2*r1*r2*m^2 - 2*r1*r2*m - 3*r1*r2 - r1 - 2*r2^2*m^2 - 2*r2^2*m
    - 2*r2*m^2 - r2*m

/-- **The quadratic of the place `x3` on the sheet `r₃ = r₂`.**  The diagonal entry `z3` of a
completion is a root.  The 4-cycle of the places `x3`, `h1`, `x1`, `h2` gives it. -/
theorem place_x3 {r1 r2 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 0 < m)
    (h : IsPolyCompletion r1 r2 m x1 x2 x3 z1 z2 z3) :
    ax3 r1 r2 m * z3 ^ 2 + bx3 r1 r2 m * z3 + cx3 r1 r2 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r2) * z3 * x1 + (-r2 - 2) * z3 + (-2*r1*r2*m + 2*r2^2*m - 2*r2^2 - r2) * x1
      + (2*r1*r2*m + 4*r1*m + 2*r2^2*m + 2*r2^2 + 4*r2*m + 5*r2 + 4*m + 2) = 0 := by
    linear_combination e13
  have f2 : (-r2*m + r2) * z1 * x1 + (-r2*m - r2 - 2*m - 2) * z1 + (-2*r2^2*m - 2*r2^2 - r2*m
      - r2) * x1 + (2*r2^2*m + 2*r2^2 + 7*r2*m + 5*r2 + 2*m + 2) = 0 := by
    linear_combination e11
  have f3 : (r1*r2) * z1 * x2 + (-r1*r2 + 2*r1*m - 2*r1 - 2*r2*m^2) * z1 + (-2*r1*r2^2
      - r1*r2) * x2 + (4*r1*r2^2*m + 2*r1*r2^2 + 4*r1*r2*m + 5*r1*r2 + 2*r1*m + 2*r1 + 4*r2^2*m^2
      + 2*r2*m^2) = 0 := by
    linear_combination e21
  have f4 : (r1*r2) * z3 * x2 + (-r1*r2 - 2*r1) * z3 + (-2*r1*r2^2 - r1*r2) * x2 + (4*r1^2*r2*m
      + 4*r1^2*m + 2*r1*r2^2 + 5*r1*r2 + 2*r1 + 4*r2^2*m^2 + 4*r2*m^2) = 0 := by
    linear_combination e23
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z3 z1 x1 x2 f1 f2 f3 f4
  have hk : (8 * r1 * m^2 * r2^2 * (r2 + 1)^2)
      * (ax3 r1 r2 m * z3 ^ 2 + bx3 r1 r2 m * z3 + cx3 r1 r2 m) = 0 := by
    unfold ax3 bx3 cx3
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x3` on the sheet `r₃ = r₂` is positive. -/
theorem ax3_pos {r1 r2 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 0 < m) :
    0 < ax3 r1 r2 m := by
  unfold ax3
  positivity

/-- The discriminant polynomial `DD` of the sheet `r₃ = r₂`: the discriminant of the place `x3`. -/
def disc (r1 r2 m : ℝ) : ℝ := bx3 r1 r2 m ^ 2 - 4 * ax3 r1 r2 m * cx3 r1 r2 m

/-- The numerator `F` of the weight sum on the sheet `r₃ = r₂`: `W = 3 - F / (2 √DD)`. -/
def num (r1 r2 m : ℝ) : ℝ :=
  8 * (r1^2*r2*m + r1^2*r2 + r1^2 + r1*r2^2 + r1*r2*m^2 + r1*r2*m + 2*r1*r2 + r1 + r2^2*m + r2*m^2
    + r2*m)

/-- The discriminant of the place `h1` on the sheet `r₃ = r₂` is a square times `DD`. -/
theorem disc_h1 (r1 r2 m : ℝ) :
    (r1) ^ 2 * (bh1 r1 r2 m ^ 2 - 4 * ah1 r1 r2 m * ch1 r1 r2 m)
      = (r1 * r2 * (r2 + 1)^2) ^ 2 * disc r1 r2 m := by
  unfold disc ah1 bh1 ch1 ax3 bx3 cx3
  ring

/-- The discriminant of the place `h2` on the sheet `r₃ = r₂` is a square times `DD`. -/
theorem disc_h2 (r1 r2 m : ℝ) :
    (r2 * (r2 + 1)^2) ^ 2 * (bh2 r1 r2 m ^ 2 - 4 * ah2 r1 r2 m * ch2 r1 r2 m)
      = (r1 * r2 * (r2 + 1)^2) ^ 2 * disc r1 r2 m := by
  unfold disc ah2 bh2 ch2 ax3 bx3 cx3
  ring

/-- The discriminant of the place `h3` on the sheet `r₃ = r₂` is a square times `DD`. -/
theorem disc_h3 (r1 r2 m : ℝ) :
    (r2 * (r2 + 1)^2) ^ 2 * (bh3 r1 r2 m ^ 2 - 4 * ah3 r1 r2 m * ch3 r1 r2 m)
      = (r1 * r2 * (r2 + 1)^2) ^ 2 * disc r1 r2 m := by
  unfold disc ah3 bh3 ch3 ax3 bx3 cx3
  ring

/-- The discriminant of the place `x1` on the sheet `r₃ = r₂` is a square times `DD`. -/
theorem disc_x1 (r1 r2 m : ℝ) :
    (r1 * r2) ^ 2 * (bx1 r1 r2 m ^ 2 - 4 * ax1 r1 r2 m * cx1 r1 r2 m)
      = (r1 * r2 * (r2 + 1)^2) ^ 2 * disc r1 r2 m := by
  unfold disc ax1 bx1 cx1 ax3 bx3 cx3
  ring

/-- The discriminant of the place `x2` on the sheet `r₃ = r₂` is a square times `DD`. -/
theorem disc_x2 (r1 r2 m : ℝ) :
    (r1 * r2 * (r2 + 1)^2) ^ 2 * (bx2 r1 r2 m ^ 2 - 4 * ax2 r1 r2 m * cx2 r1 r2 m)
      = (r1 * r2 * (r2 + 1)^2) ^ 2 * disc r1 r2 m := by
  unfold disc ax2 bx2 cx2 ax3 bx3 cx3
  ring

/-- The discriminant of the place `x3` on the sheet `r₃ = r₂` is a square times `DD`. -/
theorem disc_x3 (r1 r2 m : ℝ) :
    (r1 * r2 * (r2 + 1)^2) ^ 2 * (bx3 r1 r2 m ^ 2 - 4 * ax3 r1 r2 m * cx3 r1 r2 m)
      = (r1 * r2 * (r2 + 1)^2) ^ 2 * disc r1 r2 m := by
  unfold disc ax3 bx3 cx3
  ring

/-- The six numerators of the sheet `r₃ = r₂` have the sum `F` times the common denominator. -/
theorem num_sum (r1 r2 m : ℝ) :
    (r1) * (2 * ah1 r1 r2 m - bh1 r1 r2 m) + (r1 * r2) * (2 * ax1 r1 r2 m - bx1 r1 r2 m)
      + (r2 * (r2 + 1)^2) * (2 * ah2 r1 r2 m - bh2 r1 r2 m) + (r1 * r2 * (r2
      + 1)^2) * (2 * ax2 r1 r2 m - bx2 r1 r2 m) + (r2 * (r2 + 1)^2) * (2 * ah3 r1 r2 m
      - bh3 r1 r2 m) + (r1 * r2 * (r2 + 1)^2) * (2 * ax3 r1 r2 m - bx3 r1 r2 m)
      = (r1 * r2 * (r2 + 1)^2) * num r1 r2 m := by
  unfold num ah1 bh1 ax1 bx1 ah2 bh2 ax2 bx2 ah3 bh3 ax3 bx3
  ring

/-- **The certificate of the sheet `r₃ = r₂` in the chamber `r₁ ≤ r₂`.**  The polynomial
`16 DD - F²` is `64` times `1 + t` times a polynomial with 50 monomials.  Each coefficient is
positive. -/
theorem gap_pos_low {a x t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    num a (a + x) (1 + t) ^ 2 < 16 * disc a (a + x) (1 + t) := by
  have key : 16 * disc a (a + x) (1 + t) - num a (a + x) (1 + t) ^ 2
      = 64 * ((1 + t) * (a^5*t^2 * (2)
        + a^5*t * (2)
        + a^5 * (4)
        + a^4*t^3 * (3)
        + a^4*t^2 * (6*x + 9)
        + a^4*t * (8*x + 8)
        + a^4 * (8*x + 8)
        + a^3*t^3 * (10*x + 2)
        + a^3*t^2 * (6*x^2 + 30*x + 6)
        + a^3*t * (14*x^2 + 32*x + 6)
        + a^3 * (10*x^2 + 16*x + 4)
        + a^2*t^3 * (12*x^2 + 6*x)
        + a^2*t^2 * (2*x^3 + 40*x^2 + 18*x)
        + a^2*t * (10*x^3 + 52*x^2 + 20*x)
        + a^2 * (8*x^3 + 24*x^2 + 8*x)
        + a*t^3 * (6*x^3 + 6*x^2)
        + a*t^2 * (24*x^3 + 20*x^2)
        + a*t * (2*x^4 + 34*x^3 + 24*x^2)
        + a * (2*x^4 + 16*x^3 + 10*x^2)
        + t^3 * (x^4 + 2*x^3)
        + t^2 * (5*x^4 + 8*x^3)
        + t * (7*x^4 + 10*x^3)
        + (3*x^4 + 4*x^3))) := by
    unfold disc num ax3 bx3 cx3
    ring
  rw [← sub_pos, key]
  positivity

/-- **The certificate of the sheet `r₃ = r₂` in the chamber `r₂ ≤ r₁`.**  The polynomial
`16 DD - F²` is `64` times `1 + t` times a polynomial with 37 monomials and one square term.  Each
coefficient is positive. -/
theorem gap_pos_high {a x t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    num (a + x) a (1 + t) ^ 2 < 16 * disc (a + x) a (1 + t) := by
  have key : 16 * disc (a + x) a (1 + t) - num (a + x) a (1 + t) ^ 2
      = 64 * ((1 + t) * (t * a * (a - x) ^ 2
        + a^5*t^2 * (2)
        + a^5*t * (2)
        + a^5 * (4)
        + a^4*t^3 * (3)
        + a^4*t^2 * (4*x + 9)
        + a^4*t * (2*x + 8)
        + a^4 * (12*x + 8)
        + a^3*t^3 * (2*x + 2)
        + a^3*t^2 * (2*x^2 + 6*x + 6)
        + a^3*t * (2*x^2 + 5)
        + a^3 * (18*x^2 + 16*x + 4)
        + a^2*t^2 * (4*x^2)
        + a^2*t * (4*x^3 + 4*x^2)
        + a^2 * (14*x^3 + 24*x^2 + 4*x)
        + a*t^2 * (2*x^3 + 2*x^2)
        + a*t * (2*x^4 + 6*x^3 + x^2)
        + a * (4*x^4 + 16*x^3 + 6*x^2)
        + t * (x^4)
        + (3*x^4 + 2*x^3))) := by
    unfold disc num ax3 bx3 cx3
    ring
  rw [← sub_pos, key]
  positivity

/-- **The certificate of the sheet `r₃ = r₂`.**  The numerator `F` of the weight sum has
`F² < 16 DD` for positive parameters and `m ≥ 1`.  The chambers of the certificates are the cases of
the proof. -/
theorem num_sq_lt {r1 r2 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 1 ≤ m) :
    num r1 r2 m ^ 2 < 16 * disc r1 r2 m := by
  rcases le_total r1 r2 with h12 | h12
  · have h := gap_pos_low (a := r1) (x := r2 - r1) (t := m - 1) hr1 (sub_nonneg.mpr h12)
      (sub_nonneg.mpr hm)
    rw [show r1 + (r2 - r1) = r2 by ring, show 1 + (m - 1) = m by ring] at h
    exact h
  · have h := gap_pos_high (a := r2) (x := r1 - r2) (t := m - 1) hr2 (sub_nonneg.mpr h12)
      (sub_nonneg.mpr hm)
    rw [show r2 + (r1 - r2) = r1 by ring, show 1 + (m - 1) = m by ring] at h
    exact h

/-- **THE WEIGHT SUM ON THE SHEET `r₃ = r₂` (CF8, section 3.2, step 10).**  Two completions on the
sheet with positive parameters and `m > 1` have the diagonals `xᵢ' < xᵢ` and `zⱼ < zⱼ'`, and the two
outside triples 256 and 346 are not above the level.  Then the six weights have a sum above one.
Each diagonal entry is a root of the quadratic of its place, the six discriminants are squares times
one polynomial `DD`, and the sum is `3 - F / (2 √DD)`. -/
theorem one_lt_weight_sum {r1 r2 m x1 x2 x3 z1 z2 z3 x1' x2' x3' z1' z2' z3' : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hm : 1 < m)
    (hT256 : 0 ≤ 1 + r1 + r2 - m * r2) (hT346 : 0 ≤ r1 * r2 + m * r2 - m * r1 + r1)
    (h : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 / r2)
      (-1 - 2 * r1) (-1 - 2 * r2) (-1 - 2 * r2) (2 * m - 1)
      x1 x2 x3 z1 z2 z3)
    (h' : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 / r2)
      (-1 - 2 * r1) (-1 - 2 * r2) (-1 - 2 * r2) (2 * m - 1)
      x1' x2' x3' z1' z2' z3')
    (hx1 : x1' < x1) (hx2 : x2' < x2) (hx3 : x3' < x3) (hz1 : z1 < z1') (hz2 : z2 < z2')
    (hz3 : z3 < z3') :
    1 < (-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
      + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
      + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) := by
  have hm0 : 0 < m := by linarith
  have P := isPolyCompletion hr1.ne' hr2.ne' h
  have P' := isPolyCompletion hr1.ne' hr2.ne' h'
  have qh1 := place_h1 hr1 hr2 hm0 P
  have qh1' := place_h1 hr1 hr2 hm0 P'
  have qx1 := place_x1 hr1 hr2 hm0 P
  have qx1' := place_x1 hr1 hr2 hm0 P'
  have qh2 := place_h2 hr2 hm0 P
  have qh2' := place_h2 hr2 hm0 P'
  have qx2 := place_x2 hr1 hr2 hm0 P
  have qx2' := place_x2 hr1 hr2 hm0 P'
  have qh3 := place_h3 hr2 hm0 P
  have qh3' := place_h3 hr2 hm0 P'
  have qx3 := place_x3 hr1 hr2 hm0 P
  have qx3' := place_x3 hr1 hr2 hm0 P'
  have pa_h1 : 0 < ah1 r1 r2 m := ah1_pos hr1 hr2 hm.le hT256
  have pa_x1 : 0 < ax1 r1 r2 m := ax1_pos hr1 hr2 hm.le hT346
  have pa_h2 : 0 < ah2 r1 r2 m := ah2_pos hr1 hr2
  have pa_x2 : 0 < ax2 r1 r2 m := ax2_pos hr1 hr2 hm0
  have pa_h3 : 0 < ah3 r1 r2 m := ah3_pos hr1 hr2 hm0
  have pa_x3 : 0 < ax3 r1 r2 m := ax3_pos hr1 hr2 hm0
  have hcert := num_sq_lt hr1 hr2 hm.le
  have hD : 0 < disc r1 r2 m := by linarith only [hcert, sq_nonneg (num r1 r2 m)]
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = disc r1 r2 m :=
    ⟨Real.sqrt (disc r1 r2 m), Real.sqrt_pos.mpr hD, Real.sq_sqrt hD.le⟩
  have hγ : 0 < r1 * r2 * (r2 + 1)^2 := by positivity
  have w_h1 := Light8.place_weight pa_h1 hx1 qh1' qh1
    (by positivity : (0 : ℝ) < r1) hγ (disc_h1 r1 r2 m) hσ hσ2
  have w_x1 := Light8.place_weight pa_x1 hz1 qx1 qx1'
    (by positivity : (0 : ℝ) < r1 * r2) hγ (disc_x1 r1 r2 m) hσ hσ2
  have w_h2 := Light8.place_weight pa_h2 hx2 qh2' qh2
    (by positivity : (0 : ℝ) < r2 * (r2 + 1)^2) hγ (disc_h2 r1 r2 m) hσ hσ2
  have w_x2 := Light8.place_weight pa_x2 hz2 qx2 qx2'
    (by positivity : (0 : ℝ) < r1 * r2 * (r2 + 1)^2) hγ (disc_x2 r1 r2 m) hσ hσ2
  have w_h3 := Light8.place_weight pa_h3 hx3 qh3' qh3
    (by positivity : (0 : ℝ) < r2 * (r2 + 1)^2) hγ (disc_h3 r1 r2 m) hσ hσ2
  have w_x3 := Light8.place_weight pa_x3 hz3 qx3 qx3'
    (by positivity : (0 : ℝ) < r1 * r2 * (r2 + 1)^2) hγ (disc_x3 r1 r2 m) hσ hσ2
  have hnum : num r1 r2 m < 4 * σ := by
    by_contra hc
    push Not at hc
    have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 4 * σ) hc
    linarith only [hsq, hcert, hσ2]
  have key : 2 * (r1 * r2 * (r2 + 1)^2) * σ * ((-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
        + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) - 1)
      = (r1 * r2 * (r2 + 1)^2) * (4 * σ - num r1 r2 m) := by
    linear_combination w_h1 + w_x1 + w_h2 + w_x2 + w_h3 + w_x3 - num_sum r1 r2 m
  have hpos : 0 < 2 * (r1 * r2 * (r2 + 1)^2) * σ * ((-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
        + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) - 1) := by
    rw [key]
    exact mul_pos hγ (sub_pos.mpr hnum)
  have h2 : 0 < 2 * (r1 * r2 * (r2 + 1)^2) * σ := by positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_left h2).mp hpos)

end SheetS

namespace SheetS1

/-- The nine completion equations on the sheet `r₂ = r₁`, without denominators. -/
def IsPolyCompletion (r1 r3 m x1 x2 x3 z1 z2 z3 : ℝ) : Prop :=
  (-r1*r3*m + r1*r3) * x1 * z1 + (-2*r1^2*r3 - 2*r1*r3^2*m - r1*r3*m - r1*r3) * x1 + (-r1*r3*m
      - r1*r3 - 2*r1 - 2*r3*m) * z1 + (2*r1^2*r3 + 4*r1^2 + 2*r1*r3^2*m + 3*r1*r3*m + r1*r3 + 2*r1
      + 4*r3^2*m + 2*r3*m) = 0 ∧
  (r1*r3*m) * x1 * z2 + (-2*r1^2*r3 + 2*r1*r3^2*m - 2*r1*r3^2 + r1*r3*m - 2*r1*r3) * x1
      + (-r1*r3*m - 2*r3*m) * z2 + (2*r1^2*r3 + 4*r1^2 + 2*r1*r3^2*m + 2*r1*r3^2 - r1*r3*m
      + 6*r1*r3 + 4*r1 + 4*r3^2*m + 2*r3*m) = 0 ∧
  (r1*r3) * x1 * z3 + (-2*r1^2*r3 - r1*r3) * x1 + (-r1*r3 - 2*r1) * z3 + (4*r1^2*r3*m + 2*r1^2*r3
      + 4*r1^2 + 8*r1*r3*m + r1*r3 + 2*r1 + 4*r3*m) = 0 ∧
  (r1*r3) * x2 * z1 + (-2*r1^2*r3 - r1*r3) * x2 + (-r1*r3 + 2*r1*m - 2*r1 - 2*r3*m^2) * z1
      + (2*r1^2*r3 + 4*r1^2 + 4*r1*r3^2*m + 4*r1*r3*m + r1*r3 + 2*r1*m + 2*r1 + 4*r3^2*m^2
      + 2*r3*m^2) = 0 ∧
  (0) * x2 * z2 + (-r1^2*r3 - r1*r3^2 - r1*r3) * x2 + (-r1*r3*m - r1*m - r3*m^2) * z2 + (r1^2*r3
      + 2*r1^2 + r1*r3^2 - r1*r3*m + 3*r1*r3 - r1*m + 2*r1 + 2*r3^2*m^2 + r3*m^2) = 0 ∧
  (r1*r3) * x2 * z3 + (-2*r1^2*r3 - r1*r3) * x2 + (-r1*r3 - 2*r1) * z3 + (4*r1^2*r3*m + 2*r1^2*r3
      + 4*r1^2 + 4*r1*r3*m^2 + 4*r1*r3*m + r1*r3 + 2*r1 + 4*r3*m^2) = 0 ∧
  (r1*m) * x3 * z1 + (-2*r1*r3*m - r1*m) * x3 + (r1*m - 2*r1 - 2) * z1 + (4*r1^2 + 2*r1*r3*m
      + 3*r1*m + 6*r1 + 4*r3*m + 4*m + 2) = 0 ∧
  (r1*m) * x3 * z2 + (-2*r1*r3*m - r1*m) * x3 + (-r1*m - 2*m) * z2 + (4*r1^2 - 2*r1*r3*m + 4*r1*r3
      + r1*m + 8*r1 + 4*r3 + 2*m + 4) = 0 ∧
  (0) * x3 * z3 + (-2*r1^2*m - r1*m) * x3 + (-r1 - m - 1) * z3 + (2*r1^2 + 3*r1*m + 3*r1 + m
      + 1) = 0

/-- A completion on the sheet `r₂ = r₁` satisfies the equations without denominators. -/
theorem isPolyCompletion {r1 r3 m x1 x2 x3 z1 z2 z3 : ℝ}
    (hr1 : r1 ≠ 0) (hr3 : r3 ≠ 0)
    (h : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r1) (-1 - 2 / r3)
      (-1 - 2 * r1) (-1 - 2 * r1) (-1 - 2 * r3) (2 * m - 1)
      x1 x2 x3 z1 z2 z3) :
    IsPolyCompletion r1 r3 m x1 x2 x3 z1 z2 z3 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) (r1 * r3 / 2) * e11
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r3 / 2) * e12
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r3 / 2) * e13
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r3 / 2) * e21
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r3 / 4) * e22
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r3 / 2) * e23
    field_simp
    ring
  · linear_combination (norm := skip) (r1 / 2) * e31
    field_simp
    ring
  · linear_combination (norm := skip) (r1 / 2) * e32
    field_simp
    ring
  · linear_combination (norm := skip) (r1 / 4) * e33
    field_simp
    ring

/-- The first coefficient of the quadratic of the place `h1` on the sheet `r₂ = r₁`. -/
def ah1 (r1 r3 m : ℝ) : ℝ :=
  r1 * r3^2 * (r1 + m) * (r1 + r3 + 1)

/-- The middle coefficient of the quadratic of the place `h1` on the sheet `r₂ = r₁`. -/
def bh1 (r1 r3 m : ℝ) : ℝ :=
  -2*r1^2*r3^3*m - 2*r1^2*r3^2*m - 2*r1^2*r3*m + 2*r1^2*r3 - 4*r1*r3^3*m^2 - 2*r1*r3^3*m
    - 2*r1*r3^2*m^2 - 4*r1*r3^2*m + 2*r1*r3^2 - 2*r1*r3*m + 2*r1*r3 - 4*r3^3*m^2 - 2*r3^2*m^2

/-- The last coefficient of the quadratic of the place `h1` on the sheet `r₂ = r₁`. -/
def ch1 (r1 r3 m : ℝ) : ℝ :=
  -r1^3*r3^2 - 4*r1^3*r3 - 4*r1^3 - 2*r1^2*r3^3*m - r1^2*r3^3 - 3*r1^2*r3^2*m - 5*r1^2*r3^2
    - 2*r1^2*r3*m - 10*r1^2*r3 - 8*r1^2 - 7*r1*r3^3*m + 2*r1*r3^2*m^2 - 13*r1*r3^2*m - 2*r1*r3^2
    - 6*r1*r3*m - 6*r1*r3 - 4*r1 - 4*r3^3*m + 2*r3^2*m^2 - 8*r3^2*m - 4*r3*m

/-- **The quadratic of the place `h1` on the sheet `r₂ = r₁`.**  The diagonal entry `x1` of a
completion is a root.  The 4-cycle of the places `h1`, `x1`, `h2`, `x2` gives it. -/
theorem place_h1 {r1 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r1 r3 m x1 x2 x3 z1 z2 z3) :
    ah1 r1 r3 m * x1 ^ 2 + bh1 r1 r3 m * x1 + ch1 r1 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 z1 z2 e11 e21 e22 e12
  have hk : (4 * (r1 + 1) * m^2 * r1^2 * r3^2)
      * (ah1 r1 r3 m * x1 ^ 2 + bh1 r1 r3 m * x1 + ch1 r1 r3 m) = 0 := by
    unfold ah1 bh1 ch1
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h1` on the sheet `r₂ = r₁` is positive. -/
theorem ah1_pos {r1 r3 m : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ah1 r1 r3 m := by
  unfold ah1
  positivity

/-- The first coefficient of the quadratic of the place `h2` on the sheet `r₂ = r₁`. -/
def ah2 (r1 r3 _m : ℝ) : ℝ :=
  r1 * (r1 + 1) * r3^2 * (r1 + r3 + 1)

/-- The middle coefficient of the quadratic of the place `h2` on the sheet `r₂ = r₁`. -/
def bh2 (r1 r3 m : ℝ) : ℝ :=
  -2*r1^2*r3^3*m - 2*r1^2*r3^2 + 2*r1^2*r3*m - 2*r1^2*r3 - 4*r1*r3^3*m^2 - 2*r1*r3^3
    - 2*r1*r3^2*m^2 + 2*r1*r3^2*m - 4*r1*r3^2 + 2*r1*r3*m - 2*r1*r3 - 4*r3^3*m^2 - 2*r3^2*m^2

/-- The last coefficient of the quadratic of the place `h2` on the sheet `r₂ = r₁`. -/
def ch2 (r1 r3 m : ℝ) : ℝ :=
  -r1^3*r3^2 - 4*r1^3*r3 - 4*r1^3 - 2*r1^2*r3^3*m - r1^2*r3^3 - 4*r1^2*r3^2*m - 4*r1^2*r3^2
    - 6*r1^2*r3*m - 6*r1^2*r3 - 4*r1^2*m - 4*r1^2 - 4*r1*r3^3*m^2 - 4*r1*r3^3*m + r1*r3^3
    - 6*r1*r3^2*m^2 - 10*r1*r3^2*m + 3*r1*r3^2 - 4*r1*r3*m^2 - 10*r1*r3*m + 2*r1*r3 - 4*r1*m
    - 4*r3^3*m^3 - 8*r3^2*m^3 + 2*r3^2*m^2 - 4*r3*m^3

/-- **The quadratic of the place `h2` on the sheet `r₂ = r₁`.**  The diagonal entry `x2` of a
completion is a root.  The 4-cycle of the places `h2`, `x1`, `h1`, `x2` gives it. -/
theorem place_h2 {r1 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r1 r3 m x1 x2 x3 z1 z2 z3) :
    ah2 r1 r3 m * x2 ^ 2 + bh2 r1 r3 m * x2 + ch2 r1 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x2 x1 z1 z2 e21 e11 e12 e22
  have hk : (4 * (r1 + 1) * m^2 * r1^2 * r3^2)
      * (ah2 r1 r3 m * x2 ^ 2 + bh2 r1 r3 m * x2 + ch2 r1 r3 m) = 0 := by
    unfold ah2 bh2 ch2
    linear_combination hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h2` on the sheet `r₂ = r₁` is positive. -/
theorem ah2_pos {r1 r3 m : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) :
    0 < ah2 r1 r3 m := by
  unfold ah2
  positivity

/-- The first coefficient of the quadratic of the place `h3` on the sheet `r₂ = r₁`. -/
def ah3 (r1 r3 m : ℝ) : ℝ :=
  m * (2*r1 + 1) * (r3 + 1)^2 * r1^3

/-- The middle coefficient of the quadratic of the place `h3` on the sheet `r₂ = r₁`. -/
def bh3 (r1 r3 m : ℝ) : ℝ :=
  -2*r1^5*r3 - 4*r1^5 + 2*r1^4*r3^2*m - 2*r1^4*r3^2 - 8*r1^4*r3 - 2*r1^4*m - 10*r1^4
    + 4*r1^3*r3^2*m^2 - 2*r1^3*r3^2 + 2*r1^3*r3*m^2 - 6*r1^3*r3*m - 8*r1^3*r3 - 6*r1^3*m - 8*r1^3
    + 8*r1^2*r3^2*m^2 + 4*r1^2*r3*m^2 - 2*r1^2*r3*m - 2*r1^2*r3 - 2*r1^2*m - 2*r1^2
    + 4*r1*r3^2*m^2 + 2*r1*r3*m^2

/-- The last coefficient of the quadratic of the place `h3` on the sheet `r₂ = r₁`. -/
def ch3 (r1 r3 m : ℝ) : ℝ :=
  -2*r1^5*r3 - 2*r1^4*r3^2 - 4*r1^4*r3*m - 8*r1^4*r3 + 2*r1^4 - 5*r1^3*r3^2*m - 6*r1^3*r3^2
    - 2*r1^3*r3*m^2 - 16*r1^3*r3*m - 12*r1^3*r3 + r1^3*m + 4*r1^3 - 4*r1^2*r3^2*m^2
    - 12*r1^2*r3^2*m - 8*r1^2*r3^2 - 8*r1^2*r3*m^2 - 22*r1^2*r3*m - 10*r1^2*r3 + 2*r1^2*m + 2*r1^2
    - 8*r1*r3^2*m^2 - 12*r1*r3^2*m - 4*r1*r3^2 - 10*r1*r3*m^2 - 16*r1*r3*m - 4*r1*r3 - 4*r3^2*m^2
    - 4*r3^2*m - 4*r3*m^2 - 4*r3*m

/-- **The quadratic of the place `h3` on the sheet `r₂ = r₁`.**  The diagonal entry `x3` of a
completion is a root.  The 4-cycle of the places `h3`, `x1`, `h1`, `x2` gives it. -/
theorem place_h3 {r1 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r1 r3 m x1 x2 x3 z1 z2 z3) :
    ah3 r1 r3 m * x3 ^ 2 + bh3 r1 r3 m * x3 + ch3 r1 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x3 x1 z1 z2 e31 e11 e12 e32
  have hk : (8 * r1 * r3 * m^2)
      * (ah3 r1 r3 m * x3 ^ 2 + bh3 r1 r3 m * x3 + ch3 r1 r3 m) = 0 := by
    unfold ah3 bh3 ch3
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h3` on the sheet `r₂ = r₁` is positive. -/
theorem ah3_pos {r1 r3 m : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ah3 r1 r3 m := by
  unfold ah3
  positivity

/-- The first coefficient of the quadratic of the place `x1` on the sheet `r₂ = r₁`. -/
def ax1 (r1 r3 m : ℝ) : ℝ :=
  r1^2*r3 - r1^2*m + 2*r1^2 + r1*r3*m^2 + r1*r3 + r1 + r3*m^2

/-- The middle coefficient of the quadratic of the place `x1` on the sheet `r₂ = r₁`. -/
def bx1 (r1 r3 m : ℝ) : ℝ :=
  -2*r1^3*r3 - 4*r1^3 - 2*r1^2*r3^2*m + 2*r1^2*r3^2 - 4*r1^2*r3*m - 4*r1^2*m - 2*r1^2 - 2*r1*r3*m
    - 2*r1*m

/-- The last coefficient of the quadratic of the place `x1` on the sheet `r₂ = r₁`. -/
def cx1 (r1 r3 m : ℝ) : ℝ :=
  -4*r1^3*r3^2 - 6*r1^3*r3 - 4*r1^3 - 4*r1^2*r3^3*m - 10*r1^2*r3^2*m - 2*r1^2*r3^2 - 8*r1^2*r3*m
    - 5*r1^2*r3 - 3*r1^2*m - 4*r1^2 - 4*r1*r3^3*m^2 - 4*r1*r3^3*m - 4*r1*r3^2*m^2 - 8*r1*r3^2*m
    - r1*r3*m^2 - 6*r1*r3*m - r1*r3 - 2*r1*m - r1 - 4*r3^3*m^2 - 4*r3^2*m^2 - r3*m^2

/-- **The quadratic of the place `x1` on the sheet `r₂ = r₁`.**  The diagonal entry `z1` of a
completion is a root.  The 4-cycle of the places `x1`, `h1`, `x2`, `h2` gives it. -/
theorem place_x1 {r1 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r1 r3 m x1 x2 x3 z1 z2 z3) :
    ax1 r1 r3 m * z1 ^ 2 + bx1 r1 r3 m * z1 + cx1 r1 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (-r1*r3*m + r1*r3) * z1 * x1 + (-r1*r3*m - r1*r3 - 2*r1 - 2*r3*m) * z1 + (-2*r1^2*r3
      - 2*r1*r3^2*m - r1*r3*m - r1*r3) * x1 + (2*r1^2*r3 + 4*r1^2 + 2*r1*r3^2*m + 3*r1*r3*m
      + r1*r3 + 2*r1 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e11
  have f2 : (r1*r3*m) * z2 * x1 + (-r1*r3*m - 2*r3*m) * z2 + (-2*r1^2*r3 + 2*r1*r3^2*m - 2*r1*r3^2
      + r1*r3*m - 2*r1*r3) * x1 + (2*r1^2*r3 + 4*r1^2 + 2*r1*r3^2*m + 2*r1*r3^2 - r1*r3*m
      + 6*r1*r3 + 4*r1 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e12
  have f3 : (0) * z2 * x2 + (-r1*r3*m - r1*m - r3*m^2) * z2 + (-r1^2*r3 - r1*r3^2 - r1*r3) * x2
      + (r1^2*r3 + 2*r1^2 + r1*r3^2 - r1*r3*m + 3*r1*r3 - r1*m + 2*r1 + 2*r3^2*m^2
      + r3*m^2) = 0 := by
    linear_combination e22
  have f4 : (r1*r3) * z1 * x2 + (-r1*r3 + 2*r1*m - 2*r1 - 2*r3*m^2) * z1 + (-2*r1^2*r3
      - r1*r3) * x2 + (2*r1^2*r3 + 4*r1^2 + 4*r1*r3^2*m + 4*r1*r3*m + r1*r3 + 2*r1*m + 2*r1
      + 4*r3^2*m^2 + 2*r3*m^2) = 0 := by
    linear_combination e21
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z1 z2 x1 x2 f1 f2 f3 f4
  have hk : (4 * (r1 + 1) * m^2 * r1^2 * r3^3)
      * (ax1 r1 r3 m * z1 ^ 2 + bx1 r1 r3 m * z1 + cx1 r1 r3 m) = 0 := by
    unfold ax1 bx1 cx1
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The value at `-1` of the quadratic of the place `x1` on the sheet `r₂ = r₁` is negative. -/
theorem qx1_neg {r1 r3 m : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m) :
    ax1 r1 r3 m - bx1 r1 r3 m + cx1 r1 r3 m < 0 := by
  have e : ax1 r1 r3 m - bx1 r1 r3 m + cx1 r1 r3 m
      = -(4 * r3 * (r1 + 1) * (r3 + 1) * (r1 + m) * (r1 + r3*m)) := by
    unfold ax1 bx1 cx1
    ring
  rw [e, neg_lt_zero]
  positivity

/-- The first coefficient of the quadratic of the place `x2` on the sheet `r₂ = r₁`. -/
def ax2 (r1 r3 m : ℝ) : ℝ :=
  m * (r1 + 1) * (r1*r3 + r1 + r3*m)

/-- The middle coefficient of the quadratic of the place `x2` on the sheet `r₂ = r₁`. -/
def bx2 (r1 r3 m : ℝ) : ℝ :=
  -2*r1^3*r3 - 4*r1^3 + 2*r1^2*r3^2*m - 2*r1^2*r3^2 + 2*r1^2*r3*m - 6*r1^2*r3 - 6*r1^2 - 2*r1*r3
    - 2*r1

/-- The last coefficient of the quadratic of the place `x2` on the sheet `r₂ = r₁`. -/
def cx2 (r1 r3 m : ℝ) : ℝ :=
  -4*r1^3*r3^2 - 6*r1^3*r3 - 4*r1^3 - 4*r1^2*r3^3 + 2*r1^2*r3^2*m - 14*r1^2*r3^2 + r1^2*r3*m
    - 14*r1^2*r3 - r1^2*m - 6*r1^2 - 4*r1*r3^3*m^2 - 4*r1*r3^3 - 4*r1*r3^2*m^2 - 8*r1*r3^2
    - r1*r3*m^2 - r1*r3*m - 6*r1*r3 - r1*m - 2*r1 - 4*r3^3*m^2 - 4*r3^2*m^2 - r3*m^2

/-- **The quadratic of the place `x2` on the sheet `r₂ = r₁`.**  The diagonal entry `z2` of a
completion is a root.  The 4-cycle of the places `x2`, `h1`, `x1`, `h2` gives it. -/
theorem place_x2 {r1 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r1 r3 m x1 x2 x3 z1 z2 z3) :
    ax2 r1 r3 m * z2 ^ 2 + bx2 r1 r3 m * z2 + cx2 r1 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r1*r3*m) * z2 * x1 + (-r1*r3*m - 2*r3*m) * z2 + (-2*r1^2*r3 + 2*r1*r3^2*m - 2*r1*r3^2
      + r1*r3*m - 2*r1*r3) * x1 + (2*r1^2*r3 + 4*r1^2 + 2*r1*r3^2*m + 2*r1*r3^2 - r1*r3*m
      + 6*r1*r3 + 4*r1 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e12
  have f2 : (-r1*r3*m + r1*r3) * z1 * x1 + (-r1*r3*m - r1*r3 - 2*r1 - 2*r3*m) * z1 + (-2*r1^2*r3
      - 2*r1*r3^2*m - r1*r3*m - r1*r3) * x1 + (2*r1^2*r3 + 4*r1^2 + 2*r1*r3^2*m + 3*r1*r3*m
      + r1*r3 + 2*r1 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e11
  have f3 : (r1*r3) * z1 * x2 + (-r1*r3 + 2*r1*m - 2*r1 - 2*r3*m^2) * z1 + (-2*r1^2*r3
      - r1*r3) * x2 + (2*r1^2*r3 + 4*r1^2 + 4*r1*r3^2*m + 4*r1*r3*m + r1*r3 + 2*r1*m + 2*r1
      + 4*r3^2*m^2 + 2*r3*m^2) = 0 := by
    linear_combination e21
  have f4 : (0) * z2 * x2 + (-r1*r3*m - r1*m - r3*m^2) * z2 + (-r1^2*r3 - r1*r3^2 - r1*r3) * x2
      + (r1^2*r3 + 2*r1^2 + r1*r3^2 - r1*r3*m + 3*r1*r3 - r1*m + 2*r1 + 2*r3^2*m^2
      + r3*m^2) = 0 := by
    linear_combination e22
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z2 z1 x1 x2 f1 f2 f3 f4
  have hk : (4 * (r1 + 1) * m^2 * r1^2 * r3^3)
      * (ax2 r1 r3 m * z2 ^ 2 + bx2 r1 r3 m * z2 + cx2 r1 r3 m) = 0 := by
    unfold ax2 bx2 cx2
    linear_combination hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x2` on the sheet `r₂ = r₁` is positive. -/
theorem ax2_pos {r1 r3 m : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ax2 r1 r3 m := by
  unfold ax2
  positivity

/-- The first coefficient of the quadratic of the place `x3` on the sheet `r₂ = r₁`. -/
def ax3 (r1 r3 m : ℝ) : ℝ :=
  r1 * (r3 + 1)^2 * (r1 + m + 1)

/-- The middle coefficient of the quadratic of the place `x3` on the sheet `r₂ = r₁`. -/
def bx3 (r1 r3 m : ℝ) : ℝ :=
  2*r1^4*r3 + 4*r1^4 - 2*r1^3*r3^2*m - 2*r1^3*r3^2 + 2*r1^3*m + 6*r1^3 - 4*r1^2*r3^2*m^2
    - 6*r1^2*r3^2*m - 4*r1^2*r3^2 - 2*r1^2*r3*m^2 - 6*r1^2*r3*m - 4*r1^2*r3 + 2*r1^2
    - 8*r1*r3^2*m^2 - 2*r1*r3^2*m - 2*r1*r3^2 - 4*r1*r3*m^2 - 2*r1*r3*m - 2*r1*r3 - 4*r3^2*m^2
    - 2*r3*m^2

/-- The last coefficient of the quadratic of the place `x3` on the sheet `r₂ = r₁`. -/
def cx3 (r1 r3 m : ℝ) : ℝ :=
  -4*r1^5*r3*m - 4*r1^5*r3 - 8*r1^5 - 4*r1^4*r3*m^2 - 16*r1^4*r3*m - 10*r1^4*r3 - 4*r1^4*m
    - 20*r1^4 + 4*r1^3*r3^2*m^2 - 2*r1^3*r3^2*m + 2*r1^3*r3^2 - 12*r1^3*r3*m^2 - 20*r1^3*r3*m
    - 8*r1^3*r3 - 6*r1^3*m - 18*r1^3 + 8*r1^2*r3^2*m^2 - 6*r1^2*r3^2*m + 3*r1^2*r3^2
    - 14*r1^2*r3*m^2 - 14*r1^2*r3*m - 2*r1^2*r3 - 4*r1^2*m - 7*r1^2 + 4*r1*r3^2*m^2 - 3*r1*r3^2*m
    + r1*r3^2 - 8*r1*r3*m^2 - 4*r1*r3*m - r1*m - r1 - 2*r3*m^2

/-- **The quadratic of the place `x3` on the sheet `r₂ = r₁`.**  The diagonal entry `z3` of a
completion is a root.  The 4-cycle of the places `x3`, `h1`, `x1`, `h2` gives it. -/
theorem place_x3 {r1 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r1 r3 m x1 x2 x3 z1 z2 z3) :
    ax3 r1 r3 m * z3 ^ 2 + bx3 r1 r3 m * z3 + cx3 r1 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r1*r3) * z3 * x1 + (-r1*r3 - 2*r1) * z3 + (-2*r1^2*r3 - r1*r3) * x1 + (4*r1^2*r3*m
      + 2*r1^2*r3 + 4*r1^2 + 8*r1*r3*m + r1*r3 + 2*r1 + 4*r3*m) = 0 := by
    linear_combination e13
  have f2 : (-r1*r3*m + r1*r3) * z1 * x1 + (-r1*r3*m - r1*r3 - 2*r1 - 2*r3*m) * z1 + (-2*r1^2*r3
      - 2*r1*r3^2*m - r1*r3*m - r1*r3) * x1 + (2*r1^2*r3 + 4*r1^2 + 2*r1*r3^2*m + 3*r1*r3*m
      + r1*r3 + 2*r1 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e11
  have f3 : (r1*r3) * z1 * x2 + (-r1*r3 + 2*r1*m - 2*r1 - 2*r3*m^2) * z1 + (-2*r1^2*r3
      - r1*r3) * x2 + (2*r1^2*r3 + 4*r1^2 + 4*r1*r3^2*m + 4*r1*r3*m + r1*r3 + 2*r1*m + 2*r1
      + 4*r3^2*m^2 + 2*r3*m^2) = 0 := by
    linear_combination e21
  have f4 : (r1*r3) * z3 * x2 + (-r1*r3 - 2*r1) * z3 + (-2*r1^2*r3 - r1*r3) * x2 + (4*r1^2*r3*m
      + 2*r1^2*r3 + 4*r1^2 + 4*r1*r3*m^2 + 4*r1*r3*m + r1*r3 + 2*r1 + 4*r3*m^2) = 0 := by
    linear_combination e23
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z3 z1 x1 x2 f1 f2 f3 f4
  have hk : (8 * m^2 * r1^2 * r3^3)
      * (ax3 r1 r3 m * z3 ^ 2 + bx3 r1 r3 m * z3 + cx3 r1 r3 m) = 0 := by
    unfold ax3 bx3 cx3
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x3` on the sheet `r₂ = r₁` is positive. -/
theorem ax3_pos {r1 r3 m : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ax3 r1 r3 m := by
  unfold ax3
  positivity

/-- The discriminant polynomial `DD` of the sheet `r₂ = r₁`: the discriminant of the place `x2`. -/
def disc (r1 r3 m : ℝ) : ℝ := bx2 r1 r3 m ^ 2 - 4 * ax2 r1 r3 m * cx2 r1 r3 m

/-- The numerator `F` of the weight sum on the sheet `r₂ = r₁`: `W = 3 - F / (2 √DD)`. -/
def num (r1 r3 m : ℝ) : ℝ :=
  8 * (r1 + 1) * (r3 + 1) * (r1^2 + r1*r3*m + r1*r3 + r1*m + r1 + r3*m^2)

/-- The discriminant of the place `h1` on the sheet `r₂ = r₁` is a square times `DD`. -/
theorem disc_h1 (r1 r3 m : ℝ) :
    (r1 * (r1 + 1)) ^ 2 * (bh1 r1 r3 m ^ 2 - 4 * ah1 r1 r3 m * ch1 r1 r3 m)
      = (r1 * r3 * (r1 + 1)) ^ 2 * disc r1 r3 m := by
  unfold disc ah1 bh1 ch1 ax2 bx2 cx2
  ring

/-- The discriminant of the place `h2` on the sheet `r₂ = r₁` is a square times `DD`. -/
theorem disc_h2 (r1 r3 m : ℝ) :
    (r1 * (r1 + 1)) ^ 2 * (bh2 r1 r3 m ^ 2 - 4 * ah2 r1 r3 m * ch2 r1 r3 m)
      = (r1 * r3 * (r1 + 1)) ^ 2 * disc r1 r3 m := by
  unfold disc ah2 bh2 ch2 ax2 bx2 cx2
  ring

/-- The discriminant of the place `h3` on the sheet `r₂ = r₁` is a square times `DD`. -/
theorem disc_h3 (r1 r3 m : ℝ) :
    (r3) ^ 2 * (bh3 r1 r3 m ^ 2 - 4 * ah3 r1 r3 m * ch3 r1 r3 m)
      = (r1 * r3 * (r1 + 1)) ^ 2 * disc r1 r3 m := by
  unfold disc ah3 bh3 ch3 ax2 bx2 cx2
  ring

/-- The discriminant of the place `x1` on the sheet `r₂ = r₁` is a square times `DD`. -/
theorem disc_x1 (r1 r3 m : ℝ) :
    (r1 * r3 * (r1 + 1)) ^ 2 * (bx1 r1 r3 m ^ 2 - 4 * ax1 r1 r3 m * cx1 r1 r3 m)
      = (r1 * r3 * (r1 + 1)) ^ 2 * disc r1 r3 m := by
  unfold disc ax1 bx1 cx1 ax2 bx2 cx2
  ring

/-- The discriminant of the place `x2` on the sheet `r₂ = r₁` is a square times `DD`. -/
theorem disc_x2 (r1 r3 m : ℝ) :
    (r1 * r3 * (r1 + 1)) ^ 2 * (bx2 r1 r3 m ^ 2 - 4 * ax2 r1 r3 m * cx2 r1 r3 m)
      = (r1 * r3 * (r1 + 1)) ^ 2 * disc r1 r3 m := by
  unfold disc ax2 bx2 cx2
  ring

/-- The discriminant of the place `x3` on the sheet `r₂ = r₁` is a square times `DD`. -/
theorem disc_x3 (r1 r3 m : ℝ) :
    (r1 * r3) ^ 2 * (bx3 r1 r3 m ^ 2 - 4 * ax3 r1 r3 m * cx3 r1 r3 m)
      = (r1 * r3 * (r1 + 1)) ^ 2 * disc r1 r3 m := by
  unfold disc ax3 bx3 cx3 ax2 bx2 cx2
  ring

/-- The six numerators of the sheet `r₂ = r₁` have the sum `F` times the common denominator. -/
theorem num_sum (r1 r3 m : ℝ) :
    (r1 * (r1 + 1)) * (2 * ah1 r1 r3 m - bh1 r1 r3 m) + (r1 * r3 * (r1 + 1)) * (2 * ax1 r1 r3 m
      - bx1 r1 r3 m) + (r1 * (r1 + 1)) * (2 * ah2 r1 r3 m - bh2 r1 r3 m) + (r1 * r3 * (r1
      + 1)) * (2 * ax2 r1 r3 m - bx2 r1 r3 m) + (r3) * (2 * ah3 r1 r3 m - bh3 r1 r3 m)
      + (r1 * r3) * (2 * ax3 r1 r3 m - bx3 r1 r3 m)
      = (r1 * r3 * (r1 + 1)) * num r1 r3 m := by
  unfold num ah1 bh1 ax1 bx1 ah2 bh2 ax2 bx2 ah3 bh3 ax3 bx3
  ring

set_option maxHeartbeats 2000000 in
/-- **The certificate of the sheet `r₂ = r₁` in the chamber `r1 ≤ r3`.**  The polynomial
`16 DD - F²` is `64` times a polynomial with 115 monomials.  Each coefficient is positive. -/
theorem gap_pos_low {a x t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    num a (a + x) (1 + t) ^ 2 < 16 * disc a (a + x) (1 + t) := by
  have key : 16 * disc a (a + x) (1 + t) - num a (a + x) (1 + t) ^ 2
      = 64 * ((a^7*t^3 * (2)
        + a^7*t^2 * (4)
        + a^7*t * (6)
        + a^7 * (4)
        + a^6*t^4 * (3)
        + a^6*t^3 * (8*x + 16)
        + a^6*t^2 * (18*x + 25)
        + a^6*t * (30*x + 28)
        + a^6 * (12*x + 16)
        + a^5*t^4 * (12*x + 8)
        + a^5*t^3 * (12*x^2 + 64*x + 34)
        + a^5*t^2 * (30*x^2 + 114*x + 50)
        + a^5*t * (52*x^2 + 126*x + 48)
        + a^5 * (18*x^2 + 40*x + 24)
        + a^4*t^4 * (18*x^2 + 30*x + 7)
        + a^4*t^3 * (8*x^3 + 96*x^2 + 130*x + 28)
        + a^4*t^2 * (22*x^3 + 186*x^2 + 212*x + 41)
        + a^4*t * (38*x^3 + 200*x^2 + 186*x + 36)
        + a^4 * (14*x^3 + 60*x^2 + 48*x + 16)
        + a^3*t^4 * (12*x^3 + 42*x^2 + 24*x + 2)
        + a^3*t^3 * (2*x^4 + 64*x^3 + 184*x^2 + 98*x + 8)
        + a^3*t^2 * (6*x^4 + 130*x^3 + 316*x^2 + 152*x + 12)
        + a^3*t * (10*x^4 + 134*x^3 + 268*x^2 + 114*x + 10)
        + a^3 * (4*x^4 + 44*x^3 + 72*x^2 + 24*x + 4)
        + a^2*t^4 * (3*x^4 + 26*x^3 + 30*x^2 + 6*x)
        + a^2*t^3 * (16*x^4 + 114*x^3 + 124*x^2 + 24*x)
        + a^2*t^2 * (33*x^4 + 198*x^3 + 197*x^2 + 36*x)
        + a^2*t * (32*x^4 + 162*x^3 + 144*x^2 + 24*x)
        + a^2 * (11*x^4 + 48*x^3 + 36*x^2 + 4*x)
        + a*t^4 * (6*x^4 + 16*x^3 + 6*x^2)
        + a*t^3 * (26*x^4 + 66*x^3 + 24*x^2)
        + a*t^2 * (44*x^4 + 104*x^3 + 36*x^2)
        + a*t * (34*x^4 + 74*x^3 + 24*x^2)
        + a * (10*x^4 + 20*x^3 + 6*x^2)
        + t^4 * (3*x^4 + 2*x^3)
        + t^3 * (12*x^4 + 8*x^3)
        + t^2 * (18*x^4 + 12*x^3)
        + t * (12*x^4 + 8*x^3)
        + (3*x^4 + 2*x^3))) := by
    unfold disc num ax2 bx2 cx2
    ring
  rw [← sub_pos, key]
  positivity

set_option maxHeartbeats 2000000 in
/-- **The certificate of the sheet `r₂ = r₁` in the chamber `r3 ≤ r1 ≤ m r3`.**  The polynomial
`16 DD - F²` is `64` times a polynomial with 101 monomials.  Each coefficient is positive. -/
theorem gap_pos_mid {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    num (a * (1 + p)) a (1 + p + q) ^ 2 < 16 * disc (a * (1 + p)) a (1 + p + q) := by
  have key : 16 * disc (a * (1 + p)) a (1 + p + q) - num (a * (1 + p)) a (1 + p + q) ^ 2
      = 64 * ((a^7*p^5 * (4)
        + a^7*p^4 * (4*q^2 + 2*q + 22)
        + a^7*p^3 * (2*q^3 + 16*q^2 + 12*q + 46)
        + a^7*p^2 * (6*q^3 + 24*q^2 + 24*q + 46)
        + a^7*p * (6*q^3 + 16*q^2 + 20*q + 22)
        + a^7 * (2*q^3 + 4*q^2 + 6*q + 4)
        + a^6*p^5 * (12)
        + a^6*p^4 * (12*q^2 + 10*q + 71)
        + a^6*p^3 * (12*q^3 + 58*q^2 + 56*q + 158)
        + a^6*p^2 * (3*q^4 + 40*q^3 + 105*q^2 + 110*q + 167)
        + a^6*p * (6*q^4 + 44*q^3 + 84*q^2 + 92*q + 84)
        + a^6 * (3*q^4 + 16*q^3 + 25*q^2 + 28*q + 16)
        + a^5*p^5 * (12)
        + a^5*p^4 * (4*q^2 + 18*q + 80)
        + a^5*p^3 * (6*q^3 + 50*q^2 + 94*q + 196)
        + a^5*p^2 * (2*q^4 + 44*q^3 + 136*q^2 + 182*q + 224)
        + a^5*p * (10*q^4 + 72*q^3 + 140*q^2 + 154*q + 120)
        + a^5 * (8*q^4 + 34*q^3 + 50*q^2 + 48*q + 24)
        + a^4*p^5 * (4)
        + a^4*p^4 * (10*q + 35)
        + a^4*p^3 * (16*q^2 + 60*q + 102)
        + a^4*p^2 * (14*q^3 + 71*q^2 + 126*q + 131)
        + a^4*p * (4*q^4 + 42*q^3 + 96*q^2 + 112*q + 76)
        + a^4 * (7*q^4 + 28*q^3 + 41*q^2 + 36*q + 16)
        + a^3*p^4 * (4)
        + a^3*p^3 * (10*q + 18)
        + a^3*p^2 * (12*q^2 + 30*q + 28)
        + a^3*p * (8*q^3 + 24*q^2 + 30*q + 18)
        + a^3 * (2*q^4 + 8*q^3 + 12*q^2 + 10*q + 4))) := by
    unfold disc num ax2 bx2 cx2
    ring
  rw [← sub_pos, key]
  positivity

set_option maxHeartbeats 2000000 in
/-- **The certificate of the sheet `r₂ = r₁` in the chamber `m r3 ≤ r1`.**  The polynomial
`16 DD - F²` is `64` times a polynomial with 111 monomials.  Each coefficient is positive. -/
theorem gap_pos_high {a t q : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hq : 0 ≤ q) :
    num (a * (1 + t + q)) a (1 + t) ^ 2 < 16 * disc (a * (1 + t + q)) a (1 + t) := by
  have key : 16 * disc (a * (1 + t + q)) a (1 + t) - num (a * (1 + t + q)) a (1 + t) ^ 2
      = 64 * ((a^7*t^5 * (4)
        + a^7*t^4 * (4*q^2 + 18*q + 22)
        + a^7*t^3 * (14*q^3 + 48*q^2 + 76*q + 46)
        + a^7*t^2 * (18*q^4 + 70*q^3 + 120*q^2 + 114*q + 46)
        + a^7*t * (10*q^5 + 48*q^4 + 94*q^3 + 106*q^2 + 72*q + 22)
        + a^7 * (2*q^6 + 12*q^5 + 28*q^4 + 36*q^3 + 30*q^2 + 16*q + 4)
        + a^6*t^5 * (12)
        + a^6*t^4 * (12*q^2 + 50*q + 71)
        + a^6*t^3 * (36*q^3 + 138*q^2 + 228*q + 158)
        + a^6*t^2 * (39*q^4 + 194*q^3 + 363*q^2 + 364*q + 167)
        + a^6*t * (18*q^5 + 120*q^4 + 282*q^3 + 338*q^2 + 242*q + 84)
        + a^6 * (3*q^6 + 26*q^5 + 79*q^4 + 116*q^3 + 100*q^2 + 56*q + 16)
        + a^5*t^5 * (12)
        + a^5*t^4 * (4*q^2 + 42*q + 80)
        + a^5*t^3 * (10*q^3 + 98*q^2 + 226*q + 196)
        + a^5*t^2 * (8*q^4 + 118*q^3 + 334*q^2 + 406*q + 224)
        + a^5*t * (2*q^5 + 60*q^4 + 238*q^3 + 364*q^2 + 294*q + 120)
        + a^5 * (10*q^5 + 58*q^4 + 120*q^3 + 120*q^2 + 72*q + 24)
        + a^4*t^5 * (4)
        + a^4*t^4 * (10*q + 35)
        + a^4*t^3 * (16*q^2 + 80*q + 102)
        + a^4*t^2 * (14*q^3 + 101*q^2 + 180*q + 131)
        + a^4*t * (4*q^4 + 60*q^3 + 150*q^2 + 150*q + 76)
        + a^4 * (11*q^4 + 44*q^3 + 60*q^2 + 40*q + 16)
        + a^3*t^4 * (4)
        + a^3*t^3 * (6*q + 18)
        + a^3*t^2 * (6*q^2 + 24*q + 28)
        + a^3*t * (2*q^3 + 18*q^2 + 26*q + 18)
        + a^3 * (4*q^3 + 10*q^2 + 8*q + 4))) := by
    unfold disc num ax2 bx2 cx2
    ring
  rw [← sub_pos, key]
  positivity

/-- **The certificate of the sheet `r₂ = r₁`.**  The numerator `F` of the weight sum has
`F² < 16 DD` for positive parameters and `m ≥ 1`.  The chambers of the certificates are the cases of
the proof. -/
theorem num_sq_lt {r1 r3 m : ℝ} (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 1 ≤ m) :
    num r1 r3 m ^ 2 < 16 * disc r1 r3 m := by
  rcases le_total r1 r3 with huv | huv
  · have h := gap_pos_low (a := r1) (x := r3 - r1) (t := m - 1) hr1 (sub_nonneg.mpr huv)
      (sub_nonneg.mpr hm)
    rw [show r1 + (r3 - r1) = r3 by ring, show 1 + (m - 1) = m by ring] at h
    exact h
  · rcases le_total r1 (m * r3) with hum | hum
    · have hp : 0 ≤ (r1 - r3) / r3 := div_nonneg (sub_nonneg.mpr huv) hr3.le
      have hq : 0 ≤ m - r1 / r3 := by
        rw [sub_nonneg, div_le_iff₀ hr3]
        exact hum
      have e1 : r3 * (1 + (r1 - r3) / r3) = r1 := by
        field_simp
        ring
      have e2 : 1 + (r1 - r3) / r3 + (m - r1 / r3) = m := by
        field_simp
        ring
      have h := gap_pos_mid (a := r3) (p := (r1 - r3) / r3) (q := m - r1 / r3) hr3 hp hq
      rw [e1, e2] at h
      exact h
    · have hq : 0 ≤ r1 / r3 - m := by
        rw [sub_nonneg, le_div_iff₀ hr3]
        exact hum
      have e1 : r3 * (1 + (m - 1) + (r1 / r3 - m)) = r1 := by
        field_simp
        ring
      have h := gap_pos_high (a := r3) (t := m - 1) (q := r1 / r3 - m) hr3 (sub_nonneg.mpr hm) hq
      rw [e1, show 1 + (m - 1) = m by ring] at h
      exact h

/-- **THE WEIGHT SUM ON THE SHEET `r₂ = r₁` (CF8, section 3.2, step 11).**  Two completions on the
sheet with positive parameters and `m > 1` have the diagonals `xᵢ' < xᵢ` and `zⱼ < zⱼ'`, and the two
diagonals of the light atom of the place `x1` are on the two sides of `-1` (its weight is in
`(0, 1)`).  Then the six weights have a sum above one.  The value at `-1` of the quadratic of this
place has one sign, and this gives the sign of its first coefficient. -/
theorem one_lt_weight_sum {r1 r3 m x1 x2 x3 z1 z2 z3 x1' x2' x3' z1' z2' z3' : ℝ}
    (hr1 : 0 < r1) (hr3 : 0 < r3) (hm : 1 < m)
    (hz1lo : z1 < -1) (hz1hi : -1 < z1')
    (h : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r1) (-1 - 2 / r3)
      (-1 - 2 * r1) (-1 - 2 * r1) (-1 - 2 * r3) (2 * m - 1)
      x1 x2 x3 z1 z2 z3)
    (h' : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r1) (-1 - 2 / r3)
      (-1 - 2 * r1) (-1 - 2 * r1) (-1 - 2 * r3) (2 * m - 1)
      x1' x2' x3' z1' z2' z3')
    (hx1 : x1' < x1) (hx2 : x2' < x2) (hx3 : x3' < x3) (hz1 : z1 < z1') (hz2 : z2 < z2')
    (hz3 : z3 < z3') :
    1 < (-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
      + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
      + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) := by
  have hm0 : 0 < m := by linarith
  have P := isPolyCompletion hr1.ne' hr3.ne' h
  have P' := isPolyCompletion hr1.ne' hr3.ne' h'
  have qh1 := place_h1 hr1 hr3 hm0 P
  have qh1' := place_h1 hr1 hr3 hm0 P'
  have qx1 := place_x1 hr1 hr3 hm0 P
  have qx1' := place_x1 hr1 hr3 hm0 P'
  have qh2 := place_h2 hr1 hr3 hm0 P
  have qh2' := place_h2 hr1 hr3 hm0 P'
  have qx2 := place_x2 hr1 hr3 hm0 P
  have qx2' := place_x2 hr1 hr3 hm0 P'
  have qh3 := place_h3 hr1 hr3 hm0 P
  have qh3' := place_h3 hr1 hr3 hm0 P'
  have qx3 := place_x3 hr1 hr3 hm0 P
  have qx3' := place_x3 hr1 hr3 hm0 P'
  have pa_h1 : 0 < ah1 r1 r3 m := ah1_pos hr1 hr3 hm0
  have pa_x1 : 0 < ax1 r1 r3 m :=
    Light8.lead_pos_of_straddle hz1lo hz1hi qx1 qx1' (qx1_neg hr1 hr3 hm0)
  have pa_h2 : 0 < ah2 r1 r3 m := ah2_pos hr1 hr3
  have pa_x2 : 0 < ax2 r1 r3 m := ax2_pos hr1 hr3 hm0
  have pa_h3 : 0 < ah3 r1 r3 m := ah3_pos hr1 hr3 hm0
  have pa_x3 : 0 < ax3 r1 r3 m := ax3_pos hr1 hr3 hm0
  have hcert := num_sq_lt hr1 hr3 hm.le
  have hD : 0 < disc r1 r3 m := by linarith only [hcert, sq_nonneg (num r1 r3 m)]
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = disc r1 r3 m :=
    ⟨Real.sqrt (disc r1 r3 m), Real.sqrt_pos.mpr hD, Real.sq_sqrt hD.le⟩
  have hγ : 0 < r1 * r3 * (r1 + 1) := by positivity
  have w_h1 := Light8.place_weight pa_h1 hx1 qh1' qh1
    (by positivity : (0 : ℝ) < r1 * (r1 + 1)) hγ (disc_h1 r1 r3 m) hσ hσ2
  have w_x1 := Light8.place_weight pa_x1 hz1 qx1 qx1'
    (by positivity : (0 : ℝ) < r1 * r3 * (r1 + 1)) hγ (disc_x1 r1 r3 m) hσ hσ2
  have w_h2 := Light8.place_weight pa_h2 hx2 qh2' qh2
    (by positivity : (0 : ℝ) < r1 * (r1 + 1)) hγ (disc_h2 r1 r3 m) hσ hσ2
  have w_x2 := Light8.place_weight pa_x2 hz2 qx2 qx2'
    (by positivity : (0 : ℝ) < r1 * r3 * (r1 + 1)) hγ (disc_x2 r1 r3 m) hσ hσ2
  have w_h3 := Light8.place_weight pa_h3 hx3 qh3' qh3
    (by positivity : (0 : ℝ) < r3) hγ (disc_h3 r1 r3 m) hσ hσ2
  have w_x3 := Light8.place_weight pa_x3 hz3 qx3 qx3'
    (by positivity : (0 : ℝ) < r1 * r3) hγ (disc_x3 r1 r3 m) hσ hσ2
  have hnum : num r1 r3 m < 4 * σ := by
    by_contra hc
    push Not at hc
    have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 4 * σ) hc
    linarith only [hsq, hcert, hσ2]
  have key : 2 * (r1 * r3 * (r1 + 1)) * σ * ((-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
        + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) - 1)
      = (r1 * r3 * (r1 + 1)) * (4 * σ - num r1 r3 m) := by
    linear_combination w_h1 + w_x1 + w_h2 + w_x2 + w_h3 + w_x3 - num_sum r1 r3 m
  have hpos : 0 < 2 * (r1 * r3 * (r1 + 1)) * σ * ((-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
        + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) - 1) := by
    rw [key]
    exact mul_pos hγ (sub_pos.mpr hnum)
  have h2 : 0 < 2 * (r1 * r3 * (r1 + 1)) * σ := by positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_left h2).mp hpos)

end SheetS1

namespace SheetS3

/-- The nine completion equations on the sheet `r₁ = m r₃`, without denominators. -/
def IsPolyCompletion (r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ) : Prop :=
  (-r2*r3*m + r2*r3) * x1 * z1 + (-2*r2^2*r3 - 2*r2*r3^2*m - r2*r3*m - r2*r3) * x1 + (-r2*r3*m
      - r2*r3 - 2*r2 - 2*r3*m) * z1 + (2*r2^2*r3 + 4*r2^2 + 2*r2*r3^2*m + 3*r2*r3*m + r2*r3 + 2*r2
      + 4*r3^2*m + 2*r3*m) = 0 ∧
  (r2*r3*m) * x1 * z2 + (-2*r2*r3^2 + r2*r3*m - 2*r2*r3) * x1 + (-r2*r3*m - 2*r3*m) * z2
      + (4*r2*r3^2*m + 2*r2*r3^2 + 3*r2*r3*m + 6*r2*r3 + 4*r2 + 4*r3^2*m + 2*r3*m) = 0 ∧
  (r2*r3) * x1 * z3 + (2*r2^2*r3*m - 2*r2^2*r3 - 2*r2*r3^2*m^2 - r2*r3) * x1 + (-r2*r3
      - 2*r2) * z3 + (2*r2^2*r3*m + 2*r2^2*r3 + 4*r2^2 + 2*r2*r3^2*m^2 + 4*r2*r3*m + r2*r3 + 2*r2
      + 4*r3^2*m^2 + 4*r3*m) = 0 ∧
  (r3) * x2 * z1 + (-2*r2*r3 - r3) * x2 + (-r3 - 2) * z1 + (2*r2*r3 + 4*r2 + 4*r3^2*m + 8*r3*m
      + r3 + 4*m + 2) = 0 ∧
  (0) * x2 * z2 + (-r3^2*m - r3^2 - r3) * x2 + (-r3*m - 2*m) * z2 + (r3^2*m + r3^2 + 3*r3*m + 3*r3
      + 2) = 0 ∧
  (r3) * x2 * z3 + (-2*r2*r3 - r3) * x2 + (-r3 - 2) * z3 + (2*r2*r3 + 4*r2 + 4*r3^2*m^2 + 4*r3*m^2
      + 4*r3*m + r3 + 4*m + 2) = 0 ∧
  (r2*r3*m) * x3 * z1 + (-2*r2*r3^2*m - r2*r3*m) * x3 + (r2*r3*m - 2*r2*r3 - 2*r2 + 2*r3*m
      - 2*r3) * z1 + (4*r2^2*r3 + 4*r2^2 + 2*r2*r3^2*m - r2*r3*m + 6*r2*r3 + 2*r2 + 4*r3^2*m
      + 2*r3*m + 2*r3) = 0 ∧
  (r2*r3*m) * x3 * z2 + (-2*r2*r3^2*m - r2*r3*m) * x3 + (-r2*r3*m - 2*r3*m) * z2 + (2*r2*r3^2*m
      + 4*r2*r3^2 + r2*r3*m + 8*r2*r3 + 4*r2 + 4*r3^2 - 2*r3*m + 4*r3) = 0 ∧
  (0) * x3 * z3 + (-r2^2*r3*m - r2*r3^2*m^2 - r2*r3*m) * x3 + (-r2*r3 - r2 - r3) * z3
      + (-r2^2*r3*m + 2*r2^2*r3 + 2*r2^2 + r2*r3^2*m^2 - r2*r3*m + 3*r2*r3 + r2 + 2*r3^2*m^2
      + r3) = 0

/-- A completion on the sheet `r₁ = m r₃` satisfies the equations without denominators. -/
theorem isPolyCompletion {r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ}
    (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0) (hm : m ≠ 0)
    (h : IsCompletion (-1 - 2 * m / (m * r3)) (-1 - 2 / r2) (-1 - 2 / r3)
      (-1 - 2 * (m * r3)) (-1 - 2 * r2) (-1 - 2 * r3) (2 * m - 1)
      x1 x2 x3 z1 z2 z3) :
    IsPolyCompletion r2 r3 m x1 x2 x3 z1 z2 z3 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) (r2 * r3 / 2) * e11
    field_simp
    ring
  · linear_combination (norm := skip) (r2 * r3 / 2) * e12
    field_simp
    ring
  · linear_combination (norm := skip) (r2 * r3 / 2) * e13
    field_simp
    ring
  · linear_combination (norm := skip) (r3 / 2) * e21
    field_simp
    ring
  · linear_combination (norm := skip) (r3 / 4) * e22
    field_simp
    ring
  · linear_combination (norm := skip) (r3 / 2) * e23
    field_simp
    ring
  · linear_combination (norm := skip) (r2 * r3 / 2) * e31
    field_simp
    ring
  · linear_combination (norm := skip) (r2 * r3 / 2) * e32
    field_simp
    ring
  · linear_combination (norm := skip) (r2 * r3 / 4) * e33
    field_simp
    ring

/-- The first coefficient of the quadratic of the place `h1` on the sheet `r₁ = m r₃`. -/
def ah1 (r2 r3 m : ℝ) : ℝ :=
  r2^3*r3^2 - r2^3*r3*m + 2*r2^3*r3 + r2^2*r3^3*m^2 + r2^2*r3^2*m^2 + r2^2*r3^2 + r2^2*r3

/-- The middle coefficient of the quadratic of the place `h1` on the sheet `r₁ = m r₃`. -/
def bh1 (r2 r3 m : ℝ) : ℝ :=
  -2*r2^3*r3^2*m - 4*r2^3*r3*m - 2*r2^3*r3 - 4*r2^3 - 2*r2^2*r3^2*m - 4*r2^2*r3*m - 2*r2^2
    - 2*r2*r3*m + 2*r2*r3

/-- The last coefficient of the quadratic of the place `h1` on the sheet `r₁ = m r₃`. -/
def ch1 (r2 r3 m : ℝ) : ℝ :=
  -2*r2^3*r3^2*m - r2^3*r3^2 - 3*r2^3*r3*m - 4*r2^3*r3 - 4*r2^3 - r2^2*r3^3*m^2 - r2^2*r3^2*m^2
    - 6*r2^2*r3^2*m - r2^2*r3^2 - 8*r2^2*r3*m - 5*r2^2*r3 - 6*r2^2 - 4*r2*r3^3*m^2 - 4*r2*r3^2*m^2
    - 8*r2*r3^2*m - 10*r2*r3*m - 2*r2*r3 - 4*r2 - 4*r3^3*m^2 - 4*r3^2*m^2 - 4*r3^2*m - 4*r3*m

/-- **The quadratic of the place `h1` on the sheet `r₁ = m r₃`.**  The diagonal entry `x1` of a
completion is a root.  The 4-cycle of the places `h1`, `x1`, `h2`, `x2` gives it. -/
theorem place_h1 {r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r2 r3 m x1 x2 x3 z1 z2 z3) :
    ah1 r2 r3 m * x1 ^ 2 + bh1 r2 r3 m * x1 + ch1 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 z1 z2 e11 e21 e22 e12
  have hk : (4 * (r3 + 1) * m^2 * r3^2)
      * (ah1 r2 r3 m * x1 ^ 2 + bh1 r2 r3 m * x1 + ch1 r2 r3 m) = 0 := by
    unfold ah1 bh1 ch1
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The value at `-1` of the quadratic of the place `h1` on the sheet `r₁ = m r₃` is negative. -/
theorem qh1_neg {r2 r3 m : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m) :
    ah1 r2 r3 m - bh1 r2 r3 m + ch1 r2 r3 m < 0 := by
  have e : ah1 r2 r3 m - bh1 r2 r3 m + ch1 r2 r3 m
      = -(4 * (r2 + 1) * (r3 + 1) * (r3*m + 1) * (r2 + r3*m)) := by
    unfold ah1 bh1 ch1
    ring
  rw [e, neg_lt_zero]
  positivity

/-- The first coefficient of the quadratic of the place `h2` on the sheet `r₁ = m r₃`. -/
def ah2 (r2 r3 m : ℝ) : ℝ :=
  (r2 + 1)^2 * r3^3 * (r3*m + r3 + 1)

/-- The middle coefficient of the quadratic of the place `h2` on the sheet `r₁ = m r₃`. -/
def bh2 (r2 r3 m : ℝ) : ℝ :=
  2*r2^2*r3^3 + 2*r2^2*r3^2*m + 6*r2^2*r3^2 + 4*r2^2*r3 - 2*r2*r3^5*m^2 - 4*r2*r3^4*m^2
    - 2*r2*r3^4*m - 2*r2*r3^4 - 2*r2*r3^3*m^2 - 6*r2*r3^3*m - 4*r2*r3^3 + 2*r2*r3 - 4*r3^5*m^2
    - 8*r3^4*m^2 - 2*r3^4*m - 2*r3^4 - 4*r3^3*m^2 - 6*r3^3*m - 4*r3^3 - 2*r3^2*m - 2*r3^2

/-- The last coefficient of the quadratic of the place `h2` on the sheet `r₁ = m r₃`. -/
def ch2 (r2 r3 m : ℝ) : ℝ :=
  -r2^2*r3^4*m - r2^2*r3^4 - 4*r2^2*r3^3*m - 7*r2^2*r3^3 - 6*r2^2*r3^2*m - 18*r2^2*r3^2
    - 4*r2^2*r3*m - 20*r2^2*r3 - 8*r2^2 - 2*r2*r3^5*m^2 - 8*r2*r3^4*m^2 - 4*r2*r3^4*m
    - 14*r2*r3^3*m^2 - 14*r2*r3^3*m - 2*r2*r3^3 - 12*r2*r3^2*m^2 - 20*r2*r3^2*m - 8*r2*r3^2
    - 4*r2*r3*m^2 - 16*r2*r3*m - 10*r2*r3 - 4*r2*m - 4*r2 + 4*r3^4*m^2 - 3*r3^4*m + r3^4
    + 8*r3^3*m^2 - 6*r3^3*m + 3*r3^3 + 4*r3^2*m^2 - 2*r3^2*m + 2*r3^2

/-- **The quadratic of the place `h2` on the sheet `r₁ = m r₃`.**  The diagonal entry `x2` of a
completion is a root.  The 4-cycle of the places `h2`, `x1`, `h1`, `x2` gives it. -/
theorem place_h2 {r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r2 r3 m x1 x2 x3 z1 z2 z3) :
    ah2 r2 r3 m * x2 ^ 2 + bh2 r2 r3 m * x2 + ch2 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x2 x1 z1 z2 e21 e11 e12 e22
  have hk : (4 * r2 * r3 * m^2)
      * (ah2 r2 r3 m * x2 ^ 2 + bh2 r2 r3 m * x2 + ch2 r2 r3 m) = 0 := by
    unfold ah2 bh2 ch2
    linear_combination hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h2` on the sheet `r₁ = m r₃` is positive. -/
theorem ah2_pos {r2 r3 m : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ah2 r2 r3 m := by
  unfold ah2
  positivity

/-- The first coefficient of the quadratic of the place `h3` on the sheet `r₁ = m r₃`. -/
def ah3 (r2 r3 m : ℝ) : ℝ :=
  m * r3 * (r3 + 1) * r2^2 * (r2 + r3*m + 1)

/-- The middle coefficient of the quadratic of the place `h3` on the sheet `r₁ = m r₃`. -/
def bh3 (r2 r3 m : ℝ) : ℝ :=
  -2*r2^3*r3^2 - 6*r2^3*r3 - 4*r2^3 - 2*r2^2*r3^2 + 2*r2^2*r3*m - 6*r2^2*r3 - 2*r2^2 + 2*r2*r3*m
    - 2*r2*r3

/-- The last coefficient of the quadratic of the place `h3` on the sheet `r₁ = m r₃`. -/
def ch3 (r2 r3 m : ℝ) : ℝ :=
  -r2^3*r3^2*m - 2*r2^3*r3^2 - r2^3*r3*m - 6*r2^3*r3 - 4*r2^3 - r2^2*r3^3*m^2 - r2^2*r3^2*m^2
    - r2^2*r3^2*m - 6*r2^2*r3^2 + r2^2*r3*m - 14*r2^2*r3 - 6*r2^2 - 4*r2*r3^3*m^2 - 4*r2*r3^2*m^2
    - 8*r2*r3^2 + 2*r2*r3*m - 14*r2*r3 - 4*r2 - 4*r3^3*m^2 - 4*r3^2*m^2 - 4*r3^2 - 4*r3

/-- **The quadratic of the place `h3` on the sheet `r₁ = m r₃`.**  The diagonal entry `x3` of a
completion is a root.  The 4-cycle of the places `h3`, `x1`, `h1`, `x2` gives it. -/
theorem place_h3 {r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r2 r3 m x1 x2 x3 z1 z2 z3) :
    ah3 r2 r3 m * x3 ^ 2 + bh3 r2 r3 m * x3 + ch3 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x3 x1 z1 z2 e31 e11 e12 e32
  have hk : (8 * (r3 + 1) * m^2 * r2^2 * r3^2)
      * (ah3 r2 r3 m * x3 ^ 2 + bh3 r2 r3 m * x3 + ch3 r2 r3 m) = 0 := by
    unfold ah3 bh3 ch3
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h3` on the sheet `r₁ = m r₃` is positive. -/
theorem ah3_pos {r2 r3 m : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ah3 r2 r3 m := by
  unfold ah3
  positivity

/-- The first coefficient of the quadratic of the place `x1` on the sheet `r₁ = m r₃`. -/
def ax1 (r2 r3 m : ℝ) : ℝ :=
  (r3*m + 1) * (r2*r3 + r2 + r3)

/-- The middle coefficient of the quadratic of the place `x1` on the sheet `r₁ = m r₃`. -/
def bx1 (r2 r3 m : ℝ) : ℝ :=
  -2*r2^2*r3^2*m + 2*r2^2*r3^2 - 2*r2^2*r3*m + 2*r2^2*r3 - 2*r2*r3^3*m^2 - 2*r2*r3^2*m^2
    - 4*r2*r3^2*m + 2*r2*r3^2 - 2*r2*r3*m - 4*r3^3*m^2 - 4*r3^2*m^2 - 2*r3^2*m - 2*r3*m

/-- The last coefficient of the quadratic of the place `x1` on the sheet `r₁ = m r₃`. -/
def cx1 (r2 r3 m : ℝ) : ℝ :=
  -4*r2^3*r3^2 - 8*r2^3*r3 - 4*r2^3 - 4*r2^2*r3^3*m - 6*r2^2*r3^2*m - 6*r2^2*r3^2 - 2*r2^2*r3*m
    - 10*r2^2*r3 - 4*r2^2 + 2*r2*r3^3*m^2 - 8*r2*r3^3*m + 2*r2*r3^2*m^2 - 13*r2*r3^2*m - 2*r2*r3^2
    - 3*r2*r3*m - 5*r2*r3 - r2 - 4*r3^3*m - 7*r3^2*m - 2*r3*m - r3

/-- **The quadratic of the place `x1` on the sheet `r₁ = m r₃`.**  The diagonal entry `z1` of a
completion is a root.  The 4-cycle of the places `x1`, `h1`, `x2`, `h2` gives it. -/
theorem place_x1 {r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r2 r3 m x1 x2 x3 z1 z2 z3) :
    ax1 r2 r3 m * z1 ^ 2 + bx1 r2 r3 m * z1 + cx1 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (-r2*r3*m + r2*r3) * z1 * x1 + (-r2*r3*m - r2*r3 - 2*r2 - 2*r3*m) * z1 + (-2*r2^2*r3
      - 2*r2*r3^2*m - r2*r3*m - r2*r3) * x1 + (2*r2^2*r3 + 4*r2^2 + 2*r2*r3^2*m + 3*r2*r3*m
      + r2*r3 + 2*r2 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e11
  have f2 : (r2*r3*m) * z2 * x1 + (-r2*r3*m - 2*r3*m) * z2 + (-2*r2*r3^2 + r2*r3*m - 2*r2*r3) * x1
      + (4*r2*r3^2*m + 2*r2*r3^2 + 3*r2*r3*m + 6*r2*r3 + 4*r2 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e12
  have f3 : (0) * z2 * x2 + (-r3*m - 2*m) * z2 + (-r3^2*m - r3^2 - r3) * x2 + (r3^2*m + r3^2
      + 3*r3*m + 3*r3 + 2) = 0 := by
    linear_combination e22
  have f4 : (r3) * z1 * x2 + (-r3 - 2) * z1 + (-2*r2*r3 - r3) * x2 + (2*r2*r3 + 4*r2 + 4*r3^2*m
      + 8*r3*m + r3 + 4*m + 2) = 0 := by
    linear_combination e21
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z1 z2 x1 x2 f1 f2 f3 f4
  have hk : (4 * r2 * (r3 + 1) * m^2 * r3^2)
      * (ax1 r2 r3 m * z1 ^ 2 + bx1 r2 r3 m * z1 + cx1 r2 r3 m) = 0 := by
    unfold ax1 bx1 cx1
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x1` on the sheet `r₁ = m r₃` is positive. -/
theorem ax1_pos {r2 r3 m : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ax1 r2 r3 m := by
  unfold ax1
  positivity

/-- The first coefficient of the quadratic of the place `x2` on the sheet `r₁ = m r₃`. -/
def ax2 (r2 r3 m : ℝ) : ℝ :=
  m * r3 * (r3 + 2) * (r2 + 1)^2

/-- The middle coefficient of the quadratic of the place `x2` on the sheet `r₁ = m r₃`. -/
def bx2 (r2 r3 m : ℝ) : ℝ :=
  -2*r2^2*r3^3*m - 2*r2^2*r3^3 - 6*r2^2*r3^2*m - 8*r2^2*r3^2 - 2*r2^2*r3*m - 10*r2^2*r3 - 4*r2^2
    + 2*r2*r3^4*m^2 + 4*r2*r3^3*m^2 - 2*r2*r3^3*m - 2*r2*r3^3 + 2*r2*r3^2*m^2 - 6*r2*r3^2*m
    - 8*r2*r3^2 - 8*r2*r3 - 2*r2 + 4*r3^4*m^2 + 8*r3^3*m^2 + 4*r3^2*m^2 - 2*r3^2 + 2*r3*m - 2*r3

/-- The last coefficient of the quadratic of the place `x2` on the sheet `r₁ = m r₃`. -/
def cx2 (r2 r3 m : ℝ) : ℝ :=
  2*r2^2*r3^3*m + 2*r2^2*r3^3 + r2^2*r3^2*m + 4*r2^2*r3^2 + 2*r2^2*r3 - 4*r2*r3^5*m^2
    - 4*r2*r3^5*m - 10*r2*r3^4*m^2 - 16*r2*r3^4*m - 4*r2*r3^4 - 8*r2*r3^3*m^2 - 22*r2*r3^3*m
    - 10*r2*r3^3 - 2*r2*r3^2*m^2 - 16*r2*r3^2*m - 12*r2*r3^2 - 4*r2*r3*m - 8*r2*r3 - 2*r2
    - 4*r3^5*m^2 - 4*r3^5*m - 8*r3^4*m^2 - 12*r3^4*m - 4*r3^4 - 4*r3^3*m^2 - 12*r3^3*m - 8*r3^3
    - 5*r3^2*m - 6*r3^2 - 2*r3

/-- **The quadratic of the place `x2` on the sheet `r₁ = m r₃`.**  The diagonal entry `z2` of a
completion is a root.  The 4-cycle of the places `x2`, `h1`, `x1`, `h2` gives it. -/
theorem place_x2 {r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r2 r3 m x1 x2 x3 z1 z2 z3) :
    ax2 r2 r3 m * z2 ^ 2 + bx2 r2 r3 m * z2 + cx2 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r2*r3*m) * z2 * x1 + (-r2*r3*m - 2*r3*m) * z2 + (-2*r2*r3^2 + r2*r3*m - 2*r2*r3) * x1
      + (4*r2*r3^2*m + 2*r2*r3^2 + 3*r2*r3*m + 6*r2*r3 + 4*r2 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e12
  have f2 : (-r2*r3*m + r2*r3) * z1 * x1 + (-r2*r3*m - r2*r3 - 2*r2 - 2*r3*m) * z1 + (-2*r2^2*r3
      - 2*r2*r3^2*m - r2*r3*m - r2*r3) * x1 + (2*r2^2*r3 + 4*r2^2 + 2*r2*r3^2*m + 3*r2*r3*m
      + r2*r3 + 2*r2 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e11
  have f3 : (r3) * z1 * x2 + (-r3 - 2) * z1 + (-2*r2*r3 - r3) * x2 + (2*r2*r3 + 4*r2 + 4*r3^2*m
      + 8*r3*m + r3 + 4*m + 2) = 0 := by
    linear_combination e21
  have f4 : (0) * z2 * x2 + (-r3*m - 2*m) * z2 + (-r3^2*m - r3^2 - r3) * x2 + (r3^2*m + r3^2
      + 3*r3*m + 3*r3 + 2) = 0 := by
    linear_combination e22
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z2 z1 x1 x2 f1 f2 f3 f4
  have hk : (4 * r2 * m^2 * r3^2)
      * (ax2 r2 r3 m * z2 ^ 2 + bx2 r2 r3 m * z2 + cx2 r2 r3 m) = 0 := by
    unfold ax2 bx2 cx2
    linear_combination hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x2` on the sheet `r₁ = m r₃` is positive. -/
theorem ax2_pos {r2 r3 m : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ax2 r2 r3 m := by
  unfold ax2
  positivity

/-- The first coefficient of the quadratic of the place `x3` on the sheet `r₁ = m r₃`. -/
def ax3 (r2 r3 _m : ℝ) : ℝ :=
  (r3 + 1) * (r2*r3 + r2 + r3)

/-- The middle coefficient of the quadratic of the place `x3` on the sheet `r₁ = m r₃`. -/
def bx3 (r2 r3 m : ℝ) : ℝ :=
  2*r2^2*r3^2*m - 2*r2^2*r3^2 + 2*r2^2*r3*m - 2*r2^2*r3 - 2*r2*r3^3*m^2 - 2*r2*r3^2*m^2
    + 2*r2*r3^2*m - 4*r2*r3^2 - 2*r2*r3 - 4*r3^3*m^2 - 4*r3^2*m^2 - 2*r3^2 - 2*r3*m

/-- The last coefficient of the quadratic of the place `x3` on the sheet `r₁ = m r₃`. -/
def cx3 (r2 r3 m : ℝ) : ℝ :=
  -4*r2^3*r3^2*m - 4*r2^3*r3*m - 4*r2^3*r3 - 4*r2^3 - 4*r2^2*r3^3*m^3 - 4*r2^2*r3^2*m^2
    - 10*r2^2*r3^2*m + 2*r2^2*r3^2 - 6*r2^2*r3*m - 6*r2^2*r3 - 4*r2^2 - 8*r2*r3^3*m^3
    + 2*r2*r3^3*m^2 - 6*r2*r3^2*m^2 - 10*r2*r3^2*m + 3*r2*r3^2 - 4*r2*r3*m - 4*r2*r3 - r2
    - 4*r3^3*m^3 - 4*r3^2*m^2 - 4*r3^2*m + r3^2 - 2*r3*m - r3

/-- **The quadratic of the place `x3` on the sheet `r₁ = m r₃`.**  The diagonal entry `z3` of a
completion is a root.  The 4-cycle of the places `x3`, `h1`, `x1`, `h2` gives it. -/
theorem place_x3 {r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m)
    (h : IsPolyCompletion r2 r3 m x1 x2 x3 z1 z2 z3) :
    ax3 r2 r3 m * z3 ^ 2 + bx3 r2 r3 m * z3 + cx3 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r2*r3) * z3 * x1 + (-r2*r3 - 2*r2) * z3 + (2*r2^2*r3*m - 2*r2^2*r3 - 2*r2*r3^2*m^2
      - r2*r3) * x1 + (2*r2^2*r3*m + 2*r2^2*r3 + 4*r2^2 + 2*r2*r3^2*m^2 + 4*r2*r3*m + r2*r3 + 2*r2
      + 4*r3^2*m^2 + 4*r3*m) = 0 := by
    linear_combination e13
  have f2 : (-r2*r3*m + r2*r3) * z1 * x1 + (-r2*r3*m - r2*r3 - 2*r2 - 2*r3*m) * z1 + (-2*r2^2*r3
      - 2*r2*r3^2*m - r2*r3*m - r2*r3) * x1 + (2*r2^2*r3 + 4*r2^2 + 2*r2*r3^2*m + 3*r2*r3*m
      + r2*r3 + 2*r2 + 4*r3^2*m + 2*r3*m) = 0 := by
    linear_combination e11
  have f3 : (r3) * z1 * x2 + (-r3 - 2) * z1 + (-2*r2*r3 - r3) * x2 + (2*r2*r3 + 4*r2 + 4*r3^2*m
      + 8*r3*m + r3 + 4*m + 2) = 0 := by
    linear_combination e21
  have f4 : (r3) * z3 * x2 + (-r3 - 2) * z3 + (-2*r2*r3 - r3) * x2 + (2*r2*r3 + 4*r2 + 4*r3^2*m^2
      + 4*r3*m^2 + 4*r3*m + r3 + 4*m + 2) = 0 := by
    linear_combination e23
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z3 z1 x1 x2 f1 f2 f3 f4
  have hk : (8 * r2 * (r3 + 1) * m^2 * r3^2)
      * (ax3 r2 r3 m * z3 ^ 2 + bx3 r2 r3 m * z3 + cx3 r2 r3 m) = 0 := by
    unfold ax3 bx3 cx3
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x3` on the sheet `r₁ = m r₃` is positive. -/
theorem ax3_pos {r2 r3 m : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) :
    0 < ax3 r2 r3 m := by
  unfold ax3
  positivity

/-- The discriminant polynomial `DD` of the sheet `r₁ = m r₃`: the discriminant of the place
`x3`. -/
def disc (r2 r3 m : ℝ) : ℝ := bx3 r2 r3 m ^ 2 - 4 * ax3 r2 r3 m * cx3 r2 r3 m

/-- The numerator `F` of the weight sum on the sheet `r₁ = m r₃`: `W = 3 - F / (2 √DD)`. -/
def num (r2 r3 m : ℝ) : ℝ :=
  8 * (r2 + 1) * (r3 + 1) * (r2*r3*m + r2*r3 + r2 + r3^2*m^2 + r3*m + r3)

/-- The discriminant of the place `h1` on the sheet `r₁ = m r₃` is a square times `DD`. -/
theorem disc_h1 (r2 r3 m : ℝ) :
    (r3 * (r3 + 1)) ^ 2 * (bh1 r2 r3 m ^ 2 - 4 * ah1 r2 r3 m * ch1 r2 r3 m)
      = (r2 * r3 * (r3 + 1)) ^ 2 * disc r2 r3 m := by
  unfold disc ah1 bh1 ch1 ax3 bx3 cx3
  ring

/-- The discriminant of the place `h2` on the sheet `r₁ = m r₃` is a square times `DD`. -/
theorem disc_h2 (r2 r3 m : ℝ) :
    (r2) ^ 2 * (bh2 r2 r3 m ^ 2 - 4 * ah2 r2 r3 m * ch2 r2 r3 m)
      = (r2 * r3 * (r3 + 1)) ^ 2 * disc r2 r3 m := by
  unfold disc ah2 bh2 ch2 ax3 bx3 cx3
  ring

/-- The discriminant of the place `h3` on the sheet `r₁ = m r₃` is a square times `DD`. -/
theorem disc_h3 (r2 r3 m : ℝ) :
    (r3 * (r3 + 1)) ^ 2 * (bh3 r2 r3 m ^ 2 - 4 * ah3 r2 r3 m * ch3 r2 r3 m)
      = (r2 * r3 * (r3 + 1)) ^ 2 * disc r2 r3 m := by
  unfold disc ah3 bh3 ch3 ax3 bx3 cx3
  ring

/-- The discriminant of the place `x1` on the sheet `r₁ = m r₃` is a square times `DD`. -/
theorem disc_x1 (r2 r3 m : ℝ) :
    (r2 * r3 * (r3 + 1)) ^ 2 * (bx1 r2 r3 m ^ 2 - 4 * ax1 r2 r3 m * cx1 r2 r3 m)
      = (r2 * r3 * (r3 + 1)) ^ 2 * disc r2 r3 m := by
  unfold disc ax1 bx1 cx1 ax3 bx3 cx3
  ring

/-- The discriminant of the place `x2` on the sheet `r₁ = m r₃` is a square times `DD`. -/
theorem disc_x2 (r2 r3 m : ℝ) :
    (r2 * r3) ^ 2 * (bx2 r2 r3 m ^ 2 - 4 * ax2 r2 r3 m * cx2 r2 r3 m)
      = (r2 * r3 * (r3 + 1)) ^ 2 * disc r2 r3 m := by
  unfold disc ax2 bx2 cx2 ax3 bx3 cx3
  ring

/-- The discriminant of the place `x3` on the sheet `r₁ = m r₃` is a square times `DD`. -/
theorem disc_x3 (r2 r3 m : ℝ) :
    (r2 * r3 * (r3 + 1)) ^ 2 * (bx3 r2 r3 m ^ 2 - 4 * ax3 r2 r3 m * cx3 r2 r3 m)
      = (r2 * r3 * (r3 + 1)) ^ 2 * disc r2 r3 m := by
  unfold disc ax3 bx3 cx3
  ring

/-- The six numerators of the sheet `r₁ = m r₃` have the sum `F` times the common denominator. -/
theorem num_sum (r2 r3 m : ℝ) :
    (r3 * (r3 + 1)) * (2 * ah1 r2 r3 m - bh1 r2 r3 m) + (r2 * r3 * (r3 + 1)) * (2 * ax1 r2 r3 m
      - bx1 r2 r3 m) + (r2) * (2 * ah2 r2 r3 m - bh2 r2 r3 m) + (r2 * r3) * (2 * ax2 r2 r3 m
      - bx2 r2 r3 m) + (r3 * (r3 + 1)) * (2 * ah3 r2 r3 m - bh3 r2 r3 m) + (r2 * r3 * (r3
      + 1)) * (2 * ax3 r2 r3 m - bx3 r2 r3 m)
      = (r2 * r3 * (r3 + 1)) * num r2 r3 m := by
  unfold num ah1 bh1 ax1 bx1 ah2 bh2 ax2 bx2 ah3 bh3 ax3 bx3
  ring

set_option maxHeartbeats 2000000 in
/-- **The certificate of the sheet `r₁ = m r₃` in the chamber `r2 ≤ r3`.**  The polynomial
`16 DD - F²` is `64` times a polynomial with 141 monomials.  Each coefficient is positive. -/
theorem gap_pos_low {a x t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    num a (a + x) (1 + t) ^ 2 < 16 * disc a (a + x) (1 + t) := by
  have key : 16 * disc a (a + x) (1 + t) - num a (a + x) (1 + t) ^ 2
      = 64 * ((a^7*t^4 * (2)
        + a^7*t^3 * (8)
        + a^7*t^2 * (12)
        + a^7*t * (10)
        + a^7 * (4)
        + a^6*t^4 * (12*x + 7)
        + a^6*t^3 * (48*x + 28)
        + a^6*t^2 * (72*x + 41)
        + a^6*t * (54*x + 36)
        + a^6 * (16*x + 16)
        + a^5*t^4 * (30*x^2 + 38*x + 8)
        + a^5*t^3 * (120*x^2 + 154*x + 34)
        + a^5*t^2 * (180*x^2 + 234*x + 50)
        + a^5*t * (126*x^2 + 186*x + 48)
        + a^5 * (30*x^2 + 56*x + 24)
        + a^4*t^4 * (40*x^3 + 85*x^2 + 38*x + 3)
        + a^4*t^3 * (160*x^3 + 348*x^2 + 164*x + 16)
        + a^4*t^2 * (240*x^3 + 542*x^2 + 262*x + 25)
        + a^4*t * (162*x^3 + 408*x^2 + 234*x + 28)
        + a^4 * (36*x^3 + 100*x^2 + 72*x + 16)
        + a^3*t^4 * (30*x^4 + 100*x^3 + 72*x^2 + 12*x)
        + a^3*t^3 * (120*x^4 + 412*x^3 + 314*x^2 + 64*x + 2)
        + a^3*t^2 * (180*x^4 + 650*x^3 + 528*x^2 + 114*x + 4)
        + a^3*t * (120*x^4 + 476*x^3 + 454*x^2 + 126*x + 6)
        + a^3 * (28*x^4 + 116*x^3 + 120*x^2 + 40*x + 4)
        + a^2*t^4 * (12*x^5 + 65*x^4 + 68*x^3 + 18*x^2)
        + a^2*t^3 * (48*x^5 + 268*x^4 + 298*x^3 + 96*x^2 + 6*x)
        + a^2*t^2 * (72*x^5 + 423*x^4 + 514*x^3 + 186*x^2 + 14*x)
        + a^2*t * (48*x^5 + 304*x^4 + 430*x^3 + 200*x^2 + 24*x)
        + a^2 * (12*x^5 + 79*x^4 + 120*x^3 + 60*x^2 + 8*x)
        + a*t^4 * (2*x^6 + 22*x^5 + 32*x^4 + 12*x^3)
        + a*t^3 * (8*x^6 + 90*x^5 + 140*x^4 + 64*x^3 + 6*x^2)
        + a*t^2 * (12*x^6 + 140*x^5 + 242*x^4 + 130*x^3 + 16*x^2)
        + a*t * (8*x^6 + 98*x^5 + 196*x^4 + 134*x^3 + 28*x^2)
        + a * (2*x^6 + 26*x^5 + 58*x^4 + 44*x^3 + 10*x^2)
        + t^4 * (3*x^6 + 6*x^5 + 3*x^4)
        + t^3 * (12*x^6 + 26*x^5 + 16*x^4 + 2*x^3)
        + t^2 * (18*x^6 + 44*x^5 + 33*x^4 + 6*x^3)
        + t * (12*x^6 + 34*x^5 + 32*x^4 + 10*x^3)
        + (3*x^6 + 10*x^5 + 11*x^4 + 4*x^3))) := by
    unfold disc num ax3 bx3 cx3
    ring
  rw [← sub_pos, key]
  positivity

set_option maxHeartbeats 2000000 in
/-- **The certificate of the sheet `r₁ = m r₃` in the chamber `r3 ≤ r2 ≤ m r3`.**  The polynomial
`16 DD - F²` is `64` times a polynomial with 79 monomials.  Each coefficient is positive. -/
theorem gap_pos_mid {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    num (a * (1 + p)) a (1 + p + q) ^ 2 < 16 * disc (a * (1 + p)) a (1 + p + q) := by
  have key : 16 * disc (a * (1 + p)) a (1 + p + q) - num (a * (1 + p)) a (1 + p + q) ^ 2
      = 64 * ((a^7*p^5 * (4)
        + a^7*p^4 * (10*q + 22)
        + a^7*p^3 * (12*q^2 + 40*q + 46)
        + a^7*p^2 * (8*q^3 + 36*q^2 + 60*q + 46)
        + a^7*p * (2*q^4 + 16*q^3 + 36*q^2 + 40*q + 22)
        + a^7 * (2*q^4 + 8*q^3 + 12*q^2 + 10*q + 4)
        + a^6*p^5 * (4)
        + a^6*p^4 * (10*q + 35)
        + a^6*p^3 * (16*q^2 + 60*q + 102)
        + a^6*p^2 * (14*q^3 + 71*q^2 + 126*q + 131)
        + a^6*p * (4*q^4 + 42*q^3 + 96*q^2 + 112*q + 76)
        + a^6 * (7*q^4 + 28*q^3 + 41*q^2 + 36*q + 16)
        + a^5*p^4 * (12)
        + a^5*p^3 * (4*q^2 + 18*q + 68)
        + a^5*p^2 * (6*q^3 + 46*q^2 + 76*q + 128)
        + a^5*p * (2*q^4 + 38*q^3 + 90*q^2 + 106*q + 96)
        + a^5 * (8*q^4 + 34*q^3 + 50*q^2 + 48*q + 24)
        + a^4*p^3 * (12)
        + a^4*p^2 * (12*q^2 + 10*q + 47)
        + a^4*p * (12*q^3 + 34*q^2 + 36*q + 52)
        + a^4 * (3*q^4 + 16*q^3 + 25*q^2 + 28*q + 16)
        + a^3*p^2 * (4)
        + a^3*p * (4*q^2 + 2*q + 10)
        + a^3 * (2*q^3 + 4*q^2 + 6*q + 4))) := by
    unfold disc num ax3 bx3 cx3
    ring
  rw [← sub_pos, key]
  positivity

set_option maxHeartbeats 2000000 in
/-- **The certificate of the sheet `r₁ = m r₃` in the chamber `m r3 ≤ r2`.**  The polynomial
`16 DD - F²` is `64` times a polynomial with 79 monomials.  Each coefficient is positive. -/
theorem gap_pos_high {a t q : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hq : 0 ≤ q) :
    num (a * (1 + t + q)) a (1 + t) ^ 2 < 16 * disc (a * (1 + t + q)) a (1 + t) := by
  have key : 16 * disc (a * (1 + t + q)) a (1 + t) - num (a * (1 + t + q)) a (1 + t) ^ 2
      = 64 * ((a^7*t^5 * (4)
        + a^7*t^4 * (10*q + 22)
        + a^7*t^3 * (12*q^2 + 48*q + 46)
        + a^7*t^2 * (8*q^3 + 48*q^2 + 78*q + 46)
        + a^7*t * (2*q^4 + 24*q^3 + 54*q^2 + 52*q + 22)
        + a^7 * (4*q^4 + 14*q^3 + 18*q^2 + 12*q + 4)
        + a^6*t^5 * (4)
        + a^6*t^4 * (10*q + 35)
        + a^6*t^3 * (16*q^2 + 80*q + 102)
        + a^6*t^2 * (14*q^3 + 101*q^2 + 180*q + 131)
        + a^6*t * (4*q^4 + 60*q^3 + 150*q^2 + 150*q + 76)
        + a^6 * (11*q^4 + 44*q^3 + 60*q^2 + 40*q + 16)
        + a^5*t^4 * (12)
        + a^5*t^3 * (4*q^2 + 30*q + 68)
        + a^5*t^2 * (6*q^3 + 64*q^2 + 128*q + 128)
        + a^5*t * (2*q^4 + 48*q^3 + 142*q^2 + 150*q + 96)
        + a^5 * (10*q^4 + 48*q^3 + 72*q^2 + 48*q + 24)
        + a^4*t^3 * (12)
        + a^4*t^2 * (12*q^2 + 26*q + 47)
        + a^4*t * (12*q^3 + 50*q^2 + 58*q + 52)
        + a^4 * (3*q^4 + 20*q^3 + 36*q^2 + 24*q + 16)
        + a^3*t^2 * (4)
        + a^3*t * (4*q^2 + 6*q + 10)
        + a^3 * (2*q^3 + 6*q^2 + 4*q + 4))) := by
    unfold disc num ax3 bx3 cx3
    ring
  rw [← sub_pos, key]
  positivity

/-- **The certificate of the sheet `r₁ = m r₃`.**  The numerator `F` of the weight sum has
`F² < 16 DD` for positive parameters and `m ≥ 1`.  The chambers of the certificates are the cases of
the proof. -/
theorem num_sq_lt {r2 r3 m : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 1 ≤ m) :
    num r2 r3 m ^ 2 < 16 * disc r2 r3 m := by
  rcases le_total r2 r3 with huv | huv
  · have h := gap_pos_low (a := r2) (x := r3 - r2) (t := m - 1) hr2 (sub_nonneg.mpr huv)
      (sub_nonneg.mpr hm)
    rw [show r2 + (r3 - r2) = r3 by ring, show 1 + (m - 1) = m by ring] at h
    exact h
  · rcases le_total r2 (m * r3) with hum | hum
    · have hp : 0 ≤ (r2 - r3) / r3 := div_nonneg (sub_nonneg.mpr huv) hr3.le
      have hq : 0 ≤ m - r2 / r3 := by
        rw [sub_nonneg, div_le_iff₀ hr3]
        exact hum
      have e1 : r3 * (1 + (r2 - r3) / r3) = r2 := by
        field_simp
        ring
      have e2 : 1 + (r2 - r3) / r3 + (m - r2 / r3) = m := by
        field_simp
        ring
      have h := gap_pos_mid (a := r3) (p := (r2 - r3) / r3) (q := m - r2 / r3) hr3 hp hq
      rw [e1, e2] at h
      exact h
    · have hq : 0 ≤ r2 / r3 - m := by
        rw [sub_nonneg, le_div_iff₀ hr3]
        exact hum
      have e1 : r3 * (1 + (m - 1) + (r2 / r3 - m)) = r2 := by
        field_simp
        ring
      have h := gap_pos_high (a := r3) (t := m - 1) (q := r2 / r3 - m) hr3 (sub_nonneg.mpr hm) hq
      rw [e1, show 1 + (m - 1) = m by ring] at h
      exact h

/-- **THE WEIGHT SUM ON THE SHEET `r₁ = m r₃` (CF8, section 3.2, step 12).**  Two completions on the
sheet with positive parameters and `m > 1` have the diagonals `xᵢ' < xᵢ` and `zⱼ < zⱼ'`, and the two
diagonals of the heavy atom of the place `h1` are on the two sides of `-1` (its weight is in
`(0, 1)`).  Then the six weights have a sum above one.  The value at `-1` of the quadratic of this
place has one sign, and this gives the sign of its first coefficient. -/
theorem one_lt_weight_sum {r2 r3 m x1 x2 x3 z1 z2 z3 x1' x2' x3' z1' z2' z3' : ℝ}
    (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 1 < m)
    (hx1lo : x1' < -1) (hx1hi : -1 < x1)
    (h : IsCompletion (-1 - 2 * m / (m * r3)) (-1 - 2 / r2) (-1 - 2 / r3)
      (-1 - 2 * (m * r3)) (-1 - 2 * r2) (-1 - 2 * r3) (2 * m - 1)
      x1 x2 x3 z1 z2 z3)
    (h' : IsCompletion (-1 - 2 * m / (m * r3)) (-1 - 2 / r2) (-1 - 2 / r3)
      (-1 - 2 * (m * r3)) (-1 - 2 * r2) (-1 - 2 * r3) (2 * m - 1)
      x1' x2' x3' z1' z2' z3')
    (hx1 : x1' < x1) (hx2 : x2' < x2) (hx3 : x3' < x3) (hz1 : z1 < z1') (hz2 : z2 < z2')
    (hz3 : z3 < z3') :
    1 < (-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
      + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
      + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) := by
  have hm0 : 0 < m := by linarith
  have P := isPolyCompletion hr2.ne' hr3.ne' hm0.ne' h
  have P' := isPolyCompletion hr2.ne' hr3.ne' hm0.ne' h'
  have qh1 := place_h1 hr3 hm0 P
  have qh1' := place_h1 hr3 hm0 P'
  have qx1 := place_x1 hr2 hr3 hm0 P
  have qx1' := place_x1 hr2 hr3 hm0 P'
  have qh2 := place_h2 hr2 hr3 hm0 P
  have qh2' := place_h2 hr2 hr3 hm0 P'
  have qx2 := place_x2 hr2 hr3 hm0 P
  have qx2' := place_x2 hr2 hr3 hm0 P'
  have qh3 := place_h3 hr2 hr3 hm0 P
  have qh3' := place_h3 hr2 hr3 hm0 P'
  have qx3 := place_x3 hr2 hr3 hm0 P
  have qx3' := place_x3 hr2 hr3 hm0 P'
  have pa_h1 : 0 < ah1 r2 r3 m :=
    Light8.lead_pos_of_straddle hx1lo hx1hi qh1' qh1 (qh1_neg hr2 hr3 hm0)
  have pa_x1 : 0 < ax1 r2 r3 m := ax1_pos hr2 hr3 hm0
  have pa_h2 : 0 < ah2 r2 r3 m := ah2_pos hr2 hr3 hm0
  have pa_x2 : 0 < ax2 r2 r3 m := ax2_pos hr2 hr3 hm0
  have pa_h3 : 0 < ah3 r2 r3 m := ah3_pos hr2 hr3 hm0
  have pa_x3 : 0 < ax3 r2 r3 m := ax3_pos hr2 hr3
  have hcert := num_sq_lt hr2 hr3 hm.le
  have hD : 0 < disc r2 r3 m := by linarith only [hcert, sq_nonneg (num r2 r3 m)]
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = disc r2 r3 m :=
    ⟨Real.sqrt (disc r2 r3 m), Real.sqrt_pos.mpr hD, Real.sq_sqrt hD.le⟩
  have hγ : 0 < r2 * r3 * (r3 + 1) := by positivity
  have w_h1 := Light8.place_weight pa_h1 hx1 qh1' qh1
    (by positivity : (0 : ℝ) < r3 * (r3 + 1)) hγ (disc_h1 r2 r3 m) hσ hσ2
  have w_x1 := Light8.place_weight pa_x1 hz1 qx1 qx1'
    (by positivity : (0 : ℝ) < r2 * r3 * (r3 + 1)) hγ (disc_x1 r2 r3 m) hσ hσ2
  have w_h2 := Light8.place_weight pa_h2 hx2 qh2' qh2
    (by positivity : (0 : ℝ) < r2) hγ (disc_h2 r2 r3 m) hσ hσ2
  have w_x2 := Light8.place_weight pa_x2 hz2 qx2 qx2'
    (by positivity : (0 : ℝ) < r2 * r3) hγ (disc_x2 r2 r3 m) hσ hσ2
  have w_h3 := Light8.place_weight pa_h3 hx3 qh3' qh3
    (by positivity : (0 : ℝ) < r3 * (r3 + 1)) hγ (disc_h3 r2 r3 m) hσ hσ2
  have w_x3 := Light8.place_weight pa_x3 hz3 qx3 qx3'
    (by positivity : (0 : ℝ) < r2 * r3 * (r3 + 1)) hγ (disc_x3 r2 r3 m) hσ hσ2
  have hnum : num r2 r3 m < 4 * σ := by
    by_contra hc
    push Not at hc
    have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 4 * σ) hc
    linarith only [hsq, hcert, hσ2]
  have key : 2 * (r2 * r3 * (r3 + 1)) * σ * ((-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
        + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) - 1)
      = (r2 * r3 * (r3 + 1)) * (4 * σ - num r2 r3 m) := by
    linear_combination w_h1 + w_x1 + w_h2 + w_x2 + w_h3 + w_x3 - num_sum r2 r3 m
  have hpos : 0 < 2 * (r2 * r3 * (r3 + 1)) * σ * ((-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
        + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) - 1) := by
    rw [key]
    exact mul_pos hγ (sub_pos.mpr hnum)
  have h2 : 0 < 2 * (r2 * r3 * (r3 + 1)) * σ := by positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_left h2).mp hpos)

end SheetS3

/-! ## The class 12.C: the vector form with explicit vectors -/

open Light9 LightAtom LinkConfig TightFour SpectralChain in
set_option maxHeartbeats 16000000 in
/-- **THEOREM C12, THE VECTOR FORM WITH A BASIS AND EXPLICIT VECTORS (CF8, section 3.2).**  The
heavy atoms `h₁, h₂, h₃` are the atoms `4, 1, 5` of CF8, and the light atoms `x₁, x₂, x₃` are the
atoms `3, 2, 6`.  Eight of the nine triples `hᵢ, hⱼ, x` are tight, and the ninth triple
`h₁, h₃, x₃` (the triple 456) is not positive semidefinite.  The gap of the heavy atoms (the
triple 145) is not positive semidefinite.  The three triples of one heavy atom and two light
atoms `h₃ x₁ x₂`, `h₂ x₁ x₃`, `h₁ x₂ x₃` (235, 136, 246) and the light triple (236) are tight.  The
gaps of `h₃ x₂ x₃` and `h₁ x₁ x₃` (256, 346) are not positive definite.  The heavy atoms are a
basis with square norms above one, the light atoms `x₁, x₂` are not zero, and the Parseval
identity holds with weights `0 < sᵢ < 1` on the heavy atoms and `0 < uⱼ` on the light atoms, with
`u₁ < 1`.  Then the weight sum is above one.

The proof.  The form `F` of the heavy atoms has a negative determinant and the inverse `N`.  The
gauge gives the cross block `[[-1, 1, 1], [1, -1, e], [1, 1, -1]]` with `e² > 1`.  The triples
235, 136 and 246 give the stratum `A₂ B₂ = A₃ B₃ = 1`, `A₁ B₁ = m`, `e = 2 m - 1` with `m > 1`.  The
light triple gives one of three sheets (`Gtz.C12.lightDet_stratum`).  The two completions
(`Gtz.Light8.completions_general`) and the certificate of the sheet give the weight sum.
Real-only. -/
theorem one_lt_weight_sum_of_basis {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 u1 u2 u3 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hs1' : s1 < 1) (hs2' : s2 < 1)
    (hs3' : s3 < 1) (hu1 : 0 < u1) (hu2 : 0 < u2) (hu3 : 0 < u3) (hu1' : u1 < 1)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + u1 • atomMatrix x1
      + u2 • atomMatrix x2 + u3 • atomMatrix x3 = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0)
    (t12a : IsTightGap (lightTripleGap h1 h2 x1)) (t12b : IsTightGap (lightTripleGap h1 h2 x2))
    (t12c : IsTightGap (lightTripleGap h1 h2 x3))
    (t13a : IsTightGap (lightTripleGap h1 h3 x1)) (t13b : IsTightGap (lightTripleGap h1 h3 x2))
    (t23a : IsTightGap (lightTripleGap h2 h3 x1)) (t23b : IsTightGap (lightTripleGap h2 h3 x2))
    (t23c : IsTightGap (lightTripleGap h2 h3 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hfree : ¬ (lightTripleGap h1 h3 x3).PosSemidef)
    (hm3 : IsTightGap (lightTripleGap h3 x1 x2)) (hm2 : IsTightGap (lightTripleGap h2 x1 x3))
    (hm1 : IsTightGap (lightTripleGap h1 x2 x3)) (hX : IsTightGap (lightTripleGap x1 x2 x3))
    (ho3 : ¬ (lightTripleGap h3 x2 x3).PosDef) (ho1 : ¬ (lightTripleGap h1 x1 x3).PosDef) :
    1 < s1 + s2 + s3 + u1 + u2 + u3 := by
  -- the form of the three heavy atoms and its inverse
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin 3) (Fin 3) ℝ, F = lightTripleGap h1 h2 h3 := ⟨_, rfl⟩
  have hFdef : F = atomMatrix h1 + atomMatrix h2 + atomMatrix h3 - 1 := hF
  have hdet : F.det < 0 := by
    rw [hF]
    exact (not_posSemidef_iff_det_neg_of_covered t12a t13a t23a).mp hH
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hdet.ne
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 3) (Fin 3) ℝ, N = F⁻¹ := ⟨_, rfl⟩
  have hFN : F * N = 1 := by
    rw [hN]
    exact Matrix.mul_nonsing_inv F hunit
  have hNF : N * F = 1 := by
    rw [hN]
    exact Matrix.nonsing_inv_mul F hunit
  have hsym : Nᵀ = N := by
    rw [hN, Matrix.transpose_nonsing_inv, hF, gap_transpose]
  have hdetN : N.det < 0 := by
    have h := congrArg Matrix.det hFN
    rw [det_mul, det_one] at h
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (neg_nonneg.mpr hdet.le) hc]
  -- the pair gaps
  have Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2 :=
    pairGap_pos hh2 t23a t23c hm2.1
  have Δ12 : 0 < (h2 ⬝ᵥ h2 - 1) * (h1 ⬝ᵥ h1 - 1) - (h2 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh2 (by rw [gap_swap]; exact t12a) (by rw [gap_swap]; exact t12c) hm2.1
  have Δ13 : 0 < (h3 ⬝ᵥ h3 - 1) * (h1 ⬝ᵥ h1 - 1) - (h3 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh3 (by rw [gap_swap]; exact t13a) (by rw [gap_swap]; exact t13b) hm3.1
  rw [dotProduct_comm h2 h1] at Δ12
  rw [dotProduct_comm h3 h1] at Δ13
  -- the numbers β
  obtain ⟨β1, hβ1⟩ : ∃ β : ℝ, β = 1 - h1 ⬝ᵥ (N *ᵥ h1) := ⟨_, rfl⟩
  obtain ⟨β2, hβ2⟩ : ∃ β : ℝ, β = 1 - h2 ⬝ᵥ (N *ᵥ h2) := ⟨_, rfl⟩
  obtain ⟨β3, hβ3⟩ : ∃ β : ℝ, β = 1 - h3 ⬝ᵥ (N *ᵥ h3) := ⟨_, rfl⟩
  have hβ1pos : 0 < β1 := by
    have e := N1037.det_sub_atom_of_mul hFN h1
    have e' : F - atomMatrix h1 = atomMatrix h2 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ1] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ2pos : 0 < β2 := by
    have e := N1037.det_sub_atom_of_mul hFN h2
    have e' : F - atomMatrix h2 = atomMatrix h1 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ2] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ3pos : 0 < β3 := by
    have e := N1037.det_sub_atom_of_mul hFN h3
    have e' : F - atomMatrix h3 = atomMatrix h1 + atomMatrix h2 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ3] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  -- the numbers τ and the squares of the cross readings
  obtain ⟨τ1, hτ1⟩ : ∃ τ : ℝ, τ = -1 - x1 ⬝ᵥ (N *ᵥ x1) := ⟨_, rfl⟩
  obtain ⟨τ2, hτ2⟩ : ∃ τ : ℝ, τ = -1 - x2 ⬝ᵥ (N *ᵥ x2) := ⟨_, rfl⟩
  obtain ⟨τ3, hτ3⟩ : ∃ τ : ℝ, τ = -1 - x3 ⬝ᵥ (N *ᵥ x3) := ⟨_, rfl⟩
  have cross : ∀ {p x : Fin 3 → ℝ}, (F - atomMatrix p + atomMatrix x).det = 0 →
      (p ⬝ᵥ (N *ᵥ x)) ^ 2 = (1 - p ⬝ᵥ (N *ᵥ p)) * (-1 - x ⬝ᵥ (N *ᵥ x)) := fun {p x} h0 => by
    have e := N1037.det_sub_add_atom hFN hsym p x
    rw [h0] at e
    have e' := (mul_eq_zero.mp e.symm).resolve_left hdet.ne
    linear_combination e'
  have n11 : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β1 * τ1 := by
    rw [hβ1, hτ1]
    exact cross (by rw [hF, gap_replace_first]; exact t23a.2)
  have n12 : (h1 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β1 * τ2 := by
    rw [hβ1, hτ2]
    exact cross (by rw [hF, gap_replace_first]; exact t23b.2)
  have n13 : (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β1 * τ3 := by
    rw [hβ1, hτ3]
    exact cross (by rw [hF, gap_replace_first]; exact t23c.2)
  have n21 : (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β2 * τ1 := by
    rw [hβ2, hτ1]
    exact cross (by rw [hF, gap_replace_second]; exact t13a.2)
  have n22 : (h2 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β2 * τ2 := by
    rw [hβ2, hτ2]
    exact cross (by rw [hF, gap_replace_second]; exact t13b.2)
  have n31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β3 * τ1 := by
    rw [hβ3, hτ1]
    exact cross (by rw [hF, gap_replace_third]; exact t12a.2)
  have n32 : (h3 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β3 * τ2 := by
    rw [hβ3, hτ2]
    exact cross (by rw [hF, gap_replace_third]; exact t12b.2)
  have n33 : (h3 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β3 * τ3 := by
    rw [hβ3, hτ3]
    exact cross (by rw [hF, gap_replace_third]; exact t12c.2)
  -- the free place: the gap of h₁, h₃, x₃ has a negative determinant
  have n23 : β2 * τ3 < (h2 ⬝ᵥ (N *ᵥ x3)) ^ 2 := by
    have hneg : (lightTripleGap h1 h3 x3).det < 0 :=
      (not_posSemidef_iff_det_neg_of_covered (a := h1) (b := h3) (c := x3) (p := x1) (q := h2)
        (r := h2) t13a (isTightGap_of_eq t12c (by simp only [lightTripleGap]; abel))
        (isTightGap_of_eq t23c (by simp only [lightTripleGap]; abel))).mp hfree
    have e := N1037.det_sub_add_atom hFN hsym h2 x3
    rw [hF, gap_replace_second, ← hF, ← hβ2] at e
    rw [e] at hneg
    have h := pos_of_neg_mul_neg hdet hneg
    rw [hτ3]
    linarith
  have hτpos : ∀ {x : Fin 3 → ℝ} {τ : ℝ}, x ≠ 0 → (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ →
      (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ → (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ → 0 < τ := by
    intro x τ hx0 e1 e2 e3
    have hnn : 0 ≤ τ := by
      by_contra hc
      push Not at hc
      linarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ x)), mul_pos hβ1pos (neg_pos.mpr hc)]
    rcases hnn.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      subst hzero
      rw [mul_zero] at e1 e2 e3
      have z1 := pow_eq_zero_iff two_ne_zero |>.mp e1
      have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
      have hNx : N *ᵥ x = 0 := eq_zero_of_orthogonal_frame hbasis
        (by rw [dotProduct_comm]; exact z1) (by rw [dotProduct_comm]; exact z2)
        (by rw [dotProduct_comm]; exact z3)
      apply hx0
      have h := congrArg (fun v => F *ᵥ v) hNx
      simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h
      exact h
  have hτ1pos : 0 < τ1 := hτpos hx1 n11 n21 n31
  have hτ2pos : 0 < τ2 := hτpos hx2 n12 n22 n32
  -- the light atom of the free place: Lemma T of CF8
  have hτ3pos : 0 < τ3 := by
    have hnn : 0 ≤ τ3 := by
      by_contra hc
      push Not at hc
      linarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ x3)), mul_pos hβ1pos (neg_pos.mpr hc)]
    rcases hnn.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      rw [← hzero, mul_zero] at n13 n33
      have z1 := pow_eq_zero_iff two_ne_zero |>.mp n13
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp n33
      have hΔ : 0 < (h2 ⬝ᵥ h2 - 1) * (x3 ⬝ᵥ x3 - 1) - (h2 ⬝ᵥ x3) ^ 2 :=
        pairGap_pos (u := h2) (v := x3) (x := x1) (y := h1) hh2
          (isTightGap_of_eq hm2 (by simp only [lightTripleGap]; abel))
          (isTightGap_of_eq t12c (by simp only [lightTripleGap]; abel))
          (isTightGap_of_eq t12a (by simp only [lightTripleGap]; abel)).1
      have h0 := Light8.pairGap_eq_zero_of_tau_eq_zero hFdef hFN z1 z3 (by linarith)
      linarith
  -- the root step for the heavy atoms
  have root12 : β1 * β2 < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h1 h2
    have e' : F - atomMatrix h1 - atomMatrix h2 = atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ1, ← hβ2] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  have root13 : β1 * β3 < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h1 h3
    have e' : F - atomMatrix h1 - atomMatrix h3 = atomMatrix h2 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ1, ← hβ3] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  have root23 : β2 * β3 < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h2 h3
    have e' : F - atomMatrix h2 - atomMatrix h3 = atomMatrix h1 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ2, ← hβ3] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  -- the reverse Cauchy-Schwarz inequality for the light atoms
  have rev12 : x1 ⬝ᵥ (N *ᵥ x1) * (x2 ⬝ᵥ (N *ᵥ x2)) ≤ (x1 ⬝ᵥ (N *ᵥ x2)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12a.1 x2)
  have rev13 : x1 ⬝ᵥ (N *ᵥ x1) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x1 ⬝ᵥ (N *ᵥ x3)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12a.1 x3)
  have rev23 : x2 ⬝ᵥ (N *ᵥ x2) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x2 ⬝ᵥ (N *ᵥ x3)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12b.1 x3)
  -- the gauge
  obtain ⟨κ1, κ2, κ3, μ1, μ2, μ3, hκ1, hκ2, hκ3, hμ1, hμ2, hμ3, c11, c12, c13, c21, c31⟩ :=
    exists_gauge hβ1pos hβ2pos hβ3pos hτ1pos hτ2pos hτ3pos n11 n12 n13 n21 n31
  have hκ1ne : κ1 ≠ 0 := by
    rintro rfl
    simp at hκ1
  have hκ2ne : κ2 ≠ 0 := by
    rintro rfl
    simp at hκ2
  have hκ3ne : κ3 ≠ 0 := by
    rintro rfl
    simp at hκ3
  have hμ1ne : μ1 ≠ 0 := by
    rintro rfl
    simp at hμ1
  have hμ2ne : μ2 ≠ 0 := by
    rintro rfl
    simp at hμ2
  have hμ3ne : μ3 ≠ 0 := by
    rintro rfl
    simp at hμ3
  obtain ⟨c1, hc1⟩ : ∃ c : Fin 3 → ℝ, c = κ1 • h1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : Fin 3 → ℝ, c = κ2 • h2 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : Fin 3 → ℝ, c = κ3 • h3 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w : Fin 3 → ℝ, w = μ1 • x1 := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : Fin 3 → ℝ, w = μ2 • x2 := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w : Fin 3 → ℝ, w = μ3 • x3 := ⟨_, rfl⟩
  have hcbasis : c1 ⬝ᵥ (c2 ⨯₃ c3) ≠ 0 := by
    rw [hc1, hc2, hc3, triple_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hκ1ne hκ2ne) hκ3ne) hbasis
  -- the atoms of the scaled vectors
  have ha1 : β1 • atomMatrix c1 = atomMatrix h1 := by
    rw [hc1, Light9.atomMatrix_smul, smul_smul, show β1 * (κ1 * κ1) = 1 by linear_combination hκ1,
      one_smul]
  have ha2 : β2 • atomMatrix c2 = atomMatrix h2 := by
    rw [hc2, Light9.atomMatrix_smul, smul_smul, show β2 * (κ2 * κ2) = 1 by linear_combination hκ2,
      one_smul]
  have ha3 : β3 • atomMatrix c3 = atomMatrix h3 := by
    rw [hc3, Light9.atomMatrix_smul, smul_smul, show β3 * (κ3 * κ3) = 1 by linear_combination hκ3,
      one_smul]
  have hb1 : τ1 • atomMatrix w1 = atomMatrix x1 := by
    rw [hw1, Light9.atomMatrix_smul, smul_smul, show τ1 * (μ1 * μ1) = 1 by linear_combination hμ1,
      one_smul]
  have hb2 : τ2 • atomMatrix w2 = atomMatrix x2 := by
    rw [hw2, Light9.atomMatrix_smul, smul_smul, show τ2 * (μ2 * μ2) = 1 by linear_combination hμ2,
      one_smul]
  have hb3 : τ3 • atomMatrix w3 = atomMatrix x3 := by
    rw [hw3, Light9.atomMatrix_smul, smul_smul, show τ3 * (μ3 * μ3) = 1 by linear_combination hμ3,
      one_smul]
  -- the diagonal readings
  have hlam1 : β1 * (c1 ⬝ᵥ (N *ᵥ c1)) = 1 - β1 := by
    rw [hc1, smul_reading]
    linear_combination (h1 ⬝ᵥ (N *ᵥ h1)) * hκ1 + hβ1
  have hlam2 : β2 * (c2 ⬝ᵥ (N *ᵥ c2)) = 1 - β2 := by
    rw [hc2, smul_reading]
    linear_combination (h2 ⬝ᵥ (N *ᵥ h2)) * hκ2 + hβ2
  have hlam3 : β3 * (c3 ⬝ᵥ (N *ᵥ c3)) = 1 - β3 := by
    rw [hc3, smul_reading]
    linear_combination (h3 ⬝ᵥ (N *ᵥ h3)) * hκ3 + hβ3
  have hnu1 : τ1 * (w1 ⬝ᵥ (N *ᵥ w1)) = -(1 + τ1) := by
    rw [hw1, smul_reading]
    linear_combination (x1 ⬝ᵥ (N *ᵥ x1)) * hμ1 + hτ1
  have hnu2 : τ2 * (w2 ⬝ᵥ (N *ᵥ w2)) = -(1 + τ2) := by
    rw [hw2, smul_reading]
    linear_combination (x2 ⬝ᵥ (N *ᵥ x2)) * hμ2 + hτ2
  have hnu3 : τ3 * (w3 ⬝ᵥ (N *ᵥ w3)) = -(1 + τ3) := by
    rw [hw3, smul_reading]
    linear_combination (x3 ⬝ᵥ (N *ᵥ x3)) * hμ3 + hτ3
  -- the cross readings of the first row and of the first column
  have e11 : c1 ⬝ᵥ (N *ᵥ w1) = -1 := by
    rw [hc1, hw1, smul_reading]
    exact c11
  have e12 : c1 ⬝ᵥ (N *ᵥ w2) = 1 := by
    rw [hc1, hw2, smul_reading]
    exact c12
  have e13 : c1 ⬝ᵥ (N *ᵥ w3) = 1 := by
    rw [hc1, hw3, smul_reading]
    exact c13
  have e21 : c2 ⬝ᵥ (N *ᵥ w1) = 1 := by
    rw [hc2, hw1, smul_reading]
    exact c21
  have e31 : c3 ⬝ᵥ (N *ᵥ w1) = 1 := by
    rw [hc3, hw1, smul_reading]
    exact c31
  -- three other cross readings have the square one, and the free reading has a square above one
  have q22 : (c2 ⬝ᵥ (N *ᵥ w2)) ^ 2 = 1 := by
    rw [hc2, hw2, smul_reading]
    exact sq_cross_eq_one hκ2 hμ2 n22
  have q23 : 1 < (c2 ⬝ᵥ (N *ᵥ w3)) ^ 2 := by
    rw [hc2, hw3, smul_reading]
    exact one_lt_sq_scaled hκ2 hμ3 hκ2ne hμ3ne n23
  have q32 : (c3 ⬝ᵥ (N *ᵥ w2)) ^ 2 = 1 := by
    rw [hc3, hw2, smul_reading]
    exact sq_cross_eq_one hκ3 hμ2 n32
  have q33 : (c3 ⬝ᵥ (N *ᵥ w3)) ^ 2 = 1 := by
    rw [hc3, hw3, smul_reading]
    exact sq_cross_eq_one hκ3 hμ3 n33
  -- the readings of the pairs: the root step
  have hl3 : 1 < (c1 ⬝ᵥ (N *ᵥ c2)) ^ 2 := by
    rw [hc1, hc2, smul_reading]
    exact one_lt_sq_scaled hκ1 hκ2 hκ1ne hκ2ne root12
  have hl2 : 1 < (c1 ⬝ᵥ (N *ᵥ c3)) ^ 2 := by
    rw [hc1, hc3, smul_reading]
    exact one_lt_sq_scaled hκ1 hκ3 hκ1ne hκ3ne root13
  have hl1 : 1 < (c2 ⬝ᵥ (N *ᵥ c3)) ^ 2 := by
    rw [hc2, hc3, smul_reading]
    exact one_lt_sq_scaled hκ2 hκ3 hκ2ne hκ3ne root23
  have hm3sq : 1 < (w1 ⬝ᵥ (N *ᵥ w2)) ^ 2 := by
    rw [hw1, hw2, smul_reading]
    exact one_lt_sq_scaled hμ1 hμ2 hμ1ne hμ2ne (prod_lt_of_rev hτ1 hτ2 hτ1pos hτ2pos rev12)
  have hm2sq : 1 < (w1 ⬝ᵥ (N *ᵥ w3)) ^ 2 := by
    rw [hw1, hw3, smul_reading]
    exact one_lt_sq_scaled hμ1 hμ3 hμ1ne hμ3ne (prod_lt_of_rev hτ1 hτ3 hτ1pos hτ3pos rev13)
  have hm1sq : 1 < (w2 ⬝ᵥ (N *ᵥ w3)) ^ 2 := by
    rw [hw2, hw3, smul_reading]
    exact one_lt_sq_scaled hμ2 hμ3 hμ2ne hμ3ne (prod_lt_of_rev hτ2 hτ3 hτ2pos hτ3pos rev23)
  -- names for the readings
  have sw := fun a b : Fin 3 → ℝ => dot_mulVec_comm hsym a b
  obtain ⟨l1, hl1def⟩ : ∃ l : ℝ, c2 ⬝ᵥ (N *ᵥ c3) = l := ⟨_, rfl⟩
  obtain ⟨l2, hl2def⟩ : ∃ l : ℝ, c1 ⬝ᵥ (N *ᵥ c3) = l := ⟨_, rfl⟩
  obtain ⟨l3, hl3def⟩ : ∃ l : ℝ, c1 ⬝ᵥ (N *ᵥ c2) = l := ⟨_, rfl⟩
  obtain ⟨m1, hm1def⟩ : ∃ m : ℝ, w2 ⬝ᵥ (N *ᵥ w3) = m := ⟨_, rfl⟩
  obtain ⟨m2, hm2def⟩ : ∃ m : ℝ, w1 ⬝ᵥ (N *ᵥ w3) = m := ⟨_, rfl⟩
  obtain ⟨m3, hm3def⟩ : ∃ m : ℝ, w1 ⬝ᵥ (N *ᵥ w2) = m := ⟨_, rfl⟩
  obtain ⟨lam1, hlam1def⟩ : ∃ t : ℝ, c1 ⬝ᵥ (N *ᵥ c1) = t := ⟨_, rfl⟩
  obtain ⟨lam2, hlam2def⟩ : ∃ t : ℝ, c2 ⬝ᵥ (N *ᵥ c2) = t := ⟨_, rfl⟩
  obtain ⟨lam3, hlam3def⟩ : ∃ t : ℝ, c3 ⬝ᵥ (N *ᵥ c3) = t := ⟨_, rfl⟩
  obtain ⟨nu1, hnu1def⟩ : ∃ t : ℝ, w1 ⬝ᵥ (N *ᵥ w1) = t := ⟨_, rfl⟩
  obtain ⟨nu2, hnu2def⟩ : ∃ t : ℝ, w2 ⬝ᵥ (N *ᵥ w2) = t := ⟨_, rfl⟩
  obtain ⟨nu3, hnu3def⟩ : ∃ t : ℝ, w3 ⬝ᵥ (N *ᵥ w3) = t := ⟨_, rfl⟩
  obtain ⟨ε22, hε22⟩ : ∃ ε : ℝ, c2 ⬝ᵥ (N *ᵥ w2) = ε := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ ε : ℝ, c2 ⬝ᵥ (N *ᵥ w3) = ε := ⟨_, rfl⟩
  obtain ⟨ε32, hε32⟩ : ∃ ε : ℝ, c3 ⬝ᵥ (N *ᵥ w2) = ε := ⟨_, rfl⟩
  obtain ⟨ε33, hε33⟩ : ∃ ε : ℝ, c3 ⬝ᵥ (N *ᵥ w3) = ε := ⟨_, rfl⟩
  rw [hl1def] at hl1
  rw [hl2def] at hl2
  rw [hl3def] at hl3
  rw [hm1def] at hm1sq
  rw [hm2def] at hm2sq
  rw [hm3def] at hm3sq
  rw [hε22] at q22
  rw [he] at q23
  rw [hε32] at q32
  rw [hε33] at q33
  have hlam1s : β1 * lam1 = 1 - β1 := by
    rw [← hlam1def]
    exact hlam1
  have hlam2s : β2 * lam2 = 1 - β2 := by
    rw [← hlam2def]
    exact hlam2
  have hlam3s : β3 * lam3 = 1 - β3 := by
    rw [← hlam3def]
    exact hlam3
  have hnu1s : τ1 * nu1 = -(1 + τ1) := by
    rw [← hnu1def]
    exact hnu1
  have hnu2s : τ2 * nu2 = -(1 + τ2) := by
    rw [← hnu2def]
    exact hnu2
  have hnu3s : τ3 * nu3 = -(1 + τ3) := by
    rw [← hnu3def]
    exact hnu3
  -- the tight triple of h₂ (136): the rows c₁, c₃ and the columns w₁, w₃
  have gap2 : F + (-β1) • atomMatrix c1 + (-β3) • atomMatrix c3 + τ1 • atomMatrix w1
      + τ3 • atomMatrix w3 = lightTripleGap h2 x1 x3 := by
    rw [neg_smul, neg_smul, ha1, ha3, hb1, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have det2 := det_matching hFN hlam1 hlam3 hnu1 hnu3 hl2def ((sw c3 c1).trans hl2def) hm2def
    ((sw w3 w1).trans hm2def) e11 ((sw w1 c1).trans e11) e13 ((sw w3 c1).trans e13) e31
    ((sw w1 c3).trans e31) hε33 ((sw w3 c3).trans hε33)
  rw [gap2, hm2.2] at det2
  have hm2ne : m2 - 1 ≠ 0 := fun h => by
    have h1 : m2 = 1 := by linarith
    rw [h1] at hm2sq
    norm_num at hm2sq
  have hl2ne : l2 - 1 ≠ 0 := fun h => by
    have h1 : l2 = 1 := by linarith
    rw [h1] at hl2
    norm_num at hl2
  have hfac2 : (m2 + 1) * (l2 + 1) = 2 * (1 - ε33) := by
    have hpos : β1 * β3 * τ1 * τ3 ≠ 0 := by positivity
    have h := (mul_eq_zero.mp det2.symm).resolve_left hdet.ne
    have h' := (mul_eq_zero.mp h).resolve_left hpos
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hm2ne hl2ne)
    linarith
  have hε33v : ε33 = -1 := by
    have hcases : (ε33 - 1) * (ε33 + 1) = 0 := by linear_combination q33
    rcases mul_eq_zero.mp hcases with h | h
    · exfalso
      have h1 : ε33 = 1 := by linarith
      rw [h1] at hfac2
      have h0 : (m2 + 1) * (l2 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h2 | h2
      · have h3 : m2 = -1 := by linarith
        rw [h3] at hm2sq
        norm_num at hm2sq
      · have h3 : l2 = -1 := by linarith
        rw [h3] at hl2
        norm_num at hl2
    · linarith
  have hfac2' : (m2 + 1) * (l2 + 1) = 4 := by
    rw [hfac2, hε33v]
    norm_num
  obtain ⟨hl2neg, hm2neg⟩ := lt_neg_one_of_matching hl2 hm2sq hfac2'
  -- the tight triple of h₃ (235): the rows c₁, c₂ and the columns w₁, w₂
  have gap3 : F + (-β1) • atomMatrix c1 + (-β2) • atomMatrix c2 + τ1 • atomMatrix w1
      + τ2 • atomMatrix w2 = lightTripleGap h3 x1 x2 := by
    rw [neg_smul, neg_smul, ha1, ha2, hb1, hb2, hFdef]
    simp only [lightTripleGap]
    abel
  have det3 := det_matching hFN hlam1 hlam2 hnu1 hnu2 hl3def ((sw c2 c1).trans hl3def) hm3def
    ((sw w2 w1).trans hm3def) e11 ((sw w1 c1).trans e11) e12 ((sw w2 c1).trans e12) e21
    ((sw w1 c2).trans e21) hε22 ((sw w2 c2).trans hε22)
  rw [gap3, hm3.2] at det3
  have hm3ne : m3 - 1 ≠ 0 := fun h => by
    have h1 : m3 = 1 := by linarith
    rw [h1] at hm3sq
    norm_num at hm3sq
  have hl3ne : l3 - 1 ≠ 0 := fun h => by
    have h1 : l3 = 1 := by linarith
    rw [h1] at hl3
    norm_num at hl3
  have hfac3 : (m3 + 1) * (l3 + 1) = 2 * (1 - ε22) := by
    have hpos : β1 * β2 * τ1 * τ2 ≠ 0 := by positivity
    have h := (mul_eq_zero.mp det3.symm).resolve_left hdet.ne
    have h' := (mul_eq_zero.mp h).resolve_left hpos
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hm3ne hl3ne)
    linarith
  have hε22v : ε22 = -1 := by
    have hcases : (ε22 - 1) * (ε22 + 1) = 0 := by linear_combination q22
    rcases mul_eq_zero.mp hcases with h | h
    · exfalso
      have h1 : ε22 = 1 := by linarith
      rw [h1] at hfac3
      have h0 : (m3 + 1) * (l3 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h2 | h2
      · have h3 : m3 = -1 := by linarith
        rw [h3] at hm3sq
        norm_num at hm3sq
      · have h3 : l3 = -1 := by linarith
        rw [h3] at hl3
        norm_num at hl3
    · linarith
  have hfac3' : (m3 + 1) * (l3 + 1) = 4 := by
    rw [hfac3, hε22v]
    norm_num
  obtain ⟨hl3neg, hm3neg⟩ := lt_neg_one_of_matching hl3 hm3sq hfac3'
  -- the cross reading of c₃ and w₂: a parallel pair of light atoms is not possible
  have hε32v : ε32 = 1 := by
    have hcases : (ε32 - 1) * (ε32 + 1) = 0 := by linear_combination q32
    rcases mul_eq_zero.mp hcases with h | h
    · linarith
    · exfalso
      have hε : ε32 = -1 := by linarith
      have hNv : N *ᵥ (w1 + w2) = 0 := by
        refine eq_zero_of_orthogonal_frame hcbasis ?_ ?_ ?_
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e11, e12]
          norm_num
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e21, hε22, hε22v]
          norm_num
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e31, hε32, hε]
          norm_num
      have hv : w1 + w2 = 0 := by
        have h' := congrArg (fun v => F *ᵥ v) hNv
        simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h'
        exact h'
      rw [hw1, hw2] at hv
      have hx2eq := eq_smul_of_comb_eq_zero hμ2ne hv
      rw [hx2eq] at hm3
      exact not_posSemidef_of_parallel h3 x1 _ hm3.1
  -- the names of the three cross readings with a value
  have f22 : c2 ⬝ᵥ (N *ᵥ w2) = -1 := hε22.trans hε22v
  have f32 : c3 ⬝ᵥ (N *ᵥ w2) = 1 := hε32.trans hε32v
  have f33 : c3 ⬝ᵥ (N *ᵥ w3) = -1 := hε33.trans hε33v
  -- the tight triple of h₁ (246): the rows c₂, c₃ and the columns w₂, w₃
  have gap1 : F + (-β2) • atomMatrix c2 + (-β3) • atomMatrix c3 + τ2 • atomMatrix w2
      + τ3 • atomMatrix w3 = lightTripleGap h1 x2 x3 := by
    rw [neg_smul, neg_smul, ha2, ha3, hb2, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have det1 := Light8.det_block hFN hlam2 hlam3 hnu2 hnu3 hl1def ((sw c3 c2).trans hl1def) hm1def
    ((sw w3 w2).trans hm1def) f22 ((sw w2 c2).trans f22) he ((sw w3 c2).trans he) f32
    ((sw w2 c3).trans f32) f33 ((sw w3 c3).trans f33)
  rw [gap1, hm1.2] at det1
  have hm1ne : m1 - 1 ≠ 0 := fun h => by
    have h1 : m1 = 1 := by linarith
    rw [h1] at hm1sq
    norm_num at hm1sq
  have hl1ne : l1 - 1 ≠ 0 := fun h => by
    have h1 : l1 = 1 := by linarith
    rw [h1] at hl1
    norm_num at hl1
  have hfac1 : (m1 + 1) * (l1 + 1) = 2 * (1 + e) := by
    have hpos : β2 * β3 * τ2 * τ3 ≠ 0 := by positivity
    have h := (mul_eq_zero.mp det1.symm).resolve_left hdet.ne
    have h' := (mul_eq_zero.mp h).resolve_left hpos
    have h2 : (m1 - 1) * (l1 - 1) * ((m1 + 1) * (l1 + 1) - 2 * (1 + e)) = 0 := by
      linear_combination h'
    have h'' := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hm1ne hl1ne)
    linarith
  -- the light side: the reading m₁ is less than -1
  have hnu1neg : nu1 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ1pos.le hc]
  have hnu2neg : nu2 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ2pos.le hc]
  have hnu3neg : nu3 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ3pos.le hc]
  have rv12 : nu1 * nu2 ≤ m3 ^ 2 := by
    rw [← hnu1def, ← hnu2def, ← hm3def, hw1, hw2, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev12 (mul_self_nonneg (μ1 * μ2))
    linarith
  have rv13 : nu1 * nu3 ≤ m2 ^ 2 := by
    rw [← hnu1def, ← hnu3def, ← hm2def, hw1, hw3, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev13 (mul_self_nonneg (μ1 * μ3))
    linarith
  have rv23 : nu2 * nu3 ≤ m1 ^ 2 := by
    rw [← hnu2def, ← hnu3def, ← hm1def, hw2, hw3, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev23 (mul_self_nonneg (μ2 * μ3))
    linarith
  have hdetK := det_reading_gram hsym w1 w2 w3
  rw [hnu1def, hnu2def, hnu3def, hm1def, hm2def, hm3def] at hdetK
  have hK0 : nu1 * nu2 * nu3 - nu1 * m1 ^ 2 - m3 ^ 2 * nu3 + 2 * m3 * m2 * m1 - m2 ^ 2 * nu2
      ≤ 0 := by
    rw [hdetK]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdetN.le
  have htriK := triangle_neg_of_lorentz hnu1neg hnu2neg hnu3neg rv12 rv13 rv23 hK0
  have hm1neg : m1 < -1 := by
    refine lt_neg_one_of_sq hm1sq ?_
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (mul_pos (by linarith : (0 : ℝ) < -m3) (by linarith : (0 : ℝ) < -m2)).le
      hc]
  -- the weights
  obtain ⟨π1, hπ1⟩ : ∃ t : ℝ, t = (1 - s1) * β1 := ⟨_, rfl⟩
  obtain ⟨π2, hπ2⟩ : ∃ t : ℝ, t = (1 - s2) * β2 := ⟨_, rfl⟩
  obtain ⟨π3, hπ3⟩ : ∃ t : ℝ, t = (1 - s3) * β3 := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ t : ℝ, t = u1 * τ1 := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ t : ℝ, t = u2 * τ2 := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ t : ℝ, t = u3 * τ3 := ⟨_, rfl⟩
  have hπ1pos : 0 < π1 := by
    rw [hπ1]
    exact mul_pos (by linarith) hβ1pos
  have hπ2pos : 0 < π2 := by
    rw [hπ2]
    exact mul_pos (by linarith) hβ2pos
  have hπ3pos : 0 < π3 := by
    rw [hπ3]
    exact mul_pos (by linarith) hβ3pos
  have hy1pos : 0 < y1 := by
    rw [hy1]
    exact mul_pos hu1 hτ1pos
  have hy2pos : 0 < y2 := by
    rw [hy2]
    exact mul_pos hu2 hτ2pos
  have hy3pos : 0 < y3 := by
    rw [hy3]
    exact mul_pos hu3 hτ3pos
  have hp1 : π1 • atomMatrix c1 = (1 - s1) • atomMatrix h1 := by rw [hπ1, mul_smul, ha1]
  have hp2 : π2 • atomMatrix c2 = (1 - s2) • atomMatrix h2 := by rw [hπ2, mul_smul, ha2]
  have hp3 : π3 • atomMatrix c3 = (1 - s3) • atomMatrix h3 := by rw [hπ3, mul_smul, ha3]
  have hq1 : y1 • atomMatrix w1 = u1 • atomMatrix x1 := by rw [hy1, mul_smul, hb1]
  have hq2 : y2 • atomMatrix w2 = u2 • atomMatrix x2 := by rw [hy2, mul_smul, hb2]
  have hq3 : y3 • atomMatrix w3 = u3 • atomMatrix x3 := by rw [hy3, mul_smul, hb3]
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) = s1 • atomMatrix h1 + s2 • atomMatrix h2
      + s3 • atomMatrix h3 + u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3 :=
    hpars.symm
  have hXpsd : (u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3).PosSemidef :=
    (((posSemidef_atomMatrix x1).smul hu1.le).add ((posSemidef_atomMatrix x2).smul hu2.le)).add
      ((posSemidef_atomMatrix x3).smul hu3.le)
  have hFsplit : F = π1 • atomMatrix c1 + π2 • atomMatrix c2 + π3 • atomMatrix c3
      - (y1 • atomMatrix w1 + y2 • atomMatrix w2 + y3 • atomMatrix w3) := by
    rw [hp1, hp2, hp3, hq1, hq2, hq3, hFdef, hone]
    module
  -- the heavy side: the reading l₁ is less than -1
  have hπl1 : π1 * (lam1 + 1) = 1 - s1 := by
    rw [hπ1]
    linear_combination (1 - s1) * hlam1s
  have hπl2 : π2 * (lam2 + 1) = 1 - s2 := by
    rw [hπ2]
    linear_combination (1 - s2) * hlam2s
  have hπl3 : π3 * (lam3 + 1) = 1 - s3 := by
    rw [hπ3]
    linear_combination (1 - s3) * hlam3s
  obtain ⟨p1, hp1def⟩ : ∃ t : ℝ, t = π1⁻¹ - lam1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2def⟩ : ∃ t : ℝ, t = π2⁻¹ - lam2 := ⟨_, rfl⟩
  obtain ⟨p3, hp3def⟩ : ∃ t : ℝ, t = π3⁻¹ - lam3 := ⟨_, rfl⟩
  have hinv1 : π1 * π1⁻¹ = 1 := mul_inv_cancel₀ hπ1pos.ne'
  have hinv2 : π2 * π2⁻¹ = 1 := mul_inv_cancel₀ hπ2pos.ne'
  have hinv3 : π3 * π3⁻¹ = 1 := mul_inv_cancel₀ hπ3pos.ne'
  have hπp1 : π1 * p1 = 1 - π1 * lam1 := by
    rw [hp1def]
    linear_combination hinv1
  have hπp2 : π2 * p2 = 1 - π2 * lam2 := by
    rw [hp2def]
    linear_combination hinv2
  have hπp3 : π3 * p3 = 1 - π3 * lam3 := by
    rw [hp3def]
    linear_combination hinv3
  have hp1pos : 0 < p1 := pos_of_pos_mul_pos hπ1pos (by rw [hπp1]; linarith)
  have hp2pos : 0 < p2 := pos_of_pos_mul_pos hπ2pos (by rw [hπp2]; linarith)
  have hp3pos : 0 < p3 := pos_of_pos_mul_pos hπ3pos (by rw [hπp3]; linarith)
  have hXeq : 1 - s1 • atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3
      = u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3 := by
    rw [hone]
    abel
  have hcard : (-1 : ℝ) ^ Fintype.card (Fin 3) = -1 := by
    rw [Fintype.card_fin]
    norm_num
  -- the principal minors of the second completion
  have pp12 : p1 * p2 ≤ l3 ^ 2 := by
    have hB : (1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2).det ≤ 0 :=
      det_complement_nonpos hh3 hs1.le hs2.le hs3' (by rw [hXeq]; exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) (-π2) 0
    have e0 : F + (-π1) • atomMatrix c1 + (-π2) • atomMatrix c2 + (0 : ℝ) • atomMatrix c3
        = -(1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2) := by
      rw [neg_smul, neg_smul, hp1, hp2, hFdef]
      module
    rw [e0, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π1 * p1 * (π2 * p2) - π1 * π2 * l3 ^ 2 ≤ 0 := by
      rw [hπp1, hπp2]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ1pos hπ2pos) (sub_pos.mpr hc)]
  have pp13 : p1 * p3 ≤ l2 ^ 2 := by
    have hB : (1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3).det ≤ 0 :=
      det_complement_nonpos hh2 hs1.le hs3.le hs2' (by
        have e1 : 1 - s1 • atomMatrix h1 - s3 • atomMatrix h3 - s2 • atomMatrix h2
            = u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3 := by
          rw [hone]
          abel
        rw [e1]
        exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) 0 (-π3)
    have e0 : F + (-π1) • atomMatrix c1 + (0 : ℝ) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3) := by
      rw [neg_smul, neg_smul, hp1, hp3, hFdef]
      module
    rw [e0, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π1 * p1 * (π3 * p3) - π1 * π3 * l2 ^ 2 ≤ 0 := by
      rw [hπp1, hπp3]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ1pos hπ3pos) (sub_pos.mpr hc)]
  have pp23 : p2 * p3 ≤ l1 ^ 2 := by
    have hB : (1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3).det ≤ 0 :=
      det_complement_nonpos hh1 hs2.le hs3.le hs1' (by
        have e1 : 1 - s2 • atomMatrix h2 - s3 • atomMatrix h3 - s1 • atomMatrix h1
            = u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3 := by
          rw [hone]
          abel
        rw [e1]
        exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 0 (-π2) (-π3)
    have e0 : F + (0 : ℝ) • atomMatrix c1 + (-π2) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3) := by
      rw [neg_smul, neg_smul, hp2, hp3, hFdef]
      module
    rw [e0, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π2 * p2 * (π3 * p3) - π2 * π3 * l1 ^ 2 ≤ 0 := by
      rw [hπp2, hπp3]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ2pos hπ3pos) (sub_pos.mpr hc)]
  -- the determinant of the second completion
  have hdetP : 0 ≤ p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3 := by
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) (-π2) (-π3)
    have e0 : F + (-π1) • atomMatrix c1 + (-π2) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3) := by
      rw [neg_smul, neg_smul, neg_smul, hp1, hp2, hp3, hFdef, hone]
      module
    rw [e0, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : -1 * (u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3).det ≤ 0 := by
      linarith [hXpsd.det_nonneg]
    rw [d] at h0
    have h := nonneg_of_neg_mul_nonpos hdet h0
    have h' : 0 ≤ π1 * π2 * π3
        * (p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3) := by
      have e1 : π1 * π2 * π3
          * (p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3)
          = π1 * p1 * (π2 * p2) * (π3 * p3) - π1 * p1 * π2 * π3 * l1 ^ 2
            - π2 * p2 * π1 * π3 * l2 ^ 2 - π3 * p3 * π1 * π2 * l3 ^ 2
            - 2 * π1 * π2 * π3 * l1 * l2 * l3 := by ring
      rw [e1, hπp1, hπp2, hπp3]
      linarith
    exact nonneg_of_mul_nonneg_right h' (by positivity)
  have htriP := triangle_neg_of_lorentz (a := -p1) (d := -p2) (f := -p3) (b := l3) (c := l2)
    (e := l1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hl1neg : l1 < -1 := by
    refine lt_neg_one_of_sq hl1 ?_
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (mul_pos (by linarith : (0 : ℝ) < -l3) (by linarith : (0 : ℝ) < -l2)).le
      hc]
  -- the free reading is above one
  have he1 : 1 < e := by
    have hprod : 0 < (m1 + 1) * (l1 + 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h0 : -1 < e := by linarith
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith : (0 : ℝ) ≤ 1 + e), q23]
  -- the outside triple of h₃ (256): the rows c₁, c₂ and the columns w₂, w₃
  have gapo3 : F + (-β1) • atomMatrix c1 + (-β2) • atomMatrix c2 + τ2 • atomMatrix w2
      + τ3 • atomMatrix w3 = lightTripleGap h3 x2 x3 := by
    rw [neg_smul, neg_smul, ha1, ha2, hb2, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have deto3 := Light8.det_block hFN hlam1 hlam2 hnu2 hnu3 hl3def ((sw c2 c1).trans hl3def) hm1def
    ((sw w3 w2).trans hm1def) e12 ((sw w2 c1).trans e12) e13 ((sw w3 c1).trans e13) f22
    ((sw w2 c2).trans f22) he ((sw w3 c2).trans he)
  rw [gapo3] at deto3
  have ho3' : 2 * e ≤ m1 * l3 + m1 - l3 + 1 := by
    have hdet3 : (lightTripleGap h3 x2 x3).det ≤ 0 := by
      by_contra hc
      push Not at hc
      apply ho3
      refine posDef_of_det_pos_of_add_atom (gap_transpose h3 x2 x3) (a := h2) ?_ hc
      have e' : lightTripleGap h3 x2 x3 + atomMatrix h2
          = lightTripleGap h2 h3 x2 + atomMatrix x3 := by
        simp only [lightTripleGap]
        abel
      rw [e']
      exact t23b.1.add (posSemidef_atomMatrix x3)
    have h := nonneg_of_neg_mul_nonpos hdet (by rw [← deto3]; exact hdet3)
    have h' := nonneg_of_mul_nonneg_right h (by positivity : (0 : ℝ) < β1 * β2 * τ2 * τ3)
    have h2 : 0 ≤ (m1 + 1) * (l3 - 1) * (m1 * l3 + m1 - l3 + 1 - 2 * e) := by linarith
    have hprod : 0 < (m1 + 1) * (l3 - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h'' := nonneg_of_mul_nonneg_right h2 hprod
    linarith
  -- the outside triple of h₁ (346): the rows c₂, c₃ and the columns w₁, w₃
  have gapo1 : F + (-β2) • atomMatrix c2 + (-β3) • atomMatrix c3 + τ1 • atomMatrix w1
      + τ3 • atomMatrix w3 = lightTripleGap h1 x1 x3 := by
    rw [neg_smul, neg_smul, ha2, ha3, hb1, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have deto1 := Light8.det_block hFN hlam2 hlam3 hnu1 hnu3 hl1def ((sw c3 c2).trans hl1def) hm2def
    ((sw w3 w1).trans hm2def) e21 ((sw w1 c2).trans e21) he ((sw w3 c2).trans he) e31
    ((sw w1 c3).trans e31) f33 ((sw w3 c3).trans f33)
  rw [gapo1] at deto1
  have ho1' : 2 * e ≤ m2 * l1 - m2 + l1 + 1 := by
    have hdet1 : (lightTripleGap h1 x1 x3).det ≤ 0 := by
      by_contra hc
      push Not at hc
      apply ho1
      refine posDef_of_det_pos_of_add_atom (gap_transpose h1 x1 x3) (a := h2) ?_ hc
      have e' : lightTripleGap h1 x1 x3 + atomMatrix h2
          = lightTripleGap h1 h2 x1 + atomMatrix x3 := by
        simp only [lightTripleGap]
        abel
      rw [e']
      exact t12a.1.add (posSemidef_atomMatrix x3)
    have h := nonneg_of_neg_mul_nonpos hdet (by rw [← deto1]; exact hdet1)
    have h' := nonneg_of_mul_nonneg_right h (by positivity : (0 : ℝ) < β2 * β3 * τ1 * τ3)
    have h2 : 0 ≤ (m2 - 1) * (l1 + 1) * (m2 * l1 - m2 + l1 + 1 - 2 * e) := by linarith
    have hprod : 0 < (m2 - 1) * (l1 + 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h'' := nonneg_of_mul_nonneg_right h2 hprod
    linarith
  -- the light triple (236): a null vector of its gap
  obtain ⟨v0, hv0, hgapv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hX.2
  have hsplitX : F - lightTripleGap x1 x2 x3 = β1 • atomMatrix c1 + β2 • atomMatrix c2
      + β3 • atomMatrix c3 - (τ1 • atomMatrix w1 + τ2 • atomMatrix w2 + τ3 • atomMatrix w3) := by
    rw [ha1, ha2, ha3, hb1, hb2, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have hvec : F *ᵥ v0 = (β1 * (c1 ⬝ᵥ v0)) • c1 + (β2 * (c2 ⬝ᵥ v0)) • c2 + (β3 * (c3 ⬝ᵥ v0)) • c3
      - ((τ1 * (w1 ⬝ᵥ v0)) • w1 + (τ2 * (w2 ⬝ᵥ v0)) • w2 + (τ3 * (w3 ⬝ᵥ v0)) • w3) := by
    have h := congrArg (fun M => M *ᵥ v0) hsplitX
    simp only [sub_mulVec, add_mulVec, Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq,
      smul_smul] at h
    rw [show lightTripleGap x1 x2 x3 *ᵥ v0 = 0 from hgapv, sub_zero] at h
    exact h
  have hrow : ∀ p : Fin 3 → ℝ,
      β1 * (c1 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ c1)) + β2 * (c2 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ c2))
        + β3 * (c3 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ c3))
        - (τ1 * (w1 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ w1)) + τ2 * (w2 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ w2))
          + τ3 * (w3 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ w3))) = p ⬝ᵥ v0 := by
    intro p
    have h := congrArg (fun v => p ⬝ᵥ (N *ᵥ v)) hvec
    simp only [mulVec_mulVec, hNF, one_mulVec, mulVec_add, mulVec_sub, mulVec_smul,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
    linarith
  have R1 : l2 * (β3 * (c3 ⬝ᵥ v0)) + l3 * (β2 * (c2 ⬝ᵥ v0)) - β1 * (c1 ⬝ᵥ v0)
      + τ1 * (w1 ⬝ᵥ v0) - τ2 * (w2 ⬝ᵥ v0) - τ3 * (w3 ⬝ᵥ v0) = 0 := by
    have h := hrow c1
    rw [hlam1def, hl3def, hl2def, e11, e12, e13] at h
    linear_combination h - (c1 ⬝ᵥ v0) * hlam1s
  have R2 : l1 * (β3 * (c3 ⬝ᵥ v0)) + l3 * (β1 * (c1 ⬝ᵥ v0)) - e * (τ3 * (w3 ⬝ᵥ v0))
      - β2 * (c2 ⬝ᵥ v0) - τ1 * (w1 ⬝ᵥ v0) + τ2 * (w2 ⬝ᵥ v0) = 0 := by
    have h := hrow c2
    rw [(sw c2 c1).trans hl3def, hlam2def, hl1def, e21, f22, he] at h
    linear_combination h - (c2 ⬝ᵥ v0) * hlam2s
  have R3 : l1 * (β2 * (c2 ⬝ᵥ v0)) + l2 * (β1 * (c1 ⬝ᵥ v0)) - β3 * (c3 ⬝ᵥ v0)
      - τ1 * (w1 ⬝ᵥ v0) - τ2 * (w2 ⬝ᵥ v0) + τ3 * (w3 ⬝ᵥ v0) = 0 := by
    have h := hrow c3
    rw [(sw c3 c1).trans hl2def, (sw c3 c2).trans hl1def, hlam3def, e31, f32, f33] at h
    linear_combination h - (c3 ⬝ᵥ v0) * hlam3s
  have K1 : -m2 * (τ3 * (w3 ⬝ᵥ v0)) - m3 * (τ2 * (w2 ⬝ᵥ v0)) - β1 * (c1 ⬝ᵥ v0)
      + β2 * (c2 ⬝ᵥ v0) + β3 * (c3 ⬝ᵥ v0) + τ1 * (w1 ⬝ᵥ v0) = 0 := by
    have h := hrow w1
    rw [(sw w1 c1).trans e11, (sw w1 c2).trans e21, (sw w1 c3).trans e31, hnu1def, hm3def,
      hm2def] at h
    linear_combination h + (w1 ⬝ᵥ v0) * hnu1s
  have K2 : -m1 * (τ3 * (w3 ⬝ᵥ v0)) - m3 * (τ1 * (w1 ⬝ᵥ v0)) + β1 * (c1 ⬝ᵥ v0)
      - β2 * (c2 ⬝ᵥ v0) + β3 * (c3 ⬝ᵥ v0) + τ2 * (w2 ⬝ᵥ v0) = 0 := by
    have h := hrow w2
    rw [(sw w2 c1).trans e12, (sw w2 c2).trans f22, (sw w2 c3).trans f32, (sw w2 w1).trans hm3def,
      hnu2def, hm1def] at h
    linear_combination h + (w2 ⬝ᵥ v0) * hnu2s
  have K3 : -m1 * (τ2 * (w2 ⬝ᵥ v0)) - m2 * (τ1 * (w1 ⬝ᵥ v0)) + e * (β2 * (c2 ⬝ᵥ v0))
      + β1 * (c1 ⬝ᵥ v0) - β3 * (c3 ⬝ᵥ v0) + τ3 * (w3 ⬝ᵥ v0) = 0 := by
    have h := hrow w3
    rw [(sw w3 c1).trans e13, (sw w3 c2).trans he, (sw w3 c3).trans f33, (sw w3 w1).trans hm2def,
      (sw w3 w2).trans hm1def, hnu3def] at h
    linear_combination h + (w3 ⬝ᵥ v0) * hnu3s
  have hane : β1 * (c1 ⬝ᵥ v0) ≠ 0 ∨ β2 * (c2 ⬝ᵥ v0) ≠ 0 ∨ β3 * (c3 ⬝ᵥ v0) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨z1, z2, z3⟩ := hall
    apply hv0
    exact eq_zero_of_orthogonal_frame hcbasis
      (by rw [dotProduct_comm]; exact (mul_eq_zero.mp z1).resolve_left hβ1pos.ne')
      (by rw [dotProduct_comm]; exact (mul_eq_zero.mp z2).resolve_left hβ2pos.ne')
      (by rw [dotProduct_comm]; exact (mul_eq_zero.mp z3).resolve_left hβ3pos.ne')
  have hlight := lightDet_eq_zero R1 R2 R3 K1 K2 K3 hane
  -- the two completions
  have hC : (Matrix.of ![c1, c2, c3]).det ≠ 0 := by
    have e' : (Matrix.of ![c1, c2, c3]).det = c1 ⬝ᵥ (c2 ⨯₃ c3) :=
      (triple_product_eq_det c1 c2 c3).symm
    rw [e']
    exact hcbasis
  have hcrossM : Matrix.of ![c1, c2, c3] * (N * (Matrix.of ![w1, w2, w3])ᵀ) = crossC e := by
    ext r s
    rw [of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;> simp [crossC, e11, e12, e13, e21, e31, f22, he, f32, f33]
  have hFM : F = (Matrix.of ![c1, c2, c3])ᵀ * Matrix.diagonal ![π1, π2, π3]
        * Matrix.of ![c1, c2, c3]
      - (Matrix.of ![w1, w2, w3])ᵀ * Matrix.diagonal ![y1, y2, y3] * Matrix.of ![w1, w2, w3] := by
    rw [transpose_mul_diagonal_mul, transpose_mul_diagonal_mul]
    exact hFsplit
  have hπne : ∀ i, (![π1, π2, π3] : Fin 3 → ℝ) i ≠ 0 := fun i => by
    fin_cases i <;> simp [hπ1pos.ne', hπ2pos.ne', hπ3pos.ne']
  have hyne : ∀ j, (![y1, y2, y3] : Fin 3 → ℝ) j ≠ 0 := fun j => by
    fin_cases j <;> simp [hy1pos.ne', hy2pos.ne', hy3pos.ne']
  have hδne : 2 * e + 2 ≠ 0 := by linarith
  obtain ⟨hcomp1, hcomp2⟩ := Light8.completions_general hNF hsym hC hcrossM
    (crossC_mul_cofC_transpose e) (cofC_transpose_mul_crossC e) hδne hFM hπne hyne
  rw [reading_matrix hsym c1 c2 c3, reading_matrix hsym w1 w2 w3, hlam1def, hlam2def, hlam3def,
    hl1def, hl2def, hl3def, hnu1def, hnu2def, hnu3def, hm1def, hm2def, hm3def] at hcomp1 hcomp2
  have hsub : !![lam1, l3, l2; l3, lam2, l1; l2, l1, lam3]
      - Matrix.diagonal (fun i => ((![π1, π2, π3] : Fin 3 → ℝ) i)⁻¹)
      = !![lam1 - π1⁻¹, l3, l2; l3, lam2 - π2⁻¹, l1; l2, l1, lam3 - π3⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hadd : !![nu1, m3, m2; m3, nu2, m1; m2, m1, nu3]
      + Matrix.diagonal (fun j => ((![y1, y2, y3] : Fin 3 → ℝ) j)⁻¹)
      = !![nu1 + y1⁻¹, m3, m2; m3, nu2 + y2⁻¹, m1; m2, m1, nu3 + y3⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsub, hadd] at hcomp2
  have comp1 := C12.isCompletion_of_matrix hcomp1
  have comp2 := C12.isCompletion_of_matrix hcomp2
  -- the order of the diagonals
  have hδ1 : lam1 - π1⁻¹ < lam1 := by
    have h := inv_pos.mpr hπ1pos
    linarith
  have hδ2 : lam2 - π2⁻¹ < lam2 := by
    have h := inv_pos.mpr hπ2pos
    linarith
  have hδ3 : lam3 - π3⁻¹ < lam3 := by
    have h := inv_pos.mpr hπ3pos
    linarith
  have hζ1 : nu1 < nu1 + y1⁻¹ := by
    have h := inv_pos.mpr hy1pos
    linarith
  have hζ2 : nu2 < nu2 + y2⁻¹ := by
    have h := inv_pos.mpr hy2pos
    linarith
  have hζ3 : nu3 < nu3 + y3⁻¹ := by
    have h := inv_pos.mpr hy3pos
    linarith
  -- the two diagonals of h₁ and of x₁ are on the two sides of -1
  have hx1hi : -1 < lam1 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hβ1pos.le (by linarith : (0 : ℝ) ≤ -1 - lam1), hlam1s]
  have hx1lo : lam1 - π1⁻¹ < -1 := by
    have h : π1 * (lam1 - π1⁻¹ + 1) = -s1 := by linear_combination hπl1 - hinv1
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hπ1pos.le (by linarith : (0 : ℝ) ≤ lam1 - π1⁻¹ + 1), h]
  have hz1lo : nu1 < -1 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ1pos.le (by linarith : (0 : ℝ) ≤ nu1 + 1), hnu1s]
  have hz1hi : -1 < nu1 + y1⁻¹ := by
    have hinv : y1 * y1⁻¹ = 1 := mul_inv_cancel₀ hy1pos.ne'
    have hyn : y1 * nu1 = -(u1 * (1 + τ1)) := by
      rw [hy1]
      linear_combination u1 * hnu1s
    have h : y1 * (nu1 + y1⁻¹ + 1) = 1 - u1 := by linear_combination hyn + hinv + hy1
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hy1pos.le (by linarith : (0 : ℝ) ≤ -(nu1 + y1⁻¹ + 1)), h]
  -- the weights from the two completions
  have w1eq : (-(lam1 - π1⁻¹) - 1) / (lam1 - (lam1 - π1⁻¹)) = s1 := by
    rw [show lam1 - (lam1 - π1⁻¹) = π1⁻¹ by ring, div_eq_iff (inv_ne_zero hπ1pos.ne')]
    linear_combination (-π1⁻¹) * hπl1 + (lam1 + 1) * hinv1
  have w2eq : (-(lam2 - π2⁻¹) - 1) / (lam2 - (lam2 - π2⁻¹)) = s2 := by
    rw [show lam2 - (lam2 - π2⁻¹) = π2⁻¹ by ring, div_eq_iff (inv_ne_zero hπ2pos.ne')]
    linear_combination (-π2⁻¹) * hπl2 + (lam2 + 1) * hinv2
  have w3eq : (-(lam3 - π3⁻¹) - 1) / (lam3 - (lam3 - π3⁻¹)) = s3 := by
    rw [show lam3 - (lam3 - π3⁻¹) = π3⁻¹ by ring, div_eq_iff (inv_ne_zero hπ3pos.ne')]
    linear_combination (-π3⁻¹) * hπl3 + (lam3 + 1) * hinv3
  have v1eq : (-nu1 - 1) / (nu1 + y1⁻¹ - nu1) = u1 := by
    have hinv : y1 * y1⁻¹ = 1 := mul_inv_cancel₀ hy1pos.ne'
    have hyn : y1 * (-nu1 - 1) = u1 := by
      rw [hy1]
      linear_combination (-u1) * hnu1s
    rw [show nu1 + y1⁻¹ - nu1 = y1⁻¹ by ring, div_eq_iff (inv_ne_zero hy1pos.ne')]
    linear_combination y1⁻¹ * hyn + (nu1 + 1) * hinv
  have v2eq : (-nu2 - 1) / (nu2 + y2⁻¹ - nu2) = u2 := by
    have hinv : y2 * y2⁻¹ = 1 := mul_inv_cancel₀ hy2pos.ne'
    have hyn : y2 * (-nu2 - 1) = u2 := by
      rw [hy2]
      linear_combination (-u2) * hnu2s
    rw [show nu2 + y2⁻¹ - nu2 = y2⁻¹ by ring, div_eq_iff (inv_ne_zero hy2pos.ne')]
    linear_combination y2⁻¹ * hyn + (nu2 + 1) * hinv
  have v3eq : (-nu3 - 1) / (nu3 + y3⁻¹ - nu3) = u3 := by
    have hinv : y3 * y3⁻¹ = 1 := mul_inv_cancel₀ hy3pos.ne'
    have hyn : y3 * (-nu3 - 1) = u3 := by
      rw [hy3]
      linear_combination (-u3) * hnu3s
    rw [show nu3 + y3⁻¹ - nu3 = y3⁻¹ by ring, div_eq_iff (inv_ne_zero hy3pos.ne')]
    linear_combination y3⁻¹ * hyn + (nu3 + 1) * hinv
  -- the parameters of the stratum
  obtain ⟨r1, hr1def⟩ : ∃ r : ℝ, r = -(1 + m1) / 2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2def⟩ : ∃ r : ℝ, r = -(1 + m2) / 2 := ⟨_, rfl⟩
  obtain ⟨r3, hr3def⟩ : ∃ r : ℝ, r = -(1 + m3) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ t : ℝ, t = (1 + e) / 2 := ⟨_, rfl⟩
  have hr1 : 0 < r1 := by linarith
  have hr2 : 0 < r2 := by linarith
  have hr3 : 0 < r3 := by linarith
  have hm : 1 < m := by linarith
  have hm1eq : m1 = -1 - 2 * r1 := by linarith
  have hm2eq : m2 = -1 - 2 * r2 := by linarith
  have hm3eq : m3 = -1 - 2 * r3 := by linarith
  have heeq : e = 2 * m - 1 := by linarith
  have hl1eq : l1 = -1 - 2 * m / r1 := by
    have h : (l1 + 1) * r1 = -(2 * m) := by
      rw [hr1def, hmdef]
      linear_combination (-1 / 2 : ℝ) * hfac1
    have h' : l1 + 1 = -(2 * m) / r1 := eq_div_of_mul_eq hr1.ne' h
    rw [neg_div] at h'
    linarith
  have hl2eq : l2 = -1 - 2 / r2 := by
    have h : (l2 + 1) * r2 = -2 := by
      rw [hr2def]
      linear_combination (-1 / 2 : ℝ) * hfac2'
    have h' : l2 + 1 = -2 / r2 := eq_div_of_mul_eq hr2.ne' h
    rw [neg_div] at h'
    linarith
  have hl3eq : l3 = -1 - 2 / r3 := by
    have h : (l3 + 1) * r3 = -2 := by
      rw [hr3def]
      linear_combination (-1 / 2 : ℝ) * hfac3'
    have h' : l3 + 1 = -2 / r3 := eq_div_of_mul_eq hr3.ne' h
    rw [neg_div] at h'
    linarith
  subst hl1eq hl2eq hl3eq hm1eq hm2eq hm3eq heeq
  -- the two outside triples in the parameters
  have hT256 : 0 ≤ 1 + r1 + r3 - m * r3 := by
    have e' : (-1 - 2 * r1) * (-1 - 2 / r3) + (-1 - 2 * r1) - (-1 - 2 / r3) + 1
        = 2 + 4 * ((1 + r1) / r3) := by
      field_simp
      ring
    rw [e'] at ho3'
    have h : m - 1 ≤ (1 + r1) / r3 := by linarith
    have h' := (le_div_iff₀ hr3).mp h
    linarith
  have hT346 : 0 ≤ r1 * r2 + m * r2 - m * r1 + r1 := by
    have e' : (-1 - 2 * r2) * (-1 - 2 * m / r1) - (-1 - 2 * r2) + (-1 - 2 * m / r1) + 1
        = 2 + 4 * r2 + 4 * (m * r2 / r1) := by
      field_simp
      ring
    rw [e'] at ho1'
    have h : m - 1 - r2 ≤ m * r2 / r1 := by linarith
    have h' := (le_div_iff₀ hr1).mp h
    linarith
  -- the three sheets
  have hsheet := lightDet_stratum (m := m) hr1.ne' hr2.ne' hr3.ne'
  rw [hlight, zero_mul] at hsheet
  have hfacs : (r1 - r2) * ((r2 - r3) * (r1 - m * r3)) = 0 := by
    have hm0 : 0 < m := by linarith
    have hne : 1024 * m ^ 2 * (m - 1) * (r2 + 1) * (r3 + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (sub_pos.mpr hm).ne') (by positivity))
        (by positivity)
    have e' : 1024 * m ^ 2 * (m - 1) * (r2 + 1) * (r3 + 1)
        * ((r1 - r2) * ((r2 - r3) * (r1 - m * r3))) = 0 := by
      linear_combination -hsheet
    exact (mul_eq_zero.mp e').resolve_left hne
  have hW : ∀ {T : ℝ}, 1 < T →
      T = (-(lam1 - π1⁻¹) - 1) / (lam1 - (lam1 - π1⁻¹)) + (-nu1 - 1) / (nu1 + y1⁻¹ - nu1)
        + ((-(lam2 - π2⁻¹) - 1) / (lam2 - (lam2 - π2⁻¹)) + (-nu2 - 1) / (nu2 + y2⁻¹ - nu2))
        + ((-(lam3 - π3⁻¹) - 1) / (lam3 - (lam3 - π3⁻¹)) + (-nu3 - 1) / (nu3 + y3⁻¹ - nu3)) →
      1 < s1 + s2 + s3 + u1 + u2 + u3 := by
    intro T hT hTeq
    rw [w1eq, v1eq, w2eq, v2eq, w3eq, v3eq] at hTeq
    linarith
  rcases mul_eq_zero.mp hfacs with h12 | h23
  · -- the sheet r₂ = r₁
    have h21 : r2 = r1 := by linarith
    subst h21
    exact hW (SheetS1.one_lt_weight_sum hr2 hr3 hm hz1lo hz1hi comp1 comp2 hδ1 hδ2 hδ3 hζ1 hζ2 hζ3)
      rfl
  · rcases mul_eq_zero.mp h23 with h23 | h13
    · -- the sheet r₃ = r₂
      have h32 : r3 = r2 := by linarith
      subst h32
      exact hW (SheetS.one_lt_weight_sum hr1 hr3 hm hT256 hT346 comp1 comp2 hδ1 hδ2 hδ3 hζ1 hζ2
        hζ3) rfl
    · -- the sheet r₁ = m r₃
      have h1m : r1 = m * r3 := by linarith
      subst h1m
      exact hW (SheetS3.one_lt_weight_sum hr2 hr3 hm hx1lo hx1hi comp1 comp2 hδ1 hδ2 hδ3 hζ1 hζ2
        hζ3) rfl

open Light9 LightAtom LinkConfig TightFour SpectralChain in
/-- **THE PIVOT TRIPLE OF THE CLASS 12.C IS A BASIS (CF8, Lemma A8, and VF3, section 9).**  The
hypotheses of `Gtz.C12.one_lt_weight_sum_of_basis` on the eight tight triples `hᵢ, hⱼ, x` and on
the gap of the heavy atoms hold, the gaps of `h₃ x₁ x₂` (235), of `h₂ x₁ x₃` (136) and of the light
triple (236) are positive semidefinite, the heavy atoms and the light atoms `x₁, x₂` have a square
norm above one, and the Parseval identity holds with a nonzero weight of `x₃`.  Then the heavy
atoms `h₁, h₂, h₃` are a basis.

The proof.  If the heavy atoms are in one plane, `x₃` is in this plane or in the plane of
`x₁, x₂` (`Gtz.Light8.coplanar_pivot`).  In the first case the triple `h₁, h₂, x₃` (146) is in
one plane, and in the second case the light triple (236) is in one plane.  A triple in one
plane is not tight.  No weight sum and no common quadric are necessary.  Real-only. -/
theorem triple_ne_zero {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 u1 u2 u3 : ℝ} (hu3 : u3 ≠ 0)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + u1 • atomMatrix x1
      + u2 • atomMatrix x2 + u3 • atomMatrix x3 = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3) (hxx1 : 1 < x1 ⬝ᵥ x1)
    (hxx2 : 1 < x2 ⬝ᵥ x2)
    (t12a : IsTightGap (lightTripleGap h1 h2 x1)) (t12b : IsTightGap (lightTripleGap h1 h2 x2))
    (t12c : IsTightGap (lightTripleGap h1 h2 x3))
    (t13a : IsTightGap (lightTripleGap h1 h3 x1)) (t13b : IsTightGap (lightTripleGap h1 h3 x2))
    (t23a : IsTightGap (lightTripleGap h2 h3 x1)) (t23b : IsTightGap (lightTripleGap h2 h3 x2))
    (t23c : IsTightGap (lightTripleGap h2 h3 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hm3 : (lightTripleGap h3 x1 x2).PosSemidef) (hm2 : (lightTripleGap h2 x1 x3).PosSemidef)
    (hX : (lightTripleGap x1 x2 x3).PosSemidef) : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0 := by
  intro hdep
  have Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2 :=
    pairGap_pos hh2 t23a t23c hm2
  have Δ21 : 0 < (h2 ⬝ᵥ h2 - 1) * (h1 ⬝ᵥ h1 - 1) - (h2 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh2 (by rw [gap_swap]; exact t12a) (by rw [gap_swap]; exact t12c) hm2
  have Δ31 : 0 < (h3 ⬝ᵥ h3 - 1) * (h1 ⬝ᵥ h1 - 1) - (h3 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh3 (by rw [gap_swap]; exact t13a) (by rw [gap_swap]; exact t13b) hm3
  have Δ12 : 0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2 := by
    rw [dotProduct_comm h1 h2]
    linarith
  have Δ13 : 0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2 := by
    rw [dotProduct_comm h1 h3]
    linarith
  rcases Light8.coplanar_pivot hpars hu3 hh1 hh2 hh3 hxx1 hxx2 hdep Δ12 Δ13 Δ23 t12a t12b t13a
    t13b t23a t23b hH with hy | hy
  · exact Light8.not_posSemidef_of_common_normal (cross_ne_zero_of_pairGap hh2 hh3 Δ23) hdep
      (dot_self_cross h2 h3) hy t12c.1
  · refine Light8.not_posSemidef_of_triple_eq_zero hy ?_
    have e : lightTripleGap x3 x1 x2 = lightTripleGap x1 x2 x3 := by
      simp only [lightTripleGap]
      abel
    rw [e]
    exact hX

end C12

/-! ## The class 12.C: the forms with six labels -/

open Light9 LightAtom TightFour in
/-- **THEOREM C12, THE VECTOR FORM (CF8, section 3.1).**  Six vectors `a 0, …, a 5` of `ℝ³` (the
labels `1, …, 6` of CF8) have the weights `0 < s c < 1` of a Parseval identity
`Σ s c (a c) (a c)ᵀ = 1`, and each vector has a square norm above one.  The twelve triples
`124 125 134 135 136 146 156 235 236 245 246 345` are tight.  The gaps of 145 and of 456 are not
positive semidefinite, and the gaps of 256 and of 346 are not positive definite.  The atoms
`1, 4, 5` are linearly independent.  Then the weight sum is above one.

The statement is the statement of CF8.  The independence hypothesis follows from the other
hypotheses (`Gtz.linearIndependent_of_c12`).  Real-only. -/
theorem one_lt_sum_of_c12 {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hs1 : ∀ c, s c < 1) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hbasis : LinearIndependent ℝ ![a 0, a 3, a 4])
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h125 : IsTightGap (lightTripleGap (a 0) (a 1) (a 4)))
    (h134 : IsTightGap (lightTripleGap (a 0) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h156 : IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (h235 : IsTightGap (lightTripleGap (a 1) (a 2) (a 4)))
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h245 : IsTightGap (lightTripleGap (a 1) (a 3) (a 4)))
    (h246 : IsTightGap (lightTripleGap (a 1) (a 3) (a 5)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (hH : ¬ (lightTripleGap (a 0) (a 3) (a 4)).PosSemidef)
    (h456 : ¬ (lightTripleGap (a 3) (a 4) (a 5)).PosSemidef)
    (h256 : ¬ (lightTripleGap (a 1) (a 4) (a 5)).PosDef)
    (h346 : ¬ (lightTripleGap (a 2) (a 3) (a 5)).PosDef) :
    1 < ∑ c, s c := by
  have hne : ∀ c, a c ≠ 0 := by
    intro c h0
    have h := hheavy c
    rw [h0, dotProduct_zero] at h
    linarith
  rw [Fin.sum_univ_six] at hpars ⊢
  have hpars' : s 3 • atomMatrix (a 3) + s 0 • atomMatrix (a 0) + s 4 • atomMatrix (a 4)
      + s 2 • atomMatrix (a 2) + s 1 • atomMatrix (a 1) + s 5 • atomMatrix (a 5) = 1 := by
    rw [← hpars]
    abel
  have hb : a 3 ⬝ᵥ (a 0 ⨯₃ a 4) ≠ 0 := by
    intro h0
    apply triple_ne_zero_of_linearIndependent hbasis
    rw [Light8.triple_swap, h0, neg_zero]
  have h := C12.one_lt_weight_sum_of_basis (hs 3) (hs 0) (hs 4) (hs1 3) (hs1 0) (hs1 4) (hs 2)
    (hs 1) (hs 5) (hs1 2) hpars' (hheavy 3) (hheavy 0) (hheavy 4) (hne 2) (hne 1) hb
    (isTightGap_of_eq h134 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h146 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h345 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h245 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h135 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h125 (by simp only [lightTripleGap]; abel)) h156
    (by rw [gap_swap]; exact hH) h456
    (isTightGap_of_eq h235 (by simp only [lightTripleGap]; abel)) h136
    (isTightGap_of_eq h246 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h236 (by simp only [lightTripleGap]; abel))
    (by rw [gap_swap]; exact h256) (by rw [gap_swap]; exact h346)
  linarith

open Light9 LightAtom TightFour in
/-- **THE PIVOT TRIPLE OF THE CLASS 12.C IS A BASIS, THE FORM WITH SIX LABELS (VF3, section 9).**
Six vectors `a 0, …, a 5` of `ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1` with a nonzero
weight `s 5`, and each vector has a square norm above one.  Eight tight triples
`124 125 134 135 146 156 245 345` of the class 12.C, the positive semidefinite gaps of 136, 235
and 236, and the gap of 145 that is not positive semidefinite are sufficient: the atoms
`1, 4, 5` are linearly independent.  So the independence hypothesis of
`Gtz.one_lt_sum_of_c12` is redundant.  Real-only. -/
theorem linearIndependent_of_c12 {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ} (hs5 : s 5 ≠ 0)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hheavy : ∀ c, 1 < a c ⬝ᵥ a c)
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h125 : IsTightGap (lightTripleGap (a 0) (a 1) (a 4)))
    (h134 : IsTightGap (lightTripleGap (a 0) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h136 : (lightTripleGap (a 0) (a 2) (a 5)).PosSemidef)
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h156 : IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (h235 : (lightTripleGap (a 1) (a 2) (a 4)).PosSemidef)
    (h236 : (lightTripleGap (a 1) (a 2) (a 5)).PosSemidef)
    (h245 : IsTightGap (lightTripleGap (a 1) (a 3) (a 4)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (hH : ¬ (lightTripleGap (a 0) (a 3) (a 4)).PosSemidef) :
    LinearIndependent ℝ ![a 0, a 3, a 4] := by
  rw [Fin.sum_univ_six] at hpars
  have hpars' : s 3 • atomMatrix (a 3) + s 0 • atomMatrix (a 0) + s 4 • atomMatrix (a 4)
      + s 2 • atomMatrix (a 2) + s 1 • atomMatrix (a 1) + s 5 • atomMatrix (a 5) = 1 := by
    rw [← hpars]
    abel
  have e235 : lightTripleGap (a 4) (a 2) (a 1) = lightTripleGap (a 1) (a 2) (a 4) := by
    simp only [lightTripleGap]
    abel
  have e236 : lightTripleGap (a 2) (a 1) (a 5) = lightTripleGap (a 1) (a 2) (a 5) := by
    simp only [lightTripleGap]
    abel
  have hb := C12.triple_ne_zero hs5 hpars' (hheavy 3) (hheavy 0) (hheavy 4) (hheavy 2) (hheavy 1)
    (isTightGap_of_eq h134 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h146 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h345 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h245 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h135 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h125 (by simp only [lightTripleGap]; abel)) h156
    (by rw [gap_swap]; exact hH) (by rw [e235]; exact h235) h136 (by rw [e236]; exact h236)
  refine linearIndependent_of_triple_ne_zero ?_
  intro h0
  apply hb
  rw [Light8.triple_swap, h0, neg_zero]

/-! ## The class 12.C: the crux form -/

/-- A configuration of the class 12.C in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the twelve triples `124 125 134 135 136 146 156 235 236 245 246 345` of the
labels in the family.  The pivot labels are `b₁, b₄, b₅`, and the triples `b₁ b₄ b₅` and
`b₄ b₅ b₆` are free. -/
def IsC12Configuration (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₄} ∈ family ∧ {b₁, b₂, b₅} ∈ family ∧ {b₁, b₃, b₄} ∈ family ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧
    {b₁, b₅, b₆} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₅} ∈ family ∧ {b₂, b₄, b₆} ∈ family ∧ {b₃, b₄, b₅} ∈ family

open Light9 LightAtom TightFour in
set_option maxHeartbeats 1600000 in
/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 12.C IN ITS ARGMAX FAMILY (CF8, section 3.4).**
If the triple `b₁ b₄ b₅` is in the family, the labels `b₁, b₂, b₄, b₅` are a tight four-set,
against `Gtz.SixThreeCrux.false_of_isTightFourSet`.  If the triple `b₄ b₅ b₆` is in the family,
the labels `b₁, b₂, b₅, b₄, b₆, b₃` are an L9M2 configuration, against
`Gtz.SixThreeCrux.false_of_light9M2_mem_chartArgmaxFamily`.  If not, the gaps of the scaled atoms
of the two triples are not positive semidefinite, no gap of a crux is positive definite, the
pivot triple is a basis (`Gtz.C12.triple_ne_zero`), and
`Gtz.C12.one_lt_weight_sum_of_basis` gives a weight sum above one, against
`Σ (t_c + v) = 1 + 6 v < 1`.  Real-only. -/
theorem SixThreeCrux.false_of_c12_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsC12Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m124, m125, m134, m135, m136, m146, m156, m235, m236, m245, m246, m345⟩ :=
    hconfig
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
  have d56 : b₅ ≠ b₆ := d 4 5 (by decide)
  have sw23 : ∀ x y z : Fin 6, ({x, z, y} : Finset (Fin 6)) = {x, y, z} := fun x y z => by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have sw12 : ∀ x y z : Fin 6, ({y, x, z} : Finset (Fin 6)) = {x, y, z} := fun x y z => by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have rev : ∀ x y z : Fin 6, ({z, y, x} : Finset (Fin 6)) = {x, y, z} := fun x y z => by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases hH : ({b₁, b₄, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d12, d14, d15, d24, d25, d45, m124, m125, hH, m245⟩
  by_cases h456 : ({b₄, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · have hinj' : Function.Injective ![b₁, b₂, b₅, b₄, b₆, b₃] := by
      have e : (![b₁, b₂, b₅, b₄, b₆, b₃] : Fin 6 → Fin 6)
          = ![b₁, b₂, b₃, b₄, b₅, b₆] ∘ ![0, 1, 4, 3, 5, 2] := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact hinj.comp (by decide)
    exact crux.false_of_light9M2_mem_chartArgmaxFamily
      ⟨hinj', m125, m124, by rw [sw23]; exact m245, m156, m146, by rw [sw12]; exact h456,
        by rw [sw23]; exact m135, by rw [sw23]; exact m134, by rw [rev]; exact m345,
        by rw [sw23]; exact m235, m246⟩
  · obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
    have hvneg := crux.hasNegativeChartValue
    have hpos : ∀ c, 0 < crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) :=
      fun c => crux.weight_add_value_pos hdata c
    have hlt : ∀ c, crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) < 1 := by
      intro c
      have h1 : crux.design.weight c ≤ ∑ c', crux.design.weight c' :=
        Finset.single_le_sum (fun i _ => (crux.design.weight_pos i).le) (Finset.mem_univ c)
      rw [crux.design.weight_sum_one] at h1
      linarith
    have hheavy := crux.one_lt_cruxScaledAtom_dot
    have hne : ∀ c, cruxScaledAtom crux c ≠ 0 := by
      intro c h0
      have h := hheavy c
      rw [h0, dotProduct_zero] at h
      linarith
    -- the tight triples of the scaled atoms
    have t12a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d13 d14 d34 m134)
      (show _ = lightTripleGap (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₁)
        (cruxScaledAtom crux b₃) by simp only [lightTripleGap]; abel)
    have t12b := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
      (show _ = lightTripleGap (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₁)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have t12c := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146)
      (show _ = lightTripleGap (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₁)
        (cruxScaledAtom crux b₆) by simp only [lightTripleGap]; abel)
    have t13a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)
      (show _ = lightTripleGap (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₅)
        (cruxScaledAtom crux b₃) by simp only [lightTripleGap]; abel)
    have t13b := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245)
      (show _ = lightTripleGap (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₅)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have t23a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
      (show _ = lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₅)
        (cruxScaledAtom crux b₃) by simp only [lightTripleGap]; abel)
    have t23b := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d12 d15 d25 m125)
      (show _ = lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₅)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have t23c := crux.isTightGap_cruxScaledAtom d15 d16 d56 m156
    have hHgap := crux.not_posSemidef_cruxScaledGap_of_notMem d14.symm d45 d15
      (by rw [sw12]; exact hH)
    have hfree := crux.not_posSemidef_cruxScaledGap_of_notMem d45 d46 d56 h456
    have hm3 := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d23 d25 d35 m235)
      (show _ = lightTripleGap (cruxScaledAtom crux b₅) (cruxScaledAtom crux b₃)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have hm2 := crux.isTightGap_cruxScaledAtom d13 d16 d36 m136
    have hm1 := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d24 d26 d46 m246)
      (show _ = lightTripleGap (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₂)
        (cruxScaledAtom crux b₆) by simp only [lightTripleGap]; abel)
    have hX := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
      (show _ = lightTripleGap (cruxScaledAtom crux b₃) (cruxScaledAtom crux b₂)
        (cruxScaledAtom crux b₆) by simp only [lightTripleGap]; abel)
    have ho3 := crux.not_posDef_cruxScaledGap d25.symm d56 d26
    have ho1 := crux.not_posDef_cruxScaledGap d34.symm d46 d36
    -- the Parseval identity and the weight sum in the sequence of the labels
    have hP := crux.sum_smul_atomMatrix_cruxScaledAtom
    rw [sum_six_labels hinj] at hP
    have hW := crux.sum_weight_add_value
    rw [sum_six_labels hinj] at hW
    have hpars : (crux.design.weight b₄ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₄)
        + (crux.design.weight b₁ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₁)
        + (crux.design.weight b₅ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₅)
        + (crux.design.weight b₃ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₃)
        + (crux.design.weight b₂ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₂)
        + (crux.design.weight b₆ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₆) = 1 := by
      rw [← hP]
      abel
    -- the three pivot atoms are a basis
    have hbasis := C12.triple_ne_zero (hpos b₆).ne' hpars (hheavy b₄) (hheavy b₁) (hheavy b₅)
      (hheavy b₃) (hheavy b₂) t12a t12b t12c t13a t13b t23a t23b t23c hHgap hm3.1 hm2.1 hX.1
    have h := C12.one_lt_weight_sum_of_basis (hpos b₄) (hpos b₁) (hpos b₅) (hlt b₄) (hlt b₁)
      (hlt b₅) (hpos b₃) (hpos b₂) (hpos b₆) (hlt b₃) hpars (hheavy b₄) (hheavy b₁) (hheavy b₅)
      (hne b₃) (hne b₂) hbasis t12a t12b t12c t13a t13b t23a t23b t23c hHgap hfree hm3 hm2 hm1 hX
      ho3 ho1
    linarith

/-- **NO CONFIGURATION OF THE CLASS 12.C IN THE COMPLEMENT IMAGE.**  The complements of the argmax
triples of a crux do not contain a configuration of the class 12.C.  This is
`Gtz.SixThreeCrux.false_of_c12_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_c12_compl (crux : SixThreeCrux) {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsC12Configuration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsC12Configuration family b₁ b₂ b₃ b₄ b₅ b₆)
    (fun other hother => other.false_of_c12_mem_chartArgmaxFamily hother) hconfig

namespace H12

/-- The cross block of the class 12.H.  The free reading `e` is at the place (2, 2). -/
def crossH (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 1; 1, e, 1; 1, 1, -1]

/-- The cofactor matrix of the cross block of the class 12.H. -/
def cofH (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![-e - 1, 2, -e + 1; 2, 0, 2; -e + 1, 2, -e - 1]

/-- The cross block times the transpose of its cofactor matrix is the determinant `4`. -/
theorem crossH_mul_cofH_transpose (e : ℝ) :
    crossH e * (cofH e)ᵀ = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossH, cofH, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The transpose of the cofactor matrix times the cross block is the determinant `4`. -/
theorem cofH_transpose_mul_crossH (e : ℝ) :
    (cofH e)ᵀ * crossH e = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossH, cofH, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **The nine completion equations.**  The symmetric matrices `X` and `Z` have the entries
`l₃, l₂, l₁` and `m₃, m₂, m₁` off the diagonal and the diagonals `x` and `z`.  The equations are the
nine entries of `X cof(G) Z = det(G) G` for the cross block `G` of the class 12.H.  The entry
`(i, j)` is a bilinear relation of `xᵢ` and `zⱼ`. -/
def IsCompletion (l1 l2 l3 m1 m2 m3 e x1 x2 x3 z1 z2 z3 : ℝ) : Prop :=
  (-e - 1) * x1 * z1 + (-m2*e + m2 + 2*m3) * x1 + (-l2*e + l2 + 2*l3) * z1 + (-l2*m2*e - l2*m2
      + 2*l2*m3 + 2*l3*m2 + 4) = 0 ∧
  (2) * x1 * z2 + (-m1*e + m1 - m3*e - m3) * x1 + (2*l2) * z2 + (-l2*m1*e - l2*m1 - l2*m3*e
      + l2*m3 + 2*l3*m1 + 2*l3*m3 - 4) = 0 ∧
  (-e + 1) * x1 * z3 + (2*m1 - m2*e - m2) * x1 + (-l2*e - l2 + 2*l3) * z3 + (2*l2*m1 - l2*m2*e
      + l2*m2 + 2*l3*m2 - 4) = 0 ∧
  (2) * x2 * z1 + (2*m2) * x2 + (-l1*e + l1 - l3*e - l3) * z1 + (-l1*m2*e - l1*m2 + 2*l1*m3
      - l3*m2*e + l3*m2 + 2*l3*m3 - 4) = 0 ∧
  (0) * x2 * z2 + (2*m1 + 2*m3) * x2 + (2*l1 + 2*l3) * z2 + (-l1*m1*e - l1*m1 - l1*m3*e + l1*m3
      - l3*m1*e + l3*m1 - l3*m3*e - l3*m3 - 4*e) = 0 ∧
  (2) * x2 * z3 + (2*m2) * x2 + (-l1*e - l1 - l3*e + l3) * z3 + (2*l1*m1 - l1*m2*e + l1*m2
      + 2*l3*m1 - l3*m2*e - l3*m2 - 4) = 0 ∧
  (-e + 1) * x3 * z1 + (-m2*e - m2 + 2*m3) * x3 + (2*l1 - l2*e - l2) * z1 + (2*l1*m2 - l2*m2*e
      + l2*m2 + 2*l2*m3 - 4) = 0 ∧
  (2) * x3 * z2 + (-m1*e - m1 - m3*e + m3) * x3 + (2*l2) * z2 + (2*l1*m1 + 2*l1*m3 - l2*m1*e
      + l2*m1 - l2*m3*e - l2*m3 - 4) = 0 ∧
  (-e - 1) * x3 * z3 + (2*m1 - m2*e + m2) * x3 + (2*l1 - l2*e + l2) * z3 + (2*l1*m2 + 2*l2*m1
      - l2*m2*e - l2*m2 + 4) = 0

/-- **The scalar form of a completion.**  The matrix identity `X cof(G) Z = det(G) G` gives the nine
completion equations. -/
theorem isCompletion_of_matrix {l1 l2 l3 m1 m2 m3 e x1 x2 x3 z1 z2 z3 : ℝ}
    (h : !![x1, l3, l2; l3, x2, l1; l2, l1, x3] * cofH e
        * !![z1, m3, m2; m3, z2, m1; m2, m1, z3] = (4 : ℝ) • crossH e) :
    IsCompletion l1 l2 l3 m1 m2 m3 e x1 x2 x3 z1 z2 z3 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h12 := congrFun (congrFun h 1) 2
  have h20 := congrFun (congrFun h 2) 0
  have h21 := congrFun (congrFun h 2) 1
  have h22 := congrFun (congrFun h 2) 2
  simp [crossH, cofH, Matrix.mul_apply, Fin.sum_univ_three] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h00
  · linear_combination h01
  · linear_combination h02
  · linear_combination h10
  · linear_combination h11
  · linear_combination h12
  · linear_combination h20
  · linear_combination h21
  · linear_combination h22

namespace SheetH

/-- The nine completion equations on the stratum of the class 12.H, without denominators. -/
def IsPolyCompletion (r1 r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ) : Prop :=
  (r2*r3*m - r2*r3) * x1 * z1 + (-2*r2^2*r3*m - 2*r2*r3^2 - r2*r3*m - r2*r3) * x1 + (-r2*r3*m
      - r2*r3 - 2*r2*m - 2*r3*m) * z1 + (2*r2^2*r3*m + 4*r2^2*m + 2*r2*r3^2 + 5*r2*r3*m - r2*r3
      + 2*r2*m + 4*r3^2 + 2*r3*m) = 0 ∧
  (r2*r3) * x1 * z2 + (-2*r1*r2*r3*m - 2*r2*r3^2*m + 2*r2*r3^2 - 2*r2*r3*m + r2*r3) * x1 + (-r2*r3
      - 2*r3) * z2 + (2*r1*r2*r3*m + 4*r1*r2*m + 4*r1*r3*m - 4*r1*r3 + 2*r2*r3^2*m + 2*r2*r3^2
      + 6*r2*r3*m - r2*r3 + 4*r2*m + 4*r3^2*m + 4*r3*m - 2*r3) = 0 ∧
  (r2*r3*m) * x1 * z3 + (-2*r1*r2*r3 - 2*r2^2*r3*m + 2*r2^2*r3 - r2*r3*m) * x1 + (-r2*r3*m
      - 2*r2*m - 2*r3*m + 2*r3) * z3 + (2*r1*r2*r3 + 4*r1*r3 + 2*r2^2*r3*m + 2*r2^2*r3 + 4*r2^2*m
      + 5*r2*r3*m + 2*r2*m + 2*r3*m + 2*r3) = 0 ∧
  (r1*r3) * x2 * z1 + (-2*r1*r2*r3 - r1*r3) * x2 + (-2*r1*r3*m + r1*r3 - 2*r1*m^2 + 2*r1*m
      - 2*r3*m^2) * z1 + (4*r1*r2*r3*m - 2*r1*r2*r3 + 4*r1*r2*m^2 + 4*r1*r3^2 + 6*r1*r3*m - r1*r3
      + 2*r1*m^2 + 2*r1*m + 4*r2*r3*m^2 - 4*r2*r3*m + 4*r3^2*m + 2*r3*m^2) = 0 ∧
  (0) * x2 * z2 + (-r1^2*r3 - r1*r3^2 - r1*r3) * x2 + (-r1*r3 - r1*m - r3*m) * z2 + (2*r1^2*r3*m
      - r1^2*r3 + 2*r1^2*m^2 + 2*r1*r3^2*m - r1*r3^2 + 4*r1*r3*m^2 - 2*r1*r3 + 2*r1*m^2 - r1*m
      + 2*r3^2*m^2 + 2*r3*m^2 - r3*m) = 0 ∧
  (r1*r3) * x2 * z3 + (-2*r1*r2*r3 - r1*r3) * x2 + (-2*r1*r3*m + r1*r3 - 2*r1*m^2 - 2*r3*m^2
      + 2*r3*m) * z3 + (4*r1^2*r3 + 4*r1^2*m + 4*r1*r2*r3*m - 2*r1*r2*r3 + 4*r1*r2*m^2 - 4*r1*r2*m
      + 6*r1*r3*m - r1*r3 + 2*r1*m^2 + 4*r2*r3*m^2 + 2*r3*m^2 + 2*r3*m) = 0 ∧
  (r1*r2*m) * x3 * z1 + (-2*r1*r2^2*m + 2*r1*r2^2 - 2*r1*r2*r3 - r1*r2*m) * x3 + (-r1*r2*m
      - 2*r1*m + 2*r1 - 2*r2*m) * z1 + (2*r1*r2^2*m + 2*r1*r2^2 + 2*r1*r2*r3 + 5*r1*r2*m + 4*r1*r3
      + 2*r1*m + 2*r1 + 4*r2^2*m + 2*r2*m) = 0 ∧
  (r1*r2) * x3 * z2 + (-2*r1^2*r2*m + 2*r1^2*r2 - 2*r1*r2*r3*m - 2*r1*r2*m + r1*r2) * x3 + (-r1*r2
      - 2*r1) * z2 + (2*r1^2*r2*m + 2*r1^2*r2 + 4*r1^2*m + 2*r1*r2*r3*m + 6*r1*r2*m - r1*r2
      + 4*r1*r3*m - 4*r1*r3 + 4*r1*m - 2*r1 + 4*r2*r3*m + 4*r2*m) = 0 ∧
  (r1*r2*m - r1*r2) * x3 * z3 + (-2*r1^2*r2 - 2*r1*r2^2*m - r1*r2*m - r1*r2) * x3 + (-r1*r2*m
      - r1*r2 - 2*r1*m - 2*r2*m) * z3 + (2*r1^2*r2 + 4*r1^2 + 2*r1*r2^2*m + 5*r1*r2*m - r1*r2
      + 2*r1*m + 4*r2^2*m + 2*r2*m) = 0

/-- A completion on the stratum of the class 12.H satisfies the equations without denominators. -/
theorem isPolyCompletion {r1 r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ}
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0)
    (h : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 * m / r3)
      (-1 - 2 * r1) (-1 - 2 * r2) (-1 - 2 * r3) (1 - 2 * m)
      x1 x2 x3 z1 z2 z3) :
    IsPolyCompletion r1 r2 r3 m x1 x2 x3 z1 z2 z3 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) (r2 * r3 / 2) * e11
    field_simp
    ring
  · linear_combination (norm := skip) (r2 * r3 / 2) * e12
    field_simp
    ring
  · linear_combination (norm := skip) (r2 * r3 / 2) * e13
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r3 / 2) * e21
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r3 / 4) * e22
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r3 / 2) * e23
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 2) * e31
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 2) * e32
    field_simp
    ring
  · linear_combination (norm := skip) (r1 * r2 / 2) * e33
    field_simp
    ring

/-- The first coefficient of the quadratic of the place `h1` on the stratum of the class 12.H. -/
def ah1 (r1 r2 r3 m : ℝ) : ℝ :=
  r1^2*r2^3*r3^2*m + r1^2*r2^2*r3^3 + r1^2*r2^2*r3^2*m + r1*r2^3*r3^3*m - r1*r2^3*r3^3
    + 2*r1*r2^3*r3^2*m^2 + 2*r1*r2^2*r3^3*m + r1*r2^2*r3^2*m^2 + r1*r2^2*r3^2*m + 2*r2^3*r3^3*m^2
    - 2*r2^3*r3^3*m + 2*r2^3*r3^2*m^2 - r2^3*r3^2*m + r2^2*r3^3*m^2 + r2^2*r3^2*m^2

/-- The middle coefficient of the quadratic of the place `h1` on the stratum of the class 12.H. -/
def bh1 (r1 r2 r3 m : ℝ) : ℝ :=
  2*r1^2*r2^3*r3*m^2 - 2*r1^2*r2^3*r3*m + 2*r1^2*r2^2*r3^2 + 4*r1^2*r2^2*r3*m^2 + 2*r1^2*r2*r3^2*m
    + 2*r1^2*r2*r3^2 + 2*r1^2*r2*r3*m^2 + 2*r1^2*r2*r3*m - 2*r1*r2^3*r3^3 - 4*r1*r2^3*r3^2*m
    - 2*r1*r2^3*r3*m^2 - 2*r1*r2^3*r3*m - 2*r1*r2^2*r3^3*m - 2*r1*r2^2*r3^3 - 2*r1*r2^2*r3^2*m^2
    - 2*r1*r2^2*r3^2*m + 2*r1*r2^2*r3*m^2 - 2*r1*r2^2*r3*m - 2*r1*r2*r3^3*m - 2*r1*r2*r3^3
    + 2*r1*r2*r3*m^2 - 2*r2^3*r3^3*m^2 - 2*r2^3*r3^3*m - 6*r2^3*r3^2*m^2 - 4*r2^3*r3*m^2
    - 6*r2^2*r3^3*m^2 - 8*r2^2*r3^2*m^2 + 2*r2^2*r3^2*m - 2*r2^2*r3*m^2 - 2*r2*r3^3*m^2
    - 2*r2*r3^3*m - 2*r2*r3^2*m^2

/-- The last coefficient of the quadratic of the place `h1` on the stratum of the class 12.H. -/
def ch1 (r1 r2 r3 m : ℝ) : ℝ :=
  -r1^2*r2^3*r3^2*m - 2*r1^2*r2^3*r3*m^2 - 2*r1^2*r2^3*r3*m - 4*r1^2*r2^3*m^2 - r1^2*r2^2*r3^3
    - 5*r1^2*r2^2*r3^2*m + 2*r1^2*r2^2*r3^2 - 8*r1^2*r2^2*r3*m^2 - 8*r1^2*r2^2*m^2
    - 4*r1^2*r2*r3^3 - 10*r1^2*r2*r3^2*m + 2*r1^2*r2*r3^2 - 10*r1^2*r2*r3*m^2 + 2*r1^2*r2*r3*m
    - 4*r1^2*r2*m^2 - 4*r1^2*r3^3 - 8*r1^2*r3^2*m - 4*r1^2*r3*m^2 - r1*r2^3*r3^3*m - r1*r2^3*r3^3
    - 2*r1*r2^3*r3^2*m^2 - 4*r1*r2^3*r3^2*m - 6*r1*r2^3*r3*m^2 - 2*r1*r2^3*r3*m - 4*r1*r2^3*m^2
    - 4*r1*r2^2*r3^3*m - 2*r1*r2^2*r3^3 - 7*r1*r2^2*r3^2*m^2 - 7*r1*r2^2*r3^2*m
    - 14*r1*r2^2*r3*m^2 - 2*r1*r2^2*r3*m - 8*r1*r2^2*m^2 - 6*r1*r2*r3^3*m - 2*r1*r2*r3^3
    - 8*r1*r2*r3^2*m^2 - 8*r1*r2*r3^2*m - 14*r1*r2*r3*m^2 - 4*r1*r2*m^2 - 4*r1*r3^3*m
    - 4*r1*r3^2*m^2 - 4*r1*r3^2*m - 4*r1*r3*m^2 + r2^3*r3^2*m + r2^2*r3^3*m^2 + 3*r2^2*r3^2*m^2
    + 2*r2^2*r3^2*m + 2*r2^2*r3*m^2 + 2*r2*r3^3*m^2 - 2*r2*r3^3*m + 2*r2*r3^2*m^2

/-- **The quadratic of the place `h1` on the stratum of the class 12.H.**  The diagonal entry `x1`
of a completion is a root.  The 4-cycle of the places `h1`, `x1`, `h2`, `x2` gives it. -/
theorem place_h1 {r1 r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : r1 ≠ 0) (hr3 : r3 ≠ 0)
    (h : IsPolyCompletion r1 r2 r3 m x1 x2 x3 z1 z2 z3) :
    ah1 r1 r2 r3 m * x1 ^ 2 + bh1 r1 r2 r3 m * x1 + ch1 r1 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 z1 z2 e11 e21 e22 e12
  have hk : (4 * r1 * r3^2)
      * (ah1 r1 r2 r3 m * x1 ^ 2 + bh1 r1 r2 r3 m * x1 + ch1 r1 r2 r3 m) = 0 := by
    unfold ah1 bh1 ch1
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h1` on the stratum of the class 12.H is positive for
`m ≥ 1`.  With `m = 1 + t` each coefficient of the polynomial is positive. -/
theorem ah1_pos {r1 r2 r3 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 1 ≤ m) :
    0 < ah1 r1 r2 r3 m := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = m - 1 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    linarith
  have e : ah1 r1 r2 r3 m
      = r1^2*r2^3*r3^2*t + r1^2*r2^3*r3^2 + r1^2*r2^2*r3^3 + r1^2*r2^2*r3^2*t + r1^2*r2^2*r3^2
        + r1*r2^3*r3^3*t + 2*r1*r2^3*r3^2*t^2 + 4*r1*r2^3*r3^2*t + 2*r1*r2^3*r3^2
        + 2*r1*r2^2*r3^3*t + 2*r1*r2^2*r3^3 + r1*r2^2*r3^2*t^2 + 3*r1*r2^2*r3^2*t + 2*r1*r2^2*r3^2
        + 2*r2^3*r3^3*t^2 + 2*r2^3*r3^3*t + 2*r2^3*r3^2*t^2 + 3*r2^3*r3^2*t + r2^3*r3^2
        + r2^2*r3^3*t^2 + 2*r2^2*r3^3*t + r2^2*r3^3 + r2^2*r3^2*t^2 + 2*r2^2*r3^2*t
        + r2^2*r3^2 := by
    rw [ht]
    unfold ah1
    ring
  rw [e]
  positivity

/-- The first coefficient of the quadratic of the place `h2` on the stratum of the class 12.H. -/
def ah2 (r1 r2 r3 _m : ℝ) : ℝ :=
  r1^2 * r3^2 * (r2 + 1)^2 * (r1 + r3 + 1)

/-- The middle coefficient of the quadratic of the place `h2` on the stratum of the class 12.H. -/
def bh2 (r1 r2 r3 m : ℝ) : ℝ :=
  -2*r1^3*r2^2*r3^2*m + 2*r1^3*r2^2*r3^2 - 2*r1^3*r2^2*r3*m^2 + 2*r1^3*r2^2*r3*m - 2*r1^3*r2*r3^3
    - 6*r1^3*r2*r3^2*m + 2*r1^3*r2*r3^2 - 4*r1^3*r2*r3*m^2 - 4*r1^3*r3^3 - 6*r1^3*r3^2*m
    - 2*r1^3*r3*m^2 - 2*r1^3*r3*m - 2*r1^2*r2^2*r3^3*m + 2*r1^2*r2^2*r3^3 - 4*r1^2*r2^2*r3^2*m^2
    + 4*r1^2*r2^2*r3^2*m + 2*r1^2*r2^2*r3^2 + 2*r1^2*r2^2*r3*m^2 + 2*r1^2*r2^2*r3*m
    - 6*r1^2*r2*r3^3*m + 2*r1^2*r2*r3^3 - 8*r1^2*r2*r3^2*m^2 + 4*r1^2*r2*r3^2 - 2*r1^2*r2*r3*m^2
    + 2*r1^2*r2*r3*m - 6*r1^2*r3^3*m - 4*r1^2*r3^2*m^2 - 4*r1^2*r3^2*m + 2*r1^2*r3^2
    - 2*r1^2*r3*m^2 - 2*r1*r2^2*r3^3*m^2 + 2*r1*r2^2*r3^3*m + 2*r1*r2^2*r3^2*m^2
    + 2*r1*r2^2*r3^2*m + 4*r1*r2^2*r3*m^2 - 4*r1*r2*r3^3*m^2 - 2*r1*r2*r3^2*m^2 + 2*r1*r2*r3^2*m
    + 2*r1*r2*r3*m^2 - 2*r1*r3^3*m^2 - 2*r1*r3^3*m - 2*r1*r3^2*m^2

/-- The last coefficient of the quadratic of the place `h2` on the stratum of the class 12.H. -/
def ch2 (r1 r2 r3 m : ℝ) : ℝ :=
  -2*r1^3*r2^2*r3^2*m + r1^3*r2^2*r3^2 - 6*r1^3*r2^2*r3*m^2 + 2*r1^3*r2^2*r3*m - 4*r1^3*r2^2*m^3
    - 2*r1^3*r2*r3^3 - 6*r1^3*r2*r3^2*m - 8*r1^3*r2*r3*m^2 - 4*r1^3*r2*m^3 + 2*r1^3*r3^2*m
    - r1^3*r3^2 + 2*r1^3*r3*m^2 - 2*r1^3*r3*m - 2*r1^2*r2^2*r3^3*m + r1^2*r2^2*r3^3
    - 8*r1^2*r2^2*r3^2*m^2 + 4*r1^2*r2^2*r3^2*m + r1^2*r2^2*r3^2 - 16*r1^2*r2^2*r3*m^3
    + 6*r1^2*r2^2*r3*m^2 + 2*r1^2*r2^2*r3*m - 8*r1^2*r2^2*m^4 - 6*r1^2*r2*r3^3*m
    - 8*r1^2*r2*r3^2*m^2 - 8*r1^2*r2*r3^2*m + 2*r1^2*r2*r3^2 - 8*r1^2*r2*r3*m^3
    - 10*r1^2*r2*r3*m^2 + 2*r1^2*r2*r3*m - 4*r1^2*r2*m^4 - 4*r1^2*r2*m^3 + 2*r1^2*r3^3*m
    - r1^2*r3^3 + 8*r1^2*r3^2*m^2 - 4*r1^2*r3^2*m + r1^2*r3^2 + 4*r1^2*r3*m^3 - 2*r1^2*r3*m^2
    - 6*r1*r2^2*r3^3*m^2 + 2*r1*r2^2*r3^3*m - 16*r1*r2^2*r3^2*m^3 + 6*r1*r2^2*r3^2*m^2
    + 2*r1*r2^2*r3^2*m - 16*r1*r2^2*r3*m^4 + 8*r1*r2^2*r3*m^2 - 8*r1*r2^2*m^4 + 4*r1*r2^2*m^3
    - 8*r1*r2*r3^3*m^2 - 8*r1*r2*r3^2*m^3 - 10*r1*r2*r3^2*m^2 + 2*r1*r2*r3^2*m - 8*r1*r2*r3*m^4
    - 8*r1*r2*r3*m^3 + 2*r1*r2*r3*m^2 - 4*r1*r2*m^4 + 2*r1*r3^3*m^2 - 2*r1*r3^3*m + 4*r1*r3^2*m^3
    - 2*r1*r3^2*m^2 - 4*r2^2*r3^3*m^3 - 8*r2^2*r3^2*m^4 - 8*r2^2*r3*m^4 + 4*r2^2*r3*m^3
    - 4*r2*r3^3*m^3 - 4*r2*r3^2*m^4 - 4*r2*r3^2*m^3 - 4*r2*r3*m^4

/-- **The quadratic of the place `h2` on the stratum of the class 12.H.**  The diagonal entry `x2`
of a completion is a root.  The 4-cycle of the places `h2`, `x1`, `h1`, `x2` gives it. -/
theorem place_h2 {r1 r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0)
    (h : IsPolyCompletion r1 r2 r3 m x1 x2 x3 z1 z2 z3) :
    ah2 r1 r2 r3 m * x2 ^ 2 + bh2 r1 r2 r3 m * x2 + ch2 r1 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x2 x1 z1 z2 e21 e11 e12 e22
  have hk : (4 * r2 * r3^2)
      * (ah2 r1 r2 r3 m * x2 ^ 2 + bh2 r1 r2 r3 m * x2 + ch2 r1 r2 r3 m) = 0 := by
    unfold ah2 bh2 ch2
    linear_combination hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h2` on the stratum of the class 12.H is positive. -/
theorem ah2_pos {r1 r2 r3 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) :
    0 < ah2 r1 r2 r3 m := by
  unfold ah2
  positivity

/-- The first coefficient of the quadratic of the place `h3` on the stratum of the class 12.H. -/
def ah3 (r1 r2 r3 m : ℝ) : ℝ :=
  r1^3*r2^3*r3*m - r1^3*r2^3*r3 + 2*r1^3*r2^3*m^2 - 2*r1^3*r2^3*m + r1^3*r2^2*r3^2
    + 2*r1^3*r2^2*r3*m + r1^3*r2^2*m^2 + r1^2*r2^3*r3^2*m + 2*r1^2*r2^3*r3*m^2 + 2*r1^2*r2^3*m^2
    - r1^2*r2^3*m + r1^2*r2^2*r3^2*m + r1^2*r2^2*r3*m^2 + r1^2*r2^2*r3*m + r1^2*r2^2*m^2

/-- The middle coefficient of the quadratic of the place `h3` on the stratum of the class 12.H. -/
def bh3 (r1 r2 r3 m : ℝ) : ℝ :=
  -2*r1^3*r2^3*r3 - 2*r1^3*r2^3*m^2 - 2*r1^3*r2^3*m - 2*r1^3*r2^2*r3*m - 2*r1^3*r2^2*r3
    - 6*r1^3*r2^2*m^2 - 2*r1^3*r2*r3*m - 2*r1^3*r2*r3 - 2*r1^3*r2*m^2 - 2*r1^3*r2*m
    - 4*r1^2*r2^3*r3*m - 6*r1^2*r2^3*m^2 + 2*r1^2*r2^2*r3^2 - 2*r1^2*r2^2*r3*m^2
    - 2*r1^2*r2^2*r3*m - 8*r1^2*r2^2*m^2 + 2*r1^2*r2^2*m + 2*r1^2*r2*r3^2*m + 2*r1^2*r2*r3^2
    - 2*r1^2*r2*m^2 + 2*r1*r2^3*r3^2*m^2 - 2*r1*r2^3*r3^2*m - 2*r1*r2^3*r3*m^2 - 2*r1*r2^3*r3*m
    - 4*r1*r2^3*m^2 + 4*r1*r2^2*r3^2*m^2 + 2*r1*r2^2*r3*m^2 - 2*r1*r2^2*r3*m - 2*r1*r2^2*m^2
    + 2*r1*r2*r3^2*m^2 + 2*r1*r2*r3^2*m + 2*r1*r2*r3*m^2

/-- The last coefficient of the quadratic of the place `h3` on the stratum of the class 12.H. -/
def ch3 (r1 r2 r3 m : ℝ) : ℝ :=
  -r1^3*r2^3*r3*m - r1^3*r2^3*r3 - r1^3*r2^2*r3^2 - 4*r1^3*r2^2*r3*m - 2*r1^3*r2^2*r3
    + r1^3*r2^2*m^2 - 4*r1^3*r2*r3^2 - 6*r1^3*r2*r3*m - 2*r1^3*r2*r3 + 2*r1^3*r2*m^2 - 2*r1^3*r2*m
    - 4*r1^3*r3^2 - 4*r1^3*r3*m - r1^2*r2^3*r3^2*m - 2*r1^2*r2^3*r3*m^2 - 4*r1^2*r2^3*r3*m
    + r1^2*r2^3*m - 5*r1^2*r2^2*r3^2*m + 2*r1^2*r2^2*r3^2 - 7*r1^2*r2^2*r3*m^2 - 7*r1^2*r2^2*r3*m
    + 3*r1^2*r2^2*m^2 + 2*r1^2*r2^2*m - 10*r1^2*r2*r3^2*m + 2*r1^2*r2*r3^2 - 8*r1^2*r2*r3*m^2
    - 8*r1^2*r2*r3*m + 2*r1^2*r2*m^2 - 8*r1^2*r3^2*m - 4*r1^2*r3*m^2 - 4*r1^2*r3*m
    - 2*r1*r2^3*r3^2*m^2 - 2*r1*r2^3*r3^2*m - 6*r1*r2^3*r3*m^2 - 2*r1*r2^3*r3*m
    - 8*r1*r2^2*r3^2*m^2 - 14*r1*r2^2*r3*m^2 - 2*r1*r2^2*r3*m + 2*r1*r2^2*m^2 - 10*r1*r2*r3^2*m^2
    + 2*r1*r2*r3^2*m - 14*r1*r2*r3*m^2 - 4*r1*r3^2*m^2 - 4*r1*r3*m^2 - 4*r2^3*r3^2*m^2
    - 4*r2^3*r3*m^2 - 8*r2^2*r3^2*m^2 - 8*r2^2*r3*m^2 - 4*r2*r3^2*m^2 - 4*r2*r3*m^2

/-- **The quadratic of the place `h3` on the stratum of the class 12.H.**  The diagonal entry `x3`
of a completion is a root.  The 4-cycle of the places `h3`, `x1`, `h1`, `x2` gives it. -/
theorem place_h3 {r1 r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0)
    (h : IsPolyCompletion r1 r2 r3 m x1 x2 x3 z1 z2 z3) :
    ah3 r1 r2 r3 m * x3 ^ 2 + bh3 r1 r2 r3 m * x3 + ch3 r1 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x3 x1 z1 z2 e31 e11 e12 e32
  have hk : (8 * r3 * r2^2)
      * (ah3 r1 r2 r3 m * x3 ^ 2 + bh3 r1 r2 r3 m * x3 + ch3 r1 r2 r3 m) = 0 := by
    unfold ah3 bh3 ch3
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `h3` on the stratum of the class 12.H is positive for
`m ≥ 1`.  With `m = 1 + t` each coefficient of the polynomial is positive. -/
theorem ah3_pos {r1 r2 r3 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 1 ≤ m) :
    0 < ah3 r1 r2 r3 m := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = m - 1 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    linarith
  have e : ah3 r1 r2 r3 m
      = r1^3*r2^3*r3*t + 2*r1^3*r2^3*t^2 + 2*r1^3*r2^3*t + r1^3*r2^2*r3^2 + 2*r1^3*r2^2*r3*t
        + 2*r1^3*r2^2*r3 + r1^3*r2^2*t^2 + 2*r1^3*r2^2*t + r1^3*r2^2 + r1^2*r2^3*r3^2*t
        + r1^2*r2^3*r3^2 + 2*r1^2*r2^3*r3*t^2 + 4*r1^2*r2^3*r3*t + 2*r1^2*r2^3*r3
        + 2*r1^2*r2^3*t^2 + 3*r1^2*r2^3*t + r1^2*r2^3 + r1^2*r2^2*r3^2*t + r1^2*r2^2*r3^2
        + r1^2*r2^2*r3*t^2 + 3*r1^2*r2^2*r3*t + 2*r1^2*r2^2*r3 + r1^2*r2^2*t^2 + 2*r1^2*r2^2*t
        + r1^2*r2^2 := by
    rw [ht]
    unfold ah3
    ring
  rw [e]
  positivity

/-- The first coefficient of the quadratic of the place `x1` on the stratum of the class 12.H. -/
def ax1 (r1 r2 r3 m : ℝ) : ℝ :=
  r1^2*r2*r3*m + r1^2*r2*m^2 + 2*r1^2*r3*m - r1^2*r3 + 2*r1^2*m^2 - 2*r1^2*m + r1*r2*r3*m^2
    + r1*r2*r3*m + 2*r1*r2*m^2 + 2*r1*r3*m^2 + r1*m^2 - r1*m + r2*r3*m^2 + r2*m^2 + r3*m^2

/-- The middle coefficient of the quadratic of the place `x1` on the stratum of the class 12.H. -/
def bx1 (r1 r2 r3 m : ℝ) : ℝ :=
  -2*r1^2*r2^2*r3*m - 2*r1^2*r2^2*m^2 - 2*r1^2*r2^2*m - 2*r1^2*r2*r3^2 - 8*r1^2*r2*r3*m
    + 2*r1^2*r2*r3 - 6*r1^2*r2*m^2 - 4*r1^2*r3^2 - 6*r1^2*r3*m - 2*r1^2*m^2 - 2*r1^2*m
    + 2*r1*r2^2*r3^2*m - 2*r1*r2^2*m^2 - 2*r1*r2^2*m + 2*r1*r2*r3^2*m - 2*r1*r2*r3^2
    - 2*r1*r2*r3*m^2 - 2*r1*r2*r3*m - 2*r1*r2*m^2 - 2*r1*r2*m - 2*r1*r3^2*m - 2*r1*r3^2
    - 4*r1*r3*m - 2*r1*m + 2*r2^2*r3^2*m^2 + 2*r2^2*r3^2*m + 2*r2^2*r3*m^2 + 2*r2^2*r3*m
    + 4*r2*r3^2*m^2 + 2*r2*r3*m + 2*r3^2*m^2 - 2*r3^2*m

/-- The last coefficient of the quadratic of the place `x1` on the stratum of the class 12.H. -/
def cx1 (r1 r2 r3 m : ℝ) : ℝ :=
  2*r1^2*r2^2*r3*m + 2*r1^2*r2^2*m^2 - 2*r1^2*r2^2*m + 2*r1^2*r2*r3^2 + 3*r1^2*r2*r3*m
    + 2*r1^2*r2*r3 + r1^2*r2*m^2 + r1^2*r3 - 4*r1*r2^3*r3^2*m - 4*r1*r2^3*r3*m^2 - 4*r1*r2^3*r3*m
    - 4*r1*r2^3*m^2 - 4*r1*r2^2*r3^3 - 14*r1*r2^2*r3^2*m - 8*r1*r2^2*r3*m^2 - 8*r1*r2^2*r3*m
    - 6*r1*r2^2*m^2 - 2*r1*r2^2*m - 8*r1*r2*r3^3 - 14*r1*r2*r3^2*m - 2*r1*r2*r3^2 - 7*r1*r2*r3*m^2
    - 7*r1*r2*r3*m - 4*r1*r2*m^2 - 2*r1*r2*m - 4*r1*r3^3 - 6*r1*r3^2*m - 2*r1*r3^2 - 2*r1*r3*m^2
    - 4*r1*r3*m - r1*m^2 - r1*m - 4*r2^3*r3^2*m^2 - 8*r2^3*r3*m^2 - 4*r2^3*m^2 - 4*r2^2*r3^3*m
    - 10*r2^2*r3^2*m^2 + 2*r2^2*r3^2*m - 10*r2^2*r3*m^2 + 2*r2^2*r3*m - 4*r2^2*m^2 - 8*r2*r3^3*m
    - 8*r2*r3^2*m^2 - 5*r2*r3*m^2 + 2*r2*r3*m - r2*m^2 - 4*r3^3*m - 2*r3^2*m^2 - 2*r3^2*m - r3*m^2

/-- **The quadratic of the place `x1` on the stratum of the class 12.H.**  The diagonal entry `z1`
of a completion is a root.  The 4-cycle of the places `x1`, `h1`, `x2`, `h2` gives it. -/
theorem place_x1 {r1 r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0)
    (h : IsPolyCompletion r1 r2 r3 m x1 x2 x3 z1 z2 z3) :
    ax1 r1 r2 r3 m * z1 ^ 2 + bx1 r1 r2 r3 m * z1 + cx1 r1 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r2*r3*m - r2*r3) * z1 * x1 + (-r2*r3*m - r2*r3 - 2*r2*m - 2*r3*m) * z1
      + (-2*r2^2*r3*m - 2*r2*r3^2 - r2*r3*m - r2*r3) * x1 + (2*r2^2*r3*m + 4*r2^2*m + 2*r2*r3^2
      + 5*r2*r3*m - r2*r3 + 2*r2*m + 4*r3^2 + 2*r3*m) = 0 := by
    linear_combination e11
  have f2 : (r2*r3) * z2 * x1 + (-r2*r3 - 2*r3) * z2 + (-2*r1*r2*r3*m - 2*r2*r3^2*m + 2*r2*r3^2
      - 2*r2*r3*m + r2*r3) * x1 + (2*r1*r2*r3*m + 4*r1*r2*m + 4*r1*r3*m - 4*r1*r3 + 2*r2*r3^2*m
      + 2*r2*r3^2 + 6*r2*r3*m - r2*r3 + 4*r2*m + 4*r3^2*m + 4*r3*m - 2*r3) = 0 := by
    linear_combination e12
  have f3 : (0) * z2 * x2 + (-r1*r3 - r1*m - r3*m) * z2 + (-r1^2*r3 - r1*r3^2 - r1*r3) * x2
      + (2*r1^2*r3*m - r1^2*r3 + 2*r1^2*m^2 + 2*r1*r3^2*m - r1*r3^2 + 4*r1*r3*m^2 - 2*r1*r3
      + 2*r1*m^2 - r1*m + 2*r3^2*m^2 + 2*r3*m^2 - r3*m) = 0 := by
    linear_combination e22
  have f4 : (r1*r3) * z1 * x2 + (-2*r1*r3*m + r1*r3 - 2*r1*m^2 + 2*r1*m - 2*r3*m^2) * z1
      + (-2*r1*r2*r3 - r1*r3) * x2 + (4*r1*r2*r3*m - 2*r1*r2*r3 + 4*r1*r2*m^2 + 4*r1*r3^2
      + 6*r1*r3*m - r1*r3 + 2*r1*m^2 + 2*r1*m + 4*r2*r3*m^2 - 4*r2*r3*m + 4*r3^2*m
      + 2*r3*m^2) = 0 := by
    linear_combination e21
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z1 z2 x1 x2 f1 f2 f3 f4
  have hk : (4 * r1 * r2 * r3^3)
      * (ax1 r1 r2 r3 m * z1 ^ 2 + bx1 r1 r2 r3 m * z1 + cx1 r1 r2 r3 m) = 0 := by
    unfold ax1 bx1 cx1
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x1` on the stratum of the class 12.H is positive for
`m ≥ 1`.  With `m = 1 + t` each coefficient of the polynomial is positive. -/
theorem ax1_pos {r1 r2 r3 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 1 ≤ m) :
    0 < ax1 r1 r2 r3 m := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = m - 1 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    linarith
  have e : ax1 r1 r2 r3 m
      = r1^2*r2*r3*t + r1^2*r2*r3 + r1^2*r2*t^2 + 2*r1^2*r2*t + r1^2*r2 + 2*r1^2*r3*t + r1^2*r3
        + 2*r1^2*t^2 + 2*r1^2*t + r1*r2*r3*t^2 + 3*r1*r2*r3*t + 2*r1*r2*r3 + 2*r1*r2*t^2
        + 4*r1*r2*t + 2*r1*r2 + 2*r1*r3*t^2 + 4*r1*r3*t + 2*r1*r3 + r1*t^2 + r1*t + r2*r3*t^2
        + 2*r2*r3*t + r2*r3 + r2*t^2 + 2*r2*t + r2 + r3*t^2 + 2*r3*t + r3 := by
    rw [ht]
    unfold ax1
    ring
  rw [e]
  positivity

/-- The first coefficient of the quadratic of the place `x2` on the stratum of the class 12.H. -/
def ax2 (r1 r2 r3 m : ℝ) : ℝ :=
  (r2 + 1)^2 * (r1*r3 + r1*m + r3*m)

/-- The middle coefficient of the quadratic of the place `x2` on the stratum of the class 12.H. -/
def bx2 (r1 r2 r3 m : ℝ) : ℝ :=
  -2*r1^2*r2^2*r3*m - 2*r1^2*r2^2*m^2 - 2*r1^2*r2^2*m + 2*r1^2*r2*r3^2 - 2*r1^2*r2*r3*m
    + 2*r1^2*r2*r3 - 4*r1^2*r2*m^2 + 4*r1^2*r3^2 + 2*r1^2*r3*m + 2*r1^2*r3 - 2*r1^2*m^2 + 2*r1^2*m
    - 2*r1*r2^2*r3^2*m - 4*r1*r2^2*r3*m^2 - 4*r1*r2^2*r3*m + 2*r1*r2^2*r3 - 6*r1*r2^2*m^2
    - 2*r1*r2*r3^2*m + 2*r1*r2*r3^2 - 8*r1*r2*r3*m^2 + 4*r1*r2*r3 - 6*r1*r2*m^2 + 2*r1*r2*m
    + 2*r1*r3^2*m + 2*r1*r3^2 - 4*r1*r3*m^2 + 4*r1*r3*m + 2*r1*r3 - 2*r1*m^2 + 2*r1*m
    - 2*r2^2*r3^2*m^2 - 2*r2^2*r3^2*m - 6*r2^2*r3*m^2 - 4*r2^2*m^2 - 4*r2*r3^2*m^2 - 6*r2*r3*m^2
    + 2*r2*r3*m - 2*r2*m^2 - 2*r3^2*m^2 + 2*r3^2*m - 2*r3*m^2 + 2*r3*m

/-- The last coefficient of the quadratic of the place `x2` on the stratum of the class 12.H. -/
def cx2 (r1 r2 r3 m : ℝ) : ℝ :=
  -4*r1^3*r2*r3^2*m - 4*r1^3*r2*r3*m^2 - 4*r1^3*r2*r3*m - 4*r1^3*r2*m^2 - 8*r1^3*r3^2*m
    + 4*r1^3*r3^2 - 8*r1^3*r3*m^2 - 4*r1^3*m^2 + 4*r1^2*r2^2*r3*m^2 - 2*r1^2*r2^2*r3*m
    + 2*r1^2*r2^2*m^2 - 2*r1^2*r2^2*m - 4*r1^2*r2*r3^3*m - 8*r1^2*r2*r3^2*m^2 - 8*r1^2*r2*r3^2*m
    + 2*r1^2*r2*r3^2 - 8*r1^2*r2*r3*m^2 - 10*r1^2*r2*r3*m + 2*r1^2*r2*r3 - 8*r1^2*r2*m^2
    - 8*r1^2*r3^3*m + 4*r1^2*r3^3 - 16*r1^2*r3^2*m^2 + 8*r1^2*r3^2 - 16*r1^2*r3*m^2 + 6*r1^2*r3*m
    + 2*r1^2*r3 - 6*r1^2*m^2 + 2*r1^2*m + 4*r1*r2^2*r3^2*m^2 - 2*r1*r2^2*r3^2*m + 8*r1*r2^2*r3*m^2
    - 4*r1*r2^2*r3*m + r1*r2^2*r3 + 2*r1*r2^2*m^2 - r1*r2^2*m - 4*r1*r2*r3^3*m^2 - 4*r1*r2*r3^3*m
    - 8*r1*r2*r3^2*m^2 - 10*r1*r2*r3^2*m + 2*r1*r2*r3^2 - 8*r1*r2*r3*m^2 - 8*r1*r2*r3*m
    + 2*r1*r2*r3 - 6*r1*r2*m^2 - 8*r1*r3^3*m^2 - 16*r1*r3^2*m^2 + 6*r1*r3^2*m + 2*r1*r3^2
    - 8*r1*r3*m^2 + 4*r1*r3*m + r1*r3 - 2*r1*m^2 + r1*m + 2*r2^2*r3^2*m^2 - 2*r2^2*r3^2*m
    + 2*r2^2*r3*m^2 - r2^2*r3*m - 4*r2*r3^3*m^2 - 8*r2*r3^2*m^2 - 6*r2*r3*m^2 - 2*r2*m^2
    - 4*r3^3*m^2 - 6*r3^2*m^2 + 2*r3^2*m - 2*r3*m^2 + r3*m

/-- **The quadratic of the place `x2` on the stratum of the class 12.H.**  The diagonal entry `z2`
of a completion is a root.  The 4-cycle of the places `x2`, `h1`, `x1`, `h2` gives it. -/
theorem place_x2 {r1 r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0)
    (h : IsPolyCompletion r1 r2 r3 m x1 x2 x3 z1 z2 z3) :
    ax2 r1 r2 r3 m * z2 ^ 2 + bx2 r1 r2 r3 m * z2 + cx2 r1 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r2*r3) * z2 * x1 + (-r2*r3 - 2*r3) * z2 + (-2*r1*r2*r3*m - 2*r2*r3^2*m + 2*r2*r3^2
      - 2*r2*r3*m + r2*r3) * x1 + (2*r1*r2*r3*m + 4*r1*r2*m + 4*r1*r3*m - 4*r1*r3 + 2*r2*r3^2*m
      + 2*r2*r3^2 + 6*r2*r3*m - r2*r3 + 4*r2*m + 4*r3^2*m + 4*r3*m - 2*r3) = 0 := by
    linear_combination e12
  have f2 : (r2*r3*m - r2*r3) * z1 * x1 + (-r2*r3*m - r2*r3 - 2*r2*m - 2*r3*m) * z1
      + (-2*r2^2*r3*m - 2*r2*r3^2 - r2*r3*m - r2*r3) * x1 + (2*r2^2*r3*m + 4*r2^2*m + 2*r2*r3^2
      + 5*r2*r3*m - r2*r3 + 2*r2*m + 4*r3^2 + 2*r3*m) = 0 := by
    linear_combination e11
  have f3 : (r1*r3) * z1 * x2 + (-2*r1*r3*m + r1*r3 - 2*r1*m^2 + 2*r1*m - 2*r3*m^2) * z1
      + (-2*r1*r2*r3 - r1*r3) * x2 + (4*r1*r2*r3*m - 2*r1*r2*r3 + 4*r1*r2*m^2 + 4*r1*r3^2
      + 6*r1*r3*m - r1*r3 + 2*r1*m^2 + 2*r1*m + 4*r2*r3*m^2 - 4*r2*r3*m + 4*r3^2*m
      + 2*r3*m^2) = 0 := by
    linear_combination e21
  have f4 : (0) * z2 * x2 + (-r1*r3 - r1*m - r3*m) * z2 + (-r1^2*r3 - r1*r3^2 - r1*r3) * x2
      + (2*r1^2*r3*m - r1^2*r3 + 2*r1^2*m^2 + 2*r1*r3^2*m - r1*r3^2 + 4*r1*r3*m^2 - 2*r1*r3
      + 2*r1*m^2 - r1*m + 2*r3^2*m^2 + 2*r3*m^2 - r3*m) = 0 := by
    linear_combination e22
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z2 z1 x1 x2 f1 f2 f3 f4
  have hk : (4 * r1 * r2 * r3^3)
      * (ax2 r1 r2 r3 m * z2 ^ 2 + bx2 r1 r2 r3 m * z2 + cx2 r1 r2 r3 m) = 0 := by
    unfold ax2 bx2 cx2
    linear_combination hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x2` on the stratum of the class 12.H is positive. -/
theorem ax2_pos {r1 r2 r3 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 0 < m) :
    0 < ax2 r1 r2 r3 m := by
  unfold ax2
  positivity

/-- The first coefficient of the quadratic of the place `x3` on the stratum of the class 12.H. -/
def ax3 (r1 r2 r3 m : ℝ) : ℝ :=
  r1*r2*r3^2*m + r1*r2*r3*m^2 + r1*r2*r3*m + r1*r2*m^2 + 2*r1*r3^2*m - r1*r3^2 + 2*r1*r3*m^2
    + r1*m^2 + r2*r3^2*m^2 + 2*r2*r3*m^2 + r2*m^2 + 2*r3^2*m^2 - 2*r3^2*m + r3*m^2 - r3*m

/-- The middle coefficient of the quadratic of the place `x3` on the stratum of the class 12.H. -/
def bx3 (r1 r2 r3 m : ℝ) : ℝ :=
  2*r1^2*r2^2*r3*m + 2*r1^2*r2^2*m^2 + 2*r1^2*r2^2*m - 2*r1^2*r2*r3^2 + 2*r1^2*r2*r3*m
    - 2*r1^2*r2*r3 + 4*r1^2*r2*m^2 - 4*r1^2*r3^2 - 2*r1^2*r3*m - 2*r1^2*r3 + 2*r1^2*m^2 - 2*r1^2*m
    - 2*r1*r2^2*r3^2*m + 2*r1*r2^2*m^2 + 2*r1*r2^2*m - 8*r1*r2*r3^2*m + 2*r1*r2*r3^2
    - 2*r1*r2*r3*m^2 - 2*r1*r2*r3*m + 2*r1*r2*m - 6*r1*r3^2*m - 4*r1*r3*m - 2*r2^2*r3^2*m^2
    - 2*r2^2*r3^2*m - 2*r2^2*r3*m^2 - 2*r2^2*r3*m - 6*r2*r3^2*m^2 - 2*r2*r3*m^2 - 2*r2*r3*m
    - 2*r3^2*m^2 - 2*r3^2*m - 2*r3*m

/-- The last coefficient of the quadratic of the place `x3` on the stratum of the class 12.H. -/
def cx3 (r1 r2 r3 m : ℝ) : ℝ :=
  -4*r1^3*r2^2*r3 - 4*r1^3*r2^2*m - 8*r1^3*r2*r3 - 8*r1^3*r2*m - 4*r1^3*r3 - 4*r1^3*m
    - 4*r1^2*r2^3*r3*m - 4*r1^2*r2^3*m^2 - 14*r1^2*r2^2*r3*m - 10*r1^2*r2^2*m^2 + 2*r1^2*r2^2*m
    + 2*r1^2*r2*r3^2 - 14*r1^2*r2*r3*m - 2*r1^2*r2*r3 - 8*r1^2*r2*m^2 - 6*r1^2*r3*m - 2*r1^2*r3
    - 2*r1^2*m^2 - 2*r1^2*m - 4*r1*r2^3*r3*m^2 - 4*r1*r2^3*r3*m - 8*r1*r2^3*m^2 + 2*r1*r2^2*r3^2*m
    - 8*r1*r2^2*r3*m^2 - 8*r1*r2^2*r3*m - 10*r1*r2^2*m^2 + 2*r1*r2^2*m + 3*r1*r2*r3^2*m
    + 2*r1*r2*r3^2 - 7*r1*r2*r3*m^2 - 7*r1*r2*r3*m - 5*r1*r2*m^2 + 2*r1*r2*m + r1*r3^2
    - 2*r1*r3*m^2 - 4*r1*r3*m - r1*m^2 - 4*r2^3*r3*m^2 - 4*r2^3*m^2 + 2*r2^2*r3^2*m^2
    - 2*r2^2*r3^2*m - 6*r2^2*r3*m^2 - 2*r2^2*r3*m - 4*r2^2*m^2 + r2*r3^2*m^2 - 4*r2*r3*m^2
    - 2*r2*r3*m - r2*m^2 - r3*m^2 - r3*m

/-- **The quadratic of the place `x3` on the stratum of the class 12.H.**  The diagonal entry `z3`
of a completion is a root.  The 4-cycle of the places `x3`, `h1`, `x1`, `h2` gives it. -/
theorem place_x3 {r1 r2 r3 m x1 x2 x3 z1 z2 z3 : ℝ} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0)
    (h : IsPolyCompletion r1 r2 r3 m x1 x2 x3 z1 z2 z3) :
    ax3 r1 r2 r3 m * z3 ^ 2 + bx3 r1 r2 r3 m * z3 + cx3 r1 r2 r3 m = 0 := by
  obtain ⟨e11, e12, e13, e21, e22, e23, e31, e32, e33⟩ := h
  have f1 : (r2*r3*m) * z3 * x1 + (-r2*r3*m - 2*r2*m - 2*r3*m + 2*r3) * z3 + (-2*r1*r2*r3
      - 2*r2^2*r3*m + 2*r2^2*r3 - r2*r3*m) * x1 + (2*r1*r2*r3 + 4*r1*r3 + 2*r2^2*r3*m + 2*r2^2*r3
      + 4*r2^2*m + 5*r2*r3*m + 2*r2*m + 2*r3*m + 2*r3) = 0 := by
    linear_combination e13
  have f2 : (r2*r3*m - r2*r3) * z1 * x1 + (-r2*r3*m - r2*r3 - 2*r2*m - 2*r3*m) * z1
      + (-2*r2^2*r3*m - 2*r2*r3^2 - r2*r3*m - r2*r3) * x1 + (2*r2^2*r3*m + 4*r2^2*m + 2*r2*r3^2
      + 5*r2*r3*m - r2*r3 + 2*r2*m + 4*r3^2 + 2*r3*m) = 0 := by
    linear_combination e11
  have f3 : (r1*r3) * z1 * x2 + (-2*r1*r3*m + r1*r3 - 2*r1*m^2 + 2*r1*m - 2*r3*m^2) * z1
      + (-2*r1*r2*r3 - r1*r3) * x2 + (4*r1*r2*r3*m - 2*r1*r2*r3 + 4*r1*r2*m^2 + 4*r1*r3^2
      + 6*r1*r3*m - r1*r3 + 2*r1*m^2 + 2*r1*m + 4*r2*r3*m^2 - 4*r2*r3*m + 4*r3^2*m
      + 2*r3*m^2) = 0 := by
    linear_combination e21
  have f4 : (r1*r3) * z3 * x2 + (-2*r1*r3*m + r1*r3 - 2*r1*m^2 - 2*r3*m^2 + 2*r3*m) * z3
      + (-2*r1*r2*r3 - r1*r3) * x2 + (4*r1^2*r3 + 4*r1^2*m + 4*r1*r2*r3*m - 2*r1*r2*r3
      + 4*r1*r2*m^2 - 4*r1*r2*m + 6*r1*r3*m - r1*r3 + 2*r1*m^2 + 4*r2*r3*m^2 + 2*r3*m^2
      + 2*r3*m) = 0 := by
    linear_combination e23
  have hc := Light8.cycle_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z3 z1 x1 x2 f1 f2 f3 f4
  have hk : (8 * r1 * r2 * r3^3)
      * (ax3 r1 r2 r3 m * z3 ^ 2 + bx3 r1 r2 r3 m * z3 + cx3 r1 r2 r3 m) = 0 := by
    unfold ax3 bx3 cx3
    linear_combination (-1 : ℝ) * hc
  exact (mul_eq_zero.mp hk).resolve_left (by positivity)

/-- The first coefficient of the place `x3` on the stratum of the class 12.H is positive for
`m ≥ 1`.  With `m = 1 + t` each coefficient of the polynomial is positive. -/
theorem ax3_pos {r1 r2 r3 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 1 ≤ m) :
    0 < ax3 r1 r2 r3 m := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = m - 1 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    linarith
  have e : ax3 r1 r2 r3 m
      = r1*r2*r3^2*t + r1*r2*r3^2 + r1*r2*r3*t^2 + 3*r1*r2*r3*t + 2*r1*r2*r3 + r1*r2*t^2
        + 2*r1*r2*t + r1*r2 + 2*r1*r3^2*t + r1*r3^2 + 2*r1*r3*t^2 + 4*r1*r3*t + 2*r1*r3 + r1*t^2
        + 2*r1*t + r1 + r2*r3^2*t^2 + 2*r2*r3^2*t + r2*r3^2 + 2*r2*r3*t^2 + 4*r2*r3*t + 2*r2*r3
        + r2*t^2 + 2*r2*t + r2 + 2*r3^2*t^2 + 2*r3^2*t + r3*t^2 + r3*t := by
    rw [ht]
    unfold ax3
    ring
  rw [e]
  positivity

/-- The discriminant polynomial `DD` of the stratum of the class 12.H: the discriminant of the place
`x2`. -/
def disc (r1 r2 r3 m : ℝ) : ℝ := bx2 r1 r2 r3 m ^ 2 - 4 * ax2 r1 r2 r3 m * cx2 r1 r2 r3 m

/-- The numerator `F` of the weight sum on the stratum of the class 12.H: `W = 3 - F / (2 √DD)`. -/
def num (r1 r2 r3 m : ℝ) : ℝ :=
  8 * (r2 + 1) * (r1*r3 + r1*m + r3*m + m) * (r1*r2*m + r1*r3 + r1*m + r2*r3*m + r2*m + r3*m)

/-- The discriminant of the place `h1` on the stratum of the class 12.H is a square times `DD`. -/
theorem disc_h1 (r1 r2 r3 m : ℝ) :
    (r1) ^ 2 * (bh1 r1 r2 r3 m ^ 2 - 4 * ah1 r1 r2 r3 m * ch1 r1 r2 r3 m)
      = (r1 * r2 * r3) ^ 2 * disc r1 r2 r3 m := by
  unfold disc ah1 bh1 ch1 ax2 bx2 cx2
  ring

/-- The discriminant of the place `h2` on the stratum of the class 12.H is a square times `DD`. -/
theorem disc_h2 (r1 r2 r3 m : ℝ) :
    (r2) ^ 2 * (bh2 r1 r2 r3 m ^ 2 - 4 * ah2 r1 r2 r3 m * ch2 r1 r2 r3 m)
      = (r1 * r2 * r3) ^ 2 * disc r1 r2 r3 m := by
  unfold disc ah2 bh2 ch2 ax2 bx2 cx2
  ring

/-- The discriminant of the place `h3` on the stratum of the class 12.H is a square times `DD`. -/
theorem disc_h3 (r1 r2 r3 m : ℝ) :
    (r3) ^ 2 * (bh3 r1 r2 r3 m ^ 2 - 4 * ah3 r1 r2 r3 m * ch3 r1 r2 r3 m)
      = (r1 * r2 * r3) ^ 2 * disc r1 r2 r3 m := by
  unfold disc ah3 bh3 ch3 ax2 bx2 cx2
  ring

/-- The discriminant of the place `x1` on the stratum of the class 12.H is a square times `DD`. -/
theorem disc_x1 (r1 r2 r3 m : ℝ) :
    (r1 * r2 * r3) ^ 2 * (bx1 r1 r2 r3 m ^ 2 - 4 * ax1 r1 r2 r3 m * cx1 r1 r2 r3 m)
      = (r1 * r2 * r3) ^ 2 * disc r1 r2 r3 m := by
  unfold disc ax1 bx1 cx1 ax2 bx2 cx2
  ring

/-- The discriminant of the place `x2` on the stratum of the class 12.H is a square times `DD`. -/
theorem disc_x2 (r1 r2 r3 m : ℝ) :
    (r1 * r2 * r3) ^ 2 * (bx2 r1 r2 r3 m ^ 2 - 4 * ax2 r1 r2 r3 m * cx2 r1 r2 r3 m)
      = (r1 * r2 * r3) ^ 2 * disc r1 r2 r3 m := by
  unfold disc ax2 bx2 cx2
  ring

/-- The discriminant of the place `x3` on the stratum of the class 12.H is a square times `DD`. -/
theorem disc_x3 (r1 r2 r3 m : ℝ) :
    (r1 * r2 * r3) ^ 2 * (bx3 r1 r2 r3 m ^ 2 - 4 * ax3 r1 r2 r3 m * cx3 r1 r2 r3 m)
      = (r1 * r2 * r3) ^ 2 * disc r1 r2 r3 m := by
  unfold disc ax3 bx3 cx3 ax2 bx2 cx2
  ring

/-- The six numerators of the stratum of the class 12.H have the sum `F` times the common
denominator. -/
theorem num_sum (r1 r2 r3 m : ℝ) :
    (r1) * (2 * ah1 r1 r2 r3 m - bh1 r1 r2 r3 m) + (r1 * r2 * r3) * (2 * ax1 r1 r2 r3 m
      - bx1 r1 r2 r3 m) + (r2) * (2 * ah2 r1 r2 r3 m - bh2 r1 r2 r3 m)
      + (r1 * r2 * r3) * (2 * ax2 r1 r2 r3 m - bx2 r1 r2 r3 m) + (r3) * (2 * ah3 r1 r2 r3 m
      - bh3 r1 r2 r3 m) + (r1 * r2 * r3) * (2 * ax3 r1 r2 r3 m - bx3 r1 r2 r3 m)
      = (r1 * r2 * r3) * num r1 r2 r3 m := by
  unfold num ah1 bh1 ax1 bx1 ah2 bh2 ax2 bx2 ah3 bh3 ax3 bx3
  ring

/-- The discriminant polynomial of the stratum of the class 12.H does not change when `r₁` and `r₃`
change places. -/
theorem disc_swap (r1 r2 r3 m : ℝ) : disc r3 r2 r1 m = disc r1 r2 r3 m := by
  unfold disc ax2 bx2 cx2
  ring

/-- The numerator of the stratum of the class 12.H does not change when `r₁` and `r₃` change
places. -/
theorem num_swap (r1 r2 r3 m : ℝ) : num r3 r2 r1 m = num r1 r2 r3 m := by
  unfold num
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The certificate of the stratum of the class 12.H in the chamber `r₂ ≤ r₁ ≤ r₃`.**  The
polynomial `16 DD - F²` is `64` times a polynomial with 609 monomials.  Each coefficient is
positive. -/
theorem gap_pos_low {a x y t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    num (a + x) a (a + x + y) (1 + t) ^ 2 < 16 * disc (a + x) a (a + x + y) (1 + t) := by
  have key : 16 * disc (a + x) a (a + x + y) (1 + t) - num (a + x) a (a + x + y) (1 + t) ^ 2
      = 64 * ((a^9*t^2 * (4)
        + a^9*t * (10)
        + a^9 * (4)
        + a^8*t^3 * (16)
        + a^8*t^2 * (20*x + 10*y + 67)
        + a^8*t * (56*x + 28*y + 76)
        + a^8 * (24*x + 12*y + 24)
        + a^7*t^4 * (16)
        + a^7*t^3 * (64*x + 32*y + 124)
        + a^7*t^2 * (40*x^2 + 40*x*y + 300*x + 12*y^2 + 150*y + 270)
        + a^7*t * (134*x^2 + 134*x*y + 368*x + 36*y^2 + 184*y + 222)
        + a^7 * (66*x^2 + 66*x*y + 128*x + 18*y^2 + 64*y + 60)
        + a^6*t^4 * (48*x + 24*y + 60)
        + a^6*t^3 * (96*x^2 + 96*x*y + 428*x + 28*y^2 + 214*y + 286)
        + a^6*t^2 * (40*x^3 + 60*x^2*y + 546*x^2 + 36*x*y^2 + 546*x*y + 1024*x + 8*y^3 + 161*y^2
            + 512*y + 474)
        + a^6*t * (180*x^3 + 270*x^2*y + 770*x^2 + 138*x*y^2 + 770*x*y + 924*x + 24*y^3 + 228*y^2
            + 462*y + 328)
        + a^6 * (112*x^3 + 168*x^2*y + 320*x^2 + 84*x*y^2 + 320*x*y + 280*x + 14*y^3 + 96*y^2
            + 140*y + 80)
        + a^5*t^4 * (48*x^2 + 48*x*y + 152*x + 12*y^2 + 76*y + 72)
        + a^5*t^3 * (64*x^3 + 96*x^2*y + 556*x^2 + 56*x*y^2 + 556*x*y + 812*x + 12*y^3 + 164*y^2
            + 406*y + 286)
        + a^5*t^2 * (20*x^4 + 40*x^3*y + 524*x^3 + 36*x^2*y^2 + 786*x^2*y + 1592*x^2 + 16*x*y^3
            + 442*x*y^2 + 1592*x*y + 1492*x + 2*y^4 + 90*y^3 + 502*y^2 + 746*y + 416)
        + a^5*t * (150*x^4 + 300*x^3*y + 936*x^3 + 216*x^2*y^2 + 1404*x^2*y + 1714*x^2 + 66*x*y^3
            + 760*x*y^2 + 1714*x*y + 1152*x + 6*y^4 + 146*y^3 + 558*y^2 + 576*y + 262)
        + a^5 * (130*x^4 + 260*x^3*y + 504*x^3 + 180*x^2*y^2 + 756*x^2*y + 630*x^2 + 50*x*y^3
            + 396*x*y^2 + 630*x*y + 320*x + 4*y^4 + 72*y^3 + 210*y^2 + 160*y + 60)
        + a^4*t^4 * (16*x^3 + 24*x^2*y + 124*x^2 + 12*x*y^2 + 124*x*y + 144*x + 2*y^3 + 31*y^2
            + 72*y + 35)
        + a^4*t^3 * (16*x^4 + 32*x^3*y + 340*x^3 + 28*x^2*y^2 + 510*x^2*y + 870*x^2 + 12*x*y^3
            + 298*x*y^2 + 870*x*y + 640*x + 2*y^4 + 64*y^3 + 272*y^2 + 320*y + 130)
        + a^4*t^2 * (4*x^5 + 10*x^4*y + 291*x^4 + 12*x^3*y^2 + 582*x^3*y + 1372*x^3 + 8*x^2*y^3
            + 453*x^2*y^2 + 2058*x^2*y + 1998*x^2 + 2*x*y^4 + 162*x*y^3 + 1206*x*y^2 + 1998*x*y
            + 1048*x + 19*y^4 + 260*y^3 + 686*y^2 + 524*y + 179)
        + a^4*t * (80*x^5 + 200*x^4*y + 744*x^4 + 180*x^3*y^2 + 1488*x^3*y + 1948*x^3 + 70*x^2*y^3
            + 1086*x^2*y^2 + 2922*x^2*y + 1892*x^2 + 10*x*y^4 + 342*x*y^3 + 1662*x*y^2 + 1892*x*y
            + 752*x + 34*y^4 + 344*y^3 + 684*y^2 + 376*y + 108)
        + a^4 * (104*x^5 + 260*x^4*y + 539*x^4 + 228*x^3*y^2 + 1078*x^3*y + 900*x^3 + 82*x^2*y^3
            + 757*x^2*y^2 + 1350*x^2*y + 640*x^2 + 10*x*y^4 + 218*x*y^3 + 750*x*y^2 + 640*x*y
            + 200*x + 19*y^4 + 150*y^3 + 240*y^2 + 100*y + 24)
        + a^3*t^4 * (32*x^3 + 48*x^2*y + 88*x^2 + 24*x*y^2 + 88*x*y + 48*x + 4*y^3 + 22*y^2 + 24*y
            + 6)
        + a^3*t^3 * (104*x^4 + 208*x^3*y + 480*x^3 + 170*x^2*y^2 + 720*x^2*y + 558*x^2 + 66*x*y^3
            + 444*x*y^2 + 558*x*y + 208*x + 10*y^4 + 102*y^3 + 190*y^2 + 104*y + 22)
        + a^3*t^2 * (96*x^5 + 240*x^4*y + 754*x^4 + 224*x^3*y^2 + 1508*x^3*y + 1624*x^3
            + 96*x^2*y^3 + 1166*x^2*y^2 + 2436*x^2*y + 1202*x^2 + 16*x*y^4 + 412*x*y^3
            + 1496*x*y^2 + 1202*x*y + 336*x + 50*y^4 + 342*y^3 + 462*y^2 + 168*y + 30)
        + a^3*t * (26*x^6 + 78*x^5*y + 392*x^5 + 84*x^4*y^2 + 980*x^4*y + 1486*x^4 + 38*x^3*y^3
            + 876*x^3*y^2 + 2972*x^3*y + 1976*x^3 + 6*x^2*y^4 + 334*x^2*y^3 + 2192*x^2*y^2
            + 2964*x^2*y + 1082*x^2 + 46*x*y^4 + 706*x*y^3 + 1792*x*y^2 + 1082*x*y + 240*x
            + 74*y^4 + 402*y^3 + 444*y^2 + 120*y + 18)
        + a^3 * (54*x^6 + 162*x^5*y + 380*x^5 + 174*x^4*y^2 + 950*x^4*y + 836*x^4 + 78*x^3*y^3
            + 836*x^3*y^2 + 1672*x^3*y + 800*x^3 + 12*x^2*y^4 + 304*x^2*y^3 + 1208*x^2*y^2
            + 1200*x^2*y + 350*x^2 + 38*x*y^4 + 372*x*y^3 + 720*x*y^2 + 350*x*y + 64*x + 36*y^4
            + 160*y^3 + 150*y^2 + 32*y + 4)
        + a^2*t^4 * (16*x^3 + 24*x^2*y + 16*x^2 + 12*x*y^2 + 16*x*y + 4*x + 2*y^3 + 4*y^2 + 2*y)
        + a^2*t^3 * (16*x^5 + 40*x^4*y + 168*x^4 + 36*x^3*y^2 + 336*x^3*y + 292*x^3 + 14*x^2*y^3
            + 274*x^2*y^2 + 438*x^2*y + 138*x^2 + 2*x*y^4 + 106*x*y^3 + 286*x*y^2 + 138*x*y + 20*x
            + 16*y^4 + 70*y^3 + 56*y^2 + 10*y)
        + a^2*t^2 * (16*x^6 + 48*x^5*y + 260*x^5 + 52*x^4*y^2 + 650*x^4*y + 880*x^4 + 24*x^3*y^3
            + 592*x^3*y^2 + 1760*x^3*y + 896*x^3 + 4*x^2*y^4 + 238*x^2*y^3 + 1364*x^2*y^2
            + 1344*x^2*y + 324*x^2 + 36*x*y^4 + 484*x*y^3 + 888*x*y^2 + 324*x*y + 36*x + 61*y^4
            + 220*y^3 + 148*y^2 + 18*y)
        + a^2*t * (4*x^7 + 14*x^6*y + 122*x^6 + 18*x^5*y^2 + 366*x^5*y + 712*x^5 + 10*x^4*y^3
            + 394*x^4*y^2 + 1780*x^4*y + 1306*x^4 + 2*x^3*y^4 + 178*x^3*y^3 + 1592*x^3*y^2
            + 2612*x^3*y + 980*x^3 + 28*x^2*y^4 + 608*x^2*y^3 + 1986*x^2*y^2 + 1470*x^2*y
            + 298*x^2 + 84*x*y^4 + 680*x*y^3 + 974*x*y^2 + 298*x*y + 28*x + 78*y^4 + 242*y^3
            + 144*y^2 + 14*y)
        + a^2 * (16*x^7 + 56*x^6*y + 162*x^6 + 72*x^5*y^2 + 486*x^5*y + 468*x^5 + 40*x^4*y^3
            + 523*x^4*y^2 + 1170*x^4*y + 594*x^4 + 8*x^3*y^4 + 236*x^3*y^3 + 1044*x^3*y^2
            + 1188*x^3*y + 360*x^3 + 37*x^2*y^4 + 396*x^2*y^3 + 902*x^2*y^2 + 540*x^2*y + 96*x^2
            + 54*x*y^4 + 308*x*y^3 + 360*x*y^2 + 96*x*y + 8*x + 34*y^4 + 90*y^3 + 48*y^2 + 4*y)
        + a*t^3 * (32*x^5 + 80*x^4*y + 104*x^4 + 72*x^3*y^2 + 208*x^3*y + 64*x^3 + 28*x^2*y^3
            + 170*x^2*y^2 + 96*x^2*y + 10*x^2 + 4*x*y^4 + 66*x*y^3 + 72*x*y^2 + 10*x*y + 10*y^4
            + 20*y^3 + 6*y^2)
        + a*t^2 * (40*x^6 + 120*x^5*y + 264*x^5 + 130*x^4*y^2 + 660*x^4*y + 394*x^4 + 60*x^3*y^3
            + 596*x^3*y^2 + 788*x^3*y + 200*x^3 + 10*x^2*y^4 + 234*x^2*y^3 + 638*x^2*y^2
            + 300*x^2*y + 30*x^2 + 34*x*y^4 + 244*x*y^3 + 228*x*y^2 + 30*x*y + 34*y^4 + 64*y^3
            + 18*y^2)
        + a*t * (16*x^7 + 56*x^6*y + 178*x^6 + 72*x^5*y^2 + 534*x^5*y + 460*x^5 + 40*x^4*y^3
            + 576*x^4*y^2 + 1150*x^4*y + 476*x^4 + 8*x^3*y^4 + 262*x^3*y^3 + 1044*x^3*y^2
            + 952*x^3*y + 208*x^3 + 42*x^2*y^4 + 416*x^2*y^3 + 776*x^2*y^2 + 312*x^2*y + 30*x^2
            + 62*x*y^4 + 300*x*y^3 + 240*x*y^2 + 30*x*y + 40*y^4 + 68*y^3 + 18*y^2)
        + a * (2*x^8 + 8*x^7*y + 36*x^7 + 12*x^6*y^2 + 126*x^6*y + 138*x^6 + 8*x^5*y^3
            + 162*x^5*y^2 + 414*x^5*y + 228*x^5 + 2*x^4*y^4 + 90*x^4*y^3 + 448*x^4*y^2 + 570*x^4*y
            + 186*x^4 + 18*x^3*y^4 + 206*x^3*y^3 + 524*x^3*y^2 + 372*x^3*y + 72*x^3 + 34*x^2*y^4
            + 216*x^2*y^3 + 308*x^2*y^2 + 108*x^2*y + 10*x^2 + 34*x*y^4 + 122*x*y^3 + 84*x*y^2
            + 10*x*y + 16*y^4 + 24*y^3 + 6*y^2)
        + t^3 * (16*x^5 + 40*x^4*y + 16*x^4 + 36*x^3*y^2 + 32*x^3*y + 4*x^3 + 14*x^2*y^3
            + 28*x^2*y^2 + 6*x^2*y + 2*x*y^4 + 12*x*y^3 + 6*x*y^2 + 2*y^4 + 2*y^3)
        + t^2 * (28*x^6 + 84*x^5*y + 68*x^5 + 91*x^4*y^2 + 170*x^4*y + 51*x^4 + 42*x^3*y^3
            + 156*x^3*y^2 + 102*x^3*y + 12*x^3 + 7*x^2*y^4 + 64*x^2*y^3 + 93*x^2*y^2 + 18*x^2*y
            + 10*x*y^4 + 42*x*y^3 + 18*x*y^2 + 7*y^4 + 6*y^3)
        + t * (16*x^7 + 56*x^6*y + 62*x^6 + 72*x^5*y^2 + 186*x^5*y + 88*x^5 + 40*x^4*y^3
            + 202*x^4*y^2 + 220*x^4*y + 54*x^4 + 8*x^3*y^4 + 94*x^3*y^3 + 208*x^3*y^2 + 108*x^3*y
            + 12*x^3 + 16*x^2*y^4 + 92*x^2*y^3 + 102*x^2*y^2 + 18*x^2*y + 16*x*y^4 + 48*x*y^3
            + 18*x*y^2 + 8*y^4 + 6*y^3)
        + (3*x^8 + 12*x^7*y + 16*x^7 + 18*x^6*y^2 + 56*x^6*y + 34*x^6 + 12*x^5*y^3 + 72*x^5*y^2
            + 102*x^5*y + 36*x^5 + 3*x^4*y^4 + 40*x^4*y^3 + 112*x^4*y^2 + 90*x^4*y + 19*x^4
            + 8*x^3*y^4 + 54*x^3*y^3 + 88*x^3*y^2 + 38*x^3*y + 4*x^3 + 10*x^2*y^4 + 42*x^2*y^3
            + 37*x^2*y^2 + 6*x^2*y + 8*x*y^4 + 18*x*y^3 + 6*x*y^2 + 3*y^4 + 2*y^3))) := by
    unfold disc num ax2 bx2 cx2
    ring
  rw [← sub_pos, key]
  positivity

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The certificate of the stratum of the class 12.H in the chamber `r₁ ≤ r₂ ≤ r₃`.**  The
polynomial `16 DD - F²` is `64` times a polynomial with 730 monomials.  Each coefficient is
positive. -/
theorem gap_pos_mid {a x y t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    num a (a + x) (a + x + y) (1 + t) ^ 2 < 16 * disc a (a + x) (a + x + y) (1 + t) := by
  have key : 16 * disc a (a + x) (a + x + y) (1 + t) - num a (a + x) (a + x + y) (1 + t) ^ 2
      = 64 * ((a^9*t^2 * (4)
        + a^9*t * (10)
        + a^9 * (4)
        + a^8*t^3 * (16)
        + a^8*t^2 * (26*x + 10*y + 67)
        + a^8*t * (62*x + 28*y + 76)
        + a^8 * (24*x + 12*y + 24)
        + a^7*t^4 * (16)
        + a^7*t^3 * (96*x + 32*y + 124)
        + a^7*t^2 * (76*x^2 + 64*x*y + 386*x + 12*y^2 + 150*y + 270)
        + a^7*t * (172*x^2 + 162*x*y + 424*x + 36*y^2 + 184*y + 222)
        + a^7 * (66*x^2 + 66*x*y + 128*x + 18*y^2 + 64*y + 60)
        + a^6*t^4 * (88*x + 24*y + 60)
        + a^6*t^3 * (252*x^2 + 184*x*y + 654*x + 28*y^2 + 214*y + 286)
        + a^6*t^2 * (132*x^3 + 180*x^2*y + 987*x^2 + 72*x*y^2 + 826*x*y + 1378*x + 8*y^3 + 161*y^2
            + 512*y + 474)
        + a^6*t * (284*x^3 + 416*x^2*y + 1068*x^2 + 186*x*y^2 + 974*x*y + 1092*x + 24*y^3
            + 228*y^2 + 462*y + 328)
        + a^6 * (112*x^3 + 168*x^2*y + 320*x^2 + 84*x*y^2 + 320*x*y + 280*x + 14*y^3 + 96*y^2
            + 140*y + 80)
        + a^5*t^4 * (204*x^2 + 120*x*y + 284*x + 12*y^2 + 76*y + 72)
        + a^5*t^3 * (380*x^3 + 452*x^2*y + 1484*x^2 + 148*x*y^2 + 1056*x*y + 1310*x + 12*y^3
            + 164*y^2 + 406*y + 286)
        + a^5*t^2 * (150*x^4 + 288*x^3*y + 1478*x^3 + 180*x^2*y^2 + 1978*x^2*y + 3100*x^2
            + 40*x*y^3 + 794*x*y^2 + 2484*x*y + 2098*x + 2*y^4 + 90*y^3 + 502*y^2 + 746*y + 416)
        + a^5*t * (310*x^4 + 620*x^3*y + 1614*x^3 + 414*x^2*y^2 + 2302*x^2*y + 2448*x^2
            + 102*x*y^3 + 1046*x*y^2 + 2174*x*y + 1392*x + 6*y^4 + 146*y^3 + 558*y^2 + 576*y
            + 262)
        + a^5 * (130*x^4 + 260*x^3*y + 504*x^3 + 180*x^2*y^2 + 756*x^2*y + 630*x^2 + 50*x*y^3
            + 396*x*y^2 + 630*x*y + 320*x + 4*y^4 + 72*y^3 + 210*y^2 + 160*y + 60)
        + a^4*t^4 * (258*x^3 + 246*x^2*y + 551*x^2 + 54*x*y^2 + 318*x*y + 288*x + 2*y^3 + 31*y^2
            + 72*y + 35)
        + a^4*t^3 * (362*x^4 + 616*x^3*y + 1886*x^3 + 324*x^2*y^2 + 2176*x^2*y + 2532*x^2
            + 56*x*y^3 + 714*x*y^2 + 1704*x*y + 1110*x + 2*y^4 + 64*y^3 + 272*y^2 + 320*y + 130)
        + a^4*t^2 * (114*x^5 + 282*x^4*y + 1424*x^4 + 240*x^3*y^2 + 2664*x^3*y + 4020*x^3
            + 80*x^2*y^3 + 1636*x^2*y^2 + 5166*x^2*y + 4066*x^2 + 8*x*y^4 + 364*x*y^3 + 2084*x*y^2
            + 3104*x*y + 1556*x + 19*y^4 + 260*y^3 + 686*y^2 + 524*y + 179)
        + a^4*t * (230*x^5 + 580*x^4*y + 1604*x^4 + 510*x^3*y^2 + 3134*x^3*y + 3286*x^3
            + 180*x^2*y^3 + 2074*x^2*y^2 + 4570*x^2*y + 2724*x^2 + 20*x*y^4 + 524*x*y^3
            + 2160*x*y^2 + 2356*x*y + 934*x + 34*y^4 + 344*y^3 + 684*y^2 + 376*y + 108)
        + a^4 * (104*x^5 + 260*x^4*y + 539*x^4 + 228*x^3*y^2 + 1078*x^3*y + 900*x^3 + 82*x^2*y^3
            + 757*x^2*y^2 + 1350*x^2*y + 640*x^2 + 10*x*y^4 + 218*x*y^3 + 750*x*y^2 + 640*x*y
            + 200*x + 19*y^4 + 150*y^3 + 240*y^2 + 100*y + 24)
        + a^3*t^4 * (192*x^4 + 264*x^3*y + 560*x^3 + 96*x^2*y^2 + 524*x^2*y + 454*x^2 + 8*x*y^3
            + 112*x*y^2 + 244*x*y + 116*x + 4*y^3 + 22*y^2 + 24*y + 6)
        + a^3*t^3 * (224*x^5 + 504*x^4*y + 1454*x^4 + 376*x^3*y^2 + 2398*x^3*y + 2646*x^3
            + 104*x^2*y^3 + 1248*x^2*y^2 + 2894*x^2*y + 1770*x^2 + 8*x*y^4 + 230*x*y^3 + 950*x*y^2
            + 1102*x*y + 416*x + 10*y^4 + 102*y^3 + 190*y^2 + 104*y + 22)
        + a^3*t^2 * (56*x^6 + 168*x^5*y + 898*x^5 + 180*x^4*y^2 + 2162*x^4*y + 3240*x^4
            + 80*x^3*y^3 + 1792*x^3*y^2 + 5852*x^3*y + 4422*x^3 + 12*x^2*y^4 + 588*x^2*y^3
            + 3546*x^2*y^2 + 5426*x^2*y + 2526*x^2 + 60*x*y^4 + 828*x*y^3 + 2274*x*y^2 + 1818*x*y
            + 548*x + 50*y^4 + 342*y^3 + 462*y^2 + 168*y + 30)
        + a^3*t * (112*x^6 + 338*x^5*y + 1052*x^5 + 366*x^4*y^2 + 2602*x^4*y + 2808*x^4
            + 166*x^3*y^3 + 2246*x^3*y^2 + 5370*x^3*y + 3134*x^3 + 26*x^2*y^4 + 786*x^2*y^3
            + 3578*x^2*y^2 + 4250*x^2*y + 1560*x^2 + 90*x*y^4 + 966*x*y^3 + 2150*x*y^2 + 1310*x*y
            + 312*x + 74*y^4 + 402*y^3 + 444*y^2 + 120*y + 18)
        + a^3 * (54*x^6 + 162*x^5*y + 380*x^5 + 174*x^4*y^2 + 950*x^4*y + 836*x^4 + 78*x^3*y^3
            + 836*x^3*y^2 + 1672*x^3*y + 800*x^3 + 12*x^2*y^4 + 304*x^2*y^3 + 1208*x^2*y^2
            + 1200*x^2*y + 350*x^2 + 38*x*y^4 + 372*x*y^3 + 720*x*y^2 + 350*x*y + 64*x + 36*y^4
            + 160*y^3 + 150*y^2 + 32*y + 4)
        + a^2*t^4 * (84*x^5 + 156*x^4*y + 314*x^4 + 84*x^3*y^2 + 424*x^3*y + 352*x^3 + 12*x^2*y^3
            + 150*x^2*y^2 + 306*x^2*y + 142*x^2 + 12*x*y^3 + 60*x*y^2 + 64*x*y + 16*x + 2*y^3
            + 4*y^2 + 2*y)
        + a^2*t^3 * (88*x^6 + 248*x^5*y + 680*x^5 + 244*x^4*y^2 + 1490*x^4*y + 1572*x^4
            + 96*x^3*y^3 + 1094*x^3*y^2 + 2476*x^3*y + 1440*x^3 + 12*x^2*y^4 + 312*x^2*y^3
            + 1270*x^2*y^2 + 1462*x^2*y + 524*x^2 + 28*x*y^4 + 264*x*y^3 + 494*x*y^2 + 286*x*y
            + 56*x + 16*y^4 + 70*y^3 + 56*y^2 + 10*y)
        + a^2*t^2 * (16*x^7 + 56*x^6*y + 355*x^6 + 72*x^5*y^2 + 1042*x^5*y + 1600*x^5 + 40*x^4*y^3
            + 1089*x^4*y^2 + 3756*x^4*y + 2801*x^4 + 8*x^3*y^4 + 472*x^3*y^3 + 3060*x^3*y^2
            + 4874*x^3*y + 2182*x^3 + 70*x^2*y^4 + 1018*x^2*y^3 + 2984*x^2*y^2 + 2538*x^2*y
            + 718*x^2 + 114*x*y^4 + 786*x*y^3 + 1158*x*y^2 + 476*x*y + 72*x + 61*y^4 + 220*y^3
            + 148*y^2 + 18*y)
        + a^2*t * (32*x^7 + 112*x^6*y + 428*x^6 + 144*x^5*y^2 + 1276*x^5*y + 1470*x^5 + 80*x^4*y^3
            + 1362*x^4*y^2 + 3584*x^4*y + 2136*x^4 + 16*x^3*y^4 + 608*x^3*y^3 + 3082*x^3*y^2
            + 4006*x^3*y + 1454*x^3 + 94*x^2*y^4 + 1106*x^2*y^3 + 2760*x^2*y^2 + 1922*x^2*y
            + 432*x^2 + 138*x*y^4 + 838*x*y^3 + 1084*x*y^2 + 350*x*y + 40*x + 78*y^4 + 242*y^3
            + 144*y^2 + 14*y)
        + a^2 * (16*x^7 + 56*x^6*y + 162*x^6 + 72*x^5*y^2 + 486*x^5*y + 468*x^5 + 40*x^4*y^3
            + 523*x^4*y^2 + 1170*x^4*y + 594*x^4 + 8*x^3*y^4 + 236*x^3*y^3 + 1044*x^3*y^2
            + 1188*x^3*y + 360*x^3 + 37*x^2*y^4 + 396*x^2*y^3 + 902*x^2*y^2 + 540*x^2*y + 96*x^2
            + 54*x*y^4 + 308*x*y^3 + 360*x*y^2 + 96*x*y + 8*x + 34*y^4 + 90*y^3 + 48*y^2 + 4*y)
        + a*t^4 * (20*x^6 + 48*x^5*y + 92*x^5 + 36*x^4*y^2 + 168*x^4*y + 134*x^4 + 8*x^3*y^3
            + 88*x^3*y^2 + 168*x^3*y + 76*x^3 + 12*x^2*y^3 + 54*x^2*y^2 + 56*x^2*y + 14*x^2
            + 4*x*y^3 + 8*x*y^2 + 4*x*y)
        + a*t^3 * (20*x^7 + 68*x^6*y + 178*x^6 + 84*x^5*y^2 + 494*x^5*y + 500*x^5 + 44*x^4*y^3
            + 480*x^4*y^2 + 1060*x^4*y + 590*x^4 + 8*x^3*y^4 + 190*x^3*y^3 + 766*x^3*y^2
            + 872*x^3*y + 300*x^3 + 26*x^2*y^4 + 234*x^2*y^3 + 450*x^2*y^2 + 272*x^2*y + 52*x^2
            + 28*x*y^4 + 114*x*y^3 + 100*x*y^2 + 22*x*y + 10*y^4 + 20*y^3 + 6*y^2)
        + a*t^2 * (2*x^8 + 8*x^7*y + 78*x^7 + 12*x^6*y^2 + 270*x^6*y + 438*x^6 + 8*x^5*y^3
            + 342*x^5*y^2 + 1272*x^5*y + 954*x^5 + 2*x^4*y^4 + 186*x^4*y^3 + 1318*x^4*y^2
            + 2190*x^4*y + 964*x^4 + 36*x^3*y^4 + 572*x^3*y^3 + 1792*x^3*y^2 + 1610*x^3*y
            + 444*x^3 + 88*x^2*y^4 + 644*x^2*y^3 + 1040*x^2*y^2 + 484*x^2*y + 72*x^2 + 88*x*y^4
            + 332*x*y^3 + 260*x*y^2 + 42*x*y + 34*y^4 + 64*y^3 + 18*y^2)
        + a*t * (4*x^8 + 16*x^7*y + 94*x^7 + 24*x^6*y^2 + 328*x^6*y + 418*x^6 + 16*x^5*y^3
            + 420*x^5*y^2 + 1240*x^5*y + 774*x^5 + 4*x^4*y^4 + 232*x^4*y^3 + 1322*x^4*y^2
            + 1868*x^4*y + 694*x^4 + 46*x^3*y^4 + 596*x^3*y^3 + 1638*x^3*y^2 + 1278*x^3*y
            + 292*x^3 + 96*x^2*y^4 + 638*x^2*y^3 + 952*x^2*y^2 + 376*x^2*y + 44*x^2 + 94*x*y^4
            + 344*x*y^3 + 252*x*y^2 + 34*x*y + 40*y^4 + 68*y^3 + 18*y^2)
        + a * (2*x^8 + 8*x^7*y + 36*x^7 + 12*x^6*y^2 + 126*x^6*y + 138*x^6 + 8*x^5*y^3
            + 162*x^5*y^2 + 414*x^5*y + 228*x^5 + 2*x^4*y^4 + 90*x^4*y^3 + 448*x^4*y^2 + 570*x^4*y
            + 186*x^4 + 18*x^3*y^4 + 206*x^3*y^3 + 524*x^3*y^2 + 372*x^3*y + 72*x^3 + 34*x^2*y^4
            + 216*x^2*y^3 + 308*x^2*y^2 + 108*x^2*y + 10*x^2 + 34*x*y^4 + 122*x*y^3 + 84*x*y^2
            + 10*x*y + 16*y^4 + 24*y^3 + 6*y^2)
        + t^4 * (2*x^7 + 6*x^6*y + 11*x^6 + 6*x^5*y^2 + 26*x^5*y + 20*x^5 + 2*x^4*y^3 + 19*x^4*y^2
            + 34*x^4*y + 15*x^4 + 4*x^3*y^3 + 16*x^3*y^2 + 16*x^3*y + 4*x^3 + 2*x^2*y^3
            + 4*x^2*y^2 + 2*x^2*y)
        + t^3 * (2*x^8 + 8*x^7*y + 20*x^7 + 12*x^6*y^2 + 68*x^6*y + 66*x^6 + 8*x^5*y^3
            + 84*x^5*y^2 + 180*x^5*y + 96*x^5 + 2*x^4*y^4 + 44*x^4*y^3 + 174*x^4*y^2 + 194*x^4*y
            + 64*x^4 + 8*x^3*y^4 + 72*x^3*y^3 + 140*x^3*y^2 + 86*x^3*y + 16*x^3 + 12*x^2*y^4
            + 50*x^2*y^3 + 48*x^2*y^2 + 12*x^2*y + 8*x*y^4 + 16*x*y^3 + 6*x*y^2 + 2*y^4 + 2*y^3)
        + t^2 * (7*x^8 + 28*x^7*y + 50*x^7 + 42*x^6*y^2 + 174*x^6*y + 133*x^6 + 28*x^5*y^3
            + 222*x^5*y^2 + 384*x^5*y + 168*x^5 + 7*x^4*y^4 + 122*x^4*y^3 + 403*x^4*y^2
            + 376*x^4*y + 102*x^4 + 24*x^3*y^4 + 186*x^3*y^3 + 320*x^3*y^2 + 162*x^3*y + 24*x^3
            + 34*x^2*y^4 + 136*x^2*y^3 + 121*x^2*y^2 + 24*x^2*y + 24*x*y^4 + 50*x*y^3 + 18*x*y^2
            + 7*y^4 + 6*y^3)
        + t * (8*x^8 + 32*x^7*y + 48*x^7 + 48*x^6*y^2 + 168*x^6*y + 112*x^6 + 32*x^5*y^3
            + 216*x^5*y^2 + 332*x^5*y + 128*x^5 + 8*x^4*y^4 + 120*x^4*y^3 + 360*x^4*y^2
            + 306*x^4*y + 72*x^4 + 24*x^3*y^4 + 172*x^3*y^3 + 284*x^3*y^2 + 130*x^3*y + 16*x^3
            + 32*x^2*y^4 + 130*x^2*y^3 + 114*x^2*y^2 + 20*x^2*y + 24*x*y^4 + 52*x*y^3 + 18*x*y^2
            + 8*y^4 + 6*y^3)
        + (3*x^8 + 12*x^7*y + 16*x^7 + 18*x^6*y^2 + 56*x^6*y + 34*x^6 + 12*x^5*y^3 + 72*x^5*y^2
            + 102*x^5*y + 36*x^5 + 3*x^4*y^4 + 40*x^4*y^3 + 112*x^4*y^2 + 90*x^4*y + 19*x^4
            + 8*x^3*y^4 + 54*x^3*y^3 + 88*x^3*y^2 + 38*x^3*y + 4*x^3 + 10*x^2*y^4 + 42*x^2*y^3
            + 37*x^2*y^2 + 6*x^2*y + 8*x*y^4 + 18*x*y^3 + 6*x*y^2 + 3*y^4 + 2*y^3))) := by
    unfold disc num ax2 bx2 cx2
    ring
  rw [← sub_pos, key]
  positivity

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The certificate of the stratum of the class 12.H in the chamber `r₁ ≤ r₃ ≤ r₂`.**  The
polynomial `16 DD - F²` is `64` times a polynomial with 745 monomials.  Each coefficient is
positive. -/
theorem gap_pos_high {a x y t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    num a (a + x + y) (a + x) (1 + t) ^ 2 < 16 * disc a (a + x + y) (a + x) (1 + t) := by
  have key : 16 * disc a (a + x + y) (a + x) (1 + t) - num a (a + x + y) (a + x) (1 + t) ^ 2
      = 64 * ((a^9*t^2 * (4)
        + a^9*t * (10)
        + a^9 * (4)
        + a^8*t^3 * (16)
        + a^8*t^2 * (26*x + 16*y + 67)
        + a^8*t * (62*x + 34*y + 76)
        + a^8 * (24*x + 12*y + 24)
        + a^7*t^4 * (16)
        + a^7*t^3 * (96*x + 64*y + 124)
        + a^7*t^2 * (76*x^2 + 88*x*y + 386*x + 24*y^2 + 236*y + 270)
        + a^7*t * (172*x^2 + 182*x*y + 424*x + 46*y^2 + 240*y + 222)
        + a^7 * (66*x^2 + 66*x*y + 128*x + 18*y^2 + 64*y + 60)
        + a^6*t^4 * (88*x + 64*y + 60)
        + a^6*t^3 * (252*x^2 + 320*x*y + 654*x + 96*y^2 + 440*y + 286)
        + a^6*t^2 * (132*x^3 + 216*x^2*y + 987*x^2 + 108*x*y^2 + 1148*x*y + 1378*x + 16*y^3
            + 322*y^2 + 866*y + 474)
        + a^6*t * (284*x^3 + 436*x^2*y + 1068*x^2 + 206*x*y^2 + 1162*x*y + 1092*x + 30*y^3
            + 322*y^2 + 630*y + 328)
        + a^6 * (112*x^3 + 168*x^2*y + 320*x^2 + 84*x*y^2 + 320*x*y + 280*x + 14*y^3 + 96*y^2
            + 140*y + 80)
        + a^5*t^4 * (204*x^2 + 288*x*y + 284*x + 96*y^2 + 208*y + 72)
        + a^5*t^3 * (380*x^3 + 688*x^2*y + 1484*x^2 + 384*x*y^2 + 1912*x*y + 1310*x + 64*y^3
            + 592*y^2 + 904*y + 286)
        + a^5*t^2 * (150*x^4 + 312*x^3*y + 1478*x^3 + 216*x^2*y^2 + 2456*x^2*y + 3100*x^2
            + 56*x*y^3 + 1272*x*y^2 + 3716*x*y + 2098*x + 4*y^4 + 204*y^3 + 1118*y^2 + 1352*y
            + 416)
        + a^5*t * (310*x^4 + 620*x^3*y + 1614*x^3 + 414*x^2*y^2 + 2540*x^2*y + 2448*x^2
            + 106*x*y^3 + 1284*x*y^2 + 2722*x*y + 1392*x + 8*y^4 + 212*y^3 + 832*y^2 + 816*y
            + 262)
        + a^5 * (130*x^4 + 260*x^3*y + 504*x^3 + 180*x^2*y^2 + 756*x^2*y + 630*x^2 + 50*x*y^3
            + 396*x*y^2 + 630*x*y + 320*x + 4*y^4 + 72*y^3 + 210*y^2 + 160*y + 60)
        + a^4*t^4 * (258*x^3 + 528*x^2*y + 551*x^2 + 336*x*y^2 + 784*x*y + 288*x + 64*y^3
            + 264*y^2 + 216*y + 35)
        + a^4*t^3 * (362*x^4 + 832*x^3*y + 1886*x^3 + 648*x^2*y^2 + 3482*x^2*y + 2532*x^2
            + 192*x*y^3 + 2020*x*y^2 + 3360*x*y + 1110*x + 16*y^4 + 360*y^3 + 1100*y^2 + 790*y
            + 130)
        + a^4*t^2 * (114*x^5 + 288*x^4*y + 1424*x^4 + 252*x^3*y^2 + 3032*x^3*y + 4020*x^3
            + 88*x^2*y^3 + 2188*x^2*y^2 + 6894*x^2*y + 4066*x^2 + 10*x*y^4 + 612*x*y^3
            + 3812*x*y^2 + 5028*x*y + 1556*x + 51*y^4 + 678*y^3 + 1648*y^2 + 1032*y + 179)
        + a^4*t * (230*x^5 + 570*x^4*y + 1604*x^4 + 490*x^3*y^2 + 3282*x^3*y + 3286*x^3
            + 170*x^2*y^3 + 2296*x^2*y^2 + 5288*x^2*y + 2724*x^2 + 20*x*y^4 + 638*x*y^3
            + 2878*x*y^2 + 3092*x*y + 934*x + 54*y^4 + 532*y^3 + 1052*y^2 + 558*y + 108)
        + a^4 * (104*x^5 + 260*x^4*y + 539*x^4 + 228*x^3*y^2 + 1078*x^3*y + 900*x^3 + 82*x^2*y^3
            + 757*x^2*y^2 + 1350*x^2*y + 640*x^2 + 10*x*y^4 + 218*x*y^3 + 750*x*y^2 + 640*x*y
            + 200*x + 19*y^4 + 150*y^3 + 240*y^2 + 100*y + 24)
        + a^3*t^4 * (192*x^4 + 504*x^3*y + 560*x^3 + 456*x^2*y^2 + 1156*x^2*y + 454*x^2
            + 160*x*y^3 + 744*x*y^2 + 664*x*y + 116*x + 16*y^4 + 144*y^3 + 232*y^2 + 92*y + 6)
        + a^3*t^3 * (224*x^5 + 616*x^4*y + 1454*x^4 + 600*x^3*y^2 + 3418*x^3*y + 2646*x^3
            + 240*x^2*y^3 + 2778*x^2*y^2 + 5044*x^2*y + 1770*x^2 + 32*x*y^4 + 888*x*y^3
            + 3100*x*y^2 + 2438*x*y + 416*x + 84*y^4 + 600*y^3 + 858*y^2 + 312*y + 22)
        + a^3*t^2 * (56*x^6 + 168*x^5*y + 898*x^5 + 180*x^4*y^2 + 2328*x^4*y + 3240*x^4
            + 80*x^3*y^3 + 2124*x^3*y^2 + 7108*x^3*y + 4422*x^3 + 12*x^2*y^4 + 796*x^2*y^3
            + 5430*x^2*y^2 + 7840*x^2*y + 2526*x^2 + 102*x*y^4 + 1668*x*y^3 + 4688*x*y^2
            + 3234*x*y + 548*x + 156*y^4 + 928*y^3 + 1170*y^2 + 380*y + 30)
        + a^3*t * (112*x^6 + 334*x^5*y + 1052*x^5 + 356*x^4*y^2 + 2658*x^4*y + 2808*x^4
            + 158*x^3*y^3 + 2358*x^3*y^2 + 5862*x^3*y + 3134*x^3 + 24*x^2*y^4 + 860*x^2*y^3
            + 4316*x^2*y^2 + 5152*x^2*y + 1560*x^2 + 108*x*y^4 + 1312*x*y^3 + 3052*x*y^2
            + 1810*x*y + 312*x + 124*y^4 + 632*y^3 + 694*y^2 + 192*y + 18)
        + a^3 * (54*x^6 + 162*x^5*y + 380*x^5 + 174*x^4*y^2 + 950*x^4*y + 836*x^4 + 78*x^3*y^3
            + 836*x^3*y^2 + 1672*x^3*y + 800*x^3 + 12*x^2*y^4 + 304*x^2*y^3 + 1208*x^2*y^2
            + 1200*x^2*y + 350*x^2 + 38*x*y^4 + 372*x*y^3 + 720*x*y^2 + 350*x*y + 64*x + 36*y^4
            + 160*y^3 + 150*y^2 + 32*y + 4)
        + a^2*t^4 * (84*x^5 + 264*x^4*y + 314*x^4 + 300*x^3*y^2 + 832*x^3*y + 352*x^3
            + 144*x^2*y^3 + 762*x^2*y^2 + 750*x^2*y + 142*x^2 + 24*x*y^4 + 272*x*y^3 + 504*x*y^2
            + 220*x*y + 16*x + 28*y^4 + 104*y^3 + 82*y^2 + 14*y)
        + a^2*t^3 * (88*x^6 + 280*x^5*y + 680*x^5 + 324*x^4*y^2 + 1910*x^4*y + 1572*x^4
            + 160*x^3*y^3 + 1934*x^3*y^2 + 3812*x^3*y + 1440*x^3 + 28*x^2*y^4 + 830*x^2*y^3
            + 3274*x^2*y^2 + 2858*x^2*y + 524*x^2 + 126*x*y^4 + 1136*x*y^3 + 1890*x*y^2 + 762*x*y
            + 56*x + 118*y^4 + 402*y^3 + 294*y^2 + 46*y)
        + a^2*t^2 * (16*x^7 + 56*x^6*y + 355*x^6 + 72*x^5*y^2 + 1088*x^5*y + 1600*x^5 + 40*x^4*y^3
            + 1204*x^4*y^2 + 4244*x^4*y + 2801*x^4 + 8*x^3*y^4 + 564*x^3*y^3 + 4036*x^3*y^2
            + 6330*x^3*y + 2182*x^3 + 93*x^2*y^4 + 1626*x^2*y^3 + 5168*x^2*y^2 + 4008*x^2*y
            + 718*x^2 + 234*x*y^4 + 1764*x*y^3 + 2628*x*y^2 + 960*x*y + 72*x + 186*y^4 + 582*y^3
            + 390*y^2 + 54*y)
        + a^2*t * (32*x^7 + 112*x^6*y + 428*x^6 + 144*x^5*y^2 + 1292*x^5*y + 1470*x^5 + 80*x^4*y^3
            + 1402*x^4*y^2 + 3766*x^4*y + 2136*x^4 + 16*x^3*y^4 + 640*x^3*y^3 + 3446*x^3*y^2
            + 4538*x^3*y + 1454*x^3 + 102*x^2*y^4 + 1336*x^2*y^3 + 3558*x^2*y^2 + 2440*x^2*y
            + 432*x^2 + 186*x*y^4 + 1208*x*y^3 + 1602*x*y^2 + 514*x*y + 40*x + 130*y^4 + 374*y^3
            + 226*y^2 + 26*y)
        + a^2 * (16*x^7 + 56*x^6*y + 162*x^6 + 72*x^5*y^2 + 486*x^5*y + 468*x^5 + 40*x^4*y^3
            + 523*x^4*y^2 + 1170*x^4*y + 594*x^4 + 8*x^3*y^4 + 236*x^3*y^3 + 1044*x^3*y^2
            + 1188*x^3*y + 360*x^3 + 37*x^2*y^4 + 396*x^2*y^3 + 902*x^2*y^2 + 540*x^2*y + 96*x^2
            + 54*x*y^4 + 308*x*y^3 + 360*x*y^2 + 96*x*y + 8*x + 34*y^4 + 90*y^3 + 48*y^2 + 4*y)
        + a*t^4 * (20*x^6 + 72*x^5*y + 92*x^5 + 96*x^4*y^2 + 292*x^4*y + 134*x^4 + 56*x^3*y^3
            + 336*x^3*y^2 + 368*x^3*y + 76*x^3 + 12*x^2*y^4 + 164*x^2*y^3 + 354*x^2*y^2
            + 172*x^2*y + 14*x^2 + 28*x*y^4 + 136*x*y^3 + 124*x*y^2 + 24*x*y + 16*y^4 + 28*y^3
            + 10*y^2)
        + a*t^3 * (20*x^7 + 72*x^6*y + 178*x^6 + 96*x^5*y^2 + 574*x^5*y + 500*x^5 + 56*x^4*y^3
            + 680*x^4*y^2 + 1440*x^4*y + 590*x^4 + 12*x^3*y^4 + 350*x^3*y^3 + 1526*x^3*y^2
            + 1488*x^3*y + 300*x^3 + 66*x^2*y^4 + 704*x^2*y^3 + 1374*x^2*y^2 + 628*x^2*y + 52*x^2
            + 118*x*y^4 + 530*x*y^3 + 456*x*y^2 + 82*x*y + 64*y^4 + 108*y^3 + 36*y^2)
        + a*t^2 * (2*x^8 + 8*x^7*y + 78*x^7 + 12*x^6*y^2 + 276*x^6*y + 438*x^6 + 8*x^5*y^3
            + 360*x^5*y^2 + 1356*x^5*y + 954*x^5 + 2*x^4*y^4 + 204*x^4*y^3 + 1528*x^4*y^2
            + 2580*x^4*y + 964*x^4 + 42*x^3*y^4 + 740*x^3*y^3 + 2572*x^3*y^2 + 2246*x^3*y
            + 444*x^3 + 130*x^2*y^4 + 1132*x^2*y^3 + 1994*x^2*y^2 + 848*x^2*y + 72*x^2 + 186*x*y^4
            + 774*x*y^3 + 624*x*y^2 + 102*x*y + 96*y^4 + 156*y^3 + 48*y^2)
        + a*t * (4*x^8 + 16*x^7*y + 94*x^7 + 24*x^6*y^2 + 330*x^6*y + 418*x^6 + 16*x^5*y^3
            + 426*x^5*y^2 + 1268*x^5*y + 774*x^5 + 4*x^4*y^4 + 238*x^4*y^3 + 1392*x^4*y^2
            + 2002*x^4*y + 694*x^4 + 48*x^3*y^4 + 652*x^3*y^3 + 1906*x^3*y^2 + 1498*x^3*y
            + 292*x^3 + 110*x^2*y^4 + 808*x^2*y^3 + 1282*x^2*y^2 + 500*x^2*y + 44*x^2 + 130*x*y^4
            + 502*x*y^3 + 376*x*y^2 + 54*x*y + 64*y^4 + 100*y^3 + 28*y^2)
        + a * (2*x^8 + 8*x^7*y + 36*x^7 + 12*x^6*y^2 + 126*x^6*y + 138*x^6 + 8*x^5*y^3
            + 162*x^5*y^2 + 414*x^5*y + 228*x^5 + 2*x^4*y^4 + 90*x^4*y^3 + 448*x^4*y^2 + 570*x^4*y
            + 186*x^4 + 18*x^3*y^4 + 206*x^3*y^3 + 524*x^3*y^2 + 372*x^3*y + 72*x^3 + 34*x^2*y^4
            + 216*x^2*y^3 + 308*x^2*y^2 + 108*x^2*y + 10*x^2 + 34*x*y^4 + 122*x*y^3 + 84*x*y^2
            + 10*x*y + 16*y^4 + 24*y^3 + 6*y^2)
        + t^4 * (2*x^7 + 8*x^6*y + 11*x^6 + 12*x^5*y^2 + 40*x^5*y + 20*x^5 + 8*x^4*y^3
            + 54*x^4*y^2 + 66*x^4*y + 15*x^4 + 2*x^3*y^4 + 32*x^3*y^3 + 80*x^3*y^2 + 44*x^3*y
            + 4*x^3 + 7*x^2*y^4 + 42*x^2*y^3 + 46*x^2*y^2 + 10*x^2*y + 8*x*y^4 + 20*x*y^3
            + 8*x*y^2 + 3*y^4 + 2*y^3)
        + t^3 * (2*x^8 + 8*x^7*y + 20*x^7 + 12*x^6*y^2 + 72*x^6*y + 66*x^6 + 8*x^5*y^3
            + 96*x^5*y^2 + 216*x^5*y + 96*x^5 + 2*x^4*y^4 + 56*x^4*y^3 + 264*x^4*y^2 + 286*x^4*y
            + 64*x^4 + 12*x^3*y^4 + 144*x^3*y^3 + 324*x^3*y^2 + 170*x^3*y + 16*x^3 + 30*x^2*y^4
            + 166*x^2*y^3 + 174*x^2*y^2 + 36*x^2*y + 32*x*y^4 + 78*x*y^3 + 30*x*y^2 + 12*y^4
            + 8*y^3)
        + t^2 * (7*x^8 + 28*x^7*y + 50*x^7 + 42*x^6*y^2 + 176*x^6*y + 133*x^6 + 28*x^5*y^3
            + 228*x^5*y^2 + 414*x^5*y + 168*x^5 + 7*x^4*y^4 + 128*x^4*y^3 + 478*x^4*y^2
            + 464*x^4*y + 102*x^4 + 26*x^3*y^4 + 246*x^3*y^3 + 496*x^3*y^2 + 246*x^3*y + 24*x^3
            + 49*x^2*y^4 + 248*x^2*y^3 + 247*x^2*y^2 + 48*x^2*y + 48*x*y^4 + 114*x*y^3 + 42*x*y^2
            + 18*y^4 + 12*y^3)
        + t * (8*x^8 + 32*x^7*y + 48*x^7 + 48*x^6*y^2 + 168*x^6*y + 112*x^6 + 32*x^5*y^3
            + 216*x^5*y^2 + 340*x^5*y + 128*x^5 + 8*x^4*y^4 + 120*x^4*y^3 + 380*x^4*y^2
            + 334*x^4*y + 72*x^4 + 24*x^3*y^4 + 188*x^3*y^3 + 340*x^3*y^2 + 158*x^3*y + 16*x^3
            + 36*x^2*y^4 + 166*x^2*y^3 + 156*x^2*y^2 + 28*x^2*y + 32*x*y^4 + 74*x*y^3 + 26*x*y^2
            + 12*y^4 + 8*y^3)
        + (3*x^8 + 12*x^7*y + 16*x^7 + 18*x^6*y^2 + 56*x^6*y + 34*x^6 + 12*x^5*y^3 + 72*x^5*y^2
            + 102*x^5*y + 36*x^5 + 3*x^4*y^4 + 40*x^4*y^3 + 112*x^4*y^2 + 90*x^4*y + 19*x^4
            + 8*x^3*y^4 + 54*x^3*y^3 + 88*x^3*y^2 + 38*x^3*y + 4*x^3 + 10*x^2*y^4 + 42*x^2*y^3
            + 37*x^2*y^2 + 6*x^2*y + 8*x*y^4 + 18*x*y^3 + 6*x*y^2 + 3*y^4 + 2*y^3))) := by
    unfold disc num ax2 bx2 cx2
    ring
  rw [← sub_pos, key]
  positivity

/-- The value at `-1` of the quadratic of the place `h2` does not change when `r₁` and `r₃` change
places. -/
theorem qh2_swap (r1 r2 r3 m : ℝ) :
    ah2 r3 r2 r1 m - bh2 r3 r2 r1 m + ch2 r3 r2 r1 m
      = ah2 r1 r2 r3 m - bh2 r1 r2 r3 m + ch2 r1 r2 r3 m := by
  unfold ah2 bh2 ch2
  ring

set_option maxHeartbeats 4000000 in
/-- **THE SHEET WITH NEGATIVE PARAMETERS (CF8, section 4.2, step 7 b).**  For `r₁ ≤ r₃ < -1`,
`r₂ > 0` and `m > -r₁`, the value at `-1` of the quadratic of the place `h2` is negative.  With
`r₃ = -(1 + u)`, `r₁ = -(1 + u + w)` and `m = 1 + u + w + v` the value is minus a polynomial with
183 monomials.  Each coefficient is positive. -/
theorem qh2_neg_of_le {r1 r2 r3 m : ℝ} (h13 : r1 ≤ r3) (hr3 : r3 < -1) (hr2 : 0 < r2)
    (hm : -r1 < m) : ah2 r1 r2 r3 m - bh2 r1 r2 r3 m + ch2 r1 r2 r3 m < 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = -r3 - 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = r3 - r1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = m + r1 := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    linarith
  have hw0 : 0 ≤ w := by
    rw [hw]
    linarith
  have hv0 : 0 < v := by
    rw [hv]
    linarith
  have e : ah2 r1 r2 r3 m - bh2 r1 r2 r3 m + ch2 r1 r2 r3 m
      = -(u^6 * (4*r2^2)
        + u^5*v * (32*r2^2 + 8*r2)
        + u^5 * (28*w*r2^2 + 4*w*r2 + 16*r2^2)
        + u^4*v^2 * (84*r2^2 + 32*r2 + 4)
        + u^4*v * (164*w*r2^2 + 52*w*r2 + 4*w + 112*r2^2 + 32*r2)
        + u^4 * (76*w^2*r2^2 + 16*w^2*r2 + 96*w*r2^2 + 16*w*r2 + 24*r2^2)
        + u^3*v^3 * (88*r2^2 + 40*r2 + 8)
        + u^3*v^2 * (300*w*r2^2 + 124*w*r2 + 20*w + 248*r2^2 + 112*r2 + 16)
        + u^3*v * (316*w^2*r2^2 + 108*w^2*r2 + 12*w^2 + 472*w*r2^2 + 176*w*r2 + 16*w + 144*r2^2
            + 48*r2)
        + u^3 * (104*w^3*r2^2 + 24*w^3*r2 + 212*w^2*r2^2 + 52*w^2*r2 + 120*w*r2^2 + 24*w*r2
            + 16*r2^2)
        + u^2*v^4 * (32*r2^2 + 16*r2)
        + u^2*v^3 * (196*w*r2^2 + 92*w*r2 + 12*w + 200*r2^2 + 104*r2 + 24)
        + u^2*v^2 * (376*w^2*r2^2 + 156*w^2*r2 + 24*w^2 + 672*w*r2^2 + 324*w*r2 + 60*w + 260*r2^2
            + 144*r2 + 24)
        + u^2*v * (288*w^3*r2^2 + 96*w^3*r2 + 12*w^3 + 692*w^2*r2^2 + 280*w^2*r2 + 36*w^2
            + 476*w*r2^2 + 216*w*r2 + 24*w + 80*r2^2 + 32*r2)
        + u^2 * (76*w^4*r2^2 + 16*w^4*r2 + 220*w^3*r2^2 + 60*w^3*r2 + 204*w^2*r2^2 + 60*w^2*r2
            + 64*w*r2^2 + 16*w*r2 + 4*r2^2)
        + u*v^4 * (32*w*r2^2 + 16*w*r2 + 48*r2^2 + 24*r2)
        + u*v^3 * (132*w^2*r2^2 + 60*w^2*r2 + 4*w^2 + 296*w*r2^2 + 152*w*r2 + 24*w + 144*r2^2
            + 88*r2 + 24)
        + u*v^2 * (196*w^3*r2^2 + 76*w^3*r2 + 8*w^3 + 564*w^2*r2^2 + 268*w^2*r2 + 48*w^2
            + 476*w*r2^2 + 276*w*r2 + 60*w + 112*r2^2 + 80*r2 + 16)
        + u*v * (124*w^4*r2^2 + 36*w^4*r2 + 4*w^4 + 424*w^3*r2^2 + 168*w^3*r2 + 24*w^3
            + 476*w^2*r2^2 + 236*w^2*r2 + 36*w^2 + 192*w*r2^2 + 112*w*r2 + 16*w + 16*r2^2 + 8*r2)
        + u * (28*w^5*r2^2 + 4*w^5*r2 + 108*w^4*r2^2 + 28*w^4*r2 + 144*w^3*r2^2 + 48*w^3*r2
            + 76*w^2*r2^2 + 28*w^2*r2 + 12*w*r2^2 + 4*w*r2)
        + v^4 * (8*w^2*r2^2 + 4*w^2*r2 + 24*w*r2^2 + 12*w*r2 + 16*r2^2 + 8*r2)
        + v^3 * (28*w^3*r2^2 + 12*w^3*r2 + 100*w^2*r2^2 + 48*w^2*r2 + 4*w^2 + 104*w*r2^2 + 60*w*r2
            + 12*w + 32*r2^2 + 24*r2 + 8)
        + v^2 * (36*w^4*r2^2 + 12*w^4*r2 + 148*w^3*r2^2 + 64*w^3*r2 + 8*w^3 + 200*w^2*r2^2
            + 112*w^2*r2 + 24*w^2 + 104*w*r2^2 + 76*w*r2 + 20*w + 16*r2^2 + 16*r2 + 4)
        + v * (20*w^5*r2^2 + 4*w^5*r2 + 92*w^4*r2^2 + 32*w^4*r2 + 4*w^4 + 148*w^3*r2^2 + 72*w^3*r2
            + 12*w^3 + 100*w^2*r2^2 + 64*w^2*r2 + 12*w^2 + 24*w*r2^2 + 20*w*r2 + 4*w)
        + (4*w^6*r2^2 + 20*w^5*r2^2 + 4*w^5*r2 + 36*w^4*r2^2 + 12*w^4*r2 + 28*w^3*r2^2 + 12*w^3*r2
            + 8*w^2*r2^2 + 4*w^2*r2)) := by
    rw [hu, hw, hv]
    unfold ah2 bh2 ch2
    ring
  rw [e, neg_lt_zero]
  positivity

/-- **THE SHEET WITH NEGATIVE PARAMETERS HAS NO WEIGHT IN `(0, 1)` AT THE PLACE `h2` (CF8, section
4.2, step 7 b).**  For `r₁, r₃ < -1`, `r₂ > 0` and `m > -r₁`, `m > -r₃`, two completions do not have
the diagonals of the place `h2` on the two sides of `-1`.  The first coefficient of the quadratic of
the place and its value at `-1` are negative, and two roots on the two sides of `-1` give a product
that is not positive. -/
theorem false_of_neg_sheet {r1 r2 r3 m x1 x2 x3 z1 z2 z3 x1' x2' x3' z1' z2' z3' : ℝ}
    (hr1 : r1 < -1) (hr3 : r3 < -1) (hr2 : 0 < r2) (hm1 : -r1 < m) (hm3 : -r3 < m)
    (h : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 * m / r3)
      (-1 - 2 * r1) (-1 - 2 * r2) (-1 - 2 * r3) (1 - 2 * m)
      x1 x2 x3 z1 z2 z3)
    (h' : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 * m / r3)
      (-1 - 2 * r1) (-1 - 2 * r2) (-1 - 2 * r3) (1 - 2 * m)
      x1' x2' x3' z1' z2' z3')
    (hx2lo : x2' < -1) (hx2hi : -1 < x2) : False := by
  have hr1' : r1 ≠ 0 := by linarith
  have hr2' : r2 ≠ 0 := hr2.ne'
  have hr3' : r3 ≠ 0 := by linarith
  have P := isPolyCompletion hr1' hr2' hr3' h
  have P' := isPolyCompletion hr1' hr2' hr3' h'
  have q := place_h2 hr2' hr3' P
  have q' := place_h2 hr2' hr3' P'
  have hneg : ah2 r1 r2 r3 m - bh2 r1 r2 r3 m + ch2 r1 r2 r3 m < 0 := by
    rcases le_total r1 r3 with h13 | h13
    · exact qh2_neg_of_le h13 hr3 hr2 hm1
    · rw [← qh2_swap]
      exact qh2_neg_of_le h13 hr1 hr2 hm3
  have hpos := Light8.lead_pos_of_straddle hx2lo hx2hi q' q hneg
  have hnonpos : ah2 r1 r2 r3 m < 0 := by
    unfold ah2
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- **The certificate of the stratum of the class 12.H.**  The numerator `F` of the weight sum has
`F² < 16 DD` for positive parameters and `m ≥ 1`.  The chambers of the certificates are the cases of
the proof. -/
theorem num_sq_lt {r1 r2 r3 m : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 1 ≤ m) :
    num r1 r2 r3 m ^ 2 < 16 * disc r1 r2 r3 m := by
  wlog h13 : r1 ≤ r3 with H
  · have h := H hr3 hr2 hr1 hm (le_of_not_ge h13)
    rwa [num_swap, disc_swap] at h
  rcases le_total r2 r1 with h21 | h21
  · have h := gap_pos_low (a := r2) (x := r1 - r2) (y := r3 - r1) (t := m - 1) hr2
      (sub_nonneg.mpr h21) (sub_nonneg.mpr h13) (sub_nonneg.mpr hm)
    rw [show r2 + (r1 - r2) = r1 by ring, show r1 + (r3 - r1) = r3 by ring,
      show 1 + (m - 1) = m by ring] at h
    exact h
  · rcases le_total r2 r3 with h23 | h23
    · have h := gap_pos_mid (a := r1) (x := r2 - r1) (y := r3 - r2) (t := m - 1) hr1
        (sub_nonneg.mpr h21) (sub_nonneg.mpr h23) (sub_nonneg.mpr hm)
      rw [show r1 + (r2 - r1) = r2 by ring, show r2 + (r3 - r2) = r3 by ring,
        show 1 + (m - 1) = m by ring] at h
      exact h
    · have h := gap_pos_high (a := r1) (x := r3 - r1) (y := r2 - r3) (t := m - 1) hr1
        (sub_nonneg.mpr h13) (sub_nonneg.mpr h23) (sub_nonneg.mpr hm)
      rw [show r1 + (r3 - r1) = r3 by ring, show r3 + (r2 - r3) = r2 by ring,
        show 1 + (m - 1) = m by ring] at h
      exact h

/-- **THE WEIGHT SUM ON THE STRATUM OF THE CLASS 12.H (CF8, section 4.2, steps 8 and 9).**  Two
completions on the stratum with positive parameters and `m > 1` have the diagonals `xᵢ' < xᵢ` and
`zⱼ < zⱼ'`.  Then the six weights have a sum above one.  Each first coefficient is positive for
`m ≥ 1`, the six discriminants are squares times one polynomial `DD`, and the sum is
`3 - F / (2 √DD)`. -/
theorem one_lt_weight_sum {r1 r2 r3 m x1 x2 x3 z1 z2 z3 x1' x2' x3' z1' z2' z3' : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hm : 1 < m)
    (h : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 * m / r3)
      (-1 - 2 * r1) (-1 - 2 * r2) (-1 - 2 * r3) (1 - 2 * m)
      x1 x2 x3 z1 z2 z3)
    (h' : IsCompletion (-1 - 2 * m / r1) (-1 - 2 / r2) (-1 - 2 * m / r3)
      (-1 - 2 * r1) (-1 - 2 * r2) (-1 - 2 * r3) (1 - 2 * m)
      x1' x2' x3' z1' z2' z3')
    (hx1 : x1' < x1) (hx2 : x2' < x2) (hx3 : x3' < x3) (hz1 : z1 < z1') (hz2 : z2 < z2')
    (hz3 : z3 < z3') :
    1 < (-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
      + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
      + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) := by
  have hm0 : 0 < m := by linarith
  have P := isPolyCompletion hr1.ne' hr2.ne' hr3.ne' h
  have P' := isPolyCompletion hr1.ne' hr2.ne' hr3.ne' h'
  have qh1 := place_h1 hr1.ne' hr3.ne' P
  have qh1' := place_h1 hr1.ne' hr3.ne' P'
  have qx1 := place_x1 hr1.ne' hr2.ne' hr3.ne' P
  have qx1' := place_x1 hr1.ne' hr2.ne' hr3.ne' P'
  have qh2 := place_h2 hr2.ne' hr3.ne' P
  have qh2' := place_h2 hr2.ne' hr3.ne' P'
  have qx2 := place_x2 hr1.ne' hr2.ne' hr3.ne' P
  have qx2' := place_x2 hr1.ne' hr2.ne' hr3.ne' P'
  have qh3 := place_h3 hr2.ne' hr3.ne' P
  have qh3' := place_h3 hr2.ne' hr3.ne' P'
  have qx3 := place_x3 hr1.ne' hr2.ne' hr3.ne' P
  have qx3' := place_x3 hr1.ne' hr2.ne' hr3.ne' P'
  have pa_h1 : 0 < ah1 r1 r2 r3 m := ah1_pos hr1 hr2 hr3 hm.le
  have pa_x1 : 0 < ax1 r1 r2 r3 m := ax1_pos hr1 hr2 hr3 hm.le
  have pa_h2 : 0 < ah2 r1 r2 r3 m := ah2_pos hr1 hr2 hr3
  have pa_x2 : 0 < ax2 r1 r2 r3 m := ax2_pos hr1 hr2 hr3 hm0
  have pa_h3 : 0 < ah3 r1 r2 r3 m := ah3_pos hr1 hr2 hr3 hm.le
  have pa_x3 : 0 < ax3 r1 r2 r3 m := ax3_pos hr1 hr2 hr3 hm.le
  have hcert := num_sq_lt hr1 hr2 hr3 hm.le
  have hD : 0 < disc r1 r2 r3 m := by linarith only [hcert, sq_nonneg (num r1 r2 r3 m)]
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = disc r1 r2 r3 m :=
    ⟨Real.sqrt (disc r1 r2 r3 m), Real.sqrt_pos.mpr hD, Real.sq_sqrt hD.le⟩
  have hγ : 0 < r1 * r2 * r3 := by positivity
  have w_h1 := Light8.place_weight pa_h1 hx1 qh1' qh1
    (by positivity : (0 : ℝ) < r1) hγ (disc_h1 r1 r2 r3 m) hσ hσ2
  have w_x1 := Light8.place_weight pa_x1 hz1 qx1 qx1'
    (by positivity : (0 : ℝ) < r1 * r2 * r3) hγ (disc_x1 r1 r2 r3 m) hσ hσ2
  have w_h2 := Light8.place_weight pa_h2 hx2 qh2' qh2
    (by positivity : (0 : ℝ) < r2) hγ (disc_h2 r1 r2 r3 m) hσ hσ2
  have w_x2 := Light8.place_weight pa_x2 hz2 qx2 qx2'
    (by positivity : (0 : ℝ) < r1 * r2 * r3) hγ (disc_x2 r1 r2 r3 m) hσ hσ2
  have w_h3 := Light8.place_weight pa_h3 hx3 qh3' qh3
    (by positivity : (0 : ℝ) < r3) hγ (disc_h3 r1 r2 r3 m) hσ hσ2
  have w_x3 := Light8.place_weight pa_x3 hz3 qx3 qx3'
    (by positivity : (0 : ℝ) < r1 * r2 * r3) hγ (disc_x3 r1 r2 r3 m) hσ hσ2
  have hnum : num r1 r2 r3 m < 4 * σ := by
    by_contra hc
    push Not at hc
    have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 4 * σ) hc
    linarith only [hsq, hcert, hσ2]
  have key : 2 * (r1 * r2 * r3) * σ * ((-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
        + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) - 1)
      = (r1 * r2 * r3) * (4 * σ - num r1 r2 r3 m) := by
    linear_combination w_h1 + w_x1 + w_h2 + w_x2 + w_h3 + w_x3 - num_sum r1 r2 r3 m
  have hpos : 0 < 2 * (r1 * r2 * r3) * σ * ((-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
        + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) - 1) := by
    rw [key]
    exact mul_pos hγ (sub_pos.mpr hnum)
  have h2 : 0 < 2 * (r1 * r2 * r3) * σ := by positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_left h2).mp hpos)

end SheetH

/-! ## The class 12.H: the vector form with explicit vectors -/

open Light9 LightAtom LinkConfig TightFour SpectralChain in
set_option maxHeartbeats 16000000 in
/-- **THEOREM H12, THE VECTOR FORM WITH A BASIS AND EXPLICIT VECTORS (CF8, section 4.2).**  The
heavy atoms `h₁, h₂, h₃` are the atoms `5, 1, 4` of CF8, and the light atoms `x₁, x₂, x₃` are the
atoms `3, 6, 2`.  Eight of the nine triples `hᵢ, hⱼ, x` are tight, and the ninth triple
`h₁, h₃, x₂` (the triple 456) is not positive semidefinite.  The gap of the heavy atoms (the
triple 145) is not positive semidefinite.  The three triples of one heavy atom and two light
atoms `h₂ x₁ x₃`, `h₁ x₂ x₃`, `h₃ x₁ x₂` (123, 256, 346) and the light triple (236) are tight.  The
heavy atoms are a basis with square norms above one, the light atoms are not zero, and the
Parseval identity holds with weights `0 < sᵢ < 1` on the heavy atoms and `0 < uⱼ` on the light
atoms.  Then the weight sum is above one.

The proof.  The form `F` of the heavy atoms has a negative determinant and the inverse `N`.  The
triple 123 gives the sign relation of `Gtz.Light8.sign_relation`, and the two pair lemmas of CF8
follow with no weight: if `β₂ = 0`, the heavy atoms are in one plane, and if `τ₂ = 0`, the light
atoms are in one plane (`Gtz.Light8.triple_eq_zero_of_readings`).  The gauge gives the cross block
`[[-1, 1, 1], [1, e, 1], [1, 1, -1]]` with `e² > 1`.  The triples 123, 256 and 346 give the stratum
`A₂ B₂ = 1`, `A₁ B₁ = A₃ B₃ = m`, `e = 1 - 2 m`.  The sign cases of the readings are four sheets.
One affine completion equation removes the two mixed sheets, the weight of `h₂` removes the
sheet with negative parameters (`Gtz.H12.SheetH.false_of_neg_sheet`), and the certificate
(`Gtz.H12.SheetH.one_lt_weight_sum`) gives the weight sum on the fourth sheet.  Real-only. -/
theorem one_lt_weight_sum_of_basis {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 u1 u2 u3 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hs1' : s1 < 1) (hs2' : s2 < 1)
    (hs3' : s3 < 1) (hu1 : 0 < u1) (hu2 : 0 < u2) (hu3 : 0 < u3)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + u1 • atomMatrix x1
      + u2 • atomMatrix x2 + u3 • atomMatrix x3 = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hx3 : x3 ≠ 0) (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0)
    (t12a : IsTightGap (lightTripleGap h1 h2 x1)) (t12b : IsTightGap (lightTripleGap h1 h2 x2))
    (t12c : IsTightGap (lightTripleGap h1 h2 x3))
    (t13a : IsTightGap (lightTripleGap h1 h3 x1)) (t13c : IsTightGap (lightTripleGap h1 h3 x3))
    (t23a : IsTightGap (lightTripleGap h2 h3 x1)) (t23b : IsTightGap (lightTripleGap h2 h3 x2))
    (t23c : IsTightGap (lightTripleGap h2 h3 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hfree : ¬ (lightTripleGap h1 h3 x2).PosSemidef)
    (hm2 : IsTightGap (lightTripleGap h2 x1 x3)) (hm1 : IsTightGap (lightTripleGap h1 x2 x3))
    (hm3 : IsTightGap (lightTripleGap h3 x1 x2)) (hX : IsTightGap (lightTripleGap x1 x2 x3)) :
    1 < s1 + s2 + s3 + u1 + u2 + u3 := by
  -- the form of the three heavy atoms and its inverse
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin 3) (Fin 3) ℝ, F = lightTripleGap h1 h2 h3 := ⟨_, rfl⟩
  have hFdef : F = atomMatrix h1 + atomMatrix h2 + atomMatrix h3 - 1 := hF
  have hdet : F.det < 0 := by
    rw [hF]
    exact (not_posSemidef_iff_det_neg_of_covered t12a t13a t23a).mp hH
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hdet.ne
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 3) (Fin 3) ℝ, N = F⁻¹ := ⟨_, rfl⟩
  have hFN : F * N = 1 := by
    rw [hN]
    exact Matrix.mul_nonsing_inv F hunit
  have hNF : N * F = 1 := by
    rw [hN]
    exact Matrix.nonsing_inv_mul F hunit
  have hsym : Nᵀ = N := by
    rw [hN, Matrix.transpose_nonsing_inv, hF, gap_transpose]
  have hdetN : N.det < 0 := by
    have h := congrArg Matrix.det hFN
    rw [det_mul, det_one] at h
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (neg_nonneg.mpr hdet.le) hc]
  -- the two pair gaps with a positive semidefinite triple
  have Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2 :=
    pairGap_pos hh2 t23a t23c hm2.1
  have Δ12 : 0 < (h2 ⬝ᵥ h2 - 1) * (h1 ⬝ᵥ h1 - 1) - (h2 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh2 (by rw [gap_swap]; exact t12a) (by rw [gap_swap]; exact t12c) hm2.1
  rw [dotProduct_comm h2 h1] at Δ12
  -- the pair gap of h₁ and h₃ is not negative
  have Δ13 : (h1 ⬝ᵥ h3) ^ 2 ≤ (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) :=
    sq_le_mul_of_forall_nonneg (A := h1 ⬝ᵥ h1 - 1) (B := h1 ⬝ᵥ h3) (C := h3 ⬝ᵥ h3 - 1)
      fun s t => by
        have k := (gram_of_isTightGap t13a).1 s t 0
        linarith
  -- the numbers β
  obtain ⟨β1, hβ1⟩ : ∃ β : ℝ, β = 1 - h1 ⬝ᵥ (N *ᵥ h1) := ⟨_, rfl⟩
  obtain ⟨β2, hβ2⟩ : ∃ β : ℝ, β = 1 - h2 ⬝ᵥ (N *ᵥ h2) := ⟨_, rfl⟩
  obtain ⟨β3, hβ3⟩ : ∃ β : ℝ, β = 1 - h3 ⬝ᵥ (N *ᵥ h3) := ⟨_, rfl⟩
  have hβ1pos : 0 < β1 := by
    have e := N1037.det_sub_atom_of_mul hFN h1
    have e' : F - atomMatrix h1 = atomMatrix h2 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ1] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ2nn : 0 ≤ β2 := by
    have e := N1037.det_sub_atom_of_mul hFN h2
    have e' : F - atomMatrix h2 = atomMatrix h1 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ2] at e
    exact nonneg_of_neg_mul_nonpos hdet (by rw [← e]; linarith)
  have hβ3pos : 0 < β3 := by
    have e := N1037.det_sub_atom_of_mul hFN h3
    have e' : F - atomMatrix h3 = atomMatrix h1 + atomMatrix h2 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ3] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  -- the numbers τ and the squares of the cross readings
  obtain ⟨τ1, hτ1⟩ : ∃ τ : ℝ, τ = -1 - x1 ⬝ᵥ (N *ᵥ x1) := ⟨_, rfl⟩
  obtain ⟨τ2, hτ2⟩ : ∃ τ : ℝ, τ = -1 - x2 ⬝ᵥ (N *ᵥ x2) := ⟨_, rfl⟩
  obtain ⟨τ3, hτ3⟩ : ∃ τ : ℝ, τ = -1 - x3 ⬝ᵥ (N *ᵥ x3) := ⟨_, rfl⟩
  have cross : ∀ {p x : Fin 3 → ℝ}, (F - atomMatrix p + atomMatrix x).det = 0 →
      (p ⬝ᵥ (N *ᵥ x)) ^ 2 = (1 - p ⬝ᵥ (N *ᵥ p)) * (-1 - x ⬝ᵥ (N *ᵥ x)) := fun {p x} h0 => by
    have e := N1037.det_sub_add_atom hFN hsym p x
    rw [h0] at e
    have e' := (mul_eq_zero.mp e.symm).resolve_left hdet.ne
    linear_combination e'
  have n11 : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β1 * τ1 := by
    rw [hβ1, hτ1]
    exact cross (by rw [hF, gap_replace_first]; exact t23a.2)
  have n12 : (h1 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β1 * τ2 := by
    rw [hβ1, hτ2]
    exact cross (by rw [hF, gap_replace_first]; exact t23b.2)
  have n13 : (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β1 * τ3 := by
    rw [hβ1, hτ3]
    exact cross (by rw [hF, gap_replace_first]; exact t23c.2)
  have n21 : (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β2 * τ1 := by
    rw [hβ2, hτ1]
    exact cross (by rw [hF, gap_replace_second]; exact t13a.2)
  have n23 : (h2 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β2 * τ3 := by
    rw [hβ2, hτ3]
    exact cross (by rw [hF, gap_replace_second]; exact t13c.2)
  have n31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β3 * τ1 := by
    rw [hβ3, hτ1]
    exact cross (by rw [hF, gap_replace_third]; exact t12a.2)
  have n32 : (h3 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β3 * τ2 := by
    rw [hβ3, hτ2]
    exact cross (by rw [hF, gap_replace_third]; exact t12b.2)
  have n33 : (h3 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β3 * τ3 := by
    rw [hβ3, hτ3]
    exact cross (by rw [hF, gap_replace_third]; exact t12c.2)
  -- the free place: the gap of h₁, h₃, x₂ has a negative determinant
  have n22 : β2 * τ2 < (h2 ⬝ᵥ (N *ᵥ x2)) ^ 2 := by
    have hneg : (lightTripleGap h1 h3 x2).det < 0 :=
      (not_posSemidef_iff_det_neg_of_covered (a := h1) (b := h3) (c := x2) (p := x1) (q := h2)
        (r := h2) t13a (isTightGap_of_eq t12b (by simp only [lightTripleGap]; abel))
        (isTightGap_of_eq t23b (by simp only [lightTripleGap]; abel))).mp hfree
    have e := N1037.det_sub_add_atom hFN hsym h2 x2
    rw [hF, gap_replace_second, ← hF, ← hβ2] at e
    rw [e] at hneg
    have h := pos_of_neg_mul_neg hdet hneg
    rw [hτ2]
    linarith
  have hτpos : ∀ {x : Fin 3 → ℝ} {τ : ℝ}, x ≠ 0 → (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ →
      (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ → (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ → 0 < τ := by
    intro x τ hx0 e1 e2 e3
    have hnn : 0 ≤ τ := by
      by_contra hc
      push Not at hc
      linarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ x)), mul_pos hβ1pos (neg_pos.mpr hc)]
    rcases hnn.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      subst hzero
      rw [mul_zero] at e1 e2 e3
      have z1 := pow_eq_zero_iff two_ne_zero |>.mp e1
      have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
      have hNx : N *ᵥ x = 0 := eq_zero_of_orthogonal_frame hbasis
        (by rw [dotProduct_comm]; exact z1) (by rw [dotProduct_comm]; exact z2)
        (by rw [dotProduct_comm]; exact z3)
      apply hx0
      have h := congrArg (fun v => F *ᵥ v) hNx
      simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h
      exact h
  have hτ1pos : 0 < τ1 := hτpos hx1 n11 n21 n31
  have hτ3pos : 0 < τ3 := hτpos hx3 n13 n23 n33
  have sw := fun a b : Fin 3 → ℝ => dot_mulVec_comm hsym a b
  -- the root step and the reverse Cauchy-Schwarz inequality for the block of the triple 123
  have root13 : β1 * β3 < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h1 h3
    have e' : F - atomMatrix h1 - atomMatrix h3 = atomMatrix h2 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ1, ← hβ3] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  have rev13 : x1 ⬝ᵥ (N *ᵥ x1) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x1 ⬝ᵥ (N *ᵥ x3)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12a.1 x3)
  -- the sign relation of the triple 123
  have hSG : h1 ⬝ᵥ (N *ᵥ x1) * (h3 ⬝ᵥ (N *ᵥ x3)) = h1 ⬝ᵥ (N *ᵥ x3) * (h3 ⬝ᵥ (N *ᵥ x1)) := by
    refine Light8.sign_relation hFN hsym hdet hβ1 hβ3 hτ1 hτ3 hβ1pos hβ3pos hτ1pos hτ3pos n11 n13
      n31 n33 root13 rev13 ?_
    have e : F - atomMatrix h1 - atomMatrix h3 + atomMatrix x1 + atomMatrix x3
        = lightTripleGap h2 x1 x3 := by
      rw [hFdef]
      simp only [lightTripleGap]
      abel
    rw [e]
    exact hm2.2
  have hn11 : h1 ⬝ᵥ (N *ᵥ x1) ≠ 0 := by
    intro h0
    rw [h0] at n11
    nlinarith [mul_pos hβ1pos hτ1pos]
  have hn13 : h1 ⬝ᵥ (N *ᵥ x3) ≠ 0 := by
    intro h0
    rw [h0] at n13
    nlinarith [mul_pos hβ1pos hτ3pos]
  have hn31 : h3 ⬝ᵥ (N *ᵥ x1) ≠ 0 := by
    intro h0
    rw [h0] at n31
    nlinarith [mul_pos hβ3pos hτ1pos]
  -- the light atoms x₁, x₃ are not parallel, and the heavy atoms h₁, h₃ are not parallel
  have hx13 : x1 ⨯₃ x3 ≠ 0 := by
    intro h0
    have htri : x2 ⬝ᵥ (x1 ⨯₃ x3) = 0 := by rw [h0, dotProduct_zero]
    refine Light8.not_posSemidef_of_triple_eq_zero htri ?_
    rw [gap_swap]
    exact hX.1
  have hh13 : h1 ⨯₃ h3 ≠ 0 := by
    intro h0
    apply hbasis
    rw [Light8.triple_swap, h0, dotProduct_zero, neg_zero]
  have hh2ne : h2 ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hh2
    linarith
  -- Lemma P45 of CF8: the number β₂ is not zero
  have hβ2pos : 0 < β2 := by
    rcases hβ2nn.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      rw [← hzero, zero_mul] at n21 n23
      have z1 := pow_eq_zero_iff two_ne_zero |>.mp n21
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp n23
      apply hbasis
      refine Light8.triple_eq_zero_of_readings hFN (a1 := h3 ⬝ᵥ (N *ᵥ x1))
        (a3 := -(h1 ⬝ᵥ (N *ᵥ x1))) hx13 hn31 hh2ne ((sw x1 h2).trans z1) ((sw x3 h2).trans z3)
        ?_ ?_
      · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, sw x1 h1, sw x1 h3]
        ring
      · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, sw x3 h1, sw x3 h3]
        linear_combination -hSG
  -- Lemma P16 of CF8: the number τ₂ is not zero
  have hτ2pos : 0 < τ2 := by
    have hnn : 0 ≤ τ2 := by
      by_contra hc
      push Not at hc
      linarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ x2)), mul_pos hβ1pos (neg_pos.mpr hc)]
    rcases hnn.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      rw [← hzero, mul_zero] at n12 n32
      have z1 := pow_eq_zero_iff two_ne_zero |>.mp n12
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp n32
      have htri : x1 ⬝ᵥ (x2 ⨯₃ x3) = 0 := by
        refine Light8.triple_eq_zero_of_readings hFN (a1 := h1 ⬝ᵥ (N *ᵥ x3))
          (a3 := -(h1 ⬝ᵥ (N *ᵥ x1))) hh13 hn13 hx2 z1 z3 ?_ ?_
        · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
            dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
        · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
            dotProduct_smul, smul_eq_mul, smul_eq_mul]
          linear_combination -hSG
      exact Light8.not_posSemidef_of_triple_eq_zero htri hX.1
  -- the root step for the heavy atoms
  have root12 : β1 * β2 < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h1 h2
    have e' : F - atomMatrix h1 - atomMatrix h2 = atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ1, ← hβ2] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  have root23 : β2 * β3 < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h2 h3
    have e' : F - atomMatrix h2 - atomMatrix h3 = atomMatrix h1 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ2, ← hβ3] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  -- the reverse Cauchy-Schwarz inequality for the light atoms
  have rev12 : x1 ⬝ᵥ (N *ᵥ x1) * (x2 ⬝ᵥ (N *ᵥ x2)) ≤ (x1 ⬝ᵥ (N *ᵥ x2)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12a.1 x2)
  have rev23 : x2 ⬝ᵥ (N *ᵥ x2) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x2 ⬝ᵥ (N *ᵥ x3)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12b.1 x3)
  -- the gauge
  obtain ⟨κ1, κ2, κ3, μ1, μ2, μ3, hκ1, hκ2, hκ3, hμ1, hμ2, hμ3, c11, c12, c13, c21, c31⟩ :=
    exists_gauge hβ1pos hβ2pos hβ3pos hτ1pos hτ2pos hτ3pos n11 n12 n13 n21 n31
  have hκ1ne : κ1 ≠ 0 := by
    rintro rfl
    simp at hκ1
  have hκ2ne : κ2 ≠ 0 := by
    rintro rfl
    simp at hκ2
  have hκ3ne : κ3 ≠ 0 := by
    rintro rfl
    simp at hκ3
  have hμ1ne : μ1 ≠ 0 := by
    rintro rfl
    simp at hμ1
  have hμ2ne : μ2 ≠ 0 := by
    rintro rfl
    simp at hμ2
  have hμ3ne : μ3 ≠ 0 := by
    rintro rfl
    simp at hμ3
  obtain ⟨c1, hc1⟩ : ∃ c : Fin 3 → ℝ, c = κ1 • h1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : Fin 3 → ℝ, c = κ2 • h2 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : Fin 3 → ℝ, c = κ3 • h3 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w : Fin 3 → ℝ, w = μ1 • x1 := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : Fin 3 → ℝ, w = μ2 • x2 := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w : Fin 3 → ℝ, w = μ3 • x3 := ⟨_, rfl⟩
  have hcbasis : c1 ⬝ᵥ (c2 ⨯₃ c3) ≠ 0 := by
    rw [hc1, hc2, hc3, triple_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hκ1ne hκ2ne) hκ3ne) hbasis
  -- the atoms of the scaled vectors
  have ha1 : β1 • atomMatrix c1 = atomMatrix h1 := by
    rw [hc1, Light9.atomMatrix_smul, smul_smul, show β1 * (κ1 * κ1) = 1 by linear_combination hκ1,
      one_smul]
  have ha2 : β2 • atomMatrix c2 = atomMatrix h2 := by
    rw [hc2, Light9.atomMatrix_smul, smul_smul, show β2 * (κ2 * κ2) = 1 by linear_combination hκ2,
      one_smul]
  have ha3 : β3 • atomMatrix c3 = atomMatrix h3 := by
    rw [hc3, Light9.atomMatrix_smul, smul_smul, show β3 * (κ3 * κ3) = 1 by linear_combination hκ3,
      one_smul]
  have hb1 : τ1 • atomMatrix w1 = atomMatrix x1 := by
    rw [hw1, Light9.atomMatrix_smul, smul_smul, show τ1 * (μ1 * μ1) = 1 by linear_combination hμ1,
      one_smul]
  have hb2 : τ2 • atomMatrix w2 = atomMatrix x2 := by
    rw [hw2, Light9.atomMatrix_smul, smul_smul, show τ2 * (μ2 * μ2) = 1 by linear_combination hμ2,
      one_smul]
  have hb3 : τ3 • atomMatrix w3 = atomMatrix x3 := by
    rw [hw3, Light9.atomMatrix_smul, smul_smul, show τ3 * (μ3 * μ3) = 1 by linear_combination hμ3,
      one_smul]
  -- the diagonal readings
  have hlam1 : β1 * (c1 ⬝ᵥ (N *ᵥ c1)) = 1 - β1 := by
    rw [hc1, smul_reading]
    linear_combination (h1 ⬝ᵥ (N *ᵥ h1)) * hκ1 + hβ1
  have hlam2 : β2 * (c2 ⬝ᵥ (N *ᵥ c2)) = 1 - β2 := by
    rw [hc2, smul_reading]
    linear_combination (h2 ⬝ᵥ (N *ᵥ h2)) * hκ2 + hβ2
  have hlam3 : β3 * (c3 ⬝ᵥ (N *ᵥ c3)) = 1 - β3 := by
    rw [hc3, smul_reading]
    linear_combination (h3 ⬝ᵥ (N *ᵥ h3)) * hκ3 + hβ3
  have hnu1 : τ1 * (w1 ⬝ᵥ (N *ᵥ w1)) = -(1 + τ1) := by
    rw [hw1, smul_reading]
    linear_combination (x1 ⬝ᵥ (N *ᵥ x1)) * hμ1 + hτ1
  have hnu2 : τ2 * (w2 ⬝ᵥ (N *ᵥ w2)) = -(1 + τ2) := by
    rw [hw2, smul_reading]
    linear_combination (x2 ⬝ᵥ (N *ᵥ x2)) * hμ2 + hτ2
  have hnu3 : τ3 * (w3 ⬝ᵥ (N *ᵥ w3)) = -(1 + τ3) := by
    rw [hw3, smul_reading]
    linear_combination (x3 ⬝ᵥ (N *ᵥ x3)) * hμ3 + hτ3
  -- the cross readings of the first row and of the first column
  have e11 : c1 ⬝ᵥ (N *ᵥ w1) = -1 := by
    rw [hc1, hw1, smul_reading]
    exact c11
  have e12 : c1 ⬝ᵥ (N *ᵥ w2) = 1 := by
    rw [hc1, hw2, smul_reading]
    exact c12
  have e13 : c1 ⬝ᵥ (N *ᵥ w3) = 1 := by
    rw [hc1, hw3, smul_reading]
    exact c13
  have e21 : c2 ⬝ᵥ (N *ᵥ w1) = 1 := by
    rw [hc2, hw1, smul_reading]
    exact c21
  have e31 : c3 ⬝ᵥ (N *ᵥ w1) = 1 := by
    rw [hc3, hw1, smul_reading]
    exact c31
  -- three other cross readings have the square one, and the free reading has a square above one
  have q22 : 1 < (c2 ⬝ᵥ (N *ᵥ w2)) ^ 2 := by
    rw [hc2, hw2, smul_reading]
    exact one_lt_sq_scaled hκ2 hμ2 hκ2ne hμ2ne n22
  have q23 : (c2 ⬝ᵥ (N *ᵥ w3)) ^ 2 = 1 := by
    rw [hc2, hw3, smul_reading]
    exact sq_cross_eq_one hκ2 hμ3 n23
  have q32 : (c3 ⬝ᵥ (N *ᵥ w2)) ^ 2 = 1 := by
    rw [hc3, hw2, smul_reading]
    exact sq_cross_eq_one hκ3 hμ2 n32
  have q33 : (c3 ⬝ᵥ (N *ᵥ w3)) ^ 2 = 1 := by
    rw [hc3, hw3, smul_reading]
    exact sq_cross_eq_one hκ3 hμ3 n33
  -- the readings of the pairs: the root step
  have hl3 : 1 < (c1 ⬝ᵥ (N *ᵥ c2)) ^ 2 := by
    rw [hc1, hc2, smul_reading]
    exact one_lt_sq_scaled hκ1 hκ2 hκ1ne hκ2ne root12
  have hl2 : 1 < (c1 ⬝ᵥ (N *ᵥ c3)) ^ 2 := by
    rw [hc1, hc3, smul_reading]
    exact one_lt_sq_scaled hκ1 hκ3 hκ1ne hκ3ne root13
  have hl1 : 1 < (c2 ⬝ᵥ (N *ᵥ c3)) ^ 2 := by
    rw [hc2, hc3, smul_reading]
    exact one_lt_sq_scaled hκ2 hκ3 hκ2ne hκ3ne root23
  have hm3sq : 1 < (w1 ⬝ᵥ (N *ᵥ w2)) ^ 2 := by
    rw [hw1, hw2, smul_reading]
    exact one_lt_sq_scaled hμ1 hμ2 hμ1ne hμ2ne (prod_lt_of_rev hτ1 hτ2 hτ1pos hτ2pos rev12)
  have hm2sq : 1 < (w1 ⬝ᵥ (N *ᵥ w3)) ^ 2 := by
    rw [hw1, hw3, smul_reading]
    exact one_lt_sq_scaled hμ1 hμ3 hμ1ne hμ3ne (prod_lt_of_rev hτ1 hτ3 hτ1pos hτ3pos rev13)
  have hm1sq : 1 < (w2 ⬝ᵥ (N *ᵥ w3)) ^ 2 := by
    rw [hw2, hw3, smul_reading]
    exact one_lt_sq_scaled hμ2 hμ3 hμ2ne hμ3ne (prod_lt_of_rev hτ2 hτ3 hτ2pos hτ3pos rev23)
  -- names for the readings
  obtain ⟨l1, hl1def⟩ : ∃ l : ℝ, c2 ⬝ᵥ (N *ᵥ c3) = l := ⟨_, rfl⟩
  obtain ⟨l2, hl2def⟩ : ∃ l : ℝ, c1 ⬝ᵥ (N *ᵥ c3) = l := ⟨_, rfl⟩
  obtain ⟨l3, hl3def⟩ : ∃ l : ℝ, c1 ⬝ᵥ (N *ᵥ c2) = l := ⟨_, rfl⟩
  obtain ⟨m1, hm1def⟩ : ∃ m : ℝ, w2 ⬝ᵥ (N *ᵥ w3) = m := ⟨_, rfl⟩
  obtain ⟨m2, hm2def⟩ : ∃ m : ℝ, w1 ⬝ᵥ (N *ᵥ w3) = m := ⟨_, rfl⟩
  obtain ⟨m3, hm3def⟩ : ∃ m : ℝ, w1 ⬝ᵥ (N *ᵥ w2) = m := ⟨_, rfl⟩
  obtain ⟨lam1, hlam1def⟩ : ∃ t : ℝ, c1 ⬝ᵥ (N *ᵥ c1) = t := ⟨_, rfl⟩
  obtain ⟨lam2, hlam2def⟩ : ∃ t : ℝ, c2 ⬝ᵥ (N *ᵥ c2) = t := ⟨_, rfl⟩
  obtain ⟨lam3, hlam3def⟩ : ∃ t : ℝ, c3 ⬝ᵥ (N *ᵥ c3) = t := ⟨_, rfl⟩
  obtain ⟨nu1, hnu1def⟩ : ∃ t : ℝ, w1 ⬝ᵥ (N *ᵥ w1) = t := ⟨_, rfl⟩
  obtain ⟨nu2, hnu2def⟩ : ∃ t : ℝ, w2 ⬝ᵥ (N *ᵥ w2) = t := ⟨_, rfl⟩
  obtain ⟨nu3, hnu3def⟩ : ∃ t : ℝ, w3 ⬝ᵥ (N *ᵥ w3) = t := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ ε : ℝ, c2 ⬝ᵥ (N *ᵥ w2) = ε := ⟨_, rfl⟩
  obtain ⟨ε23, hε23⟩ : ∃ ε : ℝ, c2 ⬝ᵥ (N *ᵥ w3) = ε := ⟨_, rfl⟩
  obtain ⟨ε32, hε32⟩ : ∃ ε : ℝ, c3 ⬝ᵥ (N *ᵥ w2) = ε := ⟨_, rfl⟩
  obtain ⟨ε33, hε33⟩ : ∃ ε : ℝ, c3 ⬝ᵥ (N *ᵥ w3) = ε := ⟨_, rfl⟩
  rw [hl1def] at hl1
  rw [hl2def] at hl2
  rw [hl3def] at hl3
  rw [hm1def] at hm1sq
  rw [hm2def] at hm2sq
  rw [hm3def] at hm3sq
  rw [he] at q22
  rw [hε23] at q23
  rw [hε32] at q32
  rw [hε33] at q33
  have hlam1s : β1 * lam1 = 1 - β1 := by
    rw [← hlam1def]
    exact hlam1
  have hlam2s : β2 * lam2 = 1 - β2 := by
    rw [← hlam2def]
    exact hlam2
  have hlam3s : β3 * lam3 = 1 - β3 := by
    rw [← hlam3def]
    exact hlam3
  have hnu1s : τ1 * nu1 = -(1 + τ1) := by
    rw [← hnu1def]
    exact hnu1
  have hnu2s : τ2 * nu2 = -(1 + τ2) := by
    rw [← hnu2def]
    exact hnu2
  have hnu3s : τ3 * nu3 = -(1 + τ3) := by
    rw [← hnu3def]
    exact hnu3
  -- the tight triple of h₂ (123): the rows c₁, c₃ and the columns w₁, w₃
  have gap2 : F + (-β1) • atomMatrix c1 + (-β3) • atomMatrix c3 + τ1 • atomMatrix w1
      + τ3 • atomMatrix w3 = lightTripleGap h2 x1 x3 := by
    rw [neg_smul, neg_smul, ha1, ha3, hb1, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have det2 := det_matching hFN hlam1 hlam3 hnu1 hnu3 hl2def ((sw c3 c1).trans hl2def) hm2def
    ((sw w3 w1).trans hm2def) e11 ((sw w1 c1).trans e11) e13 ((sw w3 c1).trans e13) e31
    ((sw w1 c3).trans e31) hε33 ((sw w3 c3).trans hε33)
  rw [gap2, hm2.2] at det2
  have hm2ne : m2 - 1 ≠ 0 := fun h => by
    have h1 : m2 = 1 := by linarith
    rw [h1] at hm2sq
    norm_num at hm2sq
  have hl2ne : l2 - 1 ≠ 0 := fun h => by
    have h1 : l2 = 1 := by linarith
    rw [h1] at hl2
    norm_num at hl2
  have hfac2 : (m2 + 1) * (l2 + 1) = 2 * (1 - ε33) := by
    have hpos : β1 * β3 * τ1 * τ3 ≠ 0 := by positivity
    have h := (mul_eq_zero.mp det2.symm).resolve_left hdet.ne
    have h' := (mul_eq_zero.mp h).resolve_left hpos
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hm2ne hl2ne)
    linarith
  have hε33v : ε33 = -1 := by
    have hcases : (ε33 - 1) * (ε33 + 1) = 0 := by linear_combination q33
    rcases mul_eq_zero.mp hcases with h | h
    · exfalso
      have h1 : ε33 = 1 := by linarith
      rw [h1] at hfac2
      have h0 : (m2 + 1) * (l2 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h2 | h2
      · have h3 : m2 = -1 := by linarith
        rw [h3] at hm2sq
        norm_num at hm2sq
      · have h3 : l2 = -1 := by linarith
        rw [h3] at hl2
        norm_num at hl2
    · linarith
  have hfac2' : (m2 + 1) * (l2 + 1) = 4 := by
    rw [hfac2, hε33v]
    norm_num
  obtain ⟨hl2neg, hm2neg⟩ := lt_neg_one_of_matching hl2 hm2sq hfac2'
  -- the cross reading of c₂ and w₃: a parallel pair of light atoms is not possible
  have hε23v : ε23 = 1 := by
    have hcases : (ε23 - 1) * (ε23 + 1) = 0 := by linear_combination q23
    rcases mul_eq_zero.mp hcases with h | h
    · linarith
    · exfalso
      have hε : ε23 = -1 := by linarith
      have hNv : N *ᵥ (w1 + w3) = 0 := by
        refine eq_zero_of_orthogonal_frame hcbasis ?_ ?_ ?_
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e11, e13]
          norm_num
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e21, hε23, hε]
          norm_num
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e31, hε33, hε33v]
          norm_num
      have hv : w1 + w3 = 0 := by
        have h' := congrArg (fun v => F *ᵥ v) hNv
        simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h'
        exact h'
      rw [hw1, hw3] at hv
      have hx3eq := eq_smul_of_comb_eq_zero hμ3ne hv
      rw [hx3eq] at hm2
      exact not_posSemidef_of_parallel h2 x1 _ hm2.1
  -- the cross reading of c₃ and w₂: the light atoms are not in one plane
  have hε32v : ε32 = 1 := by
    have hcases : (ε32 - 1) * (ε32 + 1) = 0 := by linear_combination q32
    rcases mul_eq_zero.mp hcases with h | h
    · linarith
    · exfalso
      have hε : ε32 = -1 := by linarith
      have hn0 : N *ᵥ (c1 + c3) ≠ 0 := by
        intro h0
        have h' := congrArg (fun v => F *ᵥ v) h0
        simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h'
        apply hcbasis
        rw [eq_neg_of_add_eq_zero_left h', neg_dotProduct, dot_cross_self, neg_zero]
      have k1 : w1 ⬝ᵥ (N *ᵥ (c1 + c3)) = 0 := by
        rw [mulVec_add, dotProduct_add, (sw w1 c1).trans e11, (sw w1 c3).trans e31]
        norm_num
      have k2 : w2 ⬝ᵥ (N *ᵥ (c1 + c3)) = 0 := by
        rw [mulVec_add, dotProduct_add, (sw w2 c1).trans e12, (sw w2 c3).trans hε32, hε]
        norm_num
      have k3 : w3 ⬝ᵥ (N *ᵥ (c1 + c3)) = 0 := by
        rw [mulVec_add, dotProduct_add, (sw w3 c1).trans e13, (sw w3 c3).trans hε33, hε33v]
        norm_num
      rw [hw1, smul_dotProduct, smul_eq_mul] at k1
      rw [hw2, smul_dotProduct, smul_eq_mul] at k2
      rw [hw3, smul_dotProduct, smul_eq_mul] at k3
      exact Light8.not_posSemidef_of_common_normal hn0 ((mul_eq_zero.mp k1).resolve_left hμ1ne)
        ((mul_eq_zero.mp k2).resolve_left hμ2ne) ((mul_eq_zero.mp k3).resolve_left hμ3ne) hX.1
  -- the names of the three cross readings with a value
  have f23 : c2 ⬝ᵥ (N *ᵥ w3) = 1 := hε23.trans hε23v
  have f32 : c3 ⬝ᵥ (N *ᵥ w2) = 1 := hε32.trans hε32v
  have f33 : c3 ⬝ᵥ (N *ᵥ w3) = -1 := hε33.trans hε33v
  -- the tight triple of h₁ (256): the rows c₂, c₃ and the columns w₂, w₃
  have gap1 : F + (-β2) • atomMatrix c2 + (-β3) • atomMatrix c3 + τ2 • atomMatrix w2
      + τ3 • atomMatrix w3 = lightTripleGap h1 x2 x3 := by
    rw [neg_smul, neg_smul, ha2, ha3, hb2, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have det1 := Light8.det_block hFN hlam2 hlam3 hnu2 hnu3 hl1def ((sw c3 c2).trans hl1def) hm1def
    ((sw w3 w2).trans hm1def) he ((sw w2 c2).trans he) f23 ((sw w3 c2).trans f23) f32
    ((sw w2 c3).trans f32) f33 ((sw w3 c3).trans f33)
  rw [gap1, hm1.2] at det1
  have hm1ne : m1 - 1 ≠ 0 := fun h => by
    have h1 : m1 = 1 := by linarith
    rw [h1] at hm1sq
    norm_num at hm1sq
  have hl1ne : l1 - 1 ≠ 0 := fun h => by
    have h1 : l1 = 1 := by linarith
    rw [h1] at hl1
    norm_num at hl1
  have hfac1 : (m1 + 1) * (l1 + 1) = 2 * (1 - e) := by
    have hpos : β2 * β3 * τ2 * τ3 ≠ 0 := by positivity
    have h := (mul_eq_zero.mp det1.symm).resolve_left hdet.ne
    have h' := (mul_eq_zero.mp h).resolve_left hpos
    have h2 : (m1 - 1) * (l1 - 1) * ((m1 + 1) * (l1 + 1) - 2 * (1 - e)) = 0 := by
      linear_combination h'
    have h'' := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hm1ne hl1ne)
    linarith
  -- the tight triple of h₃ (346): the rows c₁, c₂ and the columns w₁, w₂
  have gap3 : F + (-β1) • atomMatrix c1 + (-β2) • atomMatrix c2 + τ1 • atomMatrix w1
      + τ2 • atomMatrix w2 = lightTripleGap h3 x1 x2 := by
    rw [neg_smul, neg_smul, ha1, ha2, hb1, hb2, hFdef]
    simp only [lightTripleGap]
    abel
  have det3 := det_matching hFN hlam1 hlam2 hnu1 hnu2 hl3def ((sw c2 c1).trans hl3def) hm3def
    ((sw w2 w1).trans hm3def) e11 ((sw w1 c1).trans e11) e12 ((sw w2 c1).trans e12) e21
    ((sw w1 c2).trans e21) he ((sw w2 c2).trans he)
  rw [gap3, hm3.2] at det3
  have hm3ne : m3 - 1 ≠ 0 := fun h => by
    have h1 : m3 = 1 := by linarith
    rw [h1] at hm3sq
    norm_num at hm3sq
  have hl3ne : l3 - 1 ≠ 0 := fun h => by
    have h1 : l3 = 1 := by linarith
    rw [h1] at hl3
    norm_num at hl3
  have hfac3 : (m3 + 1) * (l3 + 1) = 2 * (1 - e) := by
    have hpos : β1 * β2 * τ1 * τ2 ≠ 0 := by positivity
    have h := (mul_eq_zero.mp det3.symm).resolve_left hdet.ne
    have h' := (mul_eq_zero.mp h).resolve_left hpos
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hm3ne hl3ne)
    linarith
  -- the light side: the readings m₁ and m₃ have one sign
  have hnu1neg : nu1 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ1pos.le hc]
  have hnu2neg : nu2 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ2pos.le hc]
  have hnu3neg : nu3 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ3pos.le hc]
  have rv12 : nu1 * nu2 ≤ m3 ^ 2 := by
    rw [← hnu1def, ← hnu2def, ← hm3def, hw1, hw2, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev12 (mul_self_nonneg (μ1 * μ2))
    linarith
  have rv13 : nu1 * nu3 ≤ m2 ^ 2 := by
    rw [← hnu1def, ← hnu3def, ← hm2def, hw1, hw3, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev13 (mul_self_nonneg (μ1 * μ3))
    linarith
  have rv23 : nu2 * nu3 ≤ m1 ^ 2 := by
    rw [← hnu2def, ← hnu3def, ← hm1def, hw2, hw3, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev23 (mul_self_nonneg (μ2 * μ3))
    linarith
  have hdetK := det_reading_gram hsym w1 w2 w3
  rw [hnu1def, hnu2def, hnu3def, hm1def, hm2def, hm3def] at hdetK
  have hK0 : nu1 * nu2 * nu3 - nu1 * m1 ^ 2 - m3 ^ 2 * nu3 + 2 * m3 * m2 * m1 - m2 ^ 2 * nu2
      ≤ 0 := by
    rw [hdetK]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdetN.le
  have htriK := triangle_neg_of_lorentz hnu1neg hnu2neg hnu3neg rv12 rv13 rv23 hK0
  have hm13 : 0 < m1 * m3 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -m2) (neg_nonneg.mpr hc), htriK]
  have hmcase : (m1 < -1 ∧ m3 < -1) ∨ (1 < m1 ∧ 1 < m3) := by
    rcases lt_or_gt_of_ne (show m1 ≠ 0 by rintro h0; rw [h0, zero_mul] at hm13; linarith)
      with h | h
    · have h3 : m3 < 0 := by
        by_contra hc
        push Not at hc
        linarith [mul_nonneg (neg_nonneg.mpr h.le) hc, hm13]
      exact Or.inl ⟨lt_neg_one_of_sq hm1sq h, lt_neg_one_of_sq hm3sq h3⟩
    · have h3 : 0 < m3 := pos_of_pos_mul_pos h hm13
      refine Or.inr ⟨?_, ?_⟩
      · by_contra hc
        push Not at hc
        linarith [mul_nonneg h.le (by linarith : (0 : ℝ) ≤ 1 - m1), hm1sq]
      · by_contra hc
        push Not at hc
        linarith [mul_nonneg h3.le (by linarith : (0 : ℝ) ≤ 1 - m3), hm3sq]
  -- the weights
  obtain ⟨π1, hπ1⟩ : ∃ t : ℝ, t = (1 - s1) * β1 := ⟨_, rfl⟩
  obtain ⟨π2, hπ2⟩ : ∃ t : ℝ, t = (1 - s2) * β2 := ⟨_, rfl⟩
  obtain ⟨π3, hπ3⟩ : ∃ t : ℝ, t = (1 - s3) * β3 := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ t : ℝ, t = u1 * τ1 := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ t : ℝ, t = u2 * τ2 := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ t : ℝ, t = u3 * τ3 := ⟨_, rfl⟩
  have hπ1pos : 0 < π1 := by
    rw [hπ1]
    exact mul_pos (by linarith) hβ1pos
  have hπ2pos : 0 < π2 := by
    rw [hπ2]
    exact mul_pos (by linarith) hβ2pos
  have hπ3pos : 0 < π3 := by
    rw [hπ3]
    exact mul_pos (by linarith) hβ3pos
  have hy1pos : 0 < y1 := by
    rw [hy1]
    exact mul_pos hu1 hτ1pos
  have hy2pos : 0 < y2 := by
    rw [hy2]
    exact mul_pos hu2 hτ2pos
  have hy3pos : 0 < y3 := by
    rw [hy3]
    exact mul_pos hu3 hτ3pos
  have hp1 : π1 • atomMatrix c1 = (1 - s1) • atomMatrix h1 := by rw [hπ1, mul_smul, ha1]
  have hp2 : π2 • atomMatrix c2 = (1 - s2) • atomMatrix h2 := by rw [hπ2, mul_smul, ha2]
  have hp3 : π3 • atomMatrix c3 = (1 - s3) • atomMatrix h3 := by rw [hπ3, mul_smul, ha3]
  have hq1 : y1 • atomMatrix w1 = u1 • atomMatrix x1 := by rw [hy1, mul_smul, hb1]
  have hq2 : y2 • atomMatrix w2 = u2 • atomMatrix x2 := by rw [hy2, mul_smul, hb2]
  have hq3 : y3 • atomMatrix w3 = u3 • atomMatrix x3 := by rw [hy3, mul_smul, hb3]
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) = s1 • atomMatrix h1 + s2 • atomMatrix h2
      + s3 • atomMatrix h3 + u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3 :=
    hpars.symm
  have hXpsd : (u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3).PosSemidef :=
    (((posSemidef_atomMatrix x1).smul hu1.le).add ((posSemidef_atomMatrix x2).smul hu2.le)).add
      ((posSemidef_atomMatrix x3).smul hu3.le)
  have hFsplit : F = π1 • atomMatrix c1 + π2 • atomMatrix c2 + π3 • atomMatrix c3
      - (y1 • atomMatrix w1 + y2 • atomMatrix w2 + y3 • atomMatrix w3) := by
    rw [hp1, hp2, hp3, hq1, hq2, hq3, hFdef, hone]
    module
  -- the heavy side: the readings l₁ and l₃ have one sign
  have hπl1 : π1 * (lam1 + 1) = 1 - s1 := by
    rw [hπ1]
    linear_combination (1 - s1) * hlam1s
  have hπl2 : π2 * (lam2 + 1) = 1 - s2 := by
    rw [hπ2]
    linear_combination (1 - s2) * hlam2s
  have hπl3 : π3 * (lam3 + 1) = 1 - s3 := by
    rw [hπ3]
    linear_combination (1 - s3) * hlam3s
  obtain ⟨p1, hp1def⟩ : ∃ t : ℝ, t = π1⁻¹ - lam1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2def⟩ : ∃ t : ℝ, t = π2⁻¹ - lam2 := ⟨_, rfl⟩
  obtain ⟨p3, hp3def⟩ : ∃ t : ℝ, t = π3⁻¹ - lam3 := ⟨_, rfl⟩
  have hinv1 : π1 * π1⁻¹ = 1 := mul_inv_cancel₀ hπ1pos.ne'
  have hinv2 : π2 * π2⁻¹ = 1 := mul_inv_cancel₀ hπ2pos.ne'
  have hinv3 : π3 * π3⁻¹ = 1 := mul_inv_cancel₀ hπ3pos.ne'
  have hπp1 : π1 * p1 = 1 - π1 * lam1 := by
    rw [hp1def]
    linear_combination hinv1
  have hπp2 : π2 * p2 = 1 - π2 * lam2 := by
    rw [hp2def]
    linear_combination hinv2
  have hπp3 : π3 * p3 = 1 - π3 * lam3 := by
    rw [hp3def]
    linear_combination hinv3
  have hp1pos : 0 < p1 := pos_of_pos_mul_pos hπ1pos (by rw [hπp1]; linarith)
  have hp2pos : 0 < p2 := pos_of_pos_mul_pos hπ2pos (by rw [hπp2]; linarith)
  have hp3pos : 0 < p3 := pos_of_pos_mul_pos hπ3pos (by rw [hπp3]; linarith)
  have hXeq : 1 - s1 • atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3
      = u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3 := by
    rw [hone]
    abel
  have hcard : (-1 : ℝ) ^ Fintype.card (Fin 3) = -1 := by
    rw [Fintype.card_fin]
    norm_num
  -- the principal minors of the second completion
  have pp12 : p1 * p2 ≤ l3 ^ 2 := by
    have hB : (1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2).det ≤ 0 :=
      det_complement_nonpos hh3 hs1.le hs2.le hs3' (by rw [hXeq]; exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) (-π2) 0
    have e0 : F + (-π1) • atomMatrix c1 + (-π2) • atomMatrix c2 + (0 : ℝ) • atomMatrix c3
        = -(1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2) := by
      rw [neg_smul, neg_smul, hp1, hp2, hFdef]
      module
    rw [e0, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π1 * p1 * (π2 * p2) - π1 * π2 * l3 ^ 2 ≤ 0 := by
      rw [hπp1, hπp2]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ1pos hπ2pos) (sub_pos.mpr hc)]
  have pp13 : p1 * p3 ≤ l2 ^ 2 := by
    have hB : (1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3).det ≤ 0 :=
      det_complement_nonpos hh2 hs1.le hs3.le hs2' (by
        have e1 : 1 - s1 • atomMatrix h1 - s3 • atomMatrix h3 - s2 • atomMatrix h2
            = u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3 := by
          rw [hone]
          abel
        rw [e1]
        exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) 0 (-π3)
    have e0 : F + (-π1) • atomMatrix c1 + (0 : ℝ) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3) := by
      rw [neg_smul, neg_smul, hp1, hp3, hFdef]
      module
    rw [e0, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π1 * p1 * (π3 * p3) - π1 * π3 * l2 ^ 2 ≤ 0 := by
      rw [hπp1, hπp3]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ1pos hπ3pos) (sub_pos.mpr hc)]
  have pp23 : p2 * p3 ≤ l1 ^ 2 := by
    have hB : (1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3).det ≤ 0 :=
      det_complement_nonpos hh1 hs2.le hs3.le hs1' (by
        have e1 : 1 - s2 • atomMatrix h2 - s3 • atomMatrix h3 - s1 • atomMatrix h1
            = u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3 := by
          rw [hone]
          abel
        rw [e1]
        exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 0 (-π2) (-π3)
    have e0 : F + (0 : ℝ) • atomMatrix c1 + (-π2) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3) := by
      rw [neg_smul, neg_smul, hp2, hp3, hFdef]
      module
    rw [e0, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π2 * p2 * (π3 * p3) - π2 * π3 * l1 ^ 2 ≤ 0 := by
      rw [hπp2, hπp3]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ2pos hπ3pos) (sub_pos.mpr hc)]
  -- the determinant of the second completion
  have hdetP : 0 ≤ p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3 := by
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) (-π2) (-π3)
    have e0 : F + (-π1) • atomMatrix c1 + (-π2) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3) := by
      rw [neg_smul, neg_smul, neg_smul, hp1, hp2, hp3, hFdef, hone]
      module
    rw [e0, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : -1 * (u1 • atomMatrix x1 + u2 • atomMatrix x2 + u3 • atomMatrix x3).det ≤ 0 := by
      linarith [hXpsd.det_nonneg]
    rw [d] at h0
    have h := nonneg_of_neg_mul_nonpos hdet h0
    have h' : 0 ≤ π1 * π2 * π3
        * (p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3) := by
      have e1 : π1 * π2 * π3
          * (p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3)
          = π1 * p1 * (π2 * p2) * (π3 * p3) - π1 * p1 * π2 * π3 * l1 ^ 2
            - π2 * p2 * π1 * π3 * l2 ^ 2 - π3 * p3 * π1 * π2 * l3 ^ 2
            - 2 * π1 * π2 * π3 * l1 * l2 * l3 := by ring
      rw [e1, hπp1, hπp2, hπp3]
      linarith
    exact nonneg_of_mul_nonneg_right h' (by positivity)
  have htriP := triangle_neg_of_lorentz (a := -p1) (d := -p2) (f := -p3) (b := l3) (c := l2)
    (e := l1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hl13 : 0 < l1 * l3 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -l2) (neg_nonneg.mpr hc), htriP]
  have hlcase : (l1 < -1 ∧ l3 < -1) ∨ (1 < l1 ∧ 1 < l3) := by
    rcases lt_or_gt_of_ne (show l1 ≠ 0 by rintro h0; rw [h0, zero_mul] at hl13; linarith)
      with h | h
    · have h3 : l3 < 0 := by
        by_contra hc
        push Not at hc
        linarith [mul_nonneg (neg_nonneg.mpr h.le) hc, hl13]
      exact Or.inl ⟨lt_neg_one_of_sq hl1 h, lt_neg_one_of_sq hl3 h3⟩
    · have h3 : 0 < l3 := pos_of_pos_mul_pos h hl13
      refine Or.inr ⟨?_, ?_⟩
      · by_contra hc
        push Not at hc
        linarith [mul_nonneg h.le (by linarith : (0 : ℝ) ≤ 1 - l1), hl1]
      · by_contra hc
        push Not at hc
        linarith [mul_nonneg h3.le (by linarith : (0 : ℝ) ≤ 1 - l3), hl3]
  -- the two completions
  have hC : (Matrix.of ![c1, c2, c3]).det ≠ 0 := by
    have e' : (Matrix.of ![c1, c2, c3]).det = c1 ⬝ᵥ (c2 ⨯₃ c3) :=
      (triple_product_eq_det c1 c2 c3).symm
    rw [e']
    exact hcbasis
  have hcrossM : Matrix.of ![c1, c2, c3] * (N * (Matrix.of ![w1, w2, w3])ᵀ) = crossH e := by
    ext r s
    rw [of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;> simp [crossH, e11, e12, e13, e21, e31, he, f23, f32, f33]
  have hFM : F = (Matrix.of ![c1, c2, c3])ᵀ * Matrix.diagonal ![π1, π2, π3]
        * Matrix.of ![c1, c2, c3]
      - (Matrix.of ![w1, w2, w3])ᵀ * Matrix.diagonal ![y1, y2, y3] * Matrix.of ![w1, w2, w3] := by
    rw [transpose_mul_diagonal_mul, transpose_mul_diagonal_mul]
    exact hFsplit
  have hπne : ∀ i, (![π1, π2, π3] : Fin 3 → ℝ) i ≠ 0 := fun i => by
    fin_cases i <;> simp [hπ1pos.ne', hπ2pos.ne', hπ3pos.ne']
  have hyne : ∀ j, (![y1, y2, y3] : Fin 3 → ℝ) j ≠ 0 := fun j => by
    fin_cases j <;> simp [hy1pos.ne', hy2pos.ne', hy3pos.ne']
  obtain ⟨hcomp1, hcomp2⟩ := Light8.completions_general hNF hsym hC hcrossM
    (crossH_mul_cofH_transpose e) (cofH_transpose_mul_crossH e) (by norm_num) hFM hπne hyne
  rw [reading_matrix hsym c1 c2 c3, reading_matrix hsym w1 w2 w3, hlam1def, hlam2def, hlam3def,
    hl1def, hl2def, hl3def, hnu1def, hnu2def, hnu3def, hm1def, hm2def, hm3def] at hcomp1 hcomp2
  have hsub : !![lam1, l3, l2; l3, lam2, l1; l2, l1, lam3]
      - Matrix.diagonal (fun i => ((![π1, π2, π3] : Fin 3 → ℝ) i)⁻¹)
      = !![lam1 - π1⁻¹, l3, l2; l3, lam2 - π2⁻¹, l1; l2, l1, lam3 - π3⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hadd : !![nu1, m3, m2; m3, nu2, m1; m2, m1, nu3]
      + Matrix.diagonal (fun j => ((![y1, y2, y3] : Fin 3 → ℝ) j)⁻¹)
      = !![nu1 + y1⁻¹, m3, m2; m3, nu2 + y2⁻¹, m1; m2, m1, nu3 + y3⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsub, hadd] at hcomp2
  have comp1 := H12.isCompletion_of_matrix hcomp1
  have comp2 := H12.isCompletion_of_matrix hcomp2
  -- the order of the diagonals
  have hδ1 : lam1 - π1⁻¹ < lam1 := by
    have h := inv_pos.mpr hπ1pos
    linarith
  have hδ2 : lam2 - π2⁻¹ < lam2 := by
    have h := inv_pos.mpr hπ2pos
    linarith
  have hδ3 : lam3 - π3⁻¹ < lam3 := by
    have h := inv_pos.mpr hπ3pos
    linarith
  have hζ1 : nu1 < nu1 + y1⁻¹ := by
    have h := inv_pos.mpr hy1pos
    linarith
  have hζ2 : nu2 < nu2 + y2⁻¹ := by
    have h := inv_pos.mpr hy2pos
    linarith
  have hζ3 : nu3 < nu3 + y3⁻¹ := by
    have h := inv_pos.mpr hy3pos
    linarith
  -- the two diagonals of h₂ are on the two sides of -1
  have hx2hi : -1 < lam2 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hβ2pos.le (by linarith : (0 : ℝ) ≤ -1 - lam2), hlam2s]
  have hx2lo : lam2 - π2⁻¹ < -1 := by
    have h : π2 * (lam2 - π2⁻¹ + 1) = -s2 := by linear_combination hπl2 - hinv2
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hπ2pos.le (by linarith : (0 : ℝ) ≤ lam2 - π2⁻¹ + 1), h]
  -- the weights from the two completions
  have w1eq : (-(lam1 - π1⁻¹) - 1) / (lam1 - (lam1 - π1⁻¹)) = s1 := by
    rw [show lam1 - (lam1 - π1⁻¹) = π1⁻¹ by ring, div_eq_iff (inv_ne_zero hπ1pos.ne')]
    linear_combination (-π1⁻¹) * hπl1 + (lam1 + 1) * hinv1
  have w2eq : (-(lam2 - π2⁻¹) - 1) / (lam2 - (lam2 - π2⁻¹)) = s2 := by
    rw [show lam2 - (lam2 - π2⁻¹) = π2⁻¹ by ring, div_eq_iff (inv_ne_zero hπ2pos.ne')]
    linear_combination (-π2⁻¹) * hπl2 + (lam2 + 1) * hinv2
  have w3eq : (-(lam3 - π3⁻¹) - 1) / (lam3 - (lam3 - π3⁻¹)) = s3 := by
    rw [show lam3 - (lam3 - π3⁻¹) = π3⁻¹ by ring, div_eq_iff (inv_ne_zero hπ3pos.ne')]
    linear_combination (-π3⁻¹) * hπl3 + (lam3 + 1) * hinv3
  have v1eq : (-nu1 - 1) / (nu1 + y1⁻¹ - nu1) = u1 := by
    have hinv : y1 * y1⁻¹ = 1 := mul_inv_cancel₀ hy1pos.ne'
    have hyn : y1 * (-nu1 - 1) = u1 := by
      rw [hy1]
      linear_combination (-u1) * hnu1s
    rw [show nu1 + y1⁻¹ - nu1 = y1⁻¹ by ring, div_eq_iff (inv_ne_zero hy1pos.ne')]
    linear_combination y1⁻¹ * hyn + (nu1 + 1) * hinv
  have v2eq : (-nu2 - 1) / (nu2 + y2⁻¹ - nu2) = u2 := by
    have hinv : y2 * y2⁻¹ = 1 := mul_inv_cancel₀ hy2pos.ne'
    have hyn : y2 * (-nu2 - 1) = u2 := by
      rw [hy2]
      linear_combination (-u2) * hnu2s
    rw [show nu2 + y2⁻¹ - nu2 = y2⁻¹ by ring, div_eq_iff (inv_ne_zero hy2pos.ne')]
    linear_combination y2⁻¹ * hyn + (nu2 + 1) * hinv
  have v3eq : (-nu3 - 1) / (nu3 + y3⁻¹ - nu3) = u3 := by
    have hinv : y3 * y3⁻¹ = 1 := mul_inv_cancel₀ hy3pos.ne'
    have hyn : y3 * (-nu3 - 1) = u3 := by
      rw [hy3]
      linear_combination (-u3) * hnu3s
    rw [show nu3 + y3⁻¹ - nu3 = y3⁻¹ by ring, div_eq_iff (inv_ne_zero hy3pos.ne')]
    linear_combination y3⁻¹ * hyn + (nu3 + 1) * hinv
  have hW : ∀ {T : ℝ}, 1 < T →
      T = (-(lam1 - π1⁻¹) - 1) / (lam1 - (lam1 - π1⁻¹)) + (-nu1 - 1) / (nu1 + y1⁻¹ - nu1)
        + ((-(lam2 - π2⁻¹) - 1) / (lam2 - (lam2 - π2⁻¹)) + (-nu2 - 1) / (nu2 + y2⁻¹ - nu2))
        + ((-(lam3 - π3⁻¹) - 1) / (lam3 - (lam3 - π3⁻¹)) + (-nu3 - 1) / (nu3 + y3⁻¹ - nu3)) →
      1 < s1 + s2 + s3 + u1 + u2 + u3 := by
    intro T hT hTeq
    rw [w1eq, v1eq, w2eq, v2eq, w3eq, v3eq] at hTeq
    linarith
  -- the affine completion equation of the place (h₂, x₂): the two mixed sheets are not possible
  have hmix : (m1 + m3) * π2⁻¹ = (l1 + l3) * y2⁻¹ := by
    linear_combination (1 / 2 : ℝ) * comp1.2.2.2.2.1 - (1 / 2 : ℝ) * comp2.2.2.2.2.1
  have hπ2inv : 0 < π2⁻¹ := inv_pos.mpr hπ2pos
  have hy2inv : 0 < y2⁻¹ := inv_pos.mpr hy2pos
  -- the parameters of the stratum
  obtain ⟨r1, hr1def⟩ : ∃ r : ℝ, r = -(1 + m1) / 2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2def⟩ : ∃ r : ℝ, r = -(1 + m2) / 2 := ⟨_, rfl⟩
  obtain ⟨r3, hr3def⟩ : ∃ r : ℝ, r = -(1 + m3) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ t : ℝ, t = (1 - e) / 2 := ⟨_, rfl⟩
  have hr2 : 0 < r2 := by linarith
  have hr1ne : r1 ≠ 0 := by
    intro h0
    rw [hr1def] at h0
    have h1 : m1 = -1 := by linarith
    rw [h1] at hm1sq
    norm_num at hm1sq
  have hr3ne : r3 ≠ 0 := by
    intro h0
    rw [hr3def] at h0
    have h1 : m3 = -1 := by linarith
    rw [h1] at hm3sq
    norm_num at hm3sq
  have hm1eq : m1 = -1 - 2 * r1 := by linarith
  have hm2eq : m2 = -1 - 2 * r2 := by linarith
  have hm3eq : m3 = -1 - 2 * r3 := by linarith
  have heeq : e = 1 - 2 * m := by linarith
  have hlr1 : (l1 + 1) * r1 = -(2 * m) := by
    rw [hr1def, hmdef]
    linear_combination (-1 / 2 : ℝ) * hfac1
  have hlr3 : (l3 + 1) * r3 = -(2 * m) := by
    rw [hr3def, hmdef]
    linear_combination (-1 / 2 : ℝ) * hfac3
  have hl1eq : l1 = -1 - 2 * m / r1 := by
    have h' : l1 + 1 = -(2 * m) / r1 := eq_div_of_mul_eq hr1ne hlr1
    rw [neg_div] at h'
    linarith
  have hl2eq : l2 = -1 - 2 / r2 := by
    have h : (l2 + 1) * r2 = -2 := by
      rw [hr2def]
      linear_combination (-1 / 2 : ℝ) * hfac2'
    have h' : l2 + 1 = -2 / r2 := eq_div_of_mul_eq hr2.ne' h
    rw [neg_div] at h'
    linarith
  have hl3eq : l3 = -1 - 2 * m / r3 := by
    have h' : l3 + 1 = -(2 * m) / r3 := eq_div_of_mul_eq hr3ne hlr3
    rw [neg_div] at h'
    linarith
  -- the four sheets
  rcases hmcase with ⟨hm1neg, hm3neg⟩ | ⟨hm1pos, hm3pos⟩
  · rcases hlcase with ⟨hl1neg, hl3neg⟩ | ⟨hl1pos, hl3pos⟩
    · -- the sheet with positive parameters
      have hr1 : 0 < r1 := by linarith
      have hr3 : 0 < r3 := by linarith
      have hm0 : 0 < m := by
        linarith [mul_pos (by linarith : (0 : ℝ) < -(l1 + 1)) hr1, hlr1]
      have hm : 1 < m := by
        have he1 : e < 1 := by linarith
        by_contra hc
        push Not at hc
        have he2 : -1 ≤ e := by linarith
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith : (0 : ℝ) ≤ 1 + e), q22]
      subst hl1eq hl2eq hl3eq hm1eq hm2eq hm3eq heeq
      exact hW (SheetH.one_lt_weight_sum hr1 hr2 hr3 hm comp1 comp2 hδ1 hδ2 hδ3 hζ1 hζ2 hζ3) rfl
    · -- a mixed sheet
      exfalso
      have h1 : (m1 + m3) * π2⁻¹ < 0 := mul_neg_of_neg_of_pos (by linarith) hπ2inv
      have h2 : 0 < (l1 + l3) * y2⁻¹ := mul_pos (by linarith) hy2inv
      linarith
  · rcases hlcase with ⟨hl1neg, hl3neg⟩ | ⟨hl1pos, hl3pos⟩
    · -- a mixed sheet
      exfalso
      have h1 : 0 < (m1 + m3) * π2⁻¹ := mul_pos (by linarith) hπ2inv
      have h2 : (l1 + l3) * y2⁻¹ < 0 := mul_neg_of_neg_of_pos (by linarith) hy2inv
      linarith
    · -- the sheet with negative parameters
      exfalso
      have hr1 : r1 < -1 := by linarith
      have hr3 : r3 < -1 := by linarith
      have hmr1 : -r1 < m := by
        linarith [mul_pos (by linarith : (0 : ℝ) < l1 - 1) (by linarith : (0 : ℝ) < -r1), hlr1]
      have hmr3 : -r3 < m := by
        linarith [mul_pos (by linarith : (0 : ℝ) < l3 - 1) (by linarith : (0 : ℝ) < -r3), hlr3]
      subst hl1eq hl2eq hl3eq hm1eq hm2eq hm3eq heeq
      exact SheetH.false_of_neg_sheet hr1 hr3 hr2 hmr1 hmr3 comp1 comp2 hx2lo hx2hi

open Light9 LightAtom LinkConfig TightFour SpectralChain in
set_option maxHeartbeats 1600000 in
/-- **THE PIVOT TRIPLE OF THE CLASS 12.H IS A BASIS (CF8, section 4.4, and VF3, section 9).**  The
hypotheses of `Gtz.H12.one_lt_weight_sum_of_basis` on seven tight triples and on the gap of the
heavy atoms hold, the gaps of `h₂ x₁ x₃` (123) and of the light triple (236) are positive
semidefinite, the heavy atoms and the light atoms `x₁, x₃` have a square norm above one, and the
Parseval identity holds with a nonzero weight of `x₂`.  Then the heavy atoms `h₁, h₂, h₃` are a
basis.

The proof.  Let the heavy atoms be in one plane with the normal `n`.  If the pair gap of `h₁, h₃`
is positive, `Gtz.Light8.coplanar_pivot` puts `x₂` in the plane of the heavy atoms or in the plane
of `x₁, x₃`.  If the pair gap is singular, it has a null vector `ζ` in the plane of `h₁, h₃`, the
atoms `x₁, x₃` are orthogonal to `ζ`, and the Parseval identity as a bilinear form at `n` and `ζ`
has one term that is not zero: `x₂` is orthogonal to `n` or to `ζ`.  In each case the triple
`h₂, h₃, x₂` (146) or the light triple (236) is in one plane, and such a triple is not tight.
Real-only. -/
theorem triple_ne_zero {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 u1 u2 u3 : ℝ} (hu2 : u2 ≠ 0)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + u1 • atomMatrix x1
      + u2 • atomMatrix x2 + u3 • atomMatrix x3 = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3) (hxx1 : 1 < x1 ⬝ᵥ x1)
    (hxx3 : 1 < x3 ⬝ᵥ x3)
    (t12a : IsTightGap (lightTripleGap h1 h2 x1)) (t12c : IsTightGap (lightTripleGap h1 h2 x3))
    (t13a : IsTightGap (lightTripleGap h1 h3 x1)) (t13c : IsTightGap (lightTripleGap h1 h3 x3))
    (t23a : IsTightGap (lightTripleGap h2 h3 x1)) (t23b : IsTightGap (lightTripleGap h2 h3 x2))
    (t23c : IsTightGap (lightTripleGap h2 h3 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hm2 : (lightTripleGap h2 x1 x3).PosSemidef) (hX : (lightTripleGap x1 x2 x3).PosSemidef) :
    h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0 := by
  intro hdep
  have Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2 :=
    pairGap_pos hh2 t23a t23c hm2
  have Δ21 : 0 < (h2 ⬝ᵥ h2 - 1) * (h1 ⬝ᵥ h1 - 1) - (h2 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh2 (by rw [gap_swap]; exact t12a) (by rw [gap_swap]; exact t12c) hm2
  have Δ12 : 0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2 := by
    rw [dotProduct_comm h1 h2]
    linarith
  have hn0 : h2 ⨯₃ h3 ≠ 0 := cross_ne_zero_of_pairGap hh2 hh3 Δ23
  -- the two planes that the tight triples forbid for x₂
  have hplane : x2 ⬝ᵥ (h2 ⨯₃ h3) = 0 → False := fun hy =>
    Light8.not_posSemidef_of_common_normal hn0 (dot_self_cross h2 h3) (dot_cross_self h2 h3) hy
      t23b.1
  have hlight : x2 ⬝ᵥ (x1 ⨯₃ x3) = 0 → False := fun hy => by
    refine Light8.not_posSemidef_of_triple_eq_zero hy ?_
    rw [gap_swap]
    exact hX
  have gx1 := (gram_of_isTightGap t13a).1
  have gx3 := (gram_of_isTightGap t13c).1
  have Δ13le : (h1 ⬝ᵥ h3) ^ 2 ≤ (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) :=
    sq_le_mul_of_forall_nonneg (A := h1 ⬝ᵥ h1 - 1) (B := h1 ⬝ᵥ h3) (C := h3 ⬝ᵥ h3 - 1)
      fun s t => by
        have k := gx1 s t 0
        linarith
  rcases Δ13le.lt_or_eq with hlt | heq
  · -- the pair gap of h₁, h₃ is positive: Lemma A8
    have Δ13 : 0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2 := by linarith
    have hpars' : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3
        + u1 • atomMatrix x1 + u3 • atomMatrix x3 + u2 • atomMatrix x2 = 1 := by
      rw [← hpars]
      abel
    rcases Light8.coplanar_pivot hpars' hu2 hh1 hh2 hh3 hxx1 hxx3 hdep Δ12 Δ13 Δ23 t12a t12c t13a
      t13c t23a t23c hH with hy | hy
    · exact hplane hy
    · exact hlight hy
  · -- the pair gap of h₁, h₃ is singular: its null vector ζ
    obtain ⟨ζ, hζdef⟩ : ∃ ζ : Fin 3 → ℝ, ζ = (h1 ⬝ᵥ h3) • h1 - (h1 ⬝ᵥ h1 - 1) • h3 := ⟨_, rfl⟩
    have hζ : ∀ w : Fin 3 → ℝ,
        w ⬝ᵥ ζ = (h1 ⬝ᵥ h3) * (w ⬝ᵥ h1) - (h1 ⬝ᵥ h1 - 1) * (w ⬝ᵥ h3) := fun w => by
      rw [hζdef]
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hz1 : (h1 ⬝ᵥ h3) * (h1 ⬝ᵥ x1) - (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ x1) = 0 :=
      eq_zero_of_forall_nonneg (C := x1 ⬝ᵥ x1 - 1) fun s => by
        have k := gx1 (h1 ⬝ᵥ h3) (-(h1 ⬝ᵥ h1 - 1)) s
        have h0 : (h1 ⬝ᵥ h1 - 1) * (h1 ⬝ᵥ h3) ^ 2
            = (h1 ⬝ᵥ h1 - 1) * ((h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1)) := by rw [heq]
        nlinarith
    have hz3 : (h1 ⬝ᵥ h3) * (h1 ⬝ᵥ x3) - (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ x3) = 0 :=
      eq_zero_of_forall_nonneg (C := x3 ⬝ᵥ x3 - 1) fun s => by
        have k := gx3 (h1 ⬝ᵥ h3) (-(h1 ⬝ᵥ h1 - 1)) s
        have h0 : (h1 ⬝ᵥ h1 - 1) * (h1 ⬝ᵥ h3) ^ 2
            = (h1 ⬝ᵥ h1 - 1) * ((h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1)) := by rw [heq]
        nlinarith
    have hx1ζ : x1 ⬝ᵥ ζ = 0 := by
      rw [hζ, dotProduct_comm x1 h1, dotProduct_comm x1 h3]
      exact hz1
    have hx3ζ : x3 ⬝ᵥ ζ = 0 := by
      rw [hζ, dotProduct_comm x3 h1, dotProduct_comm x3 h3]
      exact hz3
    have hζζ : ζ ⬝ᵥ ζ = (h1 ⬝ᵥ h3) ^ 2 + (h1 ⬝ᵥ h1 - 1) ^ 2 := by
      have e1 : h1 ⬝ᵥ ζ = h1 ⬝ᵥ h3 := by
        rw [hζ]
        ring
      have e3 : h3 ⬝ᵥ ζ = -(h1 ⬝ᵥ h1 - 1) := by
        rw [hζ, dotProduct_comm h3 h1]
        linear_combination heq
      rw [hζ ζ, dotProduct_comm ζ h1, dotProduct_comm ζ h3, e1, e3]
      ring
    have hζ0 : ζ ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hζζ
      linarith [sq_nonneg (h1 ⬝ᵥ h3), mul_pos (sub_pos.mpr hh1) (sub_pos.mpr hh1)]
    -- the Parseval identity as a bilinear form at the normal and ζ
    have e1 : (h2 ⨯₃ h3) ⬝ᵥ h1 = 0 := by rw [dotProduct_comm]; exact hdep
    have e2 : (h2 ⨯₃ h3) ⬝ᵥ h2 = 0 := by rw [dotProduct_comm]; exact dot_self_cross h2 h3
    have e3 : (h2 ⨯₃ h3) ⬝ᵥ h3 = 0 := by rw [dotProduct_comm]; exact dot_cross_self h2 h3
    have hnζ : (h2 ⨯₃ h3) ⬝ᵥ ζ = 0 := by
      rw [hζ, e1, e3]
      ring
    have hbil := congrArg (fun M => (h2 ⨯₃ h3) ⬝ᵥ (M *ᵥ ζ)) hpars
    simp only [add_mulVec, Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq, one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hbil
    have key : u2 * ((x2 ⬝ᵥ ζ) * ((h2 ⨯₃ h3) ⬝ᵥ x2)) = 0 := by
      linear_combination hbil - s1 * (h1 ⬝ᵥ ζ) * e1 - s2 * (h2 ⬝ᵥ ζ) * e2 - s3 * (h3 ⬝ᵥ ζ) * e3
        - u1 * ((h2 ⨯₃ h3) ⬝ᵥ x1) * hx1ζ - u3 * ((h2 ⨯₃ h3) ⬝ᵥ x3) * hx3ζ + hnζ
    rcases mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hu2) with hq | hy
    · exact Light8.not_posSemidef_of_common_normal hζ0 hx1ζ hq hx3ζ hX
    · exact hplane (by rw [dotProduct_comm]; exact hy)

end H12

/-! ## The class 12.H: the forms with six labels -/

open Light9 LightAtom TightFour in
/-- **THEOREM H12, THE VECTOR FORM (CF8, section 4.1).**  Six vectors `a 0, …, a 5` of `ℝ³` (the
labels `1, …, 6` of CF8) have the weights `0 < s c < 1` of a Parseval identity
`Σ s c (a c) (a c)ᵀ = 1`, and each vector has a square norm above one.  The twelve triples
`123 124 125 134 135 146 156 236 245 256 345 346` are tight, and the gaps of 145 and of 456 are
not positive semidefinite.  The atoms `1, 4, 5` are linearly independent.  Then the weight sum
is above one.  No other outside triple and no pair hypothesis is in the list.

The statement is the statement of CF8.  The independence hypothesis follows from the other
hypotheses (`Gtz.linearIndependent_of_h12`).  Real-only. -/
theorem one_lt_sum_of_h12 {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hs1 : ∀ c, s c < 1) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hbasis : LinearIndependent ℝ ![a 0, a 3, a 4])
    (h123 : IsTightGap (lightTripleGap (a 0) (a 1) (a 2)))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h125 : IsTightGap (lightTripleGap (a 0) (a 1) (a 4)))
    (h134 : IsTightGap (lightTripleGap (a 0) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h156 : IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h245 : IsTightGap (lightTripleGap (a 1) (a 3) (a 4)))
    (h256 : IsTightGap (lightTripleGap (a 1) (a 4) (a 5)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h346 : IsTightGap (lightTripleGap (a 2) (a 3) (a 5)))
    (hH : ¬ (lightTripleGap (a 0) (a 3) (a 4)).PosSemidef)
    (h456 : ¬ (lightTripleGap (a 3) (a 4) (a 5)).PosSemidef) :
    1 < ∑ c, s c := by
  have hne : ∀ c, a c ≠ 0 := by
    intro c h0
    have h := hheavy c
    rw [h0, dotProduct_zero] at h
    linarith
  rw [Fin.sum_univ_six] at hpars ⊢
  have hpars' : s 4 • atomMatrix (a 4) + s 0 • atomMatrix (a 0) + s 3 • atomMatrix (a 3)
      + s 2 • atomMatrix (a 2) + s 5 • atomMatrix (a 5) + s 1 • atomMatrix (a 1) = 1 := by
    rw [← hpars]
    abel
  have hb : a 4 ⬝ᵥ (a 0 ⨯₃ a 3) ≠ 0 := by
    have h := triple_ne_zero_of_linearIndependent hbasis
    rw [triple_product_permutation, triple_product_permutation] at h
    exact h
  have eH : lightTripleGap (a 4) (a 0) (a 3) = lightTripleGap (a 0) (a 3) (a 4) := by
    simp only [lightTripleGap]
    abel
  have h := H12.one_lt_weight_sum_of_basis (hs 4) (hs 0) (hs 3) (hs1 4) (hs1 0) (hs1 3) (hs 2)
    (hs 5) (hs 1) hpars' (hheavy 4) (hheavy 0) (hheavy 3) (hne 2) (hne 5) (hne 1) hb
    (isTightGap_of_eq h135 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h156 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h125 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h345 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h245 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h134 (by simp only [lightTripleGap]; abel)) h146
    (isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel))
    (by rw [eH]; exact hH) (by rw [gap_swap]; exact h456)
    (isTightGap_of_eq h123 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h256 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h346 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h236 (by simp only [lightTripleGap]; abel))
  linarith

open Light9 LightAtom TightFour in
/-- **THE PIVOT TRIPLE OF THE CLASS 12.H IS A BASIS, THE FORM WITH SIX LABELS (VF3, section 9).**
Six vectors `a 0, …, a 5` of `ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1` with a nonzero
weight `s 5`, and each vector has a square norm above one.  Seven tight triples
`124 125 134 135 146 245 345` of the class 12.H, the positive semidefinite gaps of 123 and 236,
and the gap of 145 that is not positive semidefinite are sufficient: the atoms `1, 4, 5` are
linearly independent.  So the independence hypothesis of `Gtz.one_lt_sum_of_h12` is redundant.
The strict weight `s 5 ≠ 0` is necessary (VF3, section 9: a witness with `s 5 = 0`).  Real-only. -/
theorem linearIndependent_of_h12 {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ} (hs5 : s 5 ≠ 0)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hheavy : ∀ c, 1 < a c ⬝ᵥ a c)
    (h123 : (lightTripleGap (a 0) (a 1) (a 2)).PosSemidef)
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h125 : IsTightGap (lightTripleGap (a 0) (a 1) (a 4)))
    (h134 : IsTightGap (lightTripleGap (a 0) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h236 : (lightTripleGap (a 1) (a 2) (a 5)).PosSemidef)
    (h245 : IsTightGap (lightTripleGap (a 1) (a 3) (a 4)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (hH : ¬ (lightTripleGap (a 0) (a 3) (a 4)).PosSemidef) :
    LinearIndependent ℝ ![a 0, a 3, a 4] := by
  rw [Fin.sum_univ_six] at hpars
  have hpars' : s 4 • atomMatrix (a 4) + s 0 • atomMatrix (a 0) + s 3 • atomMatrix (a 3)
      + s 2 • atomMatrix (a 2) + s 5 • atomMatrix (a 5) + s 1 • atomMatrix (a 1) = 1 := by
    rw [← hpars]
    abel
  have eH : lightTripleGap (a 4) (a 0) (a 3) = lightTripleGap (a 0) (a 3) (a 4) := by
    simp only [lightTripleGap]
    abel
  have e123 : lightTripleGap (a 0) (a 2) (a 1) = lightTripleGap (a 0) (a 1) (a 2) := by
    simp only [lightTripleGap]
    abel
  have e236 : lightTripleGap (a 2) (a 5) (a 1) = lightTripleGap (a 1) (a 2) (a 5) := by
    simp only [lightTripleGap]
    abel
  have hb := H12.triple_ne_zero hs5 hpars' (hheavy 4) (hheavy 0) (hheavy 3) (hheavy 2) (hheavy 1)
    (isTightGap_of_eq h135 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h125 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h345 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h245 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h134 (by simp only [lightTripleGap]; abel)) h146
    (isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel))
    (by rw [eH]; exact hH) (by rw [e123]; exact h123) (by rw [e236]; exact h236)
  refine linearIndependent_of_triple_ne_zero ?_
  rw [triple_product_permutation, triple_product_permutation]
  exact hb

/-! ## The class 12.H: the crux form -/

/-- A configuration of the class 12.H in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the twelve triples `123 124 125 134 135 146 156 236 245 256 345 346` of the
labels in the family.  The pivot labels are `b₁, b₄, b₅`, and the triples `b₁ b₄ b₅` and
`b₄ b₅ b₆` are free. -/
def IsH12Configuration (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₃} ∈ family ∧ {b₁, b₂, b₄} ∈ family ∧ {b₁, b₂, b₅} ∈ family ∧
    {b₁, b₃, b₄} ∈ family ∧ {b₁, b₃, b₅} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧
    {b₁, b₅, b₆} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧ {b₂, b₄, b₅} ∈ family ∧
    {b₂, b₅, b₆} ∈ family ∧ {b₃, b₄, b₅} ∈ family ∧ {b₃, b₄, b₆} ∈ family

open Light9 LightAtom TightFour in
set_option maxHeartbeats 1600000 in
/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 12.H IN ITS ARGMAX FAMILY (CF8, section 4.4).**
If the triple `b₁ b₄ b₅` is in the family, the labels `b₁, b₂, b₄, b₅` are a tight four-set,
against `Gtz.SixThreeCrux.false_of_isTightFourSet`.  If the triple `b₄ b₅ b₆` is in the family,
the labels `b₄, b₂, b₁, b₅, b₆, b₃` are an L9M2 configuration, against
`Gtz.SixThreeCrux.false_of_light9M2_mem_chartArgmaxFamily`.  If not, the gaps of the scaled atoms
of the two triples are not positive semidefinite, the pivot triple is a basis
(`Gtz.H12.triple_ne_zero`), and `Gtz.H12.one_lt_weight_sum_of_basis` gives a weight sum above
one, against `Σ (t_c + v) = 1 + 6 v < 1`.  Real-only. -/
theorem SixThreeCrux.false_of_h12_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsH12Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m123, m124, m125, m134, m135, m146, m156, m236, m245, m256, m345, m346⟩ :=
    hconfig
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
  have d56 : b₅ ≠ b₆ := d 4 5 (by decide)
  have perm : ∀ {S T : Finset (Fin 6)}, S = T →
      T ∈ chartArgmaxFamily (chartPointOfDesign crux.design) →
      S ∈ chartArgmaxFamily (chartPointOfDesign crux.design) := fun h hT => h ▸ hT
  by_cases hH : ({b₁, b₄, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d12, d14, d15, d24, d25, d45, m124, m125, hH, m245⟩
  by_cases h456 : ({b₄, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · have hinj' : Function.Injective ![b₄, b₂, b₁, b₅, b₆, b₃] := by
      have e : (![b₄, b₂, b₁, b₅, b₆, b₃] : Fin 6 → Fin 6)
          = ![b₁, b₂, b₃, b₄, b₅, b₆] ∘ ![3, 1, 0, 4, 5, 2] := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact hinj.comp (by decide)
    have fs : ∀ x y z : Fin 6, ∀ t : Fin 6,
        (t = x ∨ t = y ∨ t = z) ↔ t ∈ ({x, y, z} : Finset (Fin 6)) := fun x y z t => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
    exact crux.false_of_light9M2_mem_chartArgmaxFamily
      ⟨hinj',
        perm (by ext t; rw [← fs, ← fs]; tauto) m124,
        perm (by ext t; rw [← fs, ← fs]; tauto) m245,
        perm (by ext t; rw [← fs, ← fs]; tauto) m125,
        perm (by ext t; rw [← fs, ← fs]; tauto) m146,
        h456, m156,
        perm (by ext t; rw [← fs, ← fs]; tauto) m134,
        perm (by ext t; rw [← fs, ← fs]; tauto) m345,
        perm (by ext t; rw [← fs, ← fs]; tauto) m135,
        perm (by ext t; rw [← fs, ← fs]; tauto) m123, m256⟩
  · obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
    have hvneg := crux.hasNegativeChartValue
    have hpos : ∀ c, 0 < crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) :=
      fun c => crux.weight_add_value_pos hdata c
    have hlt : ∀ c, crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) < 1 := by
      intro c
      have h1 : crux.design.weight c ≤ ∑ c', crux.design.weight c' :=
        Finset.single_le_sum (fun i _ => (crux.design.weight_pos i).le) (Finset.mem_univ c)
      rw [crux.design.weight_sum_one] at h1
      linarith
    have hheavy := crux.one_lt_cruxScaledAtom_dot
    have hne : ∀ c, cruxScaledAtom crux c ≠ 0 := by
      intro c h0
      have h := hheavy c
      rw [h0, dotProduct_zero] at h
      linarith
    -- the tight triples of the scaled atoms
    have t12a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
      (show _ = lightTripleGap (cruxScaledAtom crux b₅) (cruxScaledAtom crux b₁)
        (cruxScaledAtom crux b₃) by simp only [lightTripleGap]; abel)
    have t12b := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d15 d16 d56 m156)
      (show _ = lightTripleGap (cruxScaledAtom crux b₅) (cruxScaledAtom crux b₁)
        (cruxScaledAtom crux b₆) by simp only [lightTripleGap]; abel)
    have t12c := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d12 d15 d25 m125)
      (show _ = lightTripleGap (cruxScaledAtom crux b₅) (cruxScaledAtom crux b₁)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have t13a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)
      (show _ = lightTripleGap (cruxScaledAtom crux b₅) (cruxScaledAtom crux b₄)
        (cruxScaledAtom crux b₃) by simp only [lightTripleGap]; abel)
    have t13c := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245)
      (show _ = lightTripleGap (cruxScaledAtom crux b₅) (cruxScaledAtom crux b₄)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have t23a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d13 d14 d34 m134)
      (show _ = lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₄)
        (cruxScaledAtom crux b₃) by simp only [lightTripleGap]; abel)
    have t23b := crux.isTightGap_cruxScaledAtom d14 d16 d46 m146
    have t23c := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
      (show _ = lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₄)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have fs : ∀ x y z : Fin 6, ∀ t : Fin 6,
        (t = x ∨ t = y ∨ t = z) ↔ t ∈ ({x, y, z} : Finset (Fin 6)) := fun x y z t => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hHgap := crux.not_posSemidef_cruxScaledGap_of_notMem d15.symm d45.symm d14
      (fun hmem => hH (perm (by ext t; rw [← fs, ← fs]; tauto) hmem))
    have hfree := crux.not_posSemidef_cruxScaledGap_of_notMem d45.symm d56 d46
      (fun hmem => h456 (perm (by ext t; rw [← fs, ← fs]; tauto) hmem))
    have hm2 := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d12 d13 d23 m123)
      (show _ = lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₃)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have hm1 := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d25 d26 d56 m256)
      (show _ = lightTripleGap (cruxScaledAtom crux b₅) (cruxScaledAtom crux b₆)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have hm3 := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d34 d36 d46 m346)
      (show _ = lightTripleGap (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₃)
        (cruxScaledAtom crux b₆) by simp only [lightTripleGap]; abel)
    have hX := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
      (show _ = lightTripleGap (cruxScaledAtom crux b₃) (cruxScaledAtom crux b₆)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    -- the Parseval identity and the weight sum in the sequence of the labels
    have hP := crux.sum_smul_atomMatrix_cruxScaledAtom
    rw [sum_six_labels hinj] at hP
    have hW := crux.sum_weight_add_value
    rw [sum_six_labels hinj] at hW
    have hpars : (crux.design.weight b₅ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₅)
        + (crux.design.weight b₁ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₁)
        + (crux.design.weight b₄ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₄)
        + (crux.design.weight b₃ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₃)
        + (crux.design.weight b₆ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₆)
        + (crux.design.weight b₂ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₂) = 1 := by
      rw [← hP]
      abel
    -- the three pivot atoms are a basis
    have hbasis := H12.triple_ne_zero (hpos b₆).ne' hpars (hheavy b₅) (hheavy b₁) (hheavy b₄)
      (hheavy b₃) (hheavy b₂) t12a t12c t13a t13c t23a t23b t23c hHgap hm2.1 hX.1
    have h := H12.one_lt_weight_sum_of_basis (hpos b₅) (hpos b₁) (hpos b₄) (hlt b₅) (hlt b₁)
      (hlt b₄) (hpos b₃) (hpos b₆) (hpos b₂) hpars (hheavy b₅) (hheavy b₁) (hheavy b₄) (hne b₃)
      (hne b₆) (hne b₂) hbasis t12a t12b t12c t13a t13c t23a t23b t23c hHgap hfree hm2 hm1 hm3 hX
    linarith

/-- **NO CONFIGURATION OF THE CLASS 12.H IN THE COMPLEMENT IMAGE.**  The complements of the argmax
triples of a crux do not contain a configuration of the class 12.H.  This is
`Gtz.SixThreeCrux.false_of_h12_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_h12_compl (crux : SixThreeCrux) {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsH12Configuration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsH12Configuration family b₁ b₂ b₃ b₄ b₅ b₆)
    (fun other hother => other.false_of_h12_mem_chartArgmaxFamily hother) hconfig

end Gtz
