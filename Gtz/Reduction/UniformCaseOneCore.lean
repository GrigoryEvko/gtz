/-
# Case I of the uniform `(6,3)` cell: the core theorem

This module proves `Gtz.CaseOneCore`.  Let the spectrum `μ` have two eigenvalues in `[0, 1/6]` and
the third eigenvalue in `(5/6, 1]`.  For each two orthogonal `3 × 3` matrices `V` and `W`, some row
`c` of `V` and some row `d` of `W` give a positive semidefinite matrix
`Gtz.csDoubleGap μ (V c) (W d)`.

## The proof

Notation: `a = μ 2 - 5/6`, `bet i = 1/(5/6 - μ i)`, `x i = bet i - 6/5`, `θ = 24/5 + 36a/5`,
`T = θ - bet 0 - bet 1`, and `c i = (36/5) κ 2 κ i bet i` with `κ i = √(μ i) √(1 - μ i)`.

* **The exact condition from one linear inequality.**  The homogeneous defect
  `Gtz.caseOneDefect` of two rows is nonpositive exactly when the pair functional `E` is at most
  `θ`.  `Gtz.caseOne_posSemidef_of_defect` shows that a nonpositive defect with no zero third
  coordinate gives a positive semidefinite gap matrix.
* **One row.**  A row `v` with `bet 0 v₀² + bet 1 v₁² ≤ T v₂²` and `v₂ ≠ 0` has a partner
  (`Gtz.caseOne_exists_pair_of_row`).
* **The third coordinates.**  If no row passes the test of one row, each squared third coordinate
  is in `(1/11, 5/11)` (`Gtz.caseOne_third_coordinate_bounds`).  Then each frame has a gnomonic
  triangle (`Gtz.caseOneTriangleOfFrame`).
* **The diagonal tilt** if each squared third coordinate is at least `1/6`, and **the far vertex**
  if not.  These two steps are in `Gtz/Reduction/UniformCaseOneCoreTriangle.lean`.

The proof uses no density argument and no law of inertia.
-/
import Mathlib
import Gtz.Reduction.UniformCaseOneDefs
import Gtz.Reduction.UniformCaseOneCoreTriangle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The exact condition from one linear inequality -/

/-- The gap form is nonnegative: the statement of `Gtz.caseOne_gapForm_nonneg` with products by
the inverses in the place of the quotients. -/
theorem caseOne_gapForm_nonneg' {b0 b1 a bet0 bet1 ia p0 p1 p2 q0 q1 q2 : ℝ}
    (hb0 : 0 < b0) (hb1 : 0 < b1) (ha : 0 < a) (hbet0 : bet0 * b0 = 1) (hbet1 : bet1 * b1 = 1)
    (hia : ia * a = 1) (hp2 : p2 ≠ 0)
    (h11 : 0 ≤ -1 - (p0 ^ 2 * bet0 + p1 ^ 2 * bet1 - p2 ^ 2 * ia))
    (h22 : 0 ≤ 1 - (q0 ^ 2 * bet0 + q1 ^ 2 * bet1 - q2 ^ 2 * ia))
    (hdet : (p0 * q0 * bet0 + p1 * q1 * bet1 - p2 * q2 * ia) ^ 2
      ≤ (-1 - (p0 ^ 2 * bet0 + p1 ^ 2 * bet1 - p2 ^ 2 * ia))
        * (1 - (q0 ^ 2 * bet0 + q1 ^ 2 * bet1 - q2 ^ 2 * ia)))
    (x0 x1 x2 : ℝ) :
    0 ≤ b0 * x0 ^ 2 + b1 * x1 ^ 2 - a * x2 ^ 2 + (p0 * x0 + p1 * x1 + p2 * x2) ^ 2
        - (q0 * x0 + q1 * x1 + q2 * x2) ^ 2 := by
  have e0 : bet0 = b0⁻¹ := eq_inv_of_mul_eq_one_left hbet0
  have e1 : bet1 = b1⁻¹ := eq_inv_of_mul_eq_one_left hbet1
  have e2 : ia = a⁻¹ := eq_inv_of_mul_eq_one_left hia
  rw [e0, e1, e2] at h11 h22 hdet
  refine caseOne_gapForm_nonneg hb0 hb1 ha hp2 ?_ ?_ ?_ x0 x1 x2
  · simpa only [div_eq_mul_inv] using h11
  · simpa only [div_eq_mul_inv] using h22
  · simpa only [div_eq_mul_inv] using hdet

/-- **The quadratic form of a good pair is nonnegative.**  The numbers `s i` and `r i` are the
square roots of `m i` and `1 - m i`.  The hypothesis `hE` is the homogeneous form of `E ≤ θ`. -/
theorem caseOne_pairForm_nonneg
    {m0 m1 m2 s0 s1 s2 r0 r1 r2 bet0 bet1 v0 v1 v2 w0 w1 w2 : ℝ}
    (hm0' : m0 ≤ 1 / 6) (hm1' : m1 ≤ 1 / 6) (hm2 : 5 / 6 < m2)
    (hs0 : s0 ^ 2 = m0) (hs1 : s1 ^ 2 = m1) (hs2 : s2 ^ 2 = m2)
    (hr0 : r0 ^ 2 = 1 - m0) (hr1 : r1 ^ 2 = 1 - m1) (hr2 : r2 ^ 2 = 1 - m2)
    (hs0n : 0 ≤ s0) (hs1n : 0 ≤ s1) (hs2n : 0 ≤ s2)
    (hr0n : 0 ≤ r0) (hr1n : 0 ≤ r1) (hr2n : 0 ≤ r2)
    (hbet0 : bet0 * (5 / 6 - m0) = 1) (hbet1 : bet1 * (5 / 6 - m1) = 1)
    (hv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1) (hw : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = 1)
    (hv2 : v2 ≠ 0) (hw2 : w2 ≠ 0)
    (hE : w2 ^ 2 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2) + v2 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)
        - 72 / 5 * (s2 * r2) * (v2 * w2)
          * (s0 * r0 * bet0 * v0 * w0 + s1 * r1 * bet1 * v1 * w1)
      ≤ (24 / 5 + 36 * (m2 - 5 / 6) / 5) * (v2 ^ 2 * w2 ^ 2))
    (x0 x1 x2 : ℝ) :
    0 ≤ (5 / 6 - m0) * x0 ^ 2 + (5 / 6 - m1) * x1 ^ 2 - (m2 - 5 / 6) * x2 ^ 2
        + (s0 * v0 * x0 + s1 * v1 * x1 + s2 * v2 * x2) ^ 2
        - (r0 * w0 * x0 + r1 * w1 * x1 + r2 * w2 * x2) ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = m2 - 5 / 6 := ⟨_, rfl⟩
  have hm2a : m2 - 5 / 6 = a := ha.symm
  rw [hm2a] at hE ⊢
  have ha0 : 0 < a := by linarith
  obtain ⟨ia, hiadef⟩ : ∃ ia : ℝ, ia = a⁻¹ := ⟨_, rfl⟩
  have hia : ia * a = 1 := by
    rw [hiadef]
    exact inv_mul_cancel₀ ha0.ne'
  have hia0 : 0 < ia := by
    rw [hiadef]
    exact inv_pos.mpr ha0
  have hb0 : 0 < 5 / 6 - m0 := by linarith
  have hb1 : 0 < 5 / 6 - m1 := by linarith
  have hbet0pos : 0 < bet0 := by
    by_contra hneg
    push Not at hneg
    have hle := mul_nonpos_of_nonpos_of_nonneg hneg hb0.le
    linarith
  have hbet1pos : 0 < bet1 := by
    by_contra hneg
    push Not at hneg
    have hle := mul_nonpos_of_nonpos_of_nonneg hneg hb1.le
    linarith
  obtain ⟨k0, hk0def⟩ : ∃ k0 : ℝ, k0 = s0 * r0 := ⟨_, rfl⟩
  obtain ⟨k1, hk1def⟩ : ∃ k1 : ℝ, k1 = s1 * r1 := ⟨_, rfl⟩
  obtain ⟨k2, hk2def⟩ : ∃ k2 : ℝ, k2 = s2 * r2 := ⟨_, rfl⟩
  have hk0n : 0 ≤ k0 := by
    rw [hk0def]
    exact mul_nonneg hs0n hr0n
  have hk1n : 0 ≤ k1 := by
    rw [hk1def]
    exact mul_nonneg hs1n hr1n
  have hk2n : 0 ≤ k2 := by
    rw [hk2def]
    exact mul_nonneg hs2n hr2n
  have hk0sq : k0 ^ 2 ≤ 5 / 36 := by
    have e : k0 ^ 2 = m0 * (1 - m0) := by rw [hk0def, mul_pow, hs0, hr0]
    have hprod : 0 ≤ (1 / 6 - m0) * (5 / 6 - m0) := mul_nonneg (by linarith) hb0.le
    have e2 : (1 / 6 - m0) * (5 / 6 - m0) = 5 / 36 - m0 * (1 - m0) := by ring
    rw [e2] at hprod
    rw [e]
    linarith
  have hk1sq : k1 ^ 2 ≤ 5 / 36 := by
    have e : k1 ^ 2 = m1 * (1 - m1) := by rw [hk1def, mul_pow, hs1, hr1]
    have hprod : 0 ≤ (1 / 6 - m1) * (5 / 6 - m1) := mul_nonneg (by linarith) hb1.le
    have e2 : (1 / 6 - m1) * (5 / 6 - m1) = 5 / 36 - m1 * (1 - m1) := by ring
    rw [e2] at hprod
    rw [e]
    linarith
  have hk2sq : k2 ^ 2 = 5 / 36 - 2 / 3 * a - a ^ 2 := by
    have e : k2 ^ 2 = m2 * (1 - m2) := by rw [hk2def, mul_pow, hs2, hr2]
    have hm2e : m2 = 5 / 6 + a := by linarith
    rw [e, hm2e]
    ring
  have hE' : w2 ^ 2 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2) + v2 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)
        - 72 / 5 * k2 * (v2 * w2) * (k0 * bet0 * v0 * w0 + k1 * bet1 * v1 * w1)
      ≤ (24 / 5 + 36 * a / 5) * (v2 ^ 2 * w2 ^ 2) := by
    rw [hk0def, hk1def, hk2def]
    exact hE
  obtain ⟨hX, hY, hdet⟩ := caseOne_schur_of_defect ha0 hbet0pos hbet1pos hk0n hk1n hk2n
    hk0sq hk1sq hk2sq hv2 hw2 hE'
  have hs2ne : s2 ≠ 0 := by
    intro hz
    rw [hz] at hs2
    have : m2 = 0 := by
      rw [← hs2]
      norm_num
    linarith
  have e11 : -1 - ((s0 * v0) ^ 2 * bet0 + (s1 * v1) ^ 2 * bet1 - (s2 * v2) ^ 2 * ia)
      = 5 / 6 * (v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2)) * ia := by
    linear_combination hv + v0 ^ 2 * hbet0 + v1 ^ 2 * hbet1
      + (v2 ^ 2 + 5 / 6 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2)) * hia + v2 ^ 2 * ia * hm2a
      - v0 ^ 2 * bet0 * hs0 - v1 ^ 2 * bet1 * hs1 + v2 ^ 2 * ia * hs2
  have e22 : 1 - ((r0 * w0) ^ 2 * bet0 + (r1 * w1) ^ 2 * bet1 - (r2 * w2) ^ 2 * ia)
      = 1 / 6 * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) * ia := by
    linear_combination -hw - w0 ^ 2 * hbet0 - w1 ^ 2 * hbet1 - w2 ^ 2 * ia * hm2a
      + (-(w2 ^ 2) + 1 / 6 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) * hia
      - w0 ^ 2 * bet0 * hr0 - w1 ^ 2 * bet1 * hr1 + w2 ^ 2 * ia * hr2
  have edet : s0 * v0 * (r0 * w0) * bet0 + s1 * v1 * (r1 * w1) * bet1
        - s2 * v2 * (r2 * w2) * ia
      = ia * (a * (k0 * bet0 * v0 * w0 + k1 * bet1 * v1 * w1) - k2 * (v2 * w2)) := by
    rw [hk0def, hk1def, hk2def]
    linear_combination (-(s0 * r0 * bet0 * v0 * w0 + s1 * r1 * bet1 * v1 * w1)) * hia
  refine caseOne_gapForm_nonneg' (bet0 := bet0) (bet1 := bet1) (ia := ia)
    (p0 := s0 * v0) (p1 := s1 * v1) (p2 := s2 * v2) (q0 := r0 * w0) (q1 := r1 * w1)
    (q2 := r2 * w2) hb0 hb1 ha0 hbet0 hbet1 hia (mul_ne_zero hs2ne hv2) ?_ ?_ ?_ x0 x1 x2
  · rw [e11]
    exact mul_nonneg (mul_nonneg (by norm_num) hX) hia0.le
  · rw [e22]
    exact mul_nonneg (mul_nonneg (by norm_num) hY) hia0.le
  · rw [e11, e22, edet]
    have hfin := mul_le_mul_of_nonneg_left hdet (sq_nonneg ia)
    have el : (ia * (a * (k0 * bet0 * v0 * w0 + k1 * bet1 * v1 * w1) - k2 * (v2 * w2))) ^ 2
        = ia ^ 2 * (a * (k0 * bet0 * v0 * w0 + k1 * bet1 * v1 * w1) - k2 * (v2 * w2)) ^ 2 := by
      ring
    have er : 5 / 6 * (v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2)) * ia
          * (1 / 6 * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) * ia)
        = ia ^ 2 * (5 / 36 * (v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2))
          * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2))) := by
      ring
    rw [el, er]
    exact hfin

/-- The gap matrix of the CS chart is symmetric. -/
theorem caseOne_csDoubleGap_isHermitian (μ v w : Fin 3 → ℝ) :
    (csDoubleGap μ v w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [csDoubleGap, star_trivial, Matrix.add_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  by_cases h : i = j
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

/-- The quadratic form of the gap matrix of the CS chart. -/
theorem caseOne_csDoubleGap_form (μ v w x : Fin 3 → ℝ) :
    x ⬝ᵥ (csDoubleGap μ v w *ᵥ x)
      = (5 / 6 - μ 0) * x 0 ^ 2 + (5 / 6 - μ 1) * x 1 ^ 2 - (μ 2 - 5 / 6) * x 2 ^ 2
        + (Real.sqrt (μ 0) * v 0 * x 0 + Real.sqrt (μ 1) * v 1 * x 1
            + Real.sqrt (μ 2) * v 2 * x 2) ^ 2
        - (Real.sqrt (1 - μ 0) * w 0 * x 0 + Real.sqrt (1 - μ 1) * w 1 * x 1
            + Real.sqrt (1 - μ 2) * w 2 * x 2) ^ 2 := by
  simp only [csDoubleGap, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  simp
  ring

/-- The homogeneous defect of a pair of rows.  For rows with no zero third coordinate, the defect
is `v₂² w₂² (E - θ)` with the pair functional `E` of the two gnomonic points. -/
noncomputable def caseOneDefect (bet0 bet1 c0 c1 th : ℝ) (v w : Fin 3 → ℝ) : ℝ :=
  w 2 ^ 2 * (bet0 * v 0 ^ 2 + bet1 * v 1 ^ 2) + v 2 ^ 2 * (bet0 * w 0 ^ 2 + bet1 * w 1 ^ 2)
    - 2 * (v 2 * w 2) * (c0 * v 0 * w 0 + c1 * v 1 * w 1) - th * (v 2 ^ 2 * w 2 ^ 2)

/-- The defect is symmetric in the two rows. -/
theorem caseOneDefect_comm (bet0 bet1 c0 c1 th : ℝ) (v w : Fin 3 → ℝ) :
    caseOneDefect bet0 bet1 c0 c1 th v w = caseOneDefect bet0 bet1 c0 c1 th w v := by
  unfold caseOneDefect
  ring

/-- **The exact condition from one linear inequality.**  Two unit rows with no zero third
coordinate and a nonpositive defect give a positive semidefinite gap matrix. -/
theorem caseOne_posSemidef_of_defect {μ v w : Fin 3 → ℝ} {bet0 bet1 c0 c1 : ℝ}
    (h0 : 0 ≤ μ 0) (h0' : μ 0 ≤ 1 / 6) (h1 : 0 ≤ μ 1) (h1' : μ 1 ≤ 1 / 6) (h2 : 5 / 6 < μ 2)
    (h2' : μ 2 ≤ 1)
    (hbet0 : bet0 * (5 / 6 - μ 0) = 1) (hbet1 : bet1 * (5 / 6 - μ 1) = 1)
    (hc0 : c0 = 36 / 5 * (Real.sqrt (μ 2) * Real.sqrt (1 - μ 2))
      * (Real.sqrt (μ 0) * Real.sqrt (1 - μ 0)) * bet0)
    (hc1 : c1 = 36 / 5 * (Real.sqrt (μ 2) * Real.sqrt (1 - μ 2))
      * (Real.sqrt (μ 1) * Real.sqrt (1 - μ 1)) * bet1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1)
    (hv2 : v 2 ≠ 0) (hw2 : w 2 ≠ 0)
    (hdef : caseOneDefect bet0 bet1 c0 c1 (24 / 5 + 36 * (μ 2 - 5 / 6) / 5) v w ≤ 0) :
    (csDoubleGap μ v w).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨caseOne_csDoubleGap_isHermitian μ v w, fun x => ?_⟩
  rw [star_trivial, caseOne_csDoubleGap_form]
  have hE : w 2 ^ 2 * (bet0 * v 0 ^ 2 + bet1 * v 1 ^ 2)
        + v 2 ^ 2 * (bet0 * w 0 ^ 2 + bet1 * w 1 ^ 2)
        - 72 / 5 * (Real.sqrt (μ 2) * Real.sqrt (1 - μ 2)) * (v 2 * w 2)
          * (Real.sqrt (μ 0) * Real.sqrt (1 - μ 0) * bet0 * v 0 * w 0
            + Real.sqrt (μ 1) * Real.sqrt (1 - μ 1) * bet1 * v 1 * w 1)
      ≤ (24 / 5 + 36 * (μ 2 - 5 / 6) / 5) * (v 2 ^ 2 * w 2 ^ 2) := by
    have e : w 2 ^ 2 * (bet0 * v 0 ^ 2 + bet1 * v 1 ^ 2)
        + v 2 ^ 2 * (bet0 * w 0 ^ 2 + bet1 * w 1 ^ 2)
        - 72 / 5 * (Real.sqrt (μ 2) * Real.sqrt (1 - μ 2)) * (v 2 * w 2)
          * (Real.sqrt (μ 0) * Real.sqrt (1 - μ 0) * bet0 * v 0 * w 0
            + Real.sqrt (μ 1) * Real.sqrt (1 - μ 1) * bet1 * v 1 * w 1)
        - (24 / 5 + 36 * (μ 2 - 5 / 6) / 5) * (v 2 ^ 2 * w 2 ^ 2)
        = caseOneDefect bet0 bet1 c0 c1 (24 / 5 + 36 * (μ 2 - 5 / 6) / 5) v w := by
      unfold caseOneDefect
      rw [hc0, hc1]
      ring
    linarith
  exact caseOne_pairForm_nonneg h0' h1' h2 (Real.sq_sqrt h0) (Real.sq_sqrt h1)
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
    (Real.sq_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hbet0 hbet1 hv hw hv2 hw2 hE
    (x 0) (x 1) (x 2)

/-- The defect of two rows with no zero third coordinate, from the pair functional of the two
gnomonic points. -/
theorem caseOneDefect_of_gnomonic {x0 x1 c0 c1 th : ℝ} {v w : Fin 3 → ℝ} (hv2 : v 2 ≠ 0)
    (hw2 : w 2 ≠ 0)
    (hE : caseOneE x0 x1 c0 c1 (v 0 / v 2) (v 1 / v 2) (w 0 / w 2) (w 1 / w 2) ≤ th) :
    caseOneDefect (6 / 5 + x0) (6 / 5 + x1) c0 c1 th v w ≤ 0 := by
  have e : caseOneDefect (6 / 5 + x0) (6 / 5 + x1) c0 c1 th v w
      = v 2 ^ 2 * w 2 ^ 2
        * (caseOneE x0 x1 c0 c1 (v 0 / v 2) (v 1 / v 2) (w 0 / w 2) (w 1 / w 2) - th) := by
    unfold caseOneDefect caseOneE
    field_simp
    ring
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hE)

/-! ## 2. Orthogonal matrices -/

/-- An orthogonal matrix has orthonormal columns. -/
theorem caseOne_transpose_mul_self {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V * Vᵀ = 1) :
    Vᵀ * V = 1 :=
  mul_eq_one_comm.mp hV

/-- The inner product of two rows of an orthogonal matrix. -/
theorem caseOne_row_dot {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V * Vᵀ = 1) (c d : Fin 3) :
    V c 0 * V d 0 + V c 1 * V d 1 + V c 2 * V d 2 = if c = d then 1 else 0 := by
  have h := congrFun (congrFun hV c) d
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using h

/-- The inner product of two columns of a matrix with orthonormal columns. -/
theorem caseOne_col_dot {V : Matrix (Fin 3) (Fin 3) ℝ} (hVt : Vᵀ * V = 1) (i j : Fin 3) :
    V 0 i * V 0 j + V 1 i * V 1 j + V 2 i * V 2 j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun hVt i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using h

/-- A row of an orthogonal matrix is a unit vector. -/
theorem caseOne_row_unit {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V * Vᵀ = 1) (c : Fin 3) :
    V c 0 ^ 2 + V c 1 ^ 2 + V c 2 ^ 2 = 1 := by
  have h := caseOne_row_dot hV c c
  rw [ite_eq_left rfl] at h
  linarith

/-- The three squared entries of a column of an orthogonal matrix have sum one. -/
theorem caseOne_col_unit {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V * Vᵀ = 1) (i : Fin 3) :
    V 0 i ^ 2 + V 1 i ^ 2 + V 2 i ^ 2 = 1 := by
  have h := caseOne_col_dot (caseOne_transpose_mul_self hV) i i
  rw [ite_eq_left rfl] at h
  linarith

/-- Each element of `Fin 3` is `0`, `1`, or `2`. -/
theorem caseOne_fin_three_cases : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide

/-- Each element of `Fin 3` has two other elements. -/
theorem caseOne_fin_three_others : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  decide

/-! ## 3. One row, and the bounds of the third coordinates -/

/-- **One row.**  Let `v` be a row with `v₂ ≠ 0` and `bet0 v₀² + bet1 v₁² ≤ T v₂²`,
`T = θ - bet0 - bet1`.  Then some row of the orthogonal matrix `W` has a nonzero third coordinate
and a nonpositive defect with `v`.  The sum of the three defects is `bet0 v₀² + bet1 v₁² - T v₂²`,
and a row of `W` with a zero third coordinate has a positive defect. -/
theorem caseOne_exists_pair_of_row {bet0 bet1 c0 c1 th : ℝ} (hbet0 : 0 < bet0)
    (hbet1 : 0 < bet1) {v : Fin 3 → ℝ} {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : W * Wᵀ = 1)
    (hv2 : v 2 ≠ 0)
    (hrow : bet0 * v 0 ^ 2 + bet1 * v 1 ^ 2 ≤ (th - bet0 - bet1) * v 2 ^ 2) :
    ∃ d, W d 2 ≠ 0 ∧ caseOneDefect bet0 bet1 c0 c1 th v (W d) ≤ 0 := by
  have hWt := caseOne_transpose_mul_self hW
  have h22 := caseOne_col_unit hW 2
  have h00 := caseOne_col_unit hW 0
  have h11 := caseOne_col_unit hW 1
  have h20 : W 0 2 * W 0 0 + W 1 2 * W 1 0 + W 2 2 * W 2 0 = 0 := by
    have h := caseOne_col_dot hWt 2 0
    simpa using h
  have h21 : W 0 2 * W 0 1 + W 1 2 * W 1 1 + W 2 2 * W 2 1 = 0 := by
    have h := caseOne_col_dot hWt 2 1
    simpa using h
  have hsum : caseOneDefect bet0 bet1 c0 c1 th v (W 0)
      + caseOneDefect bet0 bet1 c0 c1 th v (W 1) + caseOneDefect bet0 bet1 c0 c1 th v (W 2)
      = bet0 * v 0 ^ 2 + bet1 * v 1 ^ 2 - (th - bet0 - bet1) * v 2 ^ 2 := by
    unfold caseOneDefect
    linear_combination (bet0 * v 0 ^ 2 + bet1 * v 1 ^ 2 - th * v 2 ^ 2) * h22
      + v 2 ^ 2 * bet0 * h00 + v 2 ^ 2 * bet1 * h11
      - 2 * v 2 * c0 * v 0 * h20 - 2 * v 2 * c1 * v 1 * h21
  by_contra hcon
  push Not at hcon
  have hv2sq : 0 < v 2 ^ 2 := by positivity
  have hpos : ∀ d, 0 < caseOneDefect bet0 bet1 c0 c1 th v (W d) := by
    intro d
    by_cases hz : W d 2 = 0
    · have hunit := caseOne_row_unit hW d
      rw [hz] at hunit
      have t0 : 0 ≤ bet0 * W d 0 ^ 2 := mul_nonneg hbet0.le (sq_nonneg _)
      have t1 : 0 ≤ bet1 * W d 1 ^ 2 := mul_nonneg hbet1.le (sq_nonneg _)
      have hB : 0 < bet0 * W d 0 ^ 2 + bet1 * W d 1 ^ 2 := by
        by_contra hle
        push Not at hle
        have z0 : bet0 * W d 0 ^ 2 = 0 := by linarith
        have z1 : bet1 * W d 1 ^ 2 = 0 := by linarith
        have w0 : W d 0 ^ 2 = 0 := (mul_eq_zero.mp z0).resolve_left hbet0.ne'
        have w1 : W d 1 ^ 2 = 0 := (mul_eq_zero.mp z1).resolve_left hbet1.ne'
        rw [w0, w1] at hunit
        norm_num at hunit
      have hm := mul_pos hv2sq hB
      unfold caseOneDefect
      rw [hz]
      have e : (0 : ℝ) ^ 2 * (bet0 * v 0 ^ 2 + bet1 * v 1 ^ 2)
          + v 2 ^ 2 * (bet0 * W d 0 ^ 2 + bet1 * W d 1 ^ 2)
          - 2 * (v 2 * 0) * (c0 * v 0 * W d 0 + c1 * v 1 * W d 1) - th * (v 2 ^ 2 * 0 ^ 2)
          = v 2 ^ 2 * (bet0 * W d 0 ^ 2 + bet1 * W d 1 ^ 2) := by ring
      rw [e]
      exact hm
    · exact hcon d hz
  have p0 := hpos 0
  have p1 := hpos 1
  have p2 := hpos 2
  linarith

/-- **The bounds of the third coordinates.**  If no row of an orthogonal matrix passes the test of
one row, each squared third coordinate is in `(1/11, 5/11)`. -/
theorem caseOne_third_coordinate_bounds {bet0 bet1 T : ℝ} (hbet0 : bet0 ≤ 3 / 2)
    (hbet1 : bet1 ≤ 3 / 2) (hT : 9 / 5 ≤ T) {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : W * Wᵀ = 1)
    (hall : ∀ d, T * W d 2 ^ 2 < bet0 * W d 0 ^ 2 + bet1 * W d 1 ^ 2) :
    ∀ d, 1 / 11 < W d 2 ^ 2 ∧ W d 2 ^ 2 < 5 / 11 := by
  have hup : ∀ d, W d 2 ^ 2 < 5 / 11 := by
    intro d
    have hunit := caseOne_row_unit hW d
    have h := hall d
    have t0 : bet0 * W d 0 ^ 2 ≤ 3 / 2 * W d 0 ^ 2 :=
      mul_le_mul_of_nonneg_right hbet0 (sq_nonneg _)
    have t1 : bet1 * W d 1 ^ 2 ≤ 3 / 2 * W d 1 ^ 2 :=
      mul_le_mul_of_nonneg_right hbet1 (sq_nonneg _)
    have t2 : 9 / 5 * W d 2 ^ 2 ≤ T * W d 2 ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    linarith
  have h22 := caseOne_col_unit hW 2
  have u0 := hup 0
  have u1 := hup 1
  have u2 := hup 2
  intro d
  refine ⟨?_, hup d⟩
  rcases caseOne_fin_three_cases d with rfl | rfl | rfl <;> linarith

/-! ## 4. The gnomonic triangle of a frame -/

/-- `b² (a/b) = b a`. -/
theorem caseOne_sq_mul_div {a b : ℝ} (hb : b ≠ 0) : b ^ 2 * (a / b) = b * a := by
  field_simp

/-- `b² (a/b)² = a²`. -/
theorem caseOne_sq_mul_div_sq {a b : ℝ} (hb : b ≠ 0) : b ^ 2 * (a / b) ^ 2 = a ^ 2 := by
  field_simp

/-- `b² ((a/b)(c/b)) = a c`. -/
theorem caseOne_sq_mul_div_div {a c b : ℝ} (hb : b ≠ 0) : b ^ 2 * (a / b * (c / b)) = a * c := by
  field_simp

/-- **The gnomonic triangle of a frame.**  The vertices are the rows of an orthogonal matrix
divided by their third coordinates, and the weights are the squares of the third coordinates. -/
noncomputable def caseOneTriangleOfFrame (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V * Vᵀ = 1)
    (hne : ∀ c, V c 2 ≠ 0) : CaseOneTriangle where
  wt := fun c => V c 2 ^ 2
  px := fun c => V c 0 / V c 2
  py := fun c => V c 1 / V c 2
  wt_pos := fun c => by
    have := hne c
    positivity
  sum_wt := caseOne_col_unit hV 2
  sum_px := by
    have h := caseOne_col_dot (caseOne_transpose_mul_self hV) 2 0
    have h' : V 0 2 * V 0 0 + V 1 2 * V 1 0 + V 2 2 * V 2 0 = 0 := by simpa using h
    show V 0 2 ^ 2 * (V 0 0 / V 0 2) + V 1 2 ^ 2 * (V 1 0 / V 1 2)
      + V 2 2 ^ 2 * (V 2 0 / V 2 2) = 0
    rw [caseOne_sq_mul_div (hne 0), caseOne_sq_mul_div (hne 1), caseOne_sq_mul_div (hne 2)]
    exact h'
  sum_py := by
    have h := caseOne_col_dot (caseOne_transpose_mul_self hV) 2 1
    have h' : V 0 2 * V 0 1 + V 1 2 * V 1 1 + V 2 2 * V 2 1 = 0 := by simpa using h
    show V 0 2 ^ 2 * (V 0 1 / V 0 2) + V 1 2 ^ 2 * (V 1 1 / V 1 2)
      + V 2 2 ^ 2 * (V 2 1 / V 2 2) = 0
    rw [caseOne_sq_mul_div (hne 0), caseOne_sq_mul_div (hne 1), caseOne_sq_mul_div (hne 2)]
    exact h'
  sum_pxpx := by
    show V 0 2 ^ 2 * (V 0 0 / V 0 2) ^ 2 + V 1 2 ^ 2 * (V 1 0 / V 1 2) ^ 2
      + V 2 2 ^ 2 * (V 2 0 / V 2 2) ^ 2 = 1
    rw [caseOne_sq_mul_div_sq (hne 0), caseOne_sq_mul_div_sq (hne 1),
      caseOne_sq_mul_div_sq (hne 2)]
    exact caseOne_col_unit hV 0
  sum_pxpy := by
    have h := caseOne_col_dot (caseOne_transpose_mul_self hV) 0 1
    have h' : V 0 0 * V 0 1 + V 1 0 * V 1 1 + V 2 0 * V 2 1 = 0 := by simpa using h
    show V 0 2 ^ 2 * (V 0 0 / V 0 2 * (V 0 1 / V 0 2))
      + V 1 2 ^ 2 * (V 1 0 / V 1 2 * (V 1 1 / V 1 2))
      + V 2 2 ^ 2 * (V 2 0 / V 2 2 * (V 2 1 / V 2 2)) = 0
    rw [caseOne_sq_mul_div_div (hne 0), caseOne_sq_mul_div_div (hne 1),
      caseOne_sq_mul_div_div (hne 2)]
    exact h'
  sum_pypy := by
    show V 0 2 ^ 2 * (V 0 1 / V 0 2) ^ 2 + V 1 2 ^ 2 * (V 1 1 / V 1 2) ^ 2
      + V 2 2 ^ 2 * (V 2 1 / V 2 2) ^ 2 = 1
    rw [caseOne_sq_mul_div_sq (hne 0), caseOne_sq_mul_div_sq (hne 1),
      caseOne_sq_mul_div_sq (hne 2)]
    exact caseOne_col_unit hV 1
  dot := fun c d hcd => by
    have h := caseOne_row_dot hV c d
    rw [ite_eq_right hcd] at h
    have hc := hne c
    have hd := hne d
    show V c 0 / V c 2 * (V d 0 / V d 2) + V c 1 / V c 2 * (V d 1 / V d 2) = -1
    field_simp
    linarith

/-- The squared radius of a gnomonic vertex, from the squared third coordinate of the row. -/
theorem caseOne_radius_eq {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V * Vᵀ = 1) (c : Fin 3)
    (hne : V c 2 ≠ 0) :
    (V c 0 / V c 2) ^ 2 + (V c 1 / V c 2) ^ 2 = (1 - V c 2 ^ 2) / V c 2 ^ 2 := by
  have h := caseOne_row_unit hV c
  field_simp
  linarith

/-- A squared third coordinate of at least `1/6` gives a squared radius of at most five. -/
theorem caseOne_radius_le_five {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V * Vᵀ = 1) (c : Fin 3)
    (hne : V c 2 ≠ 0) (h : 1 / 6 ≤ V c 2 ^ 2) :
    (V c 0 / V c 2) ^ 2 + (V c 1 / V c 2) ^ 2 ≤ 5 := by
  have hn : 0 < V c 2 ^ 2 := by positivity
  rw [caseOne_radius_eq hV c hne, div_le_iff₀ hn]
  linarith

/-- A squared third coordinate above `1/11` gives a squared radius of at most ten. -/
theorem caseOne_radius_le_ten {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V * Vᵀ = 1) (c : Fin 3)
    (hne : V c 2 ≠ 0) (h : 1 / 11 < V c 2 ^ 2) :
    (V c 0 / V c 2) ^ 2 + (V c 1 / V c 2) ^ 2 ≤ 10 := by
  have hn : 0 < V c 2 ^ 2 := by positivity
  rw [caseOne_radius_eq hV c hne, div_le_iff₀ hn]
  linarith

/-- A squared third coordinate below `1/6` gives a squared radius above five. -/
theorem caseOne_radius_gt_five {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V * Vᵀ = 1) (c : Fin 3)
    (hne : V c 2 ≠ 0) (h : V c 2 ^ 2 < 1 / 6) :
    5 < (V c 0 / V c 2) ^ 2 + (V c 1 / V c 2) ^ 2 := by
  have hn : 0 < V c 2 ^ 2 := by positivity
  rw [caseOne_radius_eq hV c hne, lt_div_iff₀ hn]
  linarith

/-! ## 5. The constants -/

/-- The bounds of the inverse `bet` of `5/6 - m` for `m` in `[0, 1/6]`. -/
theorem caseOne_beta_bounds {m bet : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 6)
    (hbet : bet * (5 / 6 - m) = 1) : 6 / 5 ≤ bet ∧ bet ≤ 3 / 2 := by
  have hb : 0 < 5 / 6 - m := by linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have h := mul_pos (sub_pos.mpr hlt) hb
    have e : (6 / 5 - bet) * (5 / 6 - m) = 6 / 5 * (5 / 6 - m) - bet * (5 / 6 - m) := by ring
    rw [e, hbet] at h
    linarith
  · by_contra hgt
    push Not at hgt
    have h := mul_pos (sub_pos.mpr hgt) hb
    have e : (bet - 3 / 2) * (5 / 6 - m) = bet * (5 / 6 - m) - 3 / 2 * (5 / 6 - m) := by ring
    rw [e, hbet] at h
    linarith

/-- The square of a coupling coefficient `c = (36/5) κ₂ κ bet`. -/
theorem caseOne_coupling_sq {m a bet kap kap2 c : ℝ} (hbet : bet * (5 / 6 - m) = 1)
    (hkap : kap ^ 2 = m * (1 - m)) (hkap2 : kap2 ^ 2 = 5 / 36 - 2 / 3 * a - a ^ 2)
    (hc : c = 36 / 5 * kap2 * kap * bet) :
    c ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * ((bet - 6 / 5) * (36 / 5 + (bet - 6 / 5))) := by
  have h1 : 36 / 5 * kap2 ^ 2 = 1 - 24 * a / 5 - 36 * a ^ 2 / 5 := by
    rw [hkap2]
    ring
  have h2 : 36 / 5 * kap ^ 2 * bet ^ 2 = (bet - 6 / 5) * (36 / 5 + (bet - 6 / 5)) := by
    rw [hkap]
    linear_combination (24 / 5 * bet - 36 / 5 * (bet * (5 / 6 - m) + 1)) * hbet
  have e : c ^ 2 = 36 / 5 * kap2 ^ 2 * (36 / 5 * kap ^ 2 * bet ^ 2) := by
    rw [hc]
    ring
  rw [e, h1, h2]

/-- One coefficient of the diagonal tilt. -/
theorem caseOne_exists_tilt_one {kk tau x c : ℝ} (hkk : 0 < kk) (htau : tau ^ 2 ≤ kk)
    (hx0 : 0 ≤ x) (hx : x ≤ 3 / 10) (hc : c ^ 2 = kk * (x * (36 / 5 + x))) :
    ∃ t : ℝ, t ^ 2 ≤ 1 / 25 ∧ c * t = tau * x := by
  by_cases hc0 : c = 0
  · have hx' : x = 0 := by
      have h36 : 0 < 36 / 5 + x := by linarith
      have hzero : kk * (x * (36 / 5 + x)) = 0 := by
        rw [← hc, hc0]
        norm_num
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h hkk.ne'
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h h36.ne'
    refine ⟨0, by norm_num, ?_⟩
    rw [hc0, hx']
    ring
  · refine ⟨tau * x / c, ?_, ?_⟩
    · have hc2 : 0 < c ^ 2 := by positivity
      rw [div_pow, div_le_iff₀ hc2, hc]
      have h1 : tau ^ 2 * x ≤ kk * x := mul_le_mul_of_nonneg_right htau hx0
      have h2 : 25 * x ≤ 36 / 5 + x := by linarith
      have h3 : tau ^ 2 * x * (25 * x) ≤ kk * x * (36 / 5 + x) :=
        mul_le_mul h1 h2 (mul_nonneg (by norm_num) hx0) (mul_nonneg hkk.le hx0)
      have e1 : (tau * x) ^ 2 = 1 / 25 * (tau ^ 2 * x * (25 * x)) := by ring
      have e2 : 1 / 25 * (kk * (x * (36 / 5 + x))) = 1 / 25 * (kk * x * (36 / 5 + x)) := by ring
      rw [e1, e2]
      linarith
    · rw [mul_comm]
      exact div_mul_cancel₀ _ hc0

/-- **The coefficients of the diagonal tilt.**  If `δ = 2 (x₀ + x₁) - 36a/5` is positive, two
numbers `t₀`, `t₁` with `|tᵢ| ≤ 1/5` give `2 (c₀ t₀ + c₁ t₁) = δ`. -/
theorem caseOne_exists_tilt {a x0 x1 c0 c1 : ℝ} (ha0 : 0 < a)
    (hx00 : 0 ≤ x0) (hx0 : x0 ≤ 3 / 10) (hx10 : 0 ≤ x1) (hx1 : x1 ≤ 3 / 10)
    (hc0 : c0 ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (x0 * (36 / 5 + x0)))
    (hc1 : c1 ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (x1 * (36 / 5 + x1)))
    (hdelta : 0 < 2 * (x0 + x1) - 36 * a / 5) :
    ∃ t0 t1 : ℝ, t0 ^ 2 ≤ 1 / 25 ∧ t1 ^ 2 ≤ 1 / 25
      ∧ 2 * (c0 * t0 + c1 * t1) = 2 * (x0 + x1) - 36 * a / 5 := by
  have hs : 0 < 2 * (x0 + x1) := by linarith
  have ha6 : a < 1 / 6 := by linarith
  obtain ⟨tau, htau⟩ : ∃ tau : ℝ,
      tau = (2 * (x0 + x1) - 36 * a / 5) / (2 * (x0 + x1)) := ⟨_, rfl⟩
  have htau_eq : 2 * (x0 + x1) * tau = 2 * (x0 + x1) - 36 * a / 5 := by
    rw [htau, mul_comm]
    exact div_mul_cancel₀ _ hs.ne'
  have htau0 : 0 ≤ tau := by
    rw [htau]
    exact div_nonneg hdelta.le hs.le
  have htau1 : tau ≤ 1 - 6 * a := by
    have hprod : 0 ≤ (1 - 6 * a - tau) * (2 * (x0 + x1)) := by
      have e : (1 - 6 * a - tau) * (2 * (x0 + x1)) = 12 * a * (3 / 5 - (x0 + x1)) := by
        linear_combination -htau_eq
      rw [e]
      exact mul_nonneg (by positivity) (by linarith)
    by_contra hgt
    push Not at hgt
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hgt) hs
    linarith
  have hkk1 : (1 - 6 * a) * (1 - 6 * a) ≤ 1 - 24 * a / 5 - 36 * a ^ 2 / 5 := by
    have hpos : 0 ≤ 216 / 5 * a * (1 / 6 - a) := mul_nonneg (by positivity) (by linarith)
    have e : 1 - 24 * a / 5 - 36 * a ^ 2 / 5 - (1 - 6 * a) * (1 - 6 * a)
        = 216 / 5 * a * (1 / 6 - a) := by ring
    linarith
  have htau2 : tau ^ 2 ≤ 1 - 24 * a / 5 - 36 * a ^ 2 / 5 := by
    have h16 : 0 ≤ 1 - 6 * a := by linarith
    have hmul := mul_le_mul htau1 htau1 htau0 h16
    rw [sq]
    linarith
  have hkk0 : 0 < 1 - 24 * a / 5 - 36 * a ^ 2 / 5 := by
    have e : 1 - 24 * a / 5 - 36 * a ^ 2 / 5 = (1 - 6 * a) * (1 + 6 / 5 * a) := by ring
    rw [e]
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨t0, ht0, hct0⟩ := caseOne_exists_tilt_one hkk0 htau2 hx00 hx0 hc0
  obtain ⟨t1, ht1, hct1⟩ := caseOne_exists_tilt_one hkk0 htau2 hx10 hx1 hc1
  refine ⟨t0, t1, ht0, ht1, ?_⟩
  rw [hct0, hct1]
  linear_combination htau_eq

/-! ## 6. The core theorem -/

/-- **THE CORE OF CASE I.**  Let two eigenvalues be in `[0, 1/6]` and the third eigenvalue in
`(5/6, 1]`.  For each two orthogonal `3 × 3` matrices, some row of the first matrix and some row of
the second matrix give a positive semidefinite gap matrix of the double exchange. -/
theorem caseOneCore : CaseOneCore := by
  intro μ h0 h0' h1 h1' h2 h2' V W hV hW
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = μ 2 - 5 / 6 := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have ha6 : a ≤ 1 / 6 := by linarith
  obtain ⟨bet0, hbet0def⟩ : ∃ bet0 : ℝ, bet0 = (5 / 6 - μ 0)⁻¹ := ⟨_, rfl⟩
  obtain ⟨bet1, hbet1def⟩ : ∃ bet1 : ℝ, bet1 = (5 / 6 - μ 1)⁻¹ := ⟨_, rfl⟩
  have hbet0 : bet0 * (5 / 6 - μ 0) = 1 := by
    rw [hbet0def]
    exact inv_mul_cancel₀ (by linarith)
  have hbet1 : bet1 * (5 / 6 - μ 1) = 1 := by
    rw [hbet1def]
    exact inv_mul_cancel₀ (by linarith)
  obtain ⟨hb0lo, hb0hi⟩ := caseOne_beta_bounds h0 h0' hbet0
  obtain ⟨hb1lo, hb1hi⟩ := caseOne_beta_bounds h1 h1' hbet1
  have hbet0pos : 0 < bet0 := by linarith
  have hbet1pos : 0 < bet1 := by linarith
  obtain ⟨x0, hx0def⟩ : ∃ x0 : ℝ, x0 = bet0 - 6 / 5 := ⟨_, rfl⟩
  obtain ⟨x1, hx1def⟩ : ∃ x1 : ℝ, x1 = bet1 - 6 / 5 := ⟨_, rfl⟩
  have hbx0 : bet0 = 6 / 5 + x0 := by linarith
  have hbx1 : bet1 = 6 / 5 + x1 := by linarith
  have hx00 : 0 ≤ x0 := by linarith
  have hx0 : x0 ≤ 3 / 10 := by linarith
  have hx10 : 0 ≤ x1 := by linarith
  have hx1 : x1 ≤ 3 / 10 := by linarith
  obtain ⟨kap0, hkap0⟩ : ∃ k : ℝ, k = Real.sqrt (μ 0) * Real.sqrt (1 - μ 0) := ⟨_, rfl⟩
  obtain ⟨kap1, hkap1⟩ : ∃ k : ℝ, k = Real.sqrt (μ 1) * Real.sqrt (1 - μ 1) := ⟨_, rfl⟩
  obtain ⟨kap2, hkap2⟩ : ∃ k : ℝ, k = Real.sqrt (μ 2) * Real.sqrt (1 - μ 2) := ⟨_, rfl⟩
  have hk0sq : kap0 ^ 2 = μ 0 * (1 - μ 0) := by
    rw [hkap0, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]
  have hk1sq : kap1 ^ 2 = μ 1 * (1 - μ 1) := by
    rw [hkap1, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt (by linarith)]
  have hk2sq : kap2 ^ 2 = 5 / 36 - 2 / 3 * a - a ^ 2 := by
    rw [hkap2, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), ha]
    ring
  obtain ⟨c0, hc0def⟩ : ∃ c : ℝ, c = 36 / 5 * kap2 * kap0 * bet0 := ⟨_, rfl⟩
  obtain ⟨c1, hc1def⟩ : ∃ c : ℝ, c = 36 / 5 * kap2 * kap1 * bet1 := ⟨_, rfl⟩
  have hc0sq : c0 ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (x0 * (36 / 5 + x0)) := by
    rw [hx0def]
    exact caseOne_coupling_sq hbet0 hk0sq hk2sq hc0def
  have hc1sq : c1 ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (x1 * (36 / 5 + x1)) := by
    rw [hx1def]
    exact caseOne_coupling_sq hbet1 hk1sq hk2sq hc1def
  obtain ⟨th, hth⟩ : ∃ th : ℝ, th = 24 / 5 + 36 * a / 5 := ⟨_, rfl⟩
  -- A nonpositive defect with no zero third coordinate gives the conclusion.
  have hbridge : ∀ c d, V c 2 ≠ 0 → W d 2 ≠ 0
      → caseOneDefect bet0 bet1 c0 c1 th (V c) (W d) ≤ 0
      → (csDoubleGap μ (V c) (W d)).PosSemidef := by
    intro c d hc hd hdef
    refine caseOne_posSemidef_of_defect (c0 := c0) (c1 := c1) h0 h0' h1 h1' h2 h2' hbet0 hbet1
      ?_ ?_ (caseOne_row_unit hV c) (caseOne_row_unit hW d) hc hd ?_
    · rw [hc0def, hkap2, hkap0]
    · rw [hc1def, hkap2, hkap1]
    · rw [← ha, ← hth]
      exact hdef
  -- The test of one row, for a row of `V` and for a row of `W`.
  by_cases hA : ∃ c, V c 2 ≠ 0
      ∧ bet0 * V c 0 ^ 2 + bet1 * V c 1 ^ 2 ≤ (th - bet0 - bet1) * V c 2 ^ 2
  · obtain ⟨c, hc2, hrow⟩ := hA
    obtain ⟨d, hd2, hdef⟩ := caseOne_exists_pair_of_row (c0 := c0) (c1 := c1) hbet0pos
      hbet1pos hW hc2 hrow
    exact ⟨c, d, hbridge c d hc2 hd2 hdef⟩
  by_cases hB : ∃ d, W d 2 ≠ 0
      ∧ bet0 * W d 0 ^ 2 + bet1 * W d 1 ^ 2 ≤ (th - bet0 - bet1) * W d 2 ^ 2
  · obtain ⟨d, hd2, hrow⟩ := hB
    obtain ⟨c, hc2, hdef⟩ := caseOne_exists_pair_of_row (c0 := c0) (c1 := c1) hbet0pos
      hbet1pos hV hd2 hrow
    rw [caseOneDefect_comm] at hdef
    exact ⟨c, d, hbridge c d hc2 hd2 hdef⟩
  push Not at hA hB
  have hT95 : 9 / 5 ≤ th - bet0 - bet1 := by
    rw [hth]
    linarith
  -- A row with a zero third coordinate fails the test of one row.
  have hzero : ∀ U : Matrix (Fin 3) (Fin 3) ℝ, U * Uᵀ = 1 → ∀ c, U c 2 = 0
      → (th - bet0 - bet1) * U c 2 ^ 2 < bet0 * U c 0 ^ 2 + bet1 * U c 1 ^ 2 := by
    intro U hU c hz
    have hunit := caseOne_row_unit hU c
    rw [hz] at hunit ⊢
    have t0 : 6 / 5 * U c 0 ^ 2 ≤ bet0 * U c 0 ^ 2 :=
      mul_le_mul_of_nonneg_right hb0lo (sq_nonneg _)
    have t1 : 6 / 5 * U c 1 ^ 2 ≤ bet1 * U c 1 ^ 2 :=
      mul_le_mul_of_nonneg_right hb1lo (sq_nonneg _)
    have e : (th - bet0 - bet1) * (0 : ℝ) ^ 2 = 0 := by ring
    rw [e]
    linarith
  have hVall : ∀ c, (th - bet0 - bet1) * V c 2 ^ 2 < bet0 * V c 0 ^ 2 + bet1 * V c 1 ^ 2 := by
    intro c
    by_cases hz : V c 2 = 0
    · exact hzero V hV c hz
    · exact hA c hz
  have hWall : ∀ d, (th - bet0 - bet1) * W d 2 ^ 2 < bet0 * W d 0 ^ 2 + bet1 * W d 1 ^ 2 := by
    intro d
    by_cases hz : W d 2 = 0
    · exact hzero W hW d hz
    · exact hB d hz
  have hVn := caseOne_third_coordinate_bounds hb0hi hb1hi hT95 hV hVall
  have hWn := caseOne_third_coordinate_bounds hb0hi hb1hi hT95 hW hWall
  have hVne : ∀ c, V c 2 ≠ 0 := by
    intro c hz
    have h := (hVn c).1
    rw [hz] at h
    norm_num at h
  have hWne : ∀ d, W d 2 ≠ 0 := by
    intro d hz
    have h := (hWn d).1
    rw [hz] at h
    norm_num at h
  -- The number `δ` is positive.
  have hdelta : 0 < 2 * (x0 + x1) - 36 * a / 5 := by
    have h22 := caseOne_col_unit hV 2
    have h00 := caseOne_col_unit hV 0
    have h11 := caseOne_col_unit hV 1
    have s0 := hVall 0
    have s1 := hVall 1
    have s2 := hVall 2
    have hS : (bet0 * V 0 0 ^ 2 + bet1 * V 0 1 ^ 2 - (th - bet0 - bet1) * V 0 2 ^ 2)
        + (bet0 * V 1 0 ^ 2 + bet1 * V 1 1 ^ 2 - (th - bet0 - bet1) * V 1 2 ^ 2)
        + (bet0 * V 2 0 ^ 2 + bet1 * V 2 1 ^ 2 - (th - bet0 - bet1) * V 2 2 ^ 2)
        = bet0 + bet1 - (th - bet0 - bet1) := by
      linear_combination bet0 * h00 + bet1 * h11 - (th - bet0 - bet1) * h22
    rw [hth] at hS s0 s1 s2
    linarith
  -- A good pair of gnomonic points gives the conclusion.
  have hfinish : ∀ c d,
      caseOneE x0 x1 c0 c1 (V c 0 / V c 2) (V c 1 / V c 2) (W d 0 / W d 2) (W d 1 / W d 2)
        ≤ 24 / 5 + 36 * a / 5
      → (csDoubleGap μ (V c) (W d)).PosSemidef := by
    intro c d hE
    have hdef := caseOneDefect_of_gnomonic (hVne c) (hWne d) hE
    rw [← hbx0, ← hbx1, ← hth] at hdef
    exact hbridge c d (hVne c) (hWne d) hdef
  by_cases hrad : (∀ c, 1 / 6 ≤ V c 2 ^ 2) ∧ (∀ d, 1 / 6 ≤ W d 2 ^ 2)
  · -- The diagonal tilt.
    obtain ⟨t0, t1, ht0, ht1, htilt⟩ :=
      caseOne_exists_tilt ha0 hx00 hx0 hx10 hx1 hc0sq hc1sq hdelta
    obtain ⟨c, d, hcd⟩ := (caseOneTriangleOfFrame V hV hVne).exists_good_of_tilt
      (caseOneTriangleOfFrame W hW hWne)
      (fun c => caseOne_radius_le_five hV c (hVne c) (hrad.1 c))
      (fun d => caseOne_radius_le_five hW d (hWne d) (hrad.2 d)) ht0 ht1 htilt
    exact ⟨c, d, hfinish c d hcd⟩
  · -- The far vertex.
    have hfar : (∃ c, V c 2 ^ 2 < 1 / 6) ∨ (∃ d, W d 2 ^ 2 < 1 / 6) := by
      by_contra hno
      push Not at hno
      exact hrad ⟨hno.1, hno.2⟩
    rcases hfar with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨j, k, hij, hik, hjk⟩ := caseOne_fin_three_others i
      obtain ⟨c, d, hcd⟩ := (caseOneTriangleOfFrame V hV hVne).exists_good_of_far
        (caseOneTriangleOfFrame W hW hWne) ha0 ha6 hx00 hx0 hx10 hx1 hc0sq hc1sq
        (fun d => caseOne_radius_le_ten hW d (hWne d) (hWn d).1) hij hik hjk
        (caseOne_radius_gt_five hV i (hVne i) hi)
      exact ⟨c, d, hfinish c d hcd⟩
    · obtain ⟨j, k, hij, hik, hjk⟩ := caseOne_fin_three_others i
      obtain ⟨d, c, hdc⟩ := (caseOneTriangleOfFrame W hW hWne).exists_good_of_far
        (caseOneTriangleOfFrame V hV hVne) ha0 ha6 hx00 hx0 hx10 hx1 hc0sq hc1sq
        (fun c => caseOne_radius_le_ten hV c (hVne c) (hVn c).1) hij hik hjk
        (caseOne_radius_gt_five hW i (hWne i) hi)
      rw [caseOneE_comm] at hdc
      exact ⟨c, d, hfinish c d hdc⟩

end Gtz
