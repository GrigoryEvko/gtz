/-
# Case I of the uniform `(6,3)` cell: the scalar lemmas

This module holds the statements about real numbers that the proof of `Gtz.CaseOneCore` uses.  It
has no matrix and no design.

## Contents

* `Gtz.caseOne_binaryForm_nonneg`: a binary quadratic form with a nonnegative diagonal and a
  nonnegative determinant is nonnegative.
* `Gtz.caseOne_gapForm_nonneg`: the quadratic form `b₀ x₀² + b₁ x₁² - a x₂² + (p·x)² - (q·x)²` is
  nonnegative if the `2 × 2` Schur matrix of the pair `(p, q)` is positive semidefinite.  The proof
  is one identity.  It replaces the law of inertia in the hand proof.
* `Gtz.caseOne_schur_of_defect`: one linear inequality between two rows gives the three conditions
  on the Schur matrix.
* `Gtz.caseOne_farVertex_point`: the far-vertex estimate for three points of the plane with
  pairwise inner products `-1`.  The steps are `Gtz.caseOne_farVertex_ordered` and
  `Gtz.caseOne_farVertex_core`.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- A binary quadratic form with a nonnegative diagonal and a nonnegative determinant takes
nonnegative values. -/
theorem caseOne_binaryForm_nonneg {s11 s12 s22 : ℝ} (h11 : 0 ≤ s11) (h22 : 0 ≤ s22)
    (hdet : s12 ^ 2 ≤ s11 * s22) (y1 y2 : ℝ) :
    0 ≤ s11 * y1 ^ 2 + 2 * s12 * y1 * y2 + s22 * y2 ^ 2 := by
  rcases eq_or_lt_of_le h11 with h | h
  · have h12 : s12 = 0 := by
      have hle : s12 ^ 2 ≤ 0 := by rw [← h] at hdet; simpa using hdet
      have hzero : s12 ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hzero
    rw [← h, h12]
    nlinarith [mul_nonneg h22 (sq_nonneg y2)]
  · have hmul : 0 ≤ s11 * (s11 * y1 ^ 2 + 2 * s12 * y1 * y2 + s22 * y2 ^ 2) := by
      nlinarith [sq_nonneg (s11 * y1 + s12 * y2), mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y2)]
    exact (mul_nonneg_iff_of_pos_left h).mp hmul

/-- **The gap form is nonnegative.**  Let `b₀`, `b₁`, `a` be positive and let `p₂` be different
from zero.  If the `2 × 2` matrix `-J - Rᵀ A⁻¹ R` with `A = diag(b₀, b₁, -a)`, `R = [p q]`,
`J = diag(1, -1)` is positive semidefinite, the quadratic form of `A + p pᵀ - q qᵀ` is nonnegative.
The proof writes the form as a sum of three squares and the binary form of the `2 × 2` matrix. -/
theorem caseOne_gapForm_nonneg {b0 b1 a p0 p1 p2 q0 q1 q2 : ℝ}
    (hb0 : 0 < b0) (hb1 : 0 < b1) (ha : 0 < a) (hp2 : p2 ≠ 0)
    (h11 : 0 ≤ -1 - (p0 ^ 2 / b0 + p1 ^ 2 / b1 - p2 ^ 2 / a))
    (h22 : 0 ≤ 1 - (q0 ^ 2 / b0 + q1 ^ 2 / b1 - q2 ^ 2 / a))
    (hdet : (p0 * q0 / b0 + p1 * q1 / b1 - p2 * q2 / a) ^ 2
      ≤ (-1 - (p0 ^ 2 / b0 + p1 ^ 2 / b1 - p2 ^ 2 / a))
        * (1 - (q0 ^ 2 / b0 + q1 ^ 2 / b1 - q2 ^ 2 / a)))
    (x0 x1 x2 : ℝ) :
    0 ≤ b0 * x0 ^ 2 + b1 * x1 ^ 2 - a * x2 ^ 2 + (p0 * x0 + p1 * x1 + p2 * x2) ^ 2
        - (q0 * x0 + q1 * x1 + q2 * x2) ^ 2 := by
  have hb0' : b0 ≠ 0 := hb0.ne'
  have hb1' : b1 ≠ 0 := hb1.ne'
  have ha' : a ≠ 0 := ha.ne'
  set e2 : ℝ := -(q0 * x0 + q1 * x1 + q2 * x2) with he2
  set e1 : ℝ := (a * x2 - q2 * e2) / p2 with he1
  have hbin := caseOne_binaryForm_nonneg (s12 := -(p0 * q0 / b0 + p1 * q1 / b1 - p2 * q2 / a))
    h11 h22 (by rw [neg_sq]; exact hdet) e1 e2
  have key : b0 * x0 ^ 2 + b1 * x1 ^ 2 - a * x2 ^ 2 + (p0 * x0 + p1 * x1 + p2 * x2) ^ 2
        - (q0 * x0 + q1 * x1 + q2 * x2) ^ 2
      = (e1 - (p0 * x0 + p1 * x1 + p2 * x2)) ^ 2
        + b0 * (x0 + (p0 * e1 + q0 * e2) / b0) ^ 2
        + b1 * (x1 + (p1 * e1 + q1 * e2) / b1) ^ 2
        + ((-1 - (p0 ^ 2 / b0 + p1 ^ 2 / b1 - p2 ^ 2 / a)) * e1 ^ 2
          + 2 * (-(p0 * q0 / b0 + p1 * q1 / b1 - p2 * q2 / a)) * e1 * e2
          + (1 - (q0 ^ 2 / b0 + q1 ^ 2 / b1 - q2 ^ 2 / a)) * e2 ^ 2) := by
    rw [he1, he2]
    field_simp
    ring
  rw [key]
  have hs0 : 0 ≤ b0 * (x0 + (p0 * e1 + q0 * e2) / b0) ^ 2 := mul_nonneg hb0.le (sq_nonneg _)
  have hs1 : 0 ≤ b1 * (x1 + (p1 * e1 + q1 * e2) / b1) ^ 2 := mul_nonneg hb1.le (sq_nonneg _)
  have hs2 : 0 ≤ (e1 - (p0 * x0 + p1 * x1 + p2 * x2)) ^ 2 := sq_nonneg _
  linarith

/-! ## The Schur conditions from one linear inequality -/

/-- The Cauchy-Schwarz bound of the coupling term of a pair of rows. -/
theorem caseOne_coupling_sq_le {bet0 bet1 kap0 kap1 v0 v1 w0 w1 : ℝ}
    (hbet0 : 0 ≤ bet0) (hbet1 : 0 ≤ bet1) (hk0 : kap0 ^ 2 ≤ 5 / 36) (hk1 : kap1 ^ 2 ≤ 5 / 36) :
    (kap0 * bet0 * v0 * w0 + kap1 * bet1 * v1 * w1) ^ 2
      ≤ 5 / 36 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2) * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2) := by
  have e : 5 / 36 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2) * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)
      - (kap0 * bet0 * v0 * w0 + kap1 * bet1 * v1 * w1) ^ 2
      = (5 / 36 - kap0 ^ 2) * (bet0 * v0 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2))
        + (5 / 36 - kap1 ^ 2) * (bet1 * v1 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2))
        + bet0 * bet1 * (kap0 * v0 * w1 - kap1 * v1 * w0) ^ 2 := by ring
  have hBw : 0 ≤ bet0 * w0 ^ 2 + bet1 * w1 ^ 2 := by positivity
  have h1 : 0 ≤ (5 / 36 - kap0 ^ 2) * (bet0 * v0 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hk0) (mul_nonneg (mul_nonneg hbet0 (sq_nonneg v0)) hBw)
  have h2 : 0 ≤ (5 / 36 - kap1 ^ 2) * (bet1 * v1 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hk1) (mul_nonneg (mul_nonneg hbet1 (sq_nonneg v1)) hBw)
  have h3 : 0 ≤ bet0 * bet1 * (kap0 * v0 * w1 - kap1 * v1 * w0) ^ 2 :=
    mul_nonneg (mul_nonneg hbet0 hbet1) (sq_nonneg _)
  linarith

/-- A weighted form of the inequality between the arithmetic mean and the geometric mean. -/
theorem caseOne_amgm_weighted {k m bet x y : ℝ} (hk : 0 ≤ k) (hkm : k ≤ m) (hbet : 0 ≤ bet) :
    2 * k * bet * (x * y) ≤ m * bet * (x ^ 2 + y ^ 2) := by
  have e : m * bet * (x ^ 2 + y ^ 2) - 2 * k * bet * (x * y)
      = (m - k) * bet * (x ^ 2 + y ^ 2) + k * bet * (x - y) ^ 2 := by ring
  have h1 : 0 ≤ (m - k) * bet * (x ^ 2 + y ^ 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hkm) hbet) (by positivity)
  have h2 : 0 ≤ k * bet * (x - y) ^ 2 := mul_nonneg (mul_nonneg hk hbet) (sq_nonneg _)
  linarith

/-- The bound of a product of two coupling constants. -/
theorem caseOne_kappa_product_le {a kap kap2 : ℝ} (hk : kap ^ 2 ≤ 5 / 36)
    (hk2 : kap2 ^ 2 = 5 / 36 - 2 / 3 * a - a ^ 2) :
    36 / 5 * kap2 * kap ≤ 1 - a * (24 / 5 + 36 * a / 5) / 2 := by
  have h := sq_nonneg (kap2 - kap)
  have e : (kap2 - kap) ^ 2 = kap2 ^ 2 - 2 * (kap2 * kap) + kap ^ 2 := by ring
  rw [e, hk2] at h
  have e2 : 1 - a * (24 / 5 + 36 * a / 5) / 2 = 1 - 12 / 5 * a - 18 / 5 * a ^ 2 := by ring
  rw [e2]
  have e3 : 36 / 5 * kap2 * kap = 36 / 5 * (kap2 * kap) := by ring
  rw [e3]
  linarith

/-- The determinant condition of the Schur matrix, from the linear inequality of the pair. -/
theorem caseOne_schur_det {a kap2 s V2 W2 Bv Bw G : ℝ} (ha0 : 0 ≤ a)
    (hk2 : kap2 ^ 2 = 5 / 36 - 2 / 3 * a - a ^ 2) (hs : s ^ 2 = V2 * W2)
    (hCS : G ^ 2 ≤ 5 / 36 * Bv * Bw)
    (hE : W2 * Bv + V2 * Bw - 72 / 5 * kap2 * s * G ≤ (24 / 5 + 36 * a / 5) * (V2 * W2)) :
    (a * G - kap2 * s) ^ 2 ≤ 5 / 36 * (V2 - a * Bv) * (W2 - a * Bw) := by
  have hid : 5 / 36 * (V2 - a * Bv) * (W2 - a * Bw) - (a * G - kap2 * s) ^ 2
      = 5 / 36 * a * ((24 / 5 + 36 * a / 5) * (V2 * W2)
          - (W2 * Bv + V2 * Bw - 72 / 5 * kap2 * s * G))
        + a ^ 2 * (5 / 36 * Bv * Bw - G ^ 2) := by
    linear_combination (-(s ^ 2)) * hk2 + (-(5 / 36 - 2 / 3 * a - a ^ 2)) * hs
  have h1 : 0 ≤ 5 / 36 * a * ((24 / 5 + 36 * a / 5) * (V2 * W2)
          - (W2 * Bv + V2 * Bw - 72 / 5 * kap2 * s * G)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hE)
  have h2 : 0 ≤ a ^ 2 * (5 / 36 * Bv * Bw - G ^ 2) :=
    mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hCS)
  linarith

/-- The trace condition of the Schur matrix, from the linear inequality of the pair. -/
theorem caseOne_schur_trace {a S Q K : ℝ} (ha0 : 0 < a)
    (hE : S - K ≤ (24 / 5 + 36 * a / 5) * Q)
    (hm : K ≤ (1 - a * (24 / 5 + 36 * a / 5) / 2) * S) :
    a * S ≤ 2 * Q := by
  have hth : 0 < 24 / 5 + 36 * a / 5 := by positivity
  have hsum : (24 / 5 + 36 * a / 5) * (a * S) ≤ (24 / 5 + 36 * a / 5) * (2 * Q) := by
    have e : (24 / 5 + 36 * a / 5) * (a * S)
        = 2 * (S - (1 - a * (24 / 5 + 36 * a / 5) / 2) * S) := by ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left hsum hth

/-- Two numbers with a nonnegative product and a nonnegative positive combination are
nonnegative. -/
theorem caseOne_nonneg_pair {X Y s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hprod : 0 ≤ X * Y)
    (htr : 0 ≤ t * X + s * Y) : 0 ≤ X ∧ 0 ≤ Y := by
  have hX : 0 ≤ X := by
    by_contra hneg
    push Not at hneg
    have hY : Y ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : X * Y < 0 := mul_neg_of_neg_of_pos hneg hpos
      linarith
    have h1 : t * X < 0 := mul_neg_of_pos_of_neg ht hneg
    have h2 : s * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hY
    linarith
  refine ⟨hX, ?_⟩
  by_contra hneg
  push Not at hneg
  have h1 : s * Y < 0 := mul_neg_of_pos_of_neg hs hneg
  rcases eq_or_lt_of_le hX with h0 | hpos
  · rw [← h0, mul_zero] at htr
    linarith
  · have : X * Y < 0 := mul_neg_of_pos_of_neg hpos hneg
    linarith

/-- **One linear inequality gives the Schur conditions.**  The numbers `v` and `w` are two rows,
`kap` holds the coupling constants, and the hypothesis `hE` is the homogeneous form of
`E ≤ θ`.  The conclusion holds the two diagonal conditions and the determinant condition. -/
theorem caseOne_schur_of_defect {a bet0 bet1 kap0 kap1 kap2 v0 v1 v2 w0 w1 w2 : ℝ}
    (ha0 : 0 < a) (hbet0 : 0 < bet0) (hbet1 : 0 < bet1)
    (hkap0 : 0 ≤ kap0) (hkap1 : 0 ≤ kap1) (hkap2 : 0 ≤ kap2)
    (hk0 : kap0 ^ 2 ≤ 5 / 36) (hk1 : kap1 ^ 2 ≤ 5 / 36)
    (hk2 : kap2 ^ 2 = 5 / 36 - 2 / 3 * a - a ^ 2)
    (hv2 : v2 ≠ 0) (hw2 : w2 ≠ 0)
    (hE : w2 ^ 2 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2) + v2 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)
        - 72 / 5 * kap2 * (v2 * w2) * (kap0 * bet0 * v0 * w0 + kap1 * bet1 * v1 * w1)
      ≤ (24 / 5 + 36 * a / 5) * (v2 ^ 2 * w2 ^ 2)) :
    0 ≤ v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2)
      ∧ 0 ≤ w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)
      ∧ (a * (kap0 * bet0 * v0 * w0 + kap1 * bet1 * v1 * w1) - kap2 * (v2 * w2)) ^ 2
          ≤ 5 / 36 * (v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2))
            * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) := by
  have hCS := caseOne_coupling_sq_le (v0 := v0) (v1 := v1) (w0 := w0) (w1 := w1)
    hbet0.le hbet1.le hk0 hk1
  have hdet := caseOne_schur_det (s := v2 * w2) (V2 := v2 ^ 2) (W2 := w2 ^ 2) ha0.le hk2
    (by ring) hCS hE
  have hc0 := caseOne_kappa_product_le hk0 hk2
  have hc1 := caseOne_kappa_product_le hk1 hk2
  have ht0 := caseOne_amgm_weighted (x := w2 * v0) (y := v2 * w0)
    (mul_nonneg (mul_nonneg (by norm_num) hkap2) hkap0) hc0 hbet0.le
  have ht1 := caseOne_amgm_weighted (x := w2 * v1) (y := v2 * w1)
    (mul_nonneg (mul_nonneg (by norm_num) hkap2) hkap1) hc1 hbet1.le
  have hm : 72 / 5 * kap2 * (v2 * w2) * (kap0 * bet0 * v0 * w0 + kap1 * bet1 * v1 * w1)
      ≤ (1 - a * (24 / 5 + 36 * a / 5) / 2)
        * (w2 ^ 2 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2) + v2 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) := by
    have e1 : 72 / 5 * kap2 * (v2 * w2) * (kap0 * bet0 * v0 * w0 + kap1 * bet1 * v1 * w1)
        = 2 * (36 / 5 * kap2 * kap0) * bet0 * (w2 * v0 * (v2 * w0))
          + 2 * (36 / 5 * kap2 * kap1) * bet1 * (w2 * v1 * (v2 * w1)) := by ring
    have e2 : (1 - a * (24 / 5 + 36 * a / 5) / 2)
        * (w2 ^ 2 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2) + v2 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2))
        = (1 - a * (24 / 5 + 36 * a / 5) / 2) * bet0 * ((w2 * v0) ^ 2 + (v2 * w0) ^ 2)
          + (1 - a * (24 / 5 + 36 * a / 5) / 2) * bet1 * ((w2 * v1) ^ 2 + (v2 * w1) ^ 2) := by ring
    rw [e1, e2]
    exact add_le_add ht0 ht1
  have htrace := caseOne_schur_trace ha0 hE hm
  have hv2sq : 0 < v2 ^ 2 := by positivity
  have hw2sq : 0 < w2 ^ 2 := by positivity
  have hprod : 0 ≤ (v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2))
      * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) := by
    have hsq := sq_nonneg (a * (kap0 * bet0 * v0 * w0 + kap1 * bet1 * v1 * w1) - kap2 * (v2 * w2))
    have e : 5 / 36 * (v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2))
        * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2))
        = 5 / 36 * ((v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2))
          * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2))) := by ring
    rw [e] at hdet
    linarith
  have htr : 0 ≤ w2 ^ 2 * (v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2))
      + v2 ^ 2 * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) := by
    have e : w2 ^ 2 * (v2 ^ 2 - a * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2))
        + v2 ^ 2 * (w2 ^ 2 - a * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2))
        = 2 * (v2 ^ 2 * w2 ^ 2)
          - a * (w2 ^ 2 * (bet0 * v0 ^ 2 + bet1 * v1 ^ 2)
            + v2 ^ 2 * (bet0 * w0 ^ 2 + bet1 * w1 ^ 2)) := by ring
    rw [e]
    linarith
  obtain ⟨hX, hY⟩ := caseOne_nonneg_pair hv2sq hw2sq hprod htr
  exact ⟨hX, hY, hdet⟩

/-! ## The far-vertex estimate -/

/-- A number with a square below the square of a positive bound is between the two bounds. -/
theorem caseOne_abs_lt_of_sq_lt {w c : ℝ} (hc : 0 < c) (h : w ^ 2 < c ^ 2) : -c < w ∧ w < c := by
  constructor
  · by_contra hcon
    push Not at hcon
    have hm : 0 ≤ (-c - w) * (c - w) := mul_nonneg (by linarith) (by linarith)
    have e : (-c - w) * (c - w) = w ^ 2 - c ^ 2 := by ring
    rw [e] at hm
    linarith
  · by_contra hcon
    push Not at hcon
    have hm : 0 ≤ (w - c) * (w + c) := mul_nonneg (by linarith) (by linarith)
    have e : (w - c) * (w + c) = w ^ 2 - c ^ 2 := by ring
    rw [e] at hm
    linarith

/-- A product of three numbers with bounded squares is bounded. -/
theorem caseOne_triple_product_lt {x y r Mx My Mr c : ℝ} (hx : x ^ 2 ≤ Mx) (hy : y ^ 2 ≤ My)
    (hr : r ^ 2 ≤ Mr) (hMx : 0 ≤ Mx) (hc : 0 < c) (hM : Mx * My * Mr < c ^ 2) :
    -c < x * y * r ∧ x * y * r < c := by
  refine caseOne_abs_lt_of_sq_lt hc ?_
  have h1 : (x * y * r) ^ 2 = x ^ 2 * y ^ 2 * r ^ 2 := by ring
  have hxy : x ^ 2 * y ^ 2 ≤ Mx * My := mul_le_mul hx hy (sq_nonneg y) hMx
  have hxyr : x ^ 2 * y ^ 2 * r ^ 2 ≤ Mx * My * Mr :=
    mul_le_mul hxy hr (sq_nonneg r) (mul_nonneg hMx (le_trans (sq_nonneg y) hy))
  rw [h1]
  linarith

/-- The upper bound of the number `H` of the far-vertex estimate. -/
theorem caseOne_far_H_lt {xe xf r : ℝ} (hxe : xe ≤ 3 / 10) (hxf0 : 0 ≤ xf) (hr : r ^ 2 < 1 / 5)
    (c : ℝ) :
    2 * (xe + xf) - c - (6 / 5 + xe) + (12 / 5 + xe + xf) * r ^ 2
      < 11 / 5 * xf - 9 / 25 - c := by
  have t1 : 0 < (xf + 27 / 10) * (1 / 5 - r ^ 2) := mul_pos (by linarith) (sub_pos.mpr hr)
  have t2 : 0 ≤ (3 / 10 - xe) * (1 + r ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hxe) (add_nonneg zero_le_one (sq_nonneg r))
  have e1 : (xf + 27 / 10) * (1 / 5 - r ^ 2) = xf / 5 - xf * r ^ 2 + 27 / 50 - 27 / 10 * r ^ 2 := by
    ring
  have e2 : (3 / 10 - xe) * (1 + r ^ 2) = 3 / 10 + 3 / 10 * r ^ 2 - xe - xe * r ^ 2 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e3 : (12 / 5 + xe + xf) * r ^ 2 = 12 / 5 * r ^ 2 + xe * r ^ 2 + xf * r ^ 2 := by ring
  rw [e3]
  linarith

/-- The lower bound of the product `q (p - q)` in the far-vertex estimate. -/
theorem caseOne_far_qu {p q : ℝ} (hq : 0 < q) (hu : 1 / 2 ≤ p - q) (hpq : 1 < p * q) :
    39 / 100 ≤ q * (p - q) := by
  by_contra hlt
  push Not at hlt
  have hhalf : q * (1 / 2) ≤ q * (p - q) := mul_le_mul_of_nonneg_left hu hq.le
  have hqs : q < 78 / 100 := by linarith
  have hqq : q * q < q * (78 / 100) := mul_lt_mul_of_pos_left hqs hq
  have e : q * (p - q) = p * q - q * q := by ring
  rw [e] at hlt
  linarith

/-- The number `1 - 24a/5 - 36a²/5` is nonnegative for `a` in `[0, 1/6]`. -/
theorem caseOne_kk_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 6) :
    0 ≤ 1 - 24 * a / 5 - 36 * a ^ 2 / 5 := by
  have haa : 0 ≤ a * (1 / 6 - a) := mul_nonneg ha0 (sub_nonneg.mpr ha)
  have e : a * (1 / 6 - a) = a / 6 - a ^ 2 := by ring
  rw [e] at haa
  linarith

/-- Two bounds of the number `1 - 24a/5 - 36a²/5` for `a` in `[0, 1/24]`. -/
theorem caseOne_kk_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha24 : a ≤ 1 / 24) :
    0 < 1 - 24 * a / 5 - 36 * a ^ 2 / 5
      ∧ 9 ≤ (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (9 + 180 * a) := by
  have haa : 0 ≤ a * (1 / 24 - a) := mul_nonneg ha0 (sub_nonneg.mpr ha24)
  have e : a * (1 / 24 - a) = a / 24 - a ^ 2 := by ring
  rw [e] at haa
  have hinner : 0 ≤ 684 / 5 - 4644 / 5 * a - 1296 * a ^ 2 := by linarith
  have hprod : 0 ≤ a * (684 / 5 - 4644 / 5 * a - 1296 * a ^ 2) := mul_nonneg ha0 hinner
  have e2 : (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (9 + 180 * a)
      = 9 + a * (684 / 5 - 4644 / 5 * a - 1296 * a ^ 2) := by ring
  constructor
  · linarith
  · rw [e2]
    linarith

/-- **The far-vertex estimate, ordered form.**  The numbers `p ≥ q > 0` are the two offsets of the
near vertices along the direction that is normal to the far vertex, and `r²` is the inverse of the
squared radius of the far vertex.  The numbers `A1`, `A2` are the two values `alpha`. -/
theorem caseOne_farVertex_ordered {a xe xf z r p q A1 A2 T : ℝ}
    (ha0 : 0 < a) (hxe : xe ≤ 3 / 10) (hxf0 : 0 ≤ xf) (hxf : xf ≤ 3 / 10)
    (hz : z ^ 2 ≤ 9 / 400) (hr0 : 0 < r) (hr : r ^ 2 < 1 / 5)
    (hq : 0 < q) (hqp : q ≤ p) (hprod : p * q = 1 + r ^ 2)
    (hA1 : A1 = (6 / 5 + xe) * r ^ 2 - 2 * p * z * r + p ^ 2 * (6 / 5 + xf))
    (hA2 : A2 = (6 / 5 + xe) * r ^ 2 + 2 * q * z * r + q ^ 2 * (6 / 5 + xf))
    (hT : T = 12 / 5 - xe - xf + 36 * a / 5) :
    A1 ≤ T ∨ A2 ≤ T ∨ (0 < A1 + A2 - 2 * T
      ∧ 5 * (A1 + A2 - 2 * T) ^ 2
        ≤ 2 * ((p + q) ^ 2 * (36 / 5 * (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf))) := by
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  obtain ⟨H, hH⟩ : ∃ H : ℝ,
      H = 2 * (xe + xf) - 36 * a / 5 - (6 / 5 + xe) + (12 / 5 + xe + xf) * r ^ 2 := ⟨_, rfl⟩
  have hI1 : A1 - T = H + p * ((p - q) * (6 / 5 + xf) - 2 * z * r) := by
    rw [hA1, hT, hH]
    linear_combination (6 / 5 + xf) * hprod
  have hI2 : A2 - T = H - q * ((p - q) * (6 / 5 + xf) - 2 * z * r) := by
    rw [hA2, hT, hH]
    linear_combination (6 / 5 + xf) * hprod
  rcases le_or_gt H 0 with hH0 | hH0
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, -⟩ := hcon
    have e1 : q * (A1 - T) + p * (A2 - T) = (p + q) * H := by
      rw [hI1, hI2]
      ring
    have hpos : 0 < q * (A1 - T) + p * (A2 - T) :=
      add_pos (mul_pos hq (sub_pos.mpr h1)) (mul_pos hp (sub_pos.mpr h2))
    have hneg : (p + q) * H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (add_pos hp hq).le hH0
    linarith
  · have hr2 : 0 < r ^ 2 := by positivity
    have hH1 : H < 11 / 5 * xf - 9 / 25 - 36 * a / 5 := by
      rw [hH]
      exact caseOne_far_H_lt hxe hxf0 hr _
    have hxflb : 9 + 180 * a < 55 * xf := by linarith
    have ha24 : a < 1 / 24 := by linarith
    have hH2 : H < 3 / 10 := by linarith
    have hpq1 : 1 < p * q := by rw [hprod]; linarith
    have hpq2 : p * q < 6 / 5 := by rw [hprod]; linarith
    have hqq : q * q ≤ p * q := mul_le_mul_of_nonneg_right hqp hq.le
    have hq2 : q ^ 2 ≤ 6 / 5 := by rw [sq]; linarith
    rcases le_or_gt (1 / 2) (p - q) with hu | hu
    · right
      left
      have hqu := caseOne_far_qu hq hu hpq1
      have hw := (caseOne_triple_product_lt hq2 hz hr.le (by norm_num)
        (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)).2
      have hA2' : A2 - T = H - q * (p - q) * (6 / 5 + xf) + 2 * (q * z * r) := by
        rw [hI2]
        ring
      have hterm : 39 / 100 * (6 / 5 + xf) ≤ q * (p - q) * (6 / 5 + xf) :=
        mul_le_mul_of_nonneg_right hqu (by linarith)
      linarith
    · have hu0 : 0 ≤ p - q := sub_nonneg.mpr hqp
      have hS : A1 + A2 - 2 * T
          = 2 * H + (p - q) ^ 2 * (6 / 5 + xf) - 2 * ((p - q) * z * r) := by
        linear_combination hI1 + hI2
      have hu2 : (p - q) ^ 2 ≤ 1 / 4 := by
        have hmul := mul_le_mul hu.le hu.le hu0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [sq]
        linarith
      have hterm1 : (p - q) ^ 2 * (6 / 5 + xf) ≤ 1 / 4 * (3 / 2) :=
        mul_le_mul hu2 (by linarith) (by linarith) (by norm_num)
      have hterm2 := (caseOne_triple_product_lt hu2 hz hr.le (by norm_num)
        (by norm_num : (0 : ℝ) < 3 / 80) (by norm_num)).1
      have hSlt : A1 + A2 - 2 * T < 21 / 20 := by
        rw [hS]
        linarith
      rcases le_or_gt (A1 + A2 - 2 * T) 0 with hS0 | hS0
      · by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2, -⟩ := hcon
        linarith
      · right
        right
        refine ⟨hS0, ?_⟩
        have hpq4 : 4 < (p + q) ^ 2 := by
          have e : (p + q) ^ 2 = (p - q) ^ 2 + 4 * (p * q) := by ring
          rw [e]
          linarith [sq_nonneg (p - q)]
        obtain ⟨hkk0, hkk9⟩ := caseOne_kk_bounds ha0.le ha24.le
        have hkx : 9 / 55 < (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf := by
          have hmul := mul_lt_mul_of_pos_left hxflb hkk0
          have e : (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (55 * xf)
              = 55 * ((1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf) := by ring
          rw [e] at hmul
          linarith
        have h1 : 36 / 5 * (9 / 55) < 36 / 5 * (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf := by
          have e : 36 / 5 * (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf
              = 36 / 5 * ((1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf) := by ring
          rw [e]
          linarith
        have h2 : 4 * (36 / 5 * (9 / 55))
            < (p + q) ^ 2 * (36 / 5 * (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf) :=
          mul_lt_mul'' hpq4 h1 (by norm_num) (by norm_num)
        have hS2 : (A1 + A2 - 2 * T) * (A1 + A2 - 2 * T) < 21 / 20 * (21 / 20) :=
          mul_lt_mul'' hSlt hSlt hS0.le hS0.le
        rw [sq]
        linarith

/-- **The far-vertex estimate in the coordinates of the far vertex.**  The numbers `y1`, `y2` are
the two offsets of the near vertices, with opposite signs. -/
theorem caseOne_farVertex_core {a xe xf z r y1 y2 A1 A2 T : ℝ}
    (ha0 : 0 < a) (hxe : xe ≤ 3 / 10) (hxf0 : 0 ≤ xf) (hxf : xf ≤ 3 / 10)
    (hz : z ^ 2 ≤ 9 / 400) (hr0 : 0 < r) (hr : r ^ 2 < 1 / 5)
    (hprod : y1 * y2 = -(1 + r ^ 2))
    (hA1 : A1 = (6 / 5 + xe) * r ^ 2 - 2 * y1 * z * r + y1 ^ 2 * (6 / 5 + xf))
    (hA2 : A2 = (6 / 5 + xe) * r ^ 2 - 2 * y2 * z * r + y2 ^ 2 * (6 / 5 + xf))
    (hT : T = 12 / 5 - xe - xf + 36 * a / 5) :
    A1 ≤ T ∨ A2 ≤ T ∨ (0 < A1 + A2 - 2 * T
      ∧ 5 * (A1 + A2 - 2 * T) ^ 2
        ≤ 2 * ((y1 - y2) ^ 2 * (36 / 5 * (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf))) := by
  have hneg : y1 * y2 < 0 := by
    rw [hprod]
    linarith [sq_nonneg r]
  have hz' : (-z) ^ 2 ≤ 9 / 400 := by rw [neg_sq]; exact hz
  rcases lt_trichotomy y1 0 with h1 | h1 | h1
  · have h2 : 0 < y2 := by
      by_contra hle
      push Not at hle
      have := mul_nonneg_of_nonpos_of_nonpos h1.le hle
      linarith
    rcases le_or_gt (-y1) y2 with hord | hord
    · have hres := caseOne_farVertex_ordered (p := y2) (q := -y1) (z := z) (A1 := A2) (A2 := A1)
        ha0 hxe hxf0 hxf hz hr0 hr (neg_pos.mpr h1) hord (by linarith)
        hA2 (by rw [hA1]; ring) hT
      rcases hres with h | h | ⟨hp, hb⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
        have e1 : A1 + A2 - 2 * T = A2 + A1 - 2 * T := by ring
        have e2 : (y1 - y2) ^ 2 = (y2 + -y1) ^ 2 := by ring
        rw [e1, e2]
        exact hb
    · have hres := caseOne_farVertex_ordered (p := -y1) (q := y2) (z := -z) (A1 := A1) (A2 := A2)
        ha0 hxe hxf0 hxf hz' hr0 hr h2 hord.le (by linarith)
        (by rw [hA1]; ring) (by rw [hA2]; ring) hT
      rcases hres with h | h | ⟨hp, hb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨hp, ?_⟩)
        have e2 : (y1 - y2) ^ 2 = (-y1 + y2) ^ 2 := by ring
        rw [e2]
        exact hb
  · rw [h1, zero_mul] at hneg
    exact absurd hneg (lt_irrefl 0)
  · have h2 : y2 < 0 := by
      by_contra hle
      push Not at hle
      have := mul_nonneg h1.le hle
      linarith
    rcases le_or_gt (-y2) y1 with hord | hord
    · have hres := caseOne_farVertex_ordered (p := y1) (q := -y2) (z := z) (A1 := A1) (A2 := A2)
        ha0 hxe hxf0 hxf hz hr0 hr (neg_pos.mpr h2) hord (by linarith)
        hA1 (by rw [hA2]; ring) hT
      rcases hres with h | h | ⟨hp, hb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨hp, ?_⟩)
        have e2 : (y1 - y2) ^ 2 = (y1 + -y2) ^ 2 := by ring
        rw [e2]
        exact hb
    · have hres := caseOne_farVertex_ordered (p := -y2) (q := y1) (z := -z) (A1 := A2) (A2 := A1)
        ha0 hxe hxf0 hxf hz' hr0 hr h1 hord.le (by linarith)
        (by rw [hA2]; ring) (by rw [hA1]; ring) hT
      rcases hres with h | h | ⟨hp, hb⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
        have e1 : A1 + A2 - 2 * T = A2 + A1 - 2 * T := by ring
        have e2 : (y1 - y2) ^ 2 = (-y2 + y1) ^ 2 := by ring
        rw [e1, e2]
        exact hb

/-- A convex combination of two numbers of `[0, M]` is in `[0, M]`. -/
theorem caseOne_convex_bounds {x0 x1 s t M : ℝ} (hx00 : 0 ≤ x0) (hx0 : x0 ≤ M) (hx10 : 0 ≤ x1)
    (hx1 : x1 ≤ M) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    0 ≤ x0 * s + x1 * t ∧ x0 * s + x1 * t ≤ M := by
  refine ⟨add_nonneg (mul_nonneg hx00 hs) (mul_nonneg hx10 ht), ?_⟩
  have h1 : 0 ≤ (M - x0) * s := mul_nonneg (sub_nonneg.mpr hx0) hs
  have h2 : 0 ≤ (M - x1) * t := mul_nonneg (sub_nonneg.mpr hx1) ht
  have e : M - (x0 * s + x1 * t) = (M - x0) * s + (M - x1) * t + M * (1 - (s + t)) := by ring
  rw [hst] at e
  linarith

/-- The bound of the off-diagonal entry of `diag(x₀, x₁)` in a rotated basis. -/
theorem caseOne_shear_sq_le {x0 x1 e0 e1 : ℝ} (hx00 : 0 ≤ x0) (hx0 : x0 ≤ 3 / 10)
    (hx10 : 0 ≤ x1) (hx1 : x1 ≤ 3 / 10) (he : e0 ^ 2 + e1 ^ 2 = 1) :
    ((x1 - x0) * e0 * e1) ^ 2 ≤ 9 / 400 := by
  have hd : (x1 - x0) ^ 2 ≤ 9 / 100 := by
    have hm : 0 ≤ (3 / 10 - (x1 - x0)) * (x1 - x0 + 3 / 10) :=
      mul_nonneg (by linarith) (by linarith)
    have e : (3 / 10 - (x1 - x0)) * (x1 - x0 + 3 / 10) = 9 / 100 - (x1 - x0) ^ 2 := by ring
    rw [e] at hm
    linarith
  have hee : e0 ^ 2 * e1 ^ 2 ≤ 1 / 4 := by
    have h4 : (e0 ^ 2 + e1 ^ 2) ^ 2 = 1 := by rw [he]; norm_num
    have hsq := sq_nonneg (e0 ^ 2 - e1 ^ 2)
    have e : (e0 ^ 2 - e1 ^ 2) ^ 2 = (e0 ^ 2 + e1 ^ 2) ^ 2 - 4 * (e0 ^ 2 * e1 ^ 2) := by ring
    rw [e, h4] at hsq
    linarith
  have hz2 : ((x1 - x0) * e0 * e1) ^ 2 = (x1 - x0) ^ 2 * (e0 ^ 2 * e1 ^ 2) := by ring
  rw [hz2]
  have hmul := mul_le_mul hd hee (mul_nonneg (sq_nonneg e0) (sq_nonneg e1))
    (by norm_num : (0 : ℝ) ≤ 9 / 100)
  linarith

/-- **The far-vertex estimate for three points of the plane.**  The three points have pairwise
inner products `-1`, and the third point has a squared radius above five.  Then one of the first
two points has `alpha ≤ T`, or the two points satisfy the hypothesis of the two-row lemma. -/
theorem caseOne_farVertex_point {a x0 x1 c0 c1 X1 Y1 X2 Y2 X3 Y3 : ℝ}
    (ha0 : 0 < a) (ha : a ≤ 1 / 6)
    (hx00 : 0 ≤ x0) (hx0 : x0 ≤ 3 / 10) (hx10 : 0 ≤ x1) (hx1 : x1 ≤ 3 / 10)
    (hc0 : c0 ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (x0 * (36 / 5 + x0)))
    (hc1 : c1 ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (x1 * (36 / 5 + x1)))
    (h13 : X1 * X3 + Y1 * Y3 = -1) (h23 : X2 * X3 + Y2 * Y3 = -1)
    (h12 : X1 * X2 + Y1 * Y2 = -1) (hfar : 5 < X3 ^ 2 + Y3 ^ 2) :
    (6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2 ≤ 12 / 5 - x0 - x1 + 36 * a / 5
    ∨ (6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2 ≤ 12 / 5 - x0 - x1 + 36 * a / 5
    ∨ (0 < ((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
            + ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2)
            - 2 * (12 / 5 - x0 - x1 + 36 * a / 5)
       ∧ 5 * (((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
            + ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2)
            - 2 * (12 / 5 - x0 - x1 + 36 * a / 5)) ^ 2
          ≤ 2 * (c0 ^ 2 * (X1 - X2) ^ 2 + c1 ^ 2 * (Y1 - Y2) ^ 2)) := by
  have hsig : 0 < X3 ^ 2 + Y3 ^ 2 := by linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (Real.sqrt (X3 ^ 2 + Y3 ^ 2))⁻¹ := ⟨_, rfl⟩
  have hsqrt : 0 < Real.sqrt (X3 ^ 2 + Y3 ^ 2) := Real.sqrt_pos.mpr hsig
  have hr0 : 0 < r := by rw [hrdef]; exact inv_pos.mpr hsqrt
  have hrs : r ^ 2 * (X3 ^ 2 + Y3 ^ 2) = 1 := by
    rw [hrdef, inv_pow, Real.sq_sqrt hsig.le]
    exact inv_mul_cancel₀ hsig.ne'
  have hr : r ^ 2 < 1 / 5 := by
    have hr2 : 0 < r ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hfar hr2
    linarith
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ, e0 = X3 * r := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = Y3 * r := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y1 : ℝ, y1 = (-X1 * Y3 + Y1 * X3) * r := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y2 : ℝ, y2 = (-X2 * Y3 + Y2 * X3) * r := ⟨_, rfl⟩
  have he : e0 ^ 2 + e1 ^ 2 = 1 := by
    rw [he0, he1]
    linear_combination hrs
  have hX1 : X1 = -e0 * r - y1 * e1 := by
    rw [he0, he1, hy1]
    linear_combination (-X1) * hrs + r ^ 2 * X3 * h13
  have hY1 : Y1 = -e1 * r + y1 * e0 := by
    rw [he0, he1, hy1]
    linear_combination (-Y1) * hrs + r ^ 2 * Y3 * h13
  have hX2 : X2 = -e0 * r - y2 * e1 := by
    rw [he0, he1, hy2]
    linear_combination (-X2) * hrs + r ^ 2 * X3 * h23
  have hY2 : Y2 = -e1 * r + y2 * e0 := by
    rw [he0, he1, hy2]
    linear_combination (-Y2) * hrs + r ^ 2 * Y3 * h23
  have hyy : y1 * y2 = -(1 + r ^ 2) := by
    rw [hy1, hy2]
    linear_combination r ^ 2 * (X3 ^ 2 + Y3 ^ 2) * h12 - r ^ 2 * (X2 * X3 + Y2 * Y3) * h13
      + r ^ 2 * h23 - hrs
  obtain ⟨xe, hxe⟩ : ∃ xe : ℝ, xe = x0 * e0 ^ 2 + x1 * e1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨xf, hxf⟩ : ∃ xf : ℝ, xf = x0 * e1 ^ 2 + x1 * e0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (x1 - x0) * e0 * e1 := ⟨_, rfl⟩
  obtain ⟨hxe0, hxe3⟩ := caseOne_convex_bounds hx00 hx0 hx10 hx1 (sq_nonneg e0) (sq_nonneg e1) he
  obtain ⟨hxf0, hxf3⟩ := caseOne_convex_bounds hx00 hx0 hx10 hx1 (sq_nonneg e1) (sq_nonneg e0)
    (by rw [add_comm]; exact he)
  rw [← hxe] at hxe0 hxe3
  rw [← hxf] at hxf0 hxf3
  have hxsum : xe + xf = x0 + x1 := by
    rw [hxe, hxf]
    linear_combination (x0 + x1) * he
  have hzsq : z ^ 2 ≤ 9 / 400 := by
    rw [hz]
    exact caseOne_shear_sq_le hx00 hx0 hx10 hx1 he
  have hal1 : (6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2
      = (6 / 5 + xe) * r ^ 2 - 2 * y1 * z * r + y1 ^ 2 * (6 / 5 + xf) := by
    rw [hX1, hY1, hxe, hxf, hz]
    linear_combination (6 / 5 * r ^ 2 + 6 / 5 * y1 ^ 2) * he
  have hal2 : (6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2
      = (6 / 5 + xe) * r ^ 2 - 2 * y2 * z * r + y2 ^ 2 * (6 / 5 + xf) := by
    rw [hX2, hY2, hxe, hxf, hz]
    linear_combination (6 / 5 * r ^ 2 + 6 / 5 * y2 ^ 2) * he
  have hT : 12 / 5 - x0 - x1 + 36 * a / 5 = 12 / 5 - xe - xf + 36 * a / 5 := by linarith
  have hkk := caseOne_kk_nonneg ha0.le ha
  have hG : (y1 - y2) ^ 2 * (36 / 5 * (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf)
      ≤ c0 ^ 2 * (X1 - X2) ^ 2 + c1 ^ 2 * (Y1 - Y2) ^ 2 := by
    have hdx : X1 - X2 = -((y1 - y2) * e1) := by rw [hX1, hX2]; ring
    have hdy : Y1 - Y2 = (y1 - y2) * e0 := by rw [hY1, hY2]; ring
    have hrest : 0 ≤ (y1 - y2) ^ 2 * ((1 - 24 * a / 5 - 36 * a ^ 2 / 5)
        * (x0 ^ 2 * e1 ^ 2 + x1 ^ 2 * e0 ^ 2)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hkk (by positivity))
    have e : c0 ^ 2 * (X1 - X2) ^ 2 + c1 ^ 2 * (Y1 - Y2) ^ 2
        - (y1 - y2) ^ 2 * (36 / 5 * (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * xf)
        = (y1 - y2) ^ 2 * ((1 - 24 * a / 5 - 36 * a ^ 2 / 5)
          * (x0 ^ 2 * e1 ^ 2 + x1 ^ 2 * e0 ^ 2)) := by
      rw [hdx, hdy, hc0, hc1, hxf]
      ring
    linarith
  rcases caseOne_farVertex_core ha0 hxe3 hxf0 hxf3 hzsq hr0 hr hyy hal1 hal2 hT
    with h | h | ⟨hp, hb⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hp, by linarith⟩)

end Gtz
