/-
# Case I of the uniform `(6,3)` cell: the gnomonic triangle of a frame

A frame of `ℝ^3` with no zero third coordinate gives three points of the plane, the rows divided
by their third coordinates, with the squares of the third coordinates as weights.  The weights have
sum one, the points have mean zero and covariance one, and two different points have the inner
product `-1`.  `Gtz.CaseOneTriangle` holds these facts.

For two triangles and the parameters `x₀`, `x₁`, `c₀`, `c₁`, `a`, the pair functional is
`Gtz.caseOneE`.  A pair of points is good if the functional is at most `θ = 24/5 + 36a/5`.

## Contents

* `Gtz.CaseOneTriangle.exists_good_of_row`: a point with `α ≤ T` has a good partner (one row).
* `Gtz.CaseOneTriangle.exists_good_of_two_rows`: two points that satisfy the two-row condition
  hold a good pair.
* `Gtz.CaseOneTriangle.exists_good_of_tilt`: if all six squared radii are at most five, the
  diagonal tilt of the product weights gives a good pair.
* `Gtz.CaseOneTriangle.exists_good_of_far`: a vertex with a squared radius above five gives a good
  pair in the two other rows.
-/
import Mathlib
import Gtz.Reduction.UniformCaseOneCoreAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The pair functional of two points `(X, Y)` and `(P, Q)` of the plane:
`ξᵀ B ξ + ηᵀ B η - 2 ξᵀ C η` with `B = diag(6/5 + x₀, 6/5 + x₁)` and `C = diag(c₀, c₁)`. -/
noncomputable def caseOneE (x0 x1 c0 c1 X Y P Q : ℝ) : ℝ :=
  (6 / 5 + x0) * X ^ 2 + (6 / 5 + x1) * Y ^ 2 + (6 / 5 + x0) * P ^ 2 + (6 / 5 + x1) * Q ^ 2
    - 2 * (c0 * X * P + c1 * Y * Q)

/-- The pair functional is symmetric in the two points. -/
theorem caseOneE_comm (x0 x1 c0 c1 X Y P Q : ℝ) :
    caseOneE x0 x1 c0 c1 X Y P Q = caseOneE x0 x1 c0 c1 P Q X Y := by
  unfold caseOneE
  ring

/-- The gnomonic triangle of a frame: three points `(px d, py d)` of the plane with positive
weights `wt d`.  The weights have sum one, the points have mean zero and covariance one, and two
different points have the inner product `-1`. -/
structure CaseOneTriangle where
  /-- The weight of a vertex, the square of the third coordinate of the row. -/
  wt : Fin 3 → ℝ
  /-- The first coordinate of a vertex. -/
  px : Fin 3 → ℝ
  /-- The second coordinate of a vertex. -/
  py : Fin 3 → ℝ
  /-- Each weight is positive. -/
  wt_pos : ∀ d, 0 < wt d
  /-- The weights have sum one. -/
  sum_wt : wt 0 + wt 1 + wt 2 = 1
  /-- The first coordinates have mean zero. -/
  sum_px : wt 0 * px 0 + wt 1 * px 1 + wt 2 * px 2 = 0
  /-- The second coordinates have mean zero. -/
  sum_py : wt 0 * py 0 + wt 1 * py 1 + wt 2 * py 2 = 0
  /-- The first coordinates have second moment one. -/
  sum_pxpx : wt 0 * px 0 ^ 2 + wt 1 * px 1 ^ 2 + wt 2 * px 2 ^ 2 = 1
  /-- The two coordinates have mixed moment zero. -/
  sum_pxpy : wt 0 * (px 0 * py 0) + wt 1 * (px 1 * py 1) + wt 2 * (px 2 * py 2) = 0
  /-- The second coordinates have second moment one. -/
  sum_pypy : wt 0 * py 0 ^ 2 + wt 1 * py 1 ^ 2 + wt 2 * py 2 ^ 2 = 1
  /-- Two different vertices have the inner product `-1`. -/
  dot : ∀ c d, c ≠ d → px c * px d + py c * py d = -1

/-- A number with a square at most the square of a nonnegative bound is between the two bounds. -/
theorem caseOne_abs_le_of_sq_le {w c : ℝ} (hc : 0 ≤ c) (h : w ^ 2 ≤ c ^ 2) : -c ≤ w ∧ w ≤ c := by
  constructor
  · by_contra hcon
    push Not at hcon
    have hm : 0 < (-c - w) * (c - w) := mul_pos (by linarith) (by linarith)
    have e : (-c - w) * (c - w) = w ^ 2 - c ^ 2 := by ring
    rw [e] at hm
    linarith
  · by_contra hcon
    push Not at hcon
    have hm : 0 < (w - c) * (w + c) := mul_pos (by linarith) (by linarith)
    have e : (w - c) * (w + c) = w ^ 2 - c ^ 2 := by ring
    rw [e] at hm
    linarith

/-- **One row.**  A point with `α ≤ T` has a good partner in each triangle.  The weighted sum of
the pair functional over the triangle is `α + tr B`. -/
theorem CaseOneTriangle.exists_good_of_row (W : CaseOneTriangle) {a x0 x1 c0 c1 X Y : ℝ}
    (hrow : (6 / 5 + x0) * X ^ 2 + (6 / 5 + x1) * Y ^ 2 ≤ 12 / 5 - x0 - x1 + 36 * a / 5) :
    ∃ d, caseOneE x0 x1 c0 c1 X Y (W.px d) (W.py d) ≤ 24 / 5 + 36 * a / 5 := by
  have hsum : W.wt 0 * (caseOneE x0 x1 c0 c1 X Y (W.px 0) (W.py 0) - (24 / 5 + 36 * a / 5))
      + W.wt 1 * (caseOneE x0 x1 c0 c1 X Y (W.px 1) (W.py 1) - (24 / 5 + 36 * a / 5))
      + W.wt 2 * (caseOneE x0 x1 c0 c1 X Y (W.px 2) (W.py 2) - (24 / 5 + 36 * a / 5))
      = (6 / 5 + x0) * X ^ 2 + (6 / 5 + x1) * Y ^ 2 - (12 / 5 - x0 - x1 + 36 * a / 5) := by
    unfold caseOneE
    linear_combination
      ((6 / 5 + x0) * X ^ 2 + (6 / 5 + x1) * Y ^ 2 - (24 / 5 + 36 * a / 5)) * W.sum_wt
      + (6 / 5 + x0) * W.sum_pxpx + (6 / 5 + x1) * W.sum_pypy
      - 2 * c0 * X * W.sum_px - 2 * c1 * Y * W.sum_py
  by_contra hcon
  push Not at hcon
  have h0 := mul_pos (W.wt_pos 0) (sub_pos.mpr (hcon 0))
  have h1 := mul_pos (W.wt_pos 1) (sub_pos.mpr (hcon 1))
  have h2 := mul_pos (W.wt_pos 2) (sub_pos.mpr (hcon 2))
  linarith

/-- **Two rows.**  Let `S = α₁ + α₂ - 2T` be positive and let `5 S² ≤ 2 |g|²` for
`g = C (ξ¹ - ξ²)`.  If each squared radius of the triangle is at most ten, one of the two points
has a good partner.  The weights are `wt d (2 |g|² ± S g·η^d)`. -/
theorem CaseOneTriangle.exists_good_of_two_rows (W : CaseOneTriangle)
    {a x0 x1 c0 c1 X1 Y1 X2 Y2 : ℝ} (hrad : ∀ d, W.px d ^ 2 + W.py d ^ 2 ≤ 10)
    (hS : 0 < ((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
        + ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2) - 2 * (12 / 5 - x0 - x1 + 36 * a / 5))
    (hG : 5 * (((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
          + ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2)
          - 2 * (12 / 5 - x0 - x1 + 36 * a / 5)) ^ 2
      ≤ 2 * (c0 ^ 2 * (X1 - X2) ^ 2 + c1 ^ 2 * (Y1 - Y2) ^ 2)) :
    ∃ d, caseOneE x0 x1 c0 c1 X1 Y1 (W.px d) (W.py d) ≤ 24 / 5 + 36 * a / 5
      ∨ caseOneE x0 x1 c0 c1 X2 Y2 (W.px d) (W.py d) ≤ 24 / 5 + 36 * a / 5 := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
      + ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2)
      - 2 * (12 / 5 - x0 - x1 + 36 * a / 5) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = c0 * (X1 - X2) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = c1 * (Y1 - Y2) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = u ^ 2 + v ^ 2 := ⟨_, rfl⟩
  rw [← hSdef] at hS hG
  have hG' : 5 * S ^ 2 ≤ 2 * G := by
    have e : G = c0 ^ 2 * (X1 - X2) ^ 2 + c1 ^ 2 * (Y1 - Y2) ^ 2 := by
      rw [hGdef, hu, hv]
      ring
    rw [e]
    exact hG
  have hS2 : 0 < S ^ 2 := by positivity
  have hGpos : 0 < G := by linarith
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → ℝ, ∀ d, g d = u * W.px d + v * W.py d :=
    ⟨fun d => _, fun d => rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1 : Fin 3 → ℝ, ∀ d,
      E1 d = caseOneE x0 x1 c0 c1 X1 Y1 (W.px d) (W.py d) - (24 / 5 + 36 * a / 5) :=
    ⟨fun d => _, fun d => rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : Fin 3 → ℝ, ∀ d,
      E2 d = caseOneE x0 x1 c0 c1 X2 Y2 (W.px d) (W.py d) - (24 / 5 + 36 * a / 5) :=
    ⟨fun d => _, fun d => rfl⟩
  -- The two weights of each vertex are nonnegative.
  have hwt : ∀ d, -(2 * G) ≤ S * g d ∧ S * g d ≤ 2 * G := by
    intro d
    refine caseOne_abs_le_of_sq_le (by linarith) ?_
    have hcs : g d ^ 2 ≤ G * (W.px d ^ 2 + W.py d ^ 2) := by
      have hsq := sq_nonneg (u * W.py d - v * W.px d)
      have e : G * (W.px d ^ 2 + W.py d ^ 2) - g d ^ 2 = (u * W.py d - v * W.px d) ^ 2 := by
        rw [hGdef, hg]
        ring
      linarith
    have h10 : G * (W.px d ^ 2 + W.py d ^ 2) ≤ G * 10 :=
      mul_le_mul_of_nonneg_left (hrad d) hGpos.le
    have hgd : g d ^ 2 ≤ 10 * G := by linarith
    have hmul : S ^ 2 * g d ^ 2 ≤ S ^ 2 * (10 * G) := mul_le_mul_of_nonneg_left hgd hS2.le
    have hfin : S ^ 2 * (10 * G) ≤ (2 * G) ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_right hG' hGpos.le
      have e : S ^ 2 * (10 * G) = 2 * (5 * S ^ 2 * G) := by ring
      have e2 : (2 * G) ^ 2 = 2 * (2 * G * G) := by ring
      rw [e, e2]
      linarith
    have e3 : (S * g d) ^ 2 = S ^ 2 * g d ^ 2 := by ring
    rw [e3]
    linarith
  -- The weighted sum of the two rows is zero.
  have hval : 2 * G * (((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
        + ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2) - 2 * (24 / 5 + 36 * a / 5))
      + 4 * G * ((6 / 5 + x0) + (6 / 5 + x1))
      - 2 * S * u * (c0 * (X1 - X2)) - 2 * S * v * (c1 * (Y1 - Y2)) = 0 := by
    rw [hGdef, hSdef, hu, hv]
    ring
  have hsum : W.wt 0 * ((2 * G + S * g 0) * E1 0 + (2 * G - S * g 0) * E2 0)
      + W.wt 1 * ((2 * G + S * g 1) * E1 1 + (2 * G - S * g 1) * E2 1)
      + W.wt 2 * ((2 * G + S * g 2) * E1 2 + (2 * G - S * g 2) * E2 2) = 0 := by
    rw [hg 0, hg 1, hg 2, hE1 0, hE1 1, hE1 2, hE2 0, hE2 1, hE2 2]
    unfold caseOneE
    linear_combination
      (2 * G * (((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
        + ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2) - 2 * (24 / 5 + 36 * a / 5))) * W.sum_wt
      + (4 * G * (6 / 5 + x0) - 2 * S * u * c0 * (X1 - X2)) * W.sum_pxpx
      + (4 * G * (6 / 5 + x1) - 2 * S * v * c1 * (Y1 - Y2)) * W.sum_pypy
      + (-4 * G * c0 * (X1 + X2)
          + S * (((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
            - ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2)) * u) * W.sum_px
      + (-4 * G * c1 * (Y1 + Y2)
          + S * (((6 / 5 + x0) * X1 ^ 2 + (6 / 5 + x1) * Y1 ^ 2)
            - ((6 / 5 + x0) * X2 ^ 2 + (6 / 5 + x1) * Y2 ^ 2)) * v) * W.sum_py
      + (-2 * S * (u * c1 * (Y1 - Y2) + v * c0 * (X1 - X2))) * W.sum_pxpy
      + hval
  by_contra hcon
  push Not at hcon
  have hterm : ∀ d, 0 < (2 * G + S * g d) * E1 d + (2 * G - S * g d) * E2 d := by
    intro d
    obtain ⟨hlo, hhi⟩ := hwt d
    obtain ⟨h1, h2⟩ := hcon d
    have hE1pos : 0 < E1 d := by rw [hE1]; exact sub_pos.mpr h1
    have hE2pos : 0 < E2 d := by rw [hE2]; exact sub_pos.mpr h2
    have hp1 : 0 ≤ (2 * G + S * g d) * E1 d := mul_nonneg (by linarith) hE1pos.le
    have hp2 : 0 ≤ (2 * G - S * g d) * E2 d := mul_nonneg (by linarith) hE2pos.le
    rcases le_or_gt 0 (S * g d) with hpos | hneg
    · have hstrict : 0 < (2 * G + S * g d) * E1 d := mul_pos (by linarith) hE1pos
      linarith
    · have hstrict : 0 < (2 * G - S * g d) * E2 d := mul_pos (by linarith) hE2pos
      linarith
  have h0 := mul_pos (W.wt_pos 0) (hterm 0)
  have h1 := mul_pos (W.wt_pos 1) (hterm 1)
  have h2 := mul_pos (W.wt_pos 2) (hterm 2)
  linarith

/-- The factor of the tilted weight is nonnegative if the two squared radii are at most five and
the two tilt coefficients are at most `1/5` in absolute value. -/
theorem caseOne_tilt_weight_nonneg {t0 t1 X Y P Q : ℝ} (ht0 : t0 ^ 2 ≤ 1 / 25)
    (ht1 : t1 ^ 2 ≤ 1 / 25) (hX : X ^ 2 + Y ^ 2 ≤ 5) (hP : P ^ 2 + Q ^ 2 ≤ 5) :
    0 ≤ 1 + t0 * X * P + t1 * Y * Q := by
  have h1 : (t0 * X * P + t1 * Y * Q) ^ 2
      ≤ (t0 ^ 2 * X ^ 2 + t1 ^ 2 * Y ^ 2) * (P ^ 2 + Q ^ 2) := by
    have hsq := sq_nonneg (t0 * X * Q - t1 * Y * P)
    have e : (t0 ^ 2 * X ^ 2 + t1 ^ 2 * Y ^ 2) * (P ^ 2 + Q ^ 2)
        - (t0 * X * P + t1 * Y * Q) ^ 2 = (t0 * X * Q - t1 * Y * P) ^ 2 := by ring
    linarith
  have h2 : t0 ^ 2 * X ^ 2 + t1 ^ 2 * Y ^ 2 ≤ 1 / 25 * (X ^ 2 + Y ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_right ht0 (sq_nonneg X)
    have a2 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg Y)
    linarith
  have hPQ : 0 ≤ P ^ 2 + Q ^ 2 := by positivity
  have b1 : (t0 ^ 2 * X ^ 2 + t1 ^ 2 * Y ^ 2) * (P ^ 2 + Q ^ 2)
      ≤ 1 / 25 * (X ^ 2 + Y ^ 2) * (P ^ 2 + Q ^ 2) := mul_le_mul_of_nonneg_right h2 hPQ
  have b2 : (X ^ 2 + Y ^ 2) * (P ^ 2 + Q ^ 2) ≤ 5 * 5 :=
    mul_le_mul hX hP hPQ (by norm_num)
  have h4 : (t0 * X * P + t1 * Y * Q) ^ 2 ≤ 1 ^ 2 := by
    have e : 1 / 25 * (X ^ 2 + Y ^ 2) * (P ^ 2 + Q ^ 2)
        = 1 / 25 * ((X ^ 2 + Y ^ 2) * (P ^ 2 + Q ^ 2)) := by ring
    rw [e] at b1
    have e1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
    rw [e1]
    linarith
  have h5 := (caseOne_abs_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 1) h4).1
  linarith

/-- A third moment of the triangle: the weighted sum of `px d · (ηᵀ B η)`. -/
noncomputable def CaseOneTriangle.thirdX (W : CaseOneTriangle) (x0 x1 : ℝ) : ℝ :=
  W.wt 0 * (W.px 0 * ((6 / 5 + x0) * W.px 0 ^ 2 + (6 / 5 + x1) * W.py 0 ^ 2))
    + W.wt 1 * (W.px 1 * ((6 / 5 + x0) * W.px 1 ^ 2 + (6 / 5 + x1) * W.py 1 ^ 2))
    + W.wt 2 * (W.px 2 * ((6 / 5 + x0) * W.px 2 ^ 2 + (6 / 5 + x1) * W.py 2 ^ 2))

/-- A third moment of the triangle: the weighted sum of `py d · (ηᵀ B η)`. -/
noncomputable def CaseOneTriangle.thirdY (W : CaseOneTriangle) (x0 x1 : ℝ) : ℝ :=
  W.wt 0 * (W.py 0 * ((6 / 5 + x0) * W.px 0 ^ 2 + (6 / 5 + x1) * W.py 0 ^ 2))
    + W.wt 1 * (W.py 1 * ((6 / 5 + x0) * W.px 1 ^ 2 + (6 / 5 + x1) * W.py 1 ^ 2))
    + W.wt 2 * (W.py 2 * ((6 / 5 + x0) * W.px 2 ^ 2 + (6 / 5 + x1) * W.py 2 ^ 2))

/-- The tilted weights of one row have sum one. -/
theorem CaseOneTriangle.tilt_inner_sum (W : CaseOneTriangle) (t0 t1 X Y : ℝ) :
    W.wt 0 * (1 + t0 * X * W.px 0 + t1 * Y * W.py 0)
      + W.wt 1 * (1 + t0 * X * W.px 1 + t1 * Y * W.py 1)
      + W.wt 2 * (1 + t0 * X * W.px 2 + t1 * Y * W.py 2) = 1 := by
  linear_combination W.sum_wt + t0 * X * W.sum_px + t1 * Y * W.sum_py

/-- The tilted sum of the pair functional over one row.  The third moments of the triangle occur
with a factor that has mean zero over the other triangle. -/
theorem CaseOneTriangle.tilt_inner_defect (W : CaseOneTriangle) (a x0 x1 c0 c1 t0 t1 X Y : ℝ) :
    W.wt 0 * ((1 + t0 * X * W.px 0 + t1 * Y * W.py 0)
        * (caseOneE x0 x1 c0 c1 X Y (W.px 0) (W.py 0) - (24 / 5 + 36 * a / 5)))
      + W.wt 1 * ((1 + t0 * X * W.px 1 + t1 * Y * W.py 1)
        * (caseOneE x0 x1 c0 c1 X Y (W.px 1) (W.py 1) - (24 / 5 + 36 * a / 5)))
      + W.wt 2 * ((1 + t0 * X * W.px 2 + t1 * Y * W.py 2)
        * (caseOneE x0 x1 c0 c1 X Y (W.px 2) (W.py 2) - (24 / 5 + 36 * a / 5)))
      = ((6 / 5 + x0) * X ^ 2 + (6 / 5 + x1) * Y ^ 2 - (24 / 5 + 36 * a / 5))
        + (12 / 5 + x0 + x1)
        + t0 * X * (W.thirdX x0 x1 - 2 * c0 * X) + t1 * Y * (W.thirdY x0 x1 - 2 * c1 * Y) := by
  unfold caseOneE CaseOneTriangle.thirdX CaseOneTriangle.thirdY
  linear_combination
    ((6 / 5 + x0) * X ^ 2 + (6 / 5 + x1) * Y ^ 2 - (24 / 5 + 36 * a / 5)) * W.sum_wt
    + ((6 / 5 + x0) - 2 * t0 * c0 * X ^ 2) * W.sum_pxpx
    + ((6 / 5 + x1) - 2 * t1 * c1 * Y ^ 2) * W.sum_pypy
    + (-2 * c0 * X
        + t0 * X * ((6 / 5 + x0) * X ^ 2 + (6 / 5 + x1) * Y ^ 2 - (24 / 5 + 36 * a / 5)))
      * W.sum_px
    + (-2 * c1 * Y
        + t1 * Y * ((6 / 5 + x0) * X ^ 2 + (6 / 5 + x1) * Y ^ 2 - (24 / 5 + 36 * a / 5)))
      * W.sum_py
    + (-2 * t0 * c1 * X * Y - 2 * t1 * c0 * X * Y) * W.sum_pxpy

/-- **The diagonal tilt.**  Let all six squared radii be at most five, and let the tilt
coefficients satisfy `|tᵢ| ≤ 1/5` and `2 (c₀ t₀ + c₁ t₁) = δ`.  The weights
`wt c · wt d · (1 + t₀ ξ₀ η₀ + t₁ ξ₁ η₁)` are nonnegative with sum one, and the pair functional has
the mean `θ`.  So some pair is good. -/
theorem CaseOneTriangle.exists_good_of_tilt (V W : CaseOneTriangle) {a x0 x1 c0 c1 t0 t1 : ℝ}
    (hVrad : ∀ c, V.px c ^ 2 + V.py c ^ 2 ≤ 5) (hWrad : ∀ d, W.px d ^ 2 + W.py d ^ 2 ≤ 5)
    (ht0 : t0 ^ 2 ≤ 1 / 25) (ht1 : t1 ^ 2 ≤ 1 / 25)
    (htilt : 2 * (c0 * t0 + c1 * t1) = 2 * (x0 + x1) - 36 * a / 5) :
    ∃ c d, caseOneE x0 x1 c0 c1 (V.px c) (V.py c) (W.px d) (W.py d) ≤ 24 / 5 + 36 * a / 5 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨om, hom⟩ : ∃ om : Fin 3 → Fin 3 → ℝ, ∀ c d,
      om c d = V.wt c * (W.wt d * (1 + t0 * V.px c * W.px d + t1 * V.py c * W.py d)) :=
    ⟨fun c d => _, fun c d => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 3 → Fin 3 → ℝ, ∀ c d,
      F c d = caseOneE x0 x1 c0 c1 (V.px c) (V.py c) (W.px d) (W.py d)
        - (24 / 5 + 36 * a / 5) :=
    ⟨fun c d => _, fun c d => rfl⟩
  have hFpos : ∀ c d, 0 < F c d := fun c d => by
    rw [hF]
    exact sub_pos.mpr (hcon c d)
  have homnn : ∀ c d, 0 ≤ om c d := fun c d => by
    rw [hom]
    exact mul_nonneg (V.wt_pos c).le (mul_nonneg (W.wt_pos d).le
      (caseOne_tilt_weight_nonneg ht0 ht1 (hVrad c) (hWrad d)))
  have hone : ∑ c, ∑ d, om c d = 1 := by
    simp only [Fin.sum_univ_three, hom]
    linear_combination V.wt 0 * W.tilt_inner_sum t0 t1 (V.px 0) (V.py 0)
      + V.wt 1 * W.tilt_inner_sum t0 t1 (V.px 1) (V.py 1)
      + V.wt 2 * W.tilt_inner_sum t0 t1 (V.px 2) (V.py 2) + V.sum_wt
  have hzero : ∑ c, ∑ d, om c d * F c d = 0 := by
    simp only [Fin.sum_univ_three, hom, hF]
    linear_combination V.wt 0 * W.tilt_inner_defect a x0 x1 c0 c1 t0 t1 (V.px 0) (V.py 0)
      + V.wt 1 * W.tilt_inner_defect a x0 x1 c0 c1 t0 t1 (V.px 1) (V.py 1)
      + V.wt 2 * W.tilt_inner_defect a x0 x1 c0 c1 t0 t1 (V.px 2) (V.py 2)
      + ((6 / 5 + x0) - 2 * t0 * c0) * V.sum_pxpx + ((6 / 5 + x1) - 2 * t1 * c1) * V.sum_pypy
      + ((12 / 5 + x0 + x1) - (24 / 5 + 36 * a / 5)) * V.sum_wt
      + t0 * W.thirdX x0 x1 * V.sum_px + t1 * W.thirdY x0 x1 * V.sum_py - htilt
  have hterm : ∀ c d, 0 ≤ om c d * F c d := fun c d => mul_nonneg (homnn c d) (hFpos c d).le
  have hall : ∀ c d, om c d * F c d = 0 := by
    intro c d
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => Finset.sum_nonneg (fun d _ => hterm c d))).mp hzero c (Finset.mem_univ c)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hterm c d)).mp hrow d (Finset.mem_univ d)
  have hom0 : ∀ c d, om c d = 0 := fun c d =>
    (mul_eq_zero.mp (hall c d)).resolve_right (hFpos c d).ne'
  simp only [hom0, Finset.sum_const_zero] at hone
  exact zero_ne_one hone

/-- **The far vertex.**  Let the vertex `i` of the triangle `V` have a squared radius above five,
and let each squared radius of the triangle `W` be at most ten.  Then one of the two other
vertices of `V` has a good partner in `W`. -/
theorem CaseOneTriangle.exists_good_of_far (V W : CaseOneTriangle) {a x0 x1 c0 c1 : ℝ}
    (ha0 : 0 < a) (ha : a ≤ 1 / 6)
    (hx00 : 0 ≤ x0) (hx0 : x0 ≤ 3 / 10) (hx10 : 0 ≤ x1) (hx1 : x1 ≤ 3 / 10)
    (hc0 : c0 ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (x0 * (36 / 5 + x0)))
    (hc1 : c1 ^ 2 = (1 - 24 * a / 5 - 36 * a ^ 2 / 5) * (x1 * (36 / 5 + x1)))
    (hWrad : ∀ d, W.px d ^ 2 + W.py d ^ 2 ≤ 10) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hfar : 5 < V.px i ^ 2 + V.py i ^ 2) :
    ∃ c d, caseOneE x0 x1 c0 c1 (V.px c) (V.py c) (W.px d) (W.py d) ≤ 24 / 5 + 36 * a / 5 := by
  rcases caseOne_farVertex_point ha0 ha hx00 hx0 hx10 hx1 hc0 hc1 (V.dot j i hij.symm)
    (V.dot k i hik.symm) (V.dot j k hjk) hfar with h | h | ⟨hS, hG⟩
  · obtain ⟨d, hd⟩ := W.exists_good_of_row (c0 := c0) (c1 := c1) h
    exact ⟨j, d, hd⟩
  · obtain ⟨d, hd⟩ := W.exists_good_of_row (c0 := c0) (c1 := c1) h
    exact ⟨k, d, hd⟩
  · obtain ⟨d, hd | hd⟩ := W.exists_good_of_two_rows hWrad hS hG
    · exact ⟨j, d, hd⟩
    · exact ⟨k, d, hd⟩

end Gtz
