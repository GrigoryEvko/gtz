/-
# The single-frame law

Let `x` and `y` be two orthogonal unit vectors of `ℝ^3`.  The single-frame law is the inequality

    `(5/6 - Σ x_c² y_c²)² ≤ 5 (Σ x_c⁴ - 1/6) (Σ y_c⁴ - 1/6)`.

It is a law of the squares of two columns of a real orthogonal `3 × 3` matrix.  For a complex
unitary matrix it is false: the flat matrix has the left side `1/4` and the right side `5/36`.

## The identity

Write `ξ_c = x_c²` and `η_c = y_c²`, and let `a = (ξ_0 - 1/3) + i (ξ_2 - ξ_1)/√3` and
`b = (η_0 - 1/3) + i (η_2 - η_1)/√3`.  The difference of the two sides of the law is
`(1/4) |6 a b - conj (a + b)|²`.  The module writes this number as `(1/4) p² + (1/12) q²` with two
real polynomials `p` and `q`.  The proof is one polynomial identity.  Its cofactors multiply the
three relations `Σ x_c² = 1`, `Σ y_c² = 1` and `Σ x_c y_c = 0`.  The cofactor of the last relation
is three factors of the Heron product of the numbers `x_c y_c`.

## The use

On the line `μ = (0, m, 1)` of the uniform `(6,3)` cell, the two weighted sums of the exchange
determinants are `(1/6) (5 m A A' - (1 - m) h h')` and `(1/6) (5 (1 - m) C C' - m h h')`, with
`A = Σ x_c⁴ - 1/6`, `C = Σ y_c⁴ - 1/6` and `h = 5/6 - Σ x_c² y_c²` for the two frames.  The law
`h² ≤ 5 A C` for each frame shows that the two sums are not negative together.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE SINGLE-FRAME IDENTITY.**  For two orthogonal unit vectors of `ℝ^3`, the difference of the
two sides of the single-frame law is `(1/4) p² + (1/12) q²`, with the two polynomials of the
module text. -/
theorem singleFrame_identity (x0 x1 x2 y0 y1 y2 : ℝ)
    (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1)
    (hxy : x0 * y0 + x1 * y1 + x2 * y2 = 0) :
    5 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 - 1 / 6) * (y0 ^ 4 + y1 ^ 4 + y2 ^ 4 - 1 / 6)
        - (5 / 6 - (x0 ^ 2 * y0 ^ 2 + x1 ^ 2 * y1 ^ 2 + x2 ^ 2 * y2 ^ 2)) ^ 2
      = 1 / 4 * (6 * (x0 ^ 2 - 1 / 3) * (y0 ^ 2 - 1 / 3) - 2 * (x2 ^ 2 - x1 ^ 2) * (y2 ^ 2 - y1 ^ 2)
            - (x0 ^ 2 + y0 ^ 2 - 2 / 3)) ^ 2
        + 1 / 12 * (6 * ((x0 ^ 2 - 1 / 3) * (y2 ^ 2 - y1 ^ 2) + (x2 ^ 2 - x1 ^ 2) * (y0 ^ 2 - 1 / 3))
            + (x2 ^ 2 - x1 ^ 2) + (y2 ^ 2 - y1 ^ 2)) ^ 2 := by
  linear_combination
    (-2 * x0 ^ 2 * y0 ^ 4 + 4 * x0 ^ 2 * y0 ^ 2 * y2 ^ 2 - x0 ^ 2 * y0 ^ 2 - 4 * x0 ^ 2 * y1 ^
      4 - 2 * x0 ^ 2 * y1 ^ 2 * y2 ^ 2 + 2 * x0 ^ 2 * y1 ^ 2 - 2 * x0 ^ 2 * y2 ^ 2 + (11 / 12)
      * x0 ^ 2 + 4 * x1 ^ 2 * y0 ^ 4 - 3 * x1 ^ 2 * y0 ^ 2 - 2 * x1 ^ 2 * y1 ^ 4 - 2 * x1 ^ 2 *
      y1 ^ 2 * y2 ^ 2 + 2 * x1 ^ 2 * y2 ^ 4 + (13 / 12) * x1 ^ 2 + 2 * x2 ^ 2 * y0 ^ 4 + x2 ^ 2
      * y0 ^ 2 + 4 * x2 ^ 2 * y1 ^ 4 + 2 * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 - (11 / 12) * x2 ^ 2 + 2 *
      y0 ^ 4 + 2 * y0 ^ 2 * y1 ^ 2 - 2 * y0 ^ 2 * y2 ^ 2 + y0 ^ 2 + 4 * y1 ^ 4 + 2 * y1 ^ 2 *
      y2 ^ 2 - (7 / 6) * y1 ^ 2 + (17 / 6) * y2 ^ 2 - (11 / 12)) * hx
    + (-6 * x0 ^ 4 * y0 ^ 2 + 6 * x0 ^ 4 * y1 ^ 2 + 2 * x0 ^ 4 * y2 ^ 2 + 4 * x0 ^ 4 - 2 * x0 ^
      2 * x1 ^ 2 * y0 ^ 2 + 6 * x0 ^ 2 * x1 ^ 2 * y1 ^ 2 - 2 * x0 ^ 2 * x1 ^ 2 * y2 ^ 2 + 2 *
      x0 ^ 2 * x1 ^ 2 + 5 * x0 ^ 2 * y0 ^ 2 - 7 * x0 ^ 2 * y1 ^ 2 + x0 ^ 2 * y2 ^ 2 - (23 / 6)
      * x0 ^ 2 - 2 * x1 ^ 4 * y0 ^ 2 + 2 * x1 ^ 4 * y1 ^ 2 + 2 * x1 ^ 4 * y2 ^ 2 + 2 * x1 ^ 4 +
      2 * x1 ^ 2 * y0 ^ 2 - 6 * x1 ^ 2 * y1 ^ 2 + 2 * x1 ^ 2 * y2 ^ 2 - 2 * x1 ^ 2 - (13 / 12)
      * y0 ^ 2 + (37 / 12) * y1 ^ 2 - (11 / 12) * y2 ^ 2 + (23 / 12)) * hy
    + (3 * x0 ^ 3 * y0 ^ 3 - 3 * x0 ^ 2 * x1 * y0 ^ 2 * y1 - 3 * x0 ^ 2 * x2 * y0 ^ 2 * y2 - 3 *
      x0 * x1 ^ 2 * y0 * y1 ^ 2 + 6 * x0 * x1 * x2 * y0 * y1 * y2 - 3 * x0 * x2 ^ 2 * y0 * y2 ^
      2 + 3 * x1 ^ 3 * y1 ^ 3 - 3 * x1 ^ 2 * x2 * y1 ^ 2 * y2 - 3 * x1 * x2 ^ 2 * y1 * y2 ^ 2 +
      3 * x2 ^ 3 * y2 ^ 3) * hxy

/-- **THE SINGLE-FRAME LAW.**  For two orthogonal unit vectors `x` and `y` of `ℝ^3`:
`(5/6 - Σ x_c² y_c²)² ≤ 5 (Σ x_c⁴ - 1/6) (Σ y_c⁴ - 1/6)`. -/
theorem singleFrame_law (x0 x1 x2 y0 y1 y2 : ℝ)
    (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1)
    (hxy : x0 * y0 + x1 * y1 + x2 * y2 = 0) :
    (5 / 6 - (x0 ^ 2 * y0 ^ 2 + x1 ^ 2 * y1 ^ 2 + x2 ^ 2 * y2 ^ 2)) ^ 2
      ≤ 5 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 - 1 / 6) * (y0 ^ 4 + y1 ^ 4 + y2 ^ 4 - 1 / 6) := by
  have hid := singleFrame_identity x0 x1 x2 y0 y1 y2 hx hy hxy
  have hp := sq_nonneg (6 * (x0 ^ 2 - 1 / 3) * (y0 ^ 2 - 1 / 3) - 2 * (x2 ^ 2 - x1 ^ 2) * (y2 ^ 2 - y1 ^ 2)
            - (x0 ^ 2 + y0 ^ 2 - 2 / 3))
  have hq := sq_nonneg (6 * ((x0 ^ 2 - 1 / 3) * (y2 ^ 2 - y1 ^ 2) + (x2 ^ 2 - x1 ^ 2) * (y0 ^ 2 - 1 / 3))
            + (x2 ^ 2 - x1 ^ 2) + (y2 ^ 2 - y1 ^ 2))
  linarith

end Gtz
