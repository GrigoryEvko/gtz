/-
# The sheet `S3` of the class 97126: the polynomial `Γ` is not negative on the cell (agent LA23)

## What this module does

The class with the mask 97126 of the campaign reports is the class 12.C without one reading.
In the frame of CF10 its stratum has three sheets (report `r7a_report.txt`, section 3.2).  On
the sheet `S3` (`r₂ = m r₃`, coordinates `x = r₁`, `y = r₃`, `m = 1 + μ`, `n = 1 + ν`) the gap
of the generator of the weights is a positive factor times a polynomial `Γ(x, y, μ, ν)` with
214 terms (`gamS3`).  This module proves Theorem A (a) of agent SH1 (report `sh1_report.txt`,
section 1.2):

    for x, y > 0 and μ, ν ≥ 0 with x ν ≤ y + 1 and y μ ≤ x (y + 1):  Γ ≥ 0.

The two inequalities are the two walls of the cell (two outside matching triples).  The
polynomial is zero at the corner of the cell, so the strict form is false.

## The proof

The cell is the union of four boxes (the chambers of SH1).  In each box the two variables
`μ, ν` are in a product of two intervals, and the base variables are `u > 0` and `t ≥ 0`
(`x = u + t, y = u` or `x = u, y = u + t`).  The product form of `Γ` on the box
(`Gtz.ElevenC.nonneg_bb`) has twenty-five coefficients.  Each coefficient is a product of
simple factors and a polynomial in `u, t` with no negative coefficient.  The kernel checks
each coefficient identity with `ring` and each sign with `positivity`.

    B1  y ≤ x, y μ ≤ x - y               B2  y ≤ x, x - y ≤ y μ ≤ x (y + 1)
    B3  x ≤ y, x ν ≤ y - x               B4  x ≤ y, y - x ≤ x ν ≤ y + 1

The hand text has the variables `c = t / u` and rational parameters `a, b, d` of the
intervals.  The Lean text has the Bernstein form of the intervals.  The walls of the cell are
points of the boxes, so no limit is necessary.

## Field status

Each identity is a polynomial identity.  The inequalities use the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.ElevenCBern

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

namespace ElevenC

/-! ## The polynomial of the sheet -/

/-- The coefficient of `μ^0 ν^0` of the polynomial `Γ` of the sheet `S3`: 19 terms. -/
def gS3_00 (x y : ℝ) : ℝ :=
  4 * x ^ 4 * y ^ 3 - 2 * x ^ 3 * y ^ 4 + 2 * x * y ^ 6 + 11 * x ^ 4 * y ^ 2 - 6 * x ^ 2 * y ^ 4
    + 8 * x * y ^ 5 + 3 * y ^ 6 + 10 * x ^ 4 * y + 8 * x ^ 3 * y ^ 2 - 12 * x ^ 2 * y ^ 3
    + 8 * x * y ^ 4 + 10 * y ^ 5 + 3 * x ^ 4 + 8 * x ^ 3 * y - 6 * x ^ 2 * y ^ 2 + 11 * y ^ 4
    + 2 * x ^ 3 - 2 * x * y ^ 2 + 4 * y ^ 3

/-- The coefficient of `μ^0 ν^1` of the polynomial `Γ` of the sheet `S3`: 16 terms. -/
def gS3_01 (x y : ℝ) : ℝ :=
  10 * x ^ 4 * y ^ 3 - 2 * x ^ 3 * y ^ 4 - 2 * x ^ 2 * y ^ 5 + 32 * x ^ 4 * y ^ 2
    + 6 * x ^ 3 * y ^ 3 - 10 * x ^ 2 * y ^ 4 + 34 * x ^ 4 * y + 26 * x ^ 3 * y ^ 2
    - 14 * x ^ 2 * y ^ 3 + 2 * y ^ 5 + 12 * x ^ 4 + 26 * x ^ 3 * y - 6 * x ^ 2 * y ^ 2 + 4 * y ^ 4
    + 8 * x ^ 3 + 2 * y ^ 3

/-- The coefficient of `μ^0 ν^2` of the polynomial `Γ` of the sheet `S3`: 14 terms. -/
def gS3_02 (x y : ℝ) : ℝ :=
  6 * x ^ 4 * y ^ 3 - 2 * x ^ 3 * y ^ 4 + 33 * x ^ 4 * y ^ 2 - 2 * x ^ 3 * y ^ 3 - 6 * x ^ 2 * y ^ 4
    + 44 * x ^ 4 * y + 22 * x ^ 3 * y ^ 2 - 14 * x ^ 2 * y ^ 3 - 2 * x * y ^ 4 + 18 * x ^ 4
    + 32 * x ^ 3 * y - 7 * x ^ 2 * y ^ 2 - 2 * x * y ^ 3 + 12 * x ^ 3

/-- The coefficient of `μ^0 ν^3` of the polynomial `Γ` of the sheet `S3`: 9 terms. -/
def gS3_03 (x y : ℝ) : ℝ :=
  2 * x ^ 4 * y ^ 3 + 16 * x ^ 4 * y ^ 2 + 26 * x ^ 4 * y + 10 * x ^ 3 * y ^ 2 - 2 * x ^ 2 * y ^ 3
    + 12 * x ^ 4 + 18 * x ^ 3 * y - 2 * x ^ 2 * y ^ 2 + 8 * x ^ 3

/-- The coefficient of `μ^0 ν^4` of the polynomial `Γ` of the sheet `S3`: 6 terms. -/
def gS3_04 (x y : ℝ) : ℝ :=
  3 * x ^ 4 * y ^ 2 + 6 * x ^ 4 * y + 2 * x ^ 3 * y ^ 2 + 3 * x ^ 4 + 4 * x ^ 3 * y + 2 * x ^ 3

/-- The coefficient of `μ^1 ν^0` of the polynomial `Γ` of the sheet `S3`: 16 terms. -/
def gS3_10 (x y : ℝ) : ℝ :=
  2 * x ^ 4 * y ^ 3 + 8 * x * y ^ 6 + 4 * x ^ 4 * y ^ 2 - 6 * x ^ 2 * y ^ 4 + 26 * x * y ^ 5
    + 12 * y ^ 6 + 2 * x ^ 4 * y - 14 * x ^ 2 * y ^ 3 + 26 * x * y ^ 4 + 34 * y ^ 5
    - 10 * x ^ 2 * y ^ 2 + 6 * x * y ^ 3 + 32 * y ^ 4 - 2 * x ^ 2 * y - 2 * x * y ^ 2 + 10 * y ^ 3

/-- The coefficient of `μ^1 ν^1` of the polynomial `Γ` of the sheet `S3`: 15 terms. -/
def gS3_11 (x y : ℝ) : ℝ :=
  8 * x ^ 4 * y ^ 3 - 6 * x ^ 2 * y ^ 5 + 16 * x ^ 4 * y ^ 2 + 10 * x ^ 3 * y ^ 3
    - 16 * x ^ 2 * y ^ 4 + 8 * x ^ 4 * y + 8 * x ^ 3 * y ^ 2 - 16 * x ^ 2 * y ^ 3 + 8 * x * y ^ 4
    + 8 * y ^ 5 - 16 * x ^ 2 * y ^ 2 + 10 * x * y ^ 3 + 16 * y ^ 4 - 6 * x ^ 2 * y + 8 * y ^ 3

/-- The coefficient of `μ^1 ν^2` of the polynomial `Γ` of the sheet `S3`: 14 terms. -/
def gS3_12 (x y : ℝ) : ℝ :=
  6 * x ^ 4 * y ^ 3 - 4 * x ^ 3 * y ^ 4 + 22 * x ^ 4 * y ^ 2 - 14 * x ^ 2 * y ^ 4 + 12 * x ^ 4 * y
    + 10 * x ^ 3 * y ^ 2 - 20 * x ^ 2 * y ^ 3 - 2 * x * y ^ 4 - 2 * x ^ 3 * y - 14 * x ^ 2 * y ^ 2
    + 2 * x * y ^ 3 + 2 * y ^ 4 - 8 * x ^ 2 * y + 2 * y ^ 3

/-- The coefficient of `μ^1 ν^3` of the polynomial `Γ` of the sheet `S3`: 8 terms. -/
def gS3_13 (x y : ℝ) : ℝ :=
  2 * x ^ 4 * y ^ 3 + 12 * x ^ 4 * y ^ 2 + 8 * x ^ 4 * y + 2 * x ^ 3 * y ^ 2 - 4 * x ^ 2 * y ^ 3
    - 4 * x ^ 3 * y - 6 * x ^ 2 * y ^ 2 - 6 * x ^ 2 * y

/-- The coefficient of `μ^1 ν^4` of the polynomial `Γ` of the sheet `S3`: 6 terms. -/
def gS3_14 (x y : ℝ) : ℝ :=
  2 * x ^ 4 * y ^ 2 + 2 * x ^ 4 * y - 2 * x ^ 3 * y ^ 2 - 2 * x ^ 3 * y - 2 * x ^ 2 * y ^ 2
    - 2 * x ^ 2 * y

/-- The coefficient of `μ^2 ν^0` of the polynomial `Γ` of the sheet `S3`: 14 terms. -/
def gS3_20 (x y : ℝ) : ℝ :=
  12 * x * y ^ 6 - 2 * x ^ 3 * y ^ 3 - 7 * x ^ 2 * y ^ 4 + 32 * x * y ^ 5 + 18 * y ^ 6
    - 2 * x ^ 3 * y ^ 2 - 14 * x ^ 2 * y ^ 3 + 22 * x * y ^ 4 + 44 * y ^ 5 - 6 * x ^ 2 * y ^ 2
    - 2 * x * y ^ 3 + 33 * y ^ 4 - 2 * x * y ^ 2 + 6 * y ^ 3

/-- The coefficient of `μ^2 ν^1` of the polynomial `Γ` of the sheet `S3`: 14 terms. -/
def gS3_21 (x y : ℝ) : ℝ :=
  2 * x ^ 4 * y ^ 3 - 8 * x ^ 2 * y ^ 5 + 2 * x ^ 4 * y ^ 2 + 2 * x ^ 3 * y ^ 3 - 14 * x ^ 2 * y ^ 4
    - 2 * x * y ^ 5 - 2 * x ^ 3 * y ^ 2 - 20 * x ^ 2 * y ^ 3 + 10 * x * y ^ 4 + 12 * y ^ 5
    - 14 * x ^ 2 * y ^ 2 + 22 * y ^ 4 - 4 * x * y ^ 2 + 6 * y ^ 3

/-- The coefficient of `μ^2 ν^2` of the polynomial `Γ` of the sheet `S3`: 13 terms. -/
def gS3_22 (x y : ℝ) : ℝ :=
  2 * x ^ 4 * y ^ 3 - 4 * x ^ 3 * y ^ 4 + 5 * x ^ 4 * y ^ 2 - 4 * x ^ 3 * y ^ 3 - 12 * x ^ 2 * y ^ 4
    + 2 * x ^ 3 * y ^ 2 - 26 * x ^ 2 * y ^ 3 + 2 * x * y ^ 4 - 12 * x ^ 2 * y ^ 2 - 4 * x * y ^ 3
    + 5 * y ^ 4 - 4 * x * y ^ 2 + 2 * y ^ 3

/-- The coefficient of `μ^2 ν^3` of the polynomial `Γ` of the sheet `S3`: 7 terms. -/
def gS3_23 (x y : ℝ) : ℝ :=
  2 * x ^ 4 * y ^ 2 - 4 * x ^ 3 * y ^ 3 - 2 * x ^ 3 * y ^ 2 - 12 * x ^ 2 * y ^ 3 - 6 * x ^ 2 * y ^ 2
    - 4 * x * y ^ 3 - 2 * x * y ^ 2

/-- The coefficient of `μ^2 ν^4` of the polynomial `Γ` of the sheet `S3`: 2 terms. -/
def gS3_24 (x y : ℝ) : ℝ :=
  -2 * x ^ 3 * y ^ 2 - x ^ 2 * y ^ 2

/-- The coefficient of `μ^3 ν^0` of the polynomial `Γ` of the sheet `S3`: 9 terms. -/
def gS3_30 (x y : ℝ) : ℝ :=
  8 * x * y ^ 6 - 2 * x ^ 2 * y ^ 4 + 18 * x * y ^ 5 + 12 * y ^ 6 - 2 * x ^ 2 * y ^ 3
    + 10 * x * y ^ 4 + 26 * y ^ 5 + 16 * y ^ 4 + 2 * y ^ 3

/-- The coefficient of `μ^3 ν^1` of the polynomial `Γ` of the sheet `S3`: 8 terms. -/
def gS3_31 (x y : ℝ) : ℝ :=
  -6 * x ^ 2 * y ^ 5 - 6 * x ^ 2 * y ^ 4 - 4 * x * y ^ 5 - 4 * x ^ 2 * y ^ 3 + 2 * x * y ^ 4
    + 8 * y ^ 5 + 12 * y ^ 4 + 2 * y ^ 3

/-- The coefficient of `μ^3 ν^2` of the polynomial `Γ` of the sheet `S3`: 7 terms. -/
def gS3_32 (x y : ℝ) : ℝ :=
  -2 * x ^ 3 * y ^ 4 - 4 * x ^ 3 * y ^ 3 - 6 * x ^ 2 * y ^ 4 - 12 * x ^ 2 * y ^ 3 - 2 * x * y ^ 4
    - 4 * x * y ^ 3 + 2 * y ^ 4

/-- The coefficient of `μ^3 ν^3` of the polynomial `Γ` of the sheet `S3`: 3 terms. -/
def gS3_33 (x y : ℝ) : ℝ :=
  -2 * x ^ 3 * y ^ 3 - 6 * x ^ 2 * y ^ 3 - 2 * x * y ^ 3

/-- The coefficient of `μ^4 ν^0` of the polynomial `Γ` of the sheet `S3`: 6 terms. -/
def gS3_40 (x y : ℝ) : ℝ :=
  2 * x * y ^ 6 + 4 * x * y ^ 5 + 3 * y ^ 6 + 2 * x * y ^ 4 + 6 * y ^ 5 + 3 * y ^ 4

/-- The coefficient of `μ^4 ν^1` of the polynomial `Γ` of the sheet `S3`: 6 terms. -/
def gS3_41 (x y : ℝ) : ℝ :=
  -2 * x ^ 2 * y ^ 5 - 2 * x ^ 2 * y ^ 4 - 2 * x * y ^ 5 - 2 * x * y ^ 4 + 2 * y ^ 5 + 2 * y ^ 4

/-- The coefficient of `μ^4 ν^2` of the polynomial `Γ` of the sheet `S3`: 2 terms. -/
def gS3_42 (x y : ℝ) : ℝ :=
  -x ^ 2 * y ^ 4 - 2 * x * y ^ 4

/-- The coefficients of the polynomial `Γ` of the sheet `S3`. -/
def gS3 (x y : ℝ) : Coef :=
  ⟨(gS3_00 x y), (gS3_01 x y), (gS3_02 x y), (gS3_03 x y), (gS3_04 x y),
    (gS3_10 x y), (gS3_11 x y), (gS3_12 x y), (gS3_13 x y), (gS3_14 x y),
    (gS3_20 x y), (gS3_21 x y), (gS3_22 x y), (gS3_23 x y), (gS3_24 x y),
    (gS3_30 x y), (gS3_31 x y), (gS3_32 x y), (gS3_33 x y), 0,
    (gS3_40 x y), (gS3_41 x y), (gS3_42 x y), 0, 0⟩


/-- **The polynomial `Γ` of the sheet `S3` of the class 97126** (the file
`gapfactors_97126.txt` of agent R7A, 214 terms): `Γ = Σ μᵏ νˡ gₖₗ(x, y)`. -/
def gamS3 (x y mu nu : ℝ) : ℝ := poly2 (gS3 x y) mu nu

/-! ## The box `B1` -/

/-- The coefficient `(0, 0)` of the box `S3B1`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s3b1_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 4 * (4 * u ^ 5 + 12 * u ^ 4 * t
      + 18 * u ^ 3 * t ^ 2 + 14 * u ^ 2 * t ^ 3 + 4 * u * t ^ 4 + 8 * u ^ 4 + 16 * u ^ 3 * t
      + 24 * u ^ 2 * t ^ 2 + 16 * u * t ^ 3 + 3 * t ^ 4 + 4 * u ^ 3 + 4 * u ^ 2 * t + 6 * u * t ^ 2
      + 2 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 1)` of the box `S3B1`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s3b1_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 4 * (16 * u ^ 5 + 58 * u ^ 4 * t
      + 88 * u ^ 3 * t ^ 2 + 68 * u ^ 2 * t ^ 3 + 24 * u * t ^ 4 + 2 * t ^ 5 + 32 * u ^ 4
      + 80 * u ^ 3 * t + 94 * u ^ 2 * t ^ 2 + 58 * u * t ^ 3 + 12 * t ^ 4 + 16 * u ^ 3
      + 22 * u ^ 2 * t + 18 * u * t ^ 2 + 6 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 2)` of the box `S3B1`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s3b1_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 4 * (24 * u ^ 7 + 102 * u ^ 6 * t + 168 * u ^ 5 * t ^ 2
      + 132 * u ^ 4 * t ^ 3 + 48 * u ^ 3 * t ^ 4 + 6 * u ^ 2 * t ^ 5 + 96 * u ^ 6 + 348 * u ^ 5 * t
      + 491 * u ^ 4 * t ^ 2 + 330 * u ^ 3 * t ^ 3 + 101 * u ^ 2 * t ^ 4 + 10 * u * t ^ 5
      + 144 * u ^ 5 + 432 * u ^ 4 * t + 500 * u ^ 3 * t ^ 2 + 270 * u ^ 2 * t ^ 3 + 64 * u * t ^ 4
      + 4 * t ^ 5 + 96 * u ^ 4 + 228 * u ^ 3 * t + 199 * u ^ 2 * t ^ 2 + 76 * u * t ^ 3 + 12 * t ^ 4
      + 24 * u ^ 3 + 42 * u ^ 2 * t + 22 * u * t ^ 2 + 4 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 3)` of the box `S3B1`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s3b1_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 4 * (u + t + 1) * (16 * u ^ 5 + 62 * u ^ 4 * t
      + 82 * u ^ 3 * t ^ 2 + 42 * u ^ 2 * t ^ 3 + 6 * u * t ^ 4 + 48 * u ^ 4 + 158 * u ^ 3 * t
      + 172 * u ^ 2 * t ^ 2 + 68 * u * t ^ 3 + 6 * t ^ 4 + 48 * u ^ 3 + 130 * u ^ 2 * t
      + 104 * u * t ^ 2 + 24 * t ^ 3 + 16 * u ^ 2 + 34 * u * t + 14 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 4)` of the box `S3B1`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s3b1_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (4 * u ^ 4 + 14 * u ^ 3 * t
      + 14 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 8 * u ^ 3 + 24 * u ^ 2 * t + 19 * u * t ^ 2 + 4 * t ^ 3
      + 4 * u ^ 2 + 10 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 0)` of the box `S3B1`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s3b1_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 3 * (22 * u ^ 6 + 94 * u ^ 5 * t
      + 172 * u ^ 4 * t ^ 2 + 166 * u ^ 3 * t ^ 3 + 82 * u ^ 2 * t ^ 4 + 16 * u * t ^ 5 + 54 * u ^ 5
      + 192 * u ^ 4 * t + 308 * u ^ 3 * t ^ 2 + 256 * u ^ 2 * t ^ 3 + 98 * u * t ^ 4 + 12 * t ^ 5
      + 42 * u ^ 4 + 122 * u ^ 3 * t + 160 * u ^ 2 * t ^ 2 + 98 * u * t ^ 3 + 20 * t ^ 4
      + 10 * u ^ 3 + 24 * u ^ 2 * t + 24 * u * t ^ 2 + 8 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 1)` of the box `S3B1`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b1_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) * (u + t) ^ 4 * (88 * u ^ 6 + 330 * u ^ 5 * t
      + 482 * u ^ 4 * t ^ 2 + 336 * u ^ 3 * t ^ 3 + 104 * u ^ 2 * t ^ 4 + 8 * u * t ^ 5
      + 304 * u ^ 5 + 954 * u ^ 4 * t + 1188 * u ^ 3 * t ^ 2 + 690 * u ^ 2 * t ^ 3 + 160 * u * t ^ 4
      + 8 * t ^ 5 + 384 * u ^ 4 + 976 * u ^ 3 * t + 984 * u ^ 2 * t ^ 2 + 424 * u * t ^ 3
      + 56 * t ^ 4 + 208 * u ^ 3 + 410 * u ^ 2 * t + 304 * u * t ^ 2 + 72 * t ^ 3 + 40 * u ^ 2
      + 58 * u * t + 26 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 2)` of the box `S3B1`: a product of simple factors and a polynomial
with 36 terms and no negative coefficient. -/
theorem s3b1_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 3 * (132 * u ^ 8 + 690 * u ^ 7 * t + 1446 * u ^ 6 * t ^ 2
      + 1546 * u ^ 5 * t ^ 3 + 880 * u ^ 4 * t ^ 4 + 248 * u ^ 3 * t ^ 5 + 26 * u ^ 2 * t ^ 6
      + 588 * u ^ 7 + 2748 * u ^ 6 * t + 5096 * u ^ 5 * t ^ 2 + 4748 * u ^ 4 * t ^ 3
      + 2302 * u ^ 3 * t ^ 4 + 534 * u ^ 2 * t ^ 5 + 44 * u * t ^ 6 + 1032 * u ^ 6
      + 4254 * u ^ 5 * t + 6806 * u ^ 4 * t ^ 2 + 5302 * u ^ 3 * t ^ 3 + 2052 * u ^ 2 * t ^ 4
      + 352 * u * t ^ 5 + 18 * t ^ 6 + 888 * u ^ 5 + 3174 * u ^ 4 * t + 4218 * u ^ 3 * t ^ 2
      + 2572 * u ^ 2 * t ^ 3 + 708 * u * t ^ 4 + 70 * t ^ 5 + 372 * u ^ 4 + 1128 * u ^ 3 * t
      + 1172 * u ^ 2 * t ^ 2 + 498 * u * t ^ 3 + 74 * t ^ 4 + 60 * u ^ 3 + 150 * u ^ 2 * t
      + 110 * u * t ^ 2 + 26 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 3)` of the box `S3B1`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s3b1_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 3 * (u + t + 1) * (88 * u ^ 7 + 414 * u ^ 6 * t
      + 730 * u ^ 5 * t ^ 2 + 598 * u ^ 4 * t ^ 3 + 222 * u ^ 3 * t ^ 4 + 28 * u ^ 2 * t ^ 5
      + 304 * u ^ 6 + 1270 * u ^ 5 * t + 1938 * u ^ 4 * t ^ 2 + 1320 * u ^ 3 * t ^ 3
      + 380 * u ^ 2 * t ^ 4 + 32 * u * t ^ 5 + 384 * u ^ 5 + 1400 * u ^ 4 * t + 1760 * u ^ 3 * t ^ 2
      + 902 * u ^ 2 * t ^ 3 + 162 * u * t ^ 4 + 4 * t ^ 5 + 208 * u ^ 4 + 646 * u ^ 3 * t
      + 616 * u ^ 2 * t ^ 2 + 196 * u * t ^ 3 + 12 * t ^ 4 + 40 * u ^ 3 + 102 * u ^ 2 * t
      + 64 * u * t ^ 2 + 8 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 4)` of the box `S3B1`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s3b1_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (22 * u ^ 5 + 92 * u ^ 4 * t
      + 132 * u ^ 3 * t ^ 2 + 78 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 54 * u ^ 4 + 200 * u ^ 3 * t
      + 242 * u ^ 2 * t ^ 2 + 112 * u * t ^ 3 + 16 * t ^ 4 + 42 * u ^ 3 + 134 * u ^ 2 * t
      + 120 * u * t ^ 2 + 30 * t ^ 3 + 10 * u ^ 2 + 26 * u * t + 14 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 0)` of the box `S3B1`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b1_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 3 * (46 * u ^ 6 + 200 * u ^ 5 * t
      + 352 * u ^ 4 * t ^ 2 + 312 * u ^ 3 * t ^ 3 + 138 * u ^ 2 * t ^ 4 + 24 * u * t ^ 5
      + 139 * u ^ 5 + 521 * u ^ 4 * t + 781 * u ^ 3 * t ^ 2 + 561 * u ^ 2 * t ^ 3 + 180 * u * t ^ 4
      + 18 * t ^ 5 + 152 * u ^ 4 + 480 * u ^ 3 * t + 574 * u ^ 2 * t ^ 2 + 290 * u * t ^ 3
      + 48 * t ^ 4 + 71 * u ^ 3 + 183 * u ^ 2 * t + 158 * u * t ^ 2 + 42 * t ^ 3 + 12 * u ^ 2
      + 24 * u * t + 12 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 1)` of the box `S3B1`: a product of simple factors and a polynomial
with 38 terms and no negative coefficient. -/
theorem s3b1_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) * (u + t) ^ 2 * (184 * u ^ 8 + 1052 * u ^ 7 * t
      + 2502 * u ^ 6 * t ^ 2 + 3190 * u ^ 5 * t ^ 3 + 2330 * u ^ 4 * t ^ 4 + 954 * u ^ 3 * t ^ 5
      + 192 * u ^ 2 * t ^ 6 + 12 * u * t ^ 7 + 740 * u ^ 7 + 3820 * u ^ 6 * t + 8100 * u ^ 5 * t ^ 2
      + 9042 * u ^ 4 * t ^ 3 + 5628 * u ^ 3 * t ^ 4 + 1882 * u ^ 2 * t ^ 5 + 288 * u * t ^ 6
      + 12 * t ^ 7 + 1164 * u ^ 6 + 5356 * u ^ 5 * t + 9880 * u ^ 4 * t ^ 2 + 9276 * u ^ 3 * t ^ 3
      + 4606 * u ^ 2 * t ^ 4 + 1114 * u * t ^ 5 + 96 * t ^ 6 + 892 * u ^ 5 + 3598 * u ^ 4 * t
      + 5584 * u ^ 3 * t ^ 2 + 4156 * u ^ 2 * t ^ 3 + 1468 * u * t ^ 4 + 192 * t ^ 5 + 332 * u ^ 4
      + 1148 * u ^ 3 * t + 1430 * u ^ 2 * t ^ 2 + 766 * u * t ^ 3 + 148 * t ^ 4 + 48 * u ^ 3
      + 138 * u ^ 2 * t + 128 * u * t ^ 2 + 40 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 2)` of the box `S3B1`: a product of simple factors and a polynomial
with 46 terms and no negative coefficient. -/
theorem s3b1_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 2 * (276 * u ^ 9 + 1680 * u ^ 8 * t + 4246 * u ^ 7 * t ^ 2
      + 5756 * u ^ 6 * t ^ 3 + 4494 * u ^ 5 * t ^ 4 + 2002 * u ^ 4 * t ^ 5 + 464 * u ^ 3 * t ^ 6
      + 42 * u ^ 2 * t ^ 7 + 1386 * u ^ 8 + 7704 * u ^ 7 * t + 17547 * u ^ 6 * t ^ 2
      + 21090 * u ^ 5 * t ^ 3 + 14298 * u ^ 4 * t ^ 4 + 5382 * u ^ 3 * t ^ 5 + 1017 * u ^ 2 * t ^ 6
      + 72 * u * t ^ 7 + 2856 * u ^ 7 + 14340 * u ^ 6 * t + 28898 * u ^ 5 * t ^ 2
      + 29938 * u ^ 4 * t ^ 3 + 16888 * u ^ 3 * t ^ 4 + 5024 * u ^ 2 * t ^ 5 + 690 * u * t ^ 6
      + 30 * t ^ 7 + 3084 * u ^ 6 + 13794 * u ^ 5 * t + 23994 * u ^ 4 * t ^ 2
      + 20592 * u ^ 3 * t ^ 3 + 9056 * u ^ 2 * t ^ 4 + 1892 * u * t ^ 5 + 143 * t ^ 6 + 1836 * u ^ 5
      + 7182 * u ^ 4 * t + 10418 * u ^ 3 * t ^ 2 + 6976 * u ^ 2 * t ^ 3 + 2134 * u * t ^ 4
      + 236 * t ^ 5 + 570 * u ^ 4 + 1902 * u ^ 3 * t + 2187 * u ^ 2 * t ^ 2 + 1032 * u * t ^ 3
      + 168 * t ^ 4 + 72 * u ^ 3 + 198 * u ^ 2 * t + 166 * u * t ^ 2 + 44 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 3)` of the box `S3B1`: a product of simple factors and a polynomial
with 36 terms and no negative coefficient. -/
theorem s3b1_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 2 * (u + t + 1) * (184 * u ^ 8 + 1004 * u ^ 7 * t
      + 2190 * u ^ 6 * t ^ 2 + 2436 * u ^ 5 * t ^ 3 + 1446 * u ^ 4 * t ^ 4 + 428 * u ^ 3 * t ^ 5
      + 48 * u ^ 2 * t ^ 6 + 740 * u ^ 7 + 3656 * u ^ 6 * t + 7066 * u ^ 5 * t ^ 2
      + 6768 * u ^ 4 * t ^ 3 + 3324 * u ^ 3 * t ^ 4 + 766 * u ^ 2 * t ^ 5 + 60 * u * t ^ 6
      + 1164 * u ^ 6 + 5124 * u ^ 5 * t + 8506 * u ^ 4 * t ^ 2 + 6652 * u ^ 3 * t ^ 3
      + 2464 * u ^ 2 * t ^ 4 + 368 * u * t ^ 5 + 12 * t ^ 6 + 892 * u ^ 5 + 3422 * u ^ 4 * t
      + 4672 * u ^ 3 * t ^ 2 + 2754 * u ^ 2 * t ^ 3 + 656 * u * t ^ 4 + 42 * t ^ 5 + 332 * u ^ 4
      + 1076 * u ^ 3 * t + 1134 * u ^ 2 * t ^ 2 + 438 * u * t ^ 3 + 46 * t ^ 4 + 48 * u ^ 3
      + 126 * u ^ 2 * t + 92 * u * t ^ 2 + 16 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 4)` of the box `S3B1`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b1_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 2 * (46 * u ^ 6 + 222 * u ^ 5 * t
      + 408 * u ^ 4 * t ^ 2 + 358 * u ^ 3 * t ^ 3 + 150 * u ^ 2 * t ^ 4 + 24 * u * t ^ 5
      + 139 * u ^ 5 + 602 * u ^ 4 * t + 958 * u ^ 3 * t ^ 2 + 692 * u ^ 2 * t ^ 3 + 222 * u * t ^ 4
      + 24 * t ^ 5 + 152 * u ^ 4 + 574 * u ^ 3 * t + 740 * u ^ 2 * t ^ 2 + 382 * u * t ^ 3
      + 66 * t ^ 4 + 71 * u ^ 3 + 224 * u ^ 2 * t + 214 * u * t ^ 2 + 60 * t ^ 3 + 12 * u ^ 2
      + 30 * u * t + 18 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 0)` of the box `S3B1`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b1_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (44 * u ^ 5 + 142 * u ^ 4 * t
      + 168 * u ^ 3 * t ^ 2 + 86 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 122 * u ^ 4 + 334 * u ^ 3 * t
      + 314 * u ^ 2 * t ^ 2 + 114 * u * t ^ 3 + 12 * t ^ 4 + 122 * u ^ 3 + 264 * u ^ 2 * t
      + 172 * u * t ^ 2 + 32 * t ^ 3 + 52 * u ^ 2 + 82 * u * t + 28 * t ^ 2 + 8 * u + 8 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 1)` of the box `S3B1`: a product of simple factors and a polynomial
with 32 terms and no negative coefficient. -/
theorem s3b1_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) * (u + t) ^ 2 * (u + t + 1) * (176 * u ^ 7 + 796 * u ^ 6 * t
      + 1428 * u ^ 5 * t ^ 2 + 1284 * u ^ 4 * t ^ 3 + 596 * u ^ 3 * t ^ 4 + 128 * u ^ 2 * t ^ 5
      + 8 * u * t ^ 6 + 664 * u ^ 6 + 2686 * u ^ 5 * t + 4198 * u ^ 4 * t ^ 2 + 3182 * u ^ 3 * t ^ 3
      + 1190 * u ^ 2 * t ^ 4 + 192 * u * t ^ 5 + 8 * t ^ 6 + 976 * u ^ 5 + 3434 * u ^ 4 * t
      + 4486 * u ^ 3 * t ^ 2 + 2684 * u ^ 2 * t ^ 3 + 716 * u * t ^ 4 + 64 * t ^ 5 + 696 * u ^ 4
      + 2058 * u ^ 3 * t + 2122 * u ^ 2 * t ^ 2 + 896 * u * t ^ 3 + 128 * t ^ 4 + 240 * u ^ 3
      + 572 * u ^ 2 * t + 426 * u * t ^ 2 + 98 * t ^ 3 + 32 * u ^ 2 + 58 * u * t + 26 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 2)` of the box `S3B1`: a product of simple factors and a polynomial
with 39 terms and no negative coefficient. -/
theorem s3b1_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 2 * (u + t + 1) * (264 * u ^ 8 + 1272 * u ^ 7 * t
      + 2450 * u ^ 6 * t ^ 2 + 2396 * u ^ 5 * t ^ 3 + 1240 * u ^ 4 * t ^ 4 + 316 * u ^ 3 * t ^ 5
      + 30 * u ^ 2 * t ^ 6 + 1260 * u ^ 7 + 5478 * u ^ 6 * t + 9322 * u ^ 5 * t ^ 2
      + 7862 * u ^ 4 * t ^ 3 + 3408 * u ^ 3 * t ^ 4 + 702 * u ^ 2 * t ^ 5 + 52 * u * t ^ 6
      + 2460 * u ^ 6 + 9456 * u ^ 5 * t + 13800 * u ^ 4 * t ^ 2 + 9612 * u ^ 3 * t ^ 3
      + 3264 * u ^ 2 * t ^ 4 + 484 * u * t ^ 5 + 22 * t ^ 6 + 2508 * u ^ 5 + 8304 * u ^ 4 * t
      + 9978 * u ^ 3 * t ^ 2 + 5376 * u ^ 2 * t ^ 3 + 1270 * u * t ^ 4 + 102 * t ^ 5 + 1404 * u ^ 4
      + 3870 * u ^ 3 * t + 3604 * u ^ 2 * t ^ 2 + 1340 * u * t ^ 3 + 166 * t ^ 4 + 408 * u ^ 3
      + 894 * u ^ 2 * t + 582 * u * t ^ 2 + 114 * t ^ 3 + 48 * u ^ 2 + 78 * u * t + 28 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 3)` of the box `S3B1`: a product of simple factors and a polynomial
with 30 terms and no negative coefficient. -/
theorem s3b1_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 2 * (u + t + 1) ^ 2 * (176 * u ^ 7 + 724 * u ^ 6 * t
      + 1132 * u ^ 5 * t ^ 2 + 834 * u ^ 4 * t ^ 3 + 286 * u ^ 3 * t ^ 4 + 36 * u ^ 2 * t ^ 5
      + 664 * u ^ 6 + 2434 * u ^ 5 * t + 3272 * u ^ 4 * t ^ 2 + 1988 * u ^ 3 * t ^ 3
      + 532 * u ^ 2 * t ^ 4 + 48 * u * t ^ 5 + 976 * u ^ 5 + 3078 * u ^ 4 * t + 3366 * u ^ 3 * t ^ 2
      + 1544 * u ^ 2 * t ^ 3 + 274 * u * t ^ 4 + 12 * t ^ 5 + 696 * u ^ 4 + 1806 * u ^ 3 * t
      + 1480 * u ^ 2 * t ^ 2 + 440 * u * t ^ 3 + 36 * t ^ 4 + 240 * u ^ 3 + 484 * u ^ 2 * t
      + 256 * u * t ^ 2 + 34 * t ^ 3 + 32 * u ^ 2 + 46 * u * t + 10 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 4)` of the box `S3B1`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b1_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 3 * (44 * u ^ 5 + 150 * u ^ 4 * t
      + 180 * u ^ 3 * t ^ 2 + 90 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 122 * u ^ 4 + 366 * u ^ 3 * t
      + 360 * u ^ 2 * t ^ 2 + 136 * u * t ^ 3 + 16 * t ^ 4 + 122 * u ^ 3 + 298 * u ^ 2 * t
      + 208 * u * t ^ 2 + 42 * t ^ 3 + 52 * u ^ 2 + 96 * u * t + 36 * t ^ 2 + 8 * u + 10 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 0)` of the box `S3B1`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s3b1_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (16 * u ^ 4 + 32 * u ^ 3 * t
      + 20 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 44 * u ^ 3 + 64 * u ^ 2 * t + 27 * u * t ^ 2
      + 3 * t ^ 3 + 40 * u ^ 2 + 38 * u * t + 8 * t ^ 2 + 15 * u + 7 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 1)` of the box `S3B1`: a product of simple factors and a polynomial
with 26 terms and no negative coefficient. -/
theorem s3b1_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) * (u + t) ^ 2 * (u + t + 1) ^ 2 * (64 * u ^ 6 + 208 * u ^ 5 * t
      + 252 * u ^ 4 * t ^ 2 + 138 * u ^ 3 * t ^ 3 + 32 * u ^ 2 * t ^ 4 + 2 * u * t ^ 5 + 240 * u ^ 5
      + 656 * u ^ 4 * t + 650 * u ^ 3 * t ^ 2 + 280 * u ^ 2 * t ^ 3 + 48 * u * t ^ 4 + 2 * t ^ 5
      + 336 * u ^ 4 + 748 * u ^ 3 * t + 572 * u ^ 2 * t ^ 2 + 172 * u * t ^ 3 + 16 * t ^ 4
      + 220 * u ^ 3 + 380 * u ^ 2 * t + 202 * u * t ^ 2 + 32 * t ^ 3 + 68 * u ^ 2 + 84 * u * t
      + 24 * t ^ 2 + 8 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 2)` of the box `S3B1`: a product of simple factors and a polynomial
with 32 terms and no negative coefficient. -/
theorem s3b1_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 2 * (u + t + 1) ^ 2 * (96 * u ^ 7 + 336 * u ^ 6 * t
      + 448 * u ^ 5 * t ^ 2 + 280 * u ^ 4 * t ^ 3 + 80 * u ^ 3 * t ^ 4 + 8 * u ^ 2 * t ^ 5
      + 456 * u ^ 6 + 1368 * u ^ 5 * t + 1534 * u ^ 4 * t ^ 2 + 788 * u ^ 3 * t ^ 3
      + 180 * u ^ 2 * t ^ 4 + 14 * u * t ^ 5 + 864 * u ^ 5 + 2160 * u ^ 4 * t + 1956 * u ^ 3 * t ^ 2
      + 774 * u ^ 2 * t ^ 3 + 126 * u * t ^ 4 + 6 * t ^ 5 + 834 * u ^ 4 + 1668 * u ^ 3 * t
      + 1144 * u ^ 2 * t ^ 2 + 310 * u * t ^ 3 + 27 * t ^ 4 + 432 * u ^ 3 + 648 * u ^ 2 * t
      + 300 * u * t ^ 2 + 42 * t ^ 3 + 114 * u ^ 2 + 114 * u * t + 27 * t ^ 2 + 12 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 3)` of the box `S3B1`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b1_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 2 * (u + t + 1) ^ 3 * (64 * u ^ 6 + 176 * u ^ 5 * t
      + 172 * u ^ 4 * t ^ 2 + 70 * u ^ 3 * t ^ 3 + 10 * u ^ 2 * t ^ 4 + 240 * u ^ 5
      + 544 * u ^ 4 * t + 426 * u ^ 3 * t ^ 2 + 134 * u ^ 2 * t ^ 3 + 14 * u * t ^ 4 + 336 * u ^ 4
      + 596 * u ^ 3 * t + 344 * u ^ 2 * t ^ 2 + 72 * u * t ^ 3 + 4 * t ^ 4 + 220 * u ^ 3
      + 280 * u ^ 2 * t + 102 * u * t ^ 2 + 10 * t ^ 3 + 68 * u ^ 2 + 52 * u * t + 8 * t ^ 2 + 8 * u
      + 2 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 4)` of the box `S3B1`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s3b1_c44 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 4 * (16 * u ^ 4 + 32 * u ^ 3 * t
      + 20 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 44 * u ^ 3 + 68 * u ^ 2 * t + 31 * u * t ^ 2
      + 4 * t ^ 3 + 40 * u ^ 2 + 42 * u * t + 10 * t ^ 2 + 15 * u + 8 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- **The box `B1` of the sheet `S3`:** `x = u + t`, `y = u`, `0 ≤ y μ ≤ t` and
`0 ≤ x ν ≤ y + 1`. -/
theorem gamS3_box1 {u t mu nu : ℝ} (hu : 0 < u) (ht0 : 0 < t) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (h1 : mu * u ≤ t) (h2 : nu * (u + t) ≤ u + 1) : 0 ≤ gamS3 (u + t) u mu nu := by
  have ht : 0 ≤ t := ht0.le
  exact nonneg_bb (add_pos hu ht0) (by linarith only [hu]) (mul_nonneg hnu (add_pos hu ht0).le) h2
    hu ht0 (mul_nonneg hmu hu.le) h1
    (s3b1_c00 hu.le ht) (s3b1_c01 hu.le ht) (s3b1_c02 hu.le ht) (s3b1_c03 hu.le ht)
    (s3b1_c04 hu.le ht) (s3b1_c10 hu.le ht) (s3b1_c11 hu.le ht) (s3b1_c12 hu.le ht)
    (s3b1_c13 hu.le ht) (s3b1_c14 hu.le ht) (s3b1_c20 hu.le ht) (s3b1_c21 hu.le ht)
    (s3b1_c22 hu.le ht) (s3b1_c23 hu.le ht) (s3b1_c24 hu.le ht) (s3b1_c30 hu.le ht)
    (s3b1_c31 hu.le ht) (s3b1_c32 hu.le ht) (s3b1_c33 hu.le ht) (s3b1_c34 hu.le ht)
    (s3b1_c40 hu.le ht) (s3b1_c41 hu.le ht) (s3b1_c42 hu.le ht) (s3b1_c43 hu.le ht)
    (s3b1_c44 hu.le ht)

/-! ## The box `B2` -/

/-- The coefficient `(0, 0)` of the box `S3B2`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s3b2_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (4 * u ^ 4 + 14 * u ^ 3 * t
      + 14 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 8 * u ^ 3 + 24 * u ^ 2 * t + 19 * u * t ^ 2 + 4 * t ^ 3
      + 4 * u ^ 2 + 10 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 1)` of the box `S3B2`: a product of simple factors and a polynomial
with 9 terms and no negative coefficient. -/
theorem s3b2_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 4 * (u + t + 1) ^ 3 * (10 * u ^ 4 + 20 * u ^ 3 * t
      + 10 * u ^ 2 * t ^ 2 + 32 * u ^ 3 + 60 * u ^ 2 * t + 26 * u * t ^ 2 + 22 * u ^ 2 + 42 * u * t
      + 16 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 2)` of the box `S3B2`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b2_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (12 * u ^ 6 + 36 * u ^ 5 * t
      + 36 * u ^ 4 * t ^ 2 + 12 * u ^ 3 * t ^ 3 + 71 * u ^ 5 + 186 * u ^ 4 * t + 161 * u ^ 3 * t ^ 2
      + 46 * u ^ 2 * t ^ 3 + 152 * u ^ 4 + 342 * u ^ 3 * t + 250 * u ^ 2 * t ^ 2 + 58 * u * t ^ 3
      + 139 * u ^ 3 + 262 * u ^ 2 * t + 150 * u * t ^ 2 + 24 * t ^ 3 + 46 * u ^ 2 + 70 * u * t
      + 24 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 3)` of the box `S3B2`: a product of simple factors and a polynomial
with 12 terms and no negative coefficient. -/
theorem s3b2_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) * (u + t) ^ 4 * (u + t + 1) ^ 3 * (8 * u ^ 5 + 16 * u ^ 4 * t
      + 8 * u ^ 3 * t ^ 2 + 44 * u ^ 4 + 74 * u ^ 3 * t + 30 * u ^ 2 * t ^ 2 + 78 * u ^ 3
      + 110 * u ^ 2 * t + 38 * u * t ^ 2 + 44 * u ^ 2 + 54 * u * t + 16 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 4)` of the box `S3B2`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b2_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (2 * u ^ 6 + 6 * u ^ 5 * t
      + 6 * u ^ 4 * t ^ 2 + 2 * u ^ 3 * t ^ 3 + 15 * u ^ 5 + 38 * u ^ 4 * t + 31 * u ^ 3 * t ^ 2
      + 8 * u ^ 2 * t ^ 3 + 40 * u ^ 4 + 82 * u ^ 3 * t + 52 * u ^ 2 * t ^ 2 + 10 * u * t ^ 3
      + 44 * u ^ 3 + 68 * u ^ 2 * t + 31 * u * t ^ 2 + 4 * t ^ 3 + 16 * u ^ 2 + 16 * u * t
      + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 0)` of the box `S3B2`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s3b2_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (22 * u ^ 5 + 92 * u ^ 4 * t
      + 132 * u ^ 3 * t ^ 2 + 78 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 54 * u ^ 4 + 200 * u ^ 3 * t
      + 242 * u ^ 2 * t ^ 2 + 112 * u * t ^ 3 + 16 * t ^ 4 + 42 * u ^ 3 + 134 * u ^ 2 * t
      + 120 * u * t ^ 2 + 30 * t ^ 3 + 10 * u ^ 2 + 26 * u * t + 14 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 1)` of the box `S3B2`: a product of simple factors and a polynomial
with 22 terms and no negative coefficient. -/
theorem s3b2_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (42 * u ^ 6 + 166 * u ^ 5 * t
      + 242 * u ^ 4 * t ^ 2 + 154 * u ^ 3 * t ^ 3 + 36 * u ^ 2 * t ^ 4 + 202 * u ^ 5
      + 726 * u ^ 4 * t + 936 * u ^ 3 * t ^ 2 + 508 * u ^ 2 * t ^ 3 + 96 * u * t ^ 4 + 320 * u ^ 4
      + 1024 * u ^ 3 * t + 1114 * u ^ 2 * t ^ 2 + 470 * u * t ^ 3 + 60 * t ^ 4 + 202 * u ^ 3
      + 560 * u ^ 2 * t + 460 * u * t ^ 2 + 108 * t ^ 3 + 42 * u ^ 2 + 96 * u * t + 48 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 2)` of the box `S3B2`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s3b2_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (42 * u ^ 7 + 166 * u ^ 6 * t
      + 244 * u ^ 5 * t ^ 2 + 158 * u ^ 4 * t ^ 3 + 38 * u ^ 3 * t ^ 4 + 272 * u ^ 6
      + 974 * u ^ 5 * t + 1282 * u ^ 4 * t ^ 2 + 732 * u ^ 3 * t ^ 3 + 152 * u ^ 2 * t ^ 4
      + 662 * u ^ 5 + 2122 * u ^ 4 * t + 2448 * u ^ 3 * t ^ 2 + 1186 * u ^ 2 * t ^ 3
      + 198 * u * t ^ 4 + 744 * u ^ 4 + 2098 * u ^ 3 * t + 2028 * u ^ 2 * t ^ 2 + 760 * u * t ^ 3
      + 84 * t ^ 4 + 380 * u ^ 3 + 918 * u ^ 2 * t + 674 * u * t ^ 2 + 144 * t ^ 3 + 68 * u ^ 2
      + 134 * u * t + 60 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 3)` of the box `S3B2`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s3b2_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) * (u + t) ^ 4 * (u + t + 1) ^ 2 * (26 * u ^ 6 + 76 * u ^ 5 * t
      + 74 * u ^ 4 * t ^ 2 + 24 * u ^ 3 * t ^ 3 + 180 * u ^ 5 + 450 * u ^ 4 * t
      + 362 * u ^ 3 * t ^ 2 + 92 * u ^ 2 * t ^ 3 + 466 * u ^ 4 + 964 * u ^ 3 * t
      + 618 * u ^ 2 * t ^ 2 + 120 * u * t ^ 3 + 554 * u ^ 3 + 896 * u ^ 2 * t + 422 * u * t ^ 2
      + 52 * t ^ 3 + 294 * u ^ 2 + 332 * u * t + 84 * t ^ 2 + 52 * u + 32 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 4)` of the box `S3B2`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s3b2_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (6 * u ^ 7 + 24 * u ^ 6 * t
      + 36 * u ^ 5 * t ^ 2 + 24 * u ^ 4 * t ^ 3 + 6 * u ^ 3 * t ^ 4 + 48 * u ^ 6 + 168 * u ^ 5 * t
      + 216 * u ^ 4 * t ^ 2 + 120 * u ^ 3 * t ^ 3 + 24 * u ^ 2 * t ^ 4 + 140 * u ^ 5
      + 418 * u ^ 4 * t + 446 * u ^ 3 * t ^ 2 + 198 * u ^ 2 * t ^ 3 + 30 * u * t ^ 4 + 180 * u ^ 4
      + 440 * u ^ 3 * t + 368 * u ^ 2 * t ^ 2 + 120 * u * t ^ 3 + 12 * t ^ 4 + 96 * u ^ 3
      + 178 * u ^ 2 * t + 102 * u * t ^ 2 + 18 * t ^ 3 + 16 * u ^ 2 + 20 * u * t + 6 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 0)` of the box `S3B2`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b2_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 2 * (46 * u ^ 6 + 222 * u ^ 5 * t
      + 408 * u ^ 4 * t ^ 2 + 358 * u ^ 3 * t ^ 3 + 150 * u ^ 2 * t ^ 4 + 24 * u * t ^ 5
      + 139 * u ^ 5 + 602 * u ^ 4 * t + 958 * u ^ 3 * t ^ 2 + 692 * u ^ 2 * t ^ 3 + 222 * u * t ^ 4
      + 24 * t ^ 5 + 152 * u ^ 4 + 574 * u ^ 3 * t + 740 * u ^ 2 * t ^ 2 + 382 * u * t ^ 3
      + 66 * t ^ 4 + 71 * u ^ 3 + 224 * u ^ 2 * t + 214 * u * t ^ 2 + 60 * t ^ 3 + 12 * u ^ 2
      + 30 * u * t + 18 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 1)` of the box `S3B2`: a product of simple factors and a polynomial
with 30 terms and no negative coefficient. -/
theorem s3b2_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 2 * (68 * u ^ 7 + 330 * u ^ 6 * t
      + 628 * u ^ 5 * t ^ 2 + 586 * u ^ 4 * t ^ 3 + 268 * u ^ 3 * t ^ 4 + 48 * u ^ 2 * t ^ 5
      + 380 * u ^ 6 + 1694 * u ^ 5 * t + 2896 * u ^ 4 * t ^ 2 + 2364 * u ^ 3 * t ^ 3
      + 914 * u ^ 2 * t ^ 4 + 132 * u * t ^ 5 + 744 * u ^ 5 + 2990 * u ^ 4 * t
      + 4436 * u ^ 3 * t ^ 2 + 2984 * u ^ 2 * t ^ 3 + 880 * u * t ^ 4 + 84 * t ^ 5 + 662 * u ^ 4
      + 2336 * u ^ 3 * t + 2830 * u ^ 2 * t ^ 2 + 1376 * u * t ^ 3 + 222 * t ^ 4 + 272 * u ^ 3
      + 810 * u ^ 2 * t + 730 * u * t ^ 2 + 194 * t ^ 3 + 42 * u ^ 2 + 100 * u * t + 56 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 2)` of the box `S3B2`: a product of simple factors and a polynomial
with 36 terms and no negative coefficient. -/
theorem s3b2_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 2 * (52 * u ^ 8 + 254 * u ^ 7 * t
      + 492 * u ^ 6 * t ^ 2 + 472 * u ^ 5 * t ^ 3 + 224 * u ^ 4 * t ^ 4 + 42 * u ^ 3 * t ^ 5
      + 381 * u ^ 7 + 1722 * u ^ 6 * t + 3048 * u ^ 5 * t ^ 2 + 2634 * u ^ 4 * t ^ 3
      + 1107 * u ^ 3 * t ^ 4 + 180 * u ^ 2 * t ^ 5 + 1082 * u ^ 6 + 4474 * u ^ 5 * t
      + 7096 * u ^ 4 * t ^ 2 + 5354 * u ^ 3 * t ^ 3 + 1896 * u ^ 2 * t ^ 4 + 246 * u * t ^ 5
      + 1506 * u ^ 5 + 5604 * u ^ 4 * t + 7706 * u ^ 3 * t ^ 2 + 4790 * u ^ 2 * t ^ 3
      + 1289 * u * t ^ 4 + 108 * t ^ 5 + 1082 * u ^ 4 + 3538 * u ^ 3 * t + 3988 * u ^ 2 * t ^ 2
      + 1808 * u * t ^ 3 + 270 * t ^ 4 + 381 * u ^ 3 + 1056 * u ^ 2 * t + 888 * u * t ^ 2
      + 222 * t ^ 3 + 52 * u ^ 2 + 116 * u * t + 60 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 3)` of the box `S3B2`: a product of simple factors and a polynomial
with 36 terms and no negative coefficient. -/
theorem s3b2_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) * (u + t) ^ 2 * (u + t + 1) ^ 2 * (28 * u ^ 8 + 136 * u ^ 7 * t
      + 264 * u ^ 6 * t ^ 2 + 256 * u ^ 5 * t ^ 3 + 124 * u ^ 4 * t ^ 4 + 24 * u ^ 3 * t ^ 5
      + 210 * u ^ 7 + 930 * u ^ 6 * t + 1626 * u ^ 5 * t ^ 2 + 1398 * u ^ 4 * t ^ 3
      + 588 * u ^ 3 * t ^ 4 + 96 * u ^ 2 * t ^ 5 + 610 * u ^ 6 + 2438 * u ^ 5 * t
      + 3784 * u ^ 4 * t ^ 2 + 2826 * u ^ 3 * t ^ 3 + 1002 * u ^ 2 * t ^ 4 + 132 * u * t ^ 5
      + 864 * u ^ 5 + 3064 * u ^ 4 * t + 4098 * u ^ 3 * t ^ 2 + 2526 * u ^ 2 * t ^ 3
      + 688 * u * t ^ 4 + 60 * t ^ 5 + 618 * u ^ 4 + 1890 * u ^ 3 * t + 2046 * u ^ 2 * t ^ 2
      + 914 * u * t ^ 3 + 138 * t ^ 4 + 208 * u ^ 3 + 528 * u ^ 2 * t + 418 * u * t ^ 2
      + 102 * t ^ 3 + 26 * u ^ 2 + 52 * u * t + 24 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 4)` of the box `S3B2`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b2_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (6 * u ^ 7 + 24 * u ^ 6 * t
      + 36 * u ^ 5 * t ^ 2 + 24 * u ^ 4 * t ^ 3 + 6 * u ^ 3 * t ^ 4 + 51 * u ^ 6 + 177 * u ^ 5 * t
      + 225 * u ^ 4 * t ^ 2 + 123 * u ^ 3 * t ^ 3 + 24 * u ^ 2 * t ^ 4 + 162 * u ^ 5
      + 474 * u ^ 4 * t + 492 * u ^ 3 * t ^ 2 + 210 * u ^ 2 * t ^ 3 + 30 * u * t ^ 4 + 238 * u ^ 4
      + 560 * u ^ 3 * t + 445 * u ^ 2 * t ^ 2 + 135 * u * t ^ 3 + 12 * t ^ 4 + 162 * u ^ 3
      + 282 * u ^ 2 * t + 150 * u * t ^ 2 + 24 * t ^ 3 + 46 * u ^ 2 + 52 * u * t + 14 * t ^ 2
      + 4 * u + 2 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 0)` of the box `S3B2`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b2_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 3 * (44 * u ^ 5 + 150 * u ^ 4 * t
      + 180 * u ^ 3 * t ^ 2 + 90 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 122 * u ^ 4 + 366 * u ^ 3 * t
      + 360 * u ^ 2 * t ^ 2 + 136 * u * t ^ 3 + 16 * t ^ 4 + 122 * u ^ 3 + 298 * u ^ 2 * t
      + 208 * u * t ^ 2 + 42 * t ^ 3 + 52 * u ^ 2 + 96 * u * t + 36 * t ^ 2 + 8 * u + 10 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 1)` of the box `S3B2`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b2_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 3 * (52 * u ^ 6 + 188 * u ^ 5 * t
      + 246 * u ^ 4 * t ^ 2 + 138 * u ^ 3 * t ^ 3 + 28 * u ^ 2 * t ^ 4 + 294 * u ^ 5
      + 952 * u ^ 4 * t + 1076 * u ^ 3 * t ^ 2 + 500 * u ^ 2 * t ^ 3 + 80 * u * t ^ 4 + 554 * u ^ 4
      + 1562 * u ^ 3 * t + 1440 * u ^ 2 * t ^ 2 + 502 * u * t ^ 3 + 52 * t ^ 4 + 466 * u ^ 3
      + 1072 * u ^ 2 * t + 704 * u * t ^ 2 + 132 * t ^ 3 + 180 * u ^ 2 + 312 * u * t + 110 * t ^ 2
      + 26 * u + 30 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 2)` of the box `S3B2`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b2_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 3 * (26 * u ^ 7 + 98 * u ^ 6 * t
      + 136 * u ^ 5 * t ^ 2 + 82 * u ^ 4 * t ^ 3 + 18 * u ^ 3 * t ^ 4 + 208 * u ^ 6
      + 716 * u ^ 5 * t + 888 * u ^ 4 * t ^ 2 + 468 * u ^ 3 * t ^ 3 + 88 * u ^ 2 * t ^ 4
      + 618 * u ^ 5 + 1902 * u ^ 4 * t + 2034 * u ^ 3 * t ^ 2 + 886 * u ^ 2 * t ^ 3
      + 130 * u * t ^ 4 + 864 * u ^ 4 + 2298 * u ^ 3 * t + 1996 * u ^ 2 * t ^ 2 + 648 * u * t ^ 3
      + 60 * t ^ 4 + 610 * u ^ 3 + 1322 * u ^ 2 * t + 820 * u * t ^ 2 + 144 * t ^ 3 + 210 * u ^ 2
      + 342 * u * t + 114 * t ^ 2 + 28 * u + 30 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 3)` of the box `S3B2`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b2_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) * (u + t) ^ 2 * (u + t + 1) ^ 3 * (10 * u ^ 7 + 38 * u ^ 6 * t
      + 54 * u ^ 5 * t ^ 2 + 34 * u ^ 4 * t ^ 3 + 8 * u ^ 3 * t ^ 4 + 76 * u ^ 6 + 262 * u ^ 5 * t
      + 332 * u ^ 4 * t ^ 2 + 182 * u ^ 3 * t ^ 3 + 36 * u ^ 2 * t ^ 4 + 224 * u ^ 5
      + 694 * u ^ 4 * t + 768 * u ^ 3 * t ^ 2 + 354 * u ^ 2 * t ^ 3 + 56 * u * t ^ 4 + 318 * u ^ 4
      + 860 * u ^ 3 * t + 784 * u ^ 2 * t ^ 2 + 274 * u * t ^ 3 + 28 * t ^ 4 + 224 * u ^ 3
      + 490 * u ^ 2 * t + 318 * u * t ^ 2 + 60 * t ^ 3 + 76 * u ^ 2 + 122 * u * t + 42 * t ^ 2
      + 10 * u + 10 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 4)` of the box `S3B2`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s3b2_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 3 * (2 * u ^ 6 + 6 * u ^ 5 * t
      + 6 * u ^ 4 * t ^ 2 + 2 * u ^ 3 * t ^ 3 + 16 * u ^ 5 + 40 * u ^ 4 * t + 32 * u ^ 3 * t ^ 2
      + 8 * u ^ 2 * t ^ 3 + 46 * u ^ 4 + 92 * u ^ 3 * t + 56 * u ^ 2 * t ^ 2 + 10 * u * t ^ 3
      + 56 * u ^ 3 + 84 * u ^ 2 * t + 36 * u * t ^ 2 + 4 * t ^ 3 + 26 * u ^ 2 + 26 * u * t
      + 6 * t ^ 2 + 4 * u + 2 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 0)` of the box `S3B2`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s3b2_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern0 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 4 * (16 * u ^ 4 + 32 * u ^ 3 * t
      + 20 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 44 * u ^ 3 + 68 * u ^ 2 * t + 31 * u * t ^ 2
      + 4 * t ^ 3 + 40 * u ^ 2 + 42 * u * t + 10 * t ^ 2 + 15 * u + 8 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 1)` of the box `S3B2`: a product of simple factors and a polynomial
with 18 terms and no negative coefficient. -/
theorem s3b2_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern1 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 4 * (16 * u ^ 5 + 36 * u ^ 4 * t
      + 26 * u ^ 3 * t ^ 2 + 6 * u ^ 2 * t ^ 3 + 96 * u ^ 4 + 178 * u ^ 3 * t + 102 * u ^ 2 * t ^ 2
      + 18 * u * t ^ 3 + 180 * u ^ 3 + 260 * u ^ 2 * t + 108 * u * t ^ 2 + 12 * t ^ 3 + 140 * u ^ 2
      + 138 * u * t + 30 * t ^ 2 + 48 * u + 24 * t + 6)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 2)` of the box `S3B2`: a product of simple factors and a polynomial
with 22 terms and no negative coefficient. -/
theorem s3b2_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern2 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + t) ^ 2 * (u + t + 1) ^ 4 * (4 * u ^ 6 + 10 * u ^ 5 * t
      + 8 * u ^ 4 * t ^ 2 + 2 * u ^ 3 * t ^ 3 + 46 * u ^ 5 + 98 * u ^ 4 * t + 66 * u ^ 3 * t ^ 2
      + 14 * u ^ 2 * t ^ 3 + 162 * u ^ 4 + 282 * u ^ 3 * t + 150 * u ^ 2 * t ^ 2 + 24 * u * t ^ 3
      + 238 * u ^ 3 + 322 * u ^ 2 * t + 123 * u * t ^ 2 + 12 * t ^ 3 + 162 * u ^ 2 + 150 * u * t
      + 30 * t ^ 2 + 51 * u + 24 * t + 6)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 3)` of the box `S3B2`: a product of simple factors and a polynomial
with 18 terms and no negative coefficient. -/
theorem s3b2_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern3 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (show (0 : ℝ) ≤ u ^ 5 * (u + 1) * (u + t) ^ 2 * (u + t + 1) ^ 4 * (4 * u ^ 5 + 10 * u ^ 4 * t
      + 8 * u ^ 3 * t ^ 2 + 2 * u ^ 2 * t ^ 3 + 26 * u ^ 4 + 52 * u ^ 3 * t + 32 * u ^ 2 * t ^ 2
      + 6 * u * t ^ 3 + 56 * u ^ 3 + 84 * u ^ 2 * t + 36 * u * t ^ 2 + 4 * t ^ 3 + 46 * u ^ 2
      + 46 * u * t + 10 * t ^ 2 + 16 * u + 8 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 4)` of the box `S3B2` is zero. -/
theorem s3b2_c44 (u t : ℝ) :
    0 ≤ cf bern4 bern4 (gS3 (u + t) u) (u + t) 0 (u + 1) u t ((u + t) * (u + 1)) :=
  (le_refl (0 : ℝ)).trans_eq (by
    simp only [cf, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- **The box `B2` of the sheet `S3`:** `x = u + t`, `y = u`, `t ≤ y μ ≤ x (y + 1)` and
`0 ≤ x ν ≤ y + 1`. -/
theorem gamS3_box2 {u t mu nu : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hnu : 0 ≤ nu)
    (h1 : t ≤ mu * u) (h1' : mu * u ≤ (u + t) * (u + 1)) (h2 : nu * (u + t) ≤ u + 1) :
    0 ≤ gamS3 (u + t) u mu nu := by
  have hx : 0 < u + t := by linarith only [hu, ht]
  have hw : t < (u + t) * (u + 1) := by nlinarith only [mul_pos hu hu, mul_nonneg hu.le ht, hu]
  exact nonneg_bb hx (by linarith only [hu]) (mul_nonneg hnu hx.le) h2 hu hw h1 h1'
    (s3b2_c00 hu.le ht) (s3b2_c01 hu.le ht) (s3b2_c02 hu.le ht) (s3b2_c03 hu.le ht)
    (s3b2_c04 hu.le ht) (s3b2_c10 hu.le ht) (s3b2_c11 hu.le ht) (s3b2_c12 hu.le ht)
    (s3b2_c13 hu.le ht) (s3b2_c14 hu.le ht) (s3b2_c20 hu.le ht) (s3b2_c21 hu.le ht)
    (s3b2_c22 hu.le ht) (s3b2_c23 hu.le ht) (s3b2_c24 hu.le ht) (s3b2_c30 hu.le ht)
    (s3b2_c31 hu.le ht) (s3b2_c32 hu.le ht) (s3b2_c33 hu.le ht) (s3b2_c34 hu.le ht)
    (s3b2_c40 hu.le ht) (s3b2_c41 hu.le ht) (s3b2_c42 hu.le ht) (s3b2_c43 hu.le ht) (s3b2_c44 u t)

/-! ## The box `B3` -/

/-- The coefficient `(0, 0)` of the box `S3B3`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s3b3_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern0 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (4 * u ^ 5 + 8 * u ^ 4 * t
      + 10 * u ^ 3 * t ^ 2 + 8 * u ^ 2 * t ^ 3 + 2 * u * t ^ 4 + 8 * u ^ 4 + 16 * u ^ 3 * t
      + 24 * u ^ 2 * t ^ 2 + 16 * u * t ^ 3 + 3 * t ^ 4 + 4 * u ^ 3 + 8 * u ^ 2 * t + 10 * u * t ^ 2
      + 4 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 1)` of the box `S3B3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b3_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern1 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (10 * u ^ 6 + 34 * u ^ 5 * t
      + 48 * u ^ 4 * t ^ 2 + 32 * u ^ 3 * t ^ 3 + 8 * u ^ 2 * t ^ 4 + 42 * u ^ 5 + 122 * u ^ 4 * t
      + 160 * u ^ 3 * t ^ 2 + 98 * u ^ 2 * t ^ 3 + 20 * u * t ^ 4 + 54 * u ^ 4 + 138 * u ^ 3 * t
      + 170 * u ^ 2 * t ^ 2 + 86 * u * t ^ 3 + 12 * t ^ 4 + 22 * u ^ 3 + 50 * u ^ 2 * t
      + 50 * u * t ^ 2 + 16 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 2)` of the box `S3B3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b3_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern2 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (12 * u ^ 7 + 48 * u ^ 6 * t
      + 72 * u ^ 5 * t ^ 2 + 48 * u ^ 4 * t ^ 3 + 12 * u ^ 3 * t ^ 4 + 71 * u ^ 6 + 254 * u ^ 5 * t
      + 341 * u ^ 4 * t ^ 2 + 200 * u ^ 3 * t ^ 3 + 42 * u ^ 2 * t ^ 4 + 152 * u ^ 5
      + 480 * u ^ 4 * t + 574 * u ^ 3 * t ^ 2 + 290 * u ^ 2 * t ^ 3 + 48 * u * t ^ 4 + 139 * u ^ 4
      + 382 * u ^ 3 * t + 399 * u ^ 2 * t ^ 2 + 162 * u * t ^ 3 + 18 * t ^ 4 + 46 * u ^ 3
      + 108 * u ^ 2 * t + 90 * u * t ^ 2 + 24 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 3)` of the box `S3B3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b3_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern3 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) * (u + t) ^ 5 * (u + t + 1) ^ 2 * (8 * u ^ 6 + 24 * u ^ 5 * t
      + 24 * u ^ 4 * t ^ 2 + 8 * u ^ 3 * t ^ 3 + 52 * u ^ 5 + 134 * u ^ 4 * t + 110 * u ^ 3 * t ^ 2
      + 28 * u ^ 2 * t ^ 3 + 122 * u ^ 4 + 264 * u ^ 3 * t + 172 * u ^ 2 * t ^ 2 + 32 * u * t ^ 3
      + 122 * u ^ 3 + 212 * u ^ 2 * t + 102 * u * t ^ 2 + 12 * t ^ 3 + 44 * u ^ 2 + 54 * u * t
      + 16 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 4)` of the box `S3B3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b3_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern4 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 5 * (u + t + 1) ^ 2 * (2 * u ^ 6 + 6 * u ^ 5 * t
      + 6 * u ^ 4 * t ^ 2 + 2 * u ^ 3 * t ^ 3 + 15 * u ^ 5 + 37 * u ^ 4 * t + 29 * u ^ 3 * t ^ 2
      + 7 * u ^ 2 * t ^ 3 + 40 * u ^ 4 + 78 * u ^ 3 * t + 46 * u ^ 2 * t ^ 2 + 8 * u * t ^ 3
      + 44 * u ^ 3 + 64 * u ^ 2 * t + 27 * u * t ^ 2 + 3 * t ^ 3 + 16 * u ^ 2 + 16 * u * t
      + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 0)` of the box `S3B3`: a product of simple factors and a polynomial
with 12 terms and no negative coefficient. -/
theorem s3b3_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern0 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 5 * (u + t + 1) ^ 2 * (16 * u ^ 5 + 22 * u ^ 4 * t
      + 18 * u ^ 3 * t ^ 2 + 6 * u ^ 2 * t ^ 3 + 32 * u ^ 4 + 48 * u ^ 3 * t + 46 * u ^ 2 * t ^ 2
      + 12 * u * t ^ 3 + 16 * u ^ 3 + 26 * u ^ 2 * t + 20 * u * t ^ 2 + 2 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 1)` of the box `S3B3`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b3_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern1 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 4 * (u + t + 1) * (40 * u ^ 8 + 178 * u ^ 7 * t
      + 320 * u ^ 6 * t ^ 2 + 292 * u ^ 5 * t ^ 3 + 136 * u ^ 4 * t ^ 4 + 26 * u ^ 3 * t ^ 5
      + 208 * u ^ 7 + 826 * u ^ 6 * t + 1332 * u ^ 5 * t ^ 2 + 1090 * u ^ 4 * t ^ 3
      + 448 * u ^ 3 * t ^ 4 + 72 * u ^ 2 * t ^ 5 + 384 * u ^ 6 + 1360 * u ^ 5 * t
      + 1960 * u ^ 4 * t ^ 2 + 1408 * u ^ 3 * t ^ 3 + 480 * u ^ 2 * t ^ 4 + 56 * u * t ^ 5
      + 304 * u ^ 5 + 954 * u ^ 4 * t + 1188 * u ^ 3 * t ^ 2 + 690 * u ^ 2 * t ^ 3 + 160 * u * t ^ 4
      + 8 * t ^ 5 + 88 * u ^ 4 + 242 * u ^ 3 * t + 240 * u ^ 2 * t ^ 2 + 96 * u * t ^ 3 + 8 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 2)` of the box `S3B3`: a product of simple factors and a polynomial
with 35 terms and no negative coefficient. -/
theorem s3b3_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern2 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 4 * (u + t + 1) * (48 * u ^ 9 + 234 * u ^ 8 * t
      + 452 * u ^ 7 * t ^ 2 + 434 * u ^ 6 * t ^ 3 + 208 * u ^ 5 * t ^ 4 + 40 * u ^ 4 * t ^ 5
      + 332 * u ^ 8 + 1480 * u ^ 7 * t + 2578 * u ^ 6 * t ^ 2 + 2196 * u ^ 5 * t ^ 3
      + 914 * u ^ 4 * t ^ 4 + 148 * u ^ 3 * t ^ 5 + 892 * u ^ 7 + 3598 * u ^ 6 * t
      + 5584 * u ^ 5 * t ^ 2 + 4156 * u ^ 4 * t ^ 3 + 1468 * u ^ 3 * t ^ 4 + 192 * u ^ 2 * t ^ 5
      + 1164 * u ^ 6 + 4192 * u ^ 5 * t + 5688 * u ^ 4 * t ^ 2 + 3588 * u ^ 3 * t ^ 3
      + 1018 * u ^ 2 * t ^ 4 + 96 * u * t ^ 5 + 740 * u ^ 5 + 2340 * u ^ 4 * t
      + 2680 * u ^ 3 * t ^ 2 + 1342 * u ^ 2 * t ^ 3 + 264 * u * t ^ 4 + 12 * t ^ 5 + 184 * u ^ 4
      + 500 * u ^ 3 * t + 450 * u ^ 2 * t ^ 2 + 156 * u * t ^ 3 + 12 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 3)` of the box `S3B3`: a product of simple factors and a polynomial
with 35 terms and no negative coefficient. -/
theorem s3b3_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern3 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 4 * (u + t + 1) * (32 * u ^ 9 + 154 * u ^ 8 * t
      + 296 * u ^ 7 * t ^ 2 + 284 * u ^ 6 * t ^ 3 + 136 * u ^ 5 * t ^ 4 + 26 * u ^ 4 * t ^ 5
      + 240 * u ^ 8 + 1052 * u ^ 7 * t + 1810 * u ^ 6 * t ^ 2 + 1522 * u ^ 5 * t ^ 3
      + 622 * u ^ 4 * t ^ 4 + 98 * u ^ 3 * t ^ 5 + 696 * u ^ 7 + 2754 * u ^ 6 * t
      + 4180 * u ^ 5 * t ^ 2 + 3018 * u ^ 4 * t ^ 3 + 1024 * u ^ 3 * t ^ 4 + 128 * u ^ 2 * t ^ 5
      + 976 * u ^ 6 + 3434 * u ^ 5 * t + 4486 * u ^ 4 * t ^ 2 + 2684 * u ^ 3 * t ^ 3
      + 716 * u ^ 2 * t ^ 4 + 64 * u * t ^ 5 + 664 * u ^ 5 + 2022 * u ^ 4 * t + 2176 * u ^ 3 * t ^ 2
      + 1006 * u ^ 2 * t ^ 3 + 184 * u * t ^ 4 + 8 * t ^ 5 + 176 * u ^ 4 + 444 * u ^ 3 * t
      + 364 * u ^ 2 * t ^ 2 + 112 * u * t ^ 3 + 8 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 4)` of the box `S3B3`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b3_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern4 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (u + t + 1) * (8 * u ^ 8 + 30 * u ^ 7 * t
      + 42 * u ^ 6 * t ^ 2 + 26 * u ^ 5 * t ^ 3 + 6 * u ^ 4 * t ^ 4 + 68 * u ^ 7 + 220 * u ^ 6 * t
      + 260 * u ^ 5 * t ^ 2 + 132 * u ^ 4 * t ^ 3 + 24 * u ^ 3 * t ^ 4 + 220 * u ^ 6
      + 600 * u ^ 5 * t + 582 * u ^ 4 * t ^ 2 + 234 * u ^ 3 * t ^ 3 + 32 * u ^ 2 * t ^ 4
      + 336 * u ^ 5 + 748 * u ^ 4 * t + 572 * u ^ 3 * t ^ 2 + 172 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4
      + 240 * u ^ 4 + 416 * u ^ 3 * t + 234 * u ^ 2 * t ^ 2 + 46 * u * t ^ 3 + 2 * t ^ 4
      + 64 * u ^ 3 + 80 * u ^ 2 * t + 28 * u * t ^ 2 + 2 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 0)` of the box `S3B3`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s3b3_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern0 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 5 * (24 * u ^ 7 + 90 * u ^ 6 * t + 130 * u ^ 5 * t ^ 2
      + 90 * u ^ 4 * t ^ 3 + 30 * u ^ 3 * t ^ 4 + 4 * u ^ 2 * t ^ 5 + 96 * u ^ 6 + 324 * u ^ 5 * t
      + 427 * u ^ 4 * t ^ 2 + 275 * u ^ 3 * t ^ 3 + 88 * u ^ 2 * t ^ 4 + 12 * u * t ^ 5
      + 144 * u ^ 5 + 432 * u ^ 4 * t + 500 * u ^ 3 * t ^ 2 + 270 * u ^ 2 * t ^ 3 + 64 * u * t ^ 4
      + 4 * t ^ 5 + 96 * u ^ 4 + 252 * u ^ 3 * t + 239 * u ^ 2 * t ^ 2 + 91 * u * t ^ 3 + 10 * t ^ 4
      + 24 * u ^ 3 + 54 * u ^ 2 * t + 36 * u * t ^ 2 + 6 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 1)` of the box `S3B3`: a product of simple factors and a polynomial
with 39 terms and no negative coefficient. -/
theorem s3b3_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern1 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 4 * (60 * u ^ 9 + 330 * u ^ 8 * t + 740 * u ^ 7 * t ^ 2
      + 866 * u ^ 6 * t ^ 3 + 558 * u ^ 5 * t ^ 4 + 188 * u ^ 4 * t ^ 5 + 26 * u ^ 3 * t ^ 6
      + 372 * u ^ 8 + 1872 * u ^ 7 * t + 3800 * u ^ 6 * t ^ 2 + 3970 * u ^ 5 * t ^ 3
      + 2242 * u ^ 4 * t ^ 4 + 646 * u ^ 3 * t ^ 5 + 74 * u ^ 2 * t ^ 6 + 888 * u ^ 7
      + 4062 * u ^ 6 * t + 7392 * u ^ 5 * t ^ 2 + 6790 * u ^ 4 * t ^ 3 + 3280 * u ^ 3 * t ^ 4
      + 778 * u ^ 2 * t ^ 5 + 70 * u * t ^ 6 + 1032 * u ^ 6 + 4254 * u ^ 5 * t
      + 6806 * u ^ 4 * t ^ 2 + 5302 * u ^ 3 * t ^ 3 + 2052 * u ^ 2 * t ^ 4 + 352 * u * t ^ 5
      + 18 * t ^ 6 + 588 * u ^ 5 + 2160 * u ^ 4 * t + 2936 * u ^ 3 * t ^ 2 + 1812 * u ^ 2 * t ^ 3
      + 490 * u * t ^ 4 + 44 * t ^ 5 + 132 * u ^ 4 + 426 * u ^ 3 * t + 462 * u ^ 2 * t ^ 2
      + 196 * u * t ^ 3 + 26 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 2)` of the box `S3B3`: a product of simple factors and a polynomial
with 46 terms and no negative coefficient. -/
theorem s3b3_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern2 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 4 * (72 * u ^ 10 + 414 * u ^ 9 * t + 976 * u ^ 8 * t ^ 2
      + 1208 * u ^ 7 * t ^ 3 + 828 * u ^ 6 * t ^ 4 + 298 * u ^ 5 * t ^ 5 + 44 * u ^ 4 * t ^ 6
      + 570 * u ^ 9 + 3042 * u ^ 8 * t + 6561 * u ^ 7 * t ^ 2 + 7308 * u ^ 6 * t ^ 3
      + 4419 * u ^ 5 * t ^ 4 + 1368 * u ^ 4 * t ^ 5 + 168 * u ^ 3 * t ^ 6 + 1836 * u ^ 8
      + 9018 * u ^ 7 * t + 17600 * u ^ 6 * t ^ 2 + 17394 * u ^ 5 * t ^ 3 + 9110 * u ^ 4 * t ^ 4
      + 2370 * u ^ 3 * t ^ 5 + 236 * u ^ 2 * t ^ 6 + 3084 * u ^ 7 + 13794 * u ^ 6 * t
      + 23994 * u ^ 5 * t ^ 2 + 20592 * u ^ 4 * t ^ 3 + 9056 * u ^ 3 * t ^ 4 + 1892 * u ^ 2 * t ^ 5
      + 143 * u * t ^ 6 + 2856 * u ^ 6 + 11484 * u ^ 5 * t + 17414 * u ^ 4 * t ^ 2
      + 12524 * u ^ 3 * t ^ 3 + 4364 * u ^ 2 * t ^ 4 + 660 * u * t ^ 5 + 30 * t ^ 6 + 1386 * u ^ 5
      + 4932 * u ^ 4 * t + 6297 * u ^ 3 * t ^ 2 + 3564 * u ^ 2 * t ^ 3 + 873 * u * t ^ 4
      + 72 * t ^ 5 + 276 * u ^ 4 + 852 * u ^ 3 * t + 862 * u ^ 2 * t ^ 2 + 338 * u * t ^ 3
      + 42 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 3)` of the box `S3B3`: a product of simple factors and a polynomial
with 46 terms and no negative coefficient. -/
theorem s3b3_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern3 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 4 * (48 * u ^ 10 + 270 * u ^ 9 * t
      + 628 * u ^ 8 * t ^ 2 + 772 * u ^ 7 * t ^ 3 + 528 * u ^ 6 * t ^ 4 + 190 * u ^ 5 * t ^ 5
      + 28 * u ^ 4 * t ^ 6 + 408 * u ^ 9 + 2118 * u ^ 8 * t + 4488 * u ^ 7 * t ^ 2
      + 4950 * u ^ 6 * t ^ 3 + 2982 * u ^ 5 * t ^ 4 + 924 * u ^ 4 * t ^ 5 + 114 * u ^ 3 * t ^ 6
      + 1404 * u ^ 8 + 6678 * u ^ 7 * t + 12748 * u ^ 6 * t ^ 2 + 12418 * u ^ 5 * t ^ 3
      + 6450 * u ^ 4 * t ^ 4 + 1672 * u ^ 3 * t ^ 5 + 166 * u ^ 2 * t ^ 6 + 2508 * u ^ 7
      + 10812 * u ^ 6 * t + 18282 * u ^ 5 * t ^ 2 + 15354 * u ^ 4 * t ^ 3 + 6646 * u ^ 3 * t ^ 4
      + 1372 * u ^ 2 * t ^ 5 + 102 * u * t ^ 6 + 2460 * u ^ 6 + 9456 * u ^ 5 * t
      + 13800 * u ^ 4 * t ^ 2 + 9612 * u ^ 3 * t ^ 3 + 3264 * u ^ 2 * t ^ 4 + 484 * u * t ^ 5
      + 22 * t ^ 6 + 1260 * u ^ 5 + 4218 * u ^ 4 * t + 5104 * u ^ 3 * t ^ 2 + 2758 * u ^ 2 * t ^ 3
      + 650 * u * t ^ 4 + 52 * t ^ 5 + 264 * u ^ 4 + 744 * u ^ 3 * t + 698 * u ^ 2 * t ^ 2
      + 256 * u * t ^ 3 + 30 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 4)` of the box `S3B3`: a product of simple factors and a polynomial
with 39 terms and no negative coefficient. -/
theorem s3b3_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern4 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (12 * u ^ 9 + 54 * u ^ 8 * t
      + 96 * u ^ 7 * t ^ 2 + 84 * u ^ 6 * t ^ 3 + 36 * u ^ 5 * t ^ 4 + 6 * u ^ 4 * t ^ 5
      + 114 * u ^ 8 + 456 * u ^ 7 * t + 711 * u ^ 6 * t ^ 2 + 537 * u ^ 5 * t ^ 3
      + 195 * u ^ 4 * t ^ 4 + 27 * u ^ 3 * t ^ 5 + 432 * u ^ 7 + 1512 * u ^ 6 * t
      + 2028 * u ^ 5 * t ^ 2 + 1290 * u ^ 4 * t ^ 3 + 384 * u ^ 3 * t ^ 4 + 42 * u ^ 2 * t ^ 5
      + 834 * u ^ 6 + 2502 * u ^ 5 * t + 2812 * u ^ 4 * t ^ 2 + 1454 * u ^ 3 * t ^ 3
      + 337 * u ^ 2 * t ^ 4 + 27 * u * t ^ 5 + 864 * u ^ 5 + 2160 * u ^ 4 * t + 1956 * u ^ 3 * t ^ 2
      + 774 * u ^ 2 * t ^ 3 + 126 * u * t ^ 4 + 6 * t ^ 5 + 456 * u ^ 4 + 912 * u ^ 3 * t
      + 622 * u ^ 2 * t ^ 2 + 166 * u * t ^ 3 + 14 * t ^ 4 + 96 * u ^ 3 + 144 * u ^ 2 * t
      + 64 * u * t ^ 2 + 8 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 0)` of the box `S3B3`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s3b3_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern0 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 6 * (16 * u ^ 5 + 50 * u ^ 4 * t + 48 * u ^ 3 * t ^ 2
      + 14 * u ^ 2 * t ^ 3 + 48 * u ^ 4 + 130 * u ^ 3 * t + 104 * u ^ 2 * t ^ 2 + 24 * u * t ^ 3
      + 48 * u ^ 3 + 110 * u ^ 2 * t + 62 * u * t ^ 2 + 6 * t ^ 3 + 16 * u ^ 2 + 30 * u * t
      + 6 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 1)` of the box `S3B3`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s3b3_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern1 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 5 * (40 * u ^ 7 + 182 * u ^ 6 * t
      + 308 * u ^ 5 * t ^ 2 + 238 * u ^ 4 * t ^ 3 + 80 * u ^ 3 * t ^ 4 + 8 * u ^ 2 * t ^ 5
      + 208 * u ^ 6 + 854 * u ^ 5 * t + 1262 * u ^ 4 * t ^ 2 + 812 * u ^ 3 * t ^ 3
      + 208 * u ^ 2 * t ^ 4 + 12 * u * t ^ 5 + 384 * u ^ 5 + 1400 * u ^ 4 * t + 1760 * u ^ 3 * t ^ 2
      + 902 * u ^ 2 * t ^ 3 + 162 * u * t ^ 4 + 4 * t ^ 5 + 304 * u ^ 4 + 966 * u ^ 3 * t
      + 972 * u ^ 2 * t ^ 2 + 348 * u * t ^ 3 + 32 * t ^ 4 + 88 * u ^ 3 + 238 * u ^ 2 * t
      + 166 * u * t ^ 2 + 28 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 2)` of the box `S3B3`: a product of simple factors and a polynomial
with 39 terms and no negative coefficient. -/
theorem s3b3_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern2 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 4 * (48 * u ^ 9 + 270 * u ^ 8 * t
      + 614 * u ^ 7 * t ^ 2 + 718 * u ^ 6 * t ^ 3 + 450 * u ^ 5 * t ^ 4 + 140 * u ^ 4 * t ^ 5
      + 16 * u ^ 3 * t ^ 6 + 332 * u ^ 8 + 1740 * u ^ 7 * t + 3618 * u ^ 6 * t ^ 2
      + 3782 * u ^ 5 * t ^ 3 + 2056 * u ^ 4 * t ^ 4 + 530 * u ^ 3 * t ^ 5 + 46 * u ^ 2 * t ^ 6
      + 892 * u ^ 7 + 4314 * u ^ 6 * t + 8094 * u ^ 5 * t ^ 2 + 7426 * u ^ 4 * t ^ 3
      + 3410 * u ^ 3 * t ^ 4 + 698 * u ^ 2 * t ^ 5 + 42 * u * t ^ 6 + 1164 * u ^ 6
      + 5124 * u ^ 5 * t + 8506 * u ^ 4 * t ^ 2 + 6652 * u ^ 3 * t ^ 3 + 2464 * u ^ 2 * t ^ 4
      + 368 * u * t ^ 5 + 12 * t ^ 6 + 740 * u ^ 5 + 2916 * u ^ 4 * t + 4150 * u ^ 3 * t ^ 2
      + 2618 * u ^ 2 * t ^ 3 + 706 * u * t ^ 4 + 60 * t ^ 5 + 184 * u ^ 4 + 636 * u ^ 3 * t
      + 734 * u ^ 2 * t ^ 2 + 332 * u * t ^ 3 + 48 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 3)` of the box `S3B3`: a product of simple factors and a polynomial
with 39 terms and no negative coefficient. -/
theorem s3b3_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern3 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (32 * u ^ 9 + 174 * u ^ 8 * t
      + 386 * u ^ 7 * t ^ 2 + 444 * u ^ 6 * t ^ 3 + 276 * u ^ 5 * t ^ 4 + 86 * u ^ 4 * t ^ 5
      + 10 * u ^ 3 * t ^ 6 + 240 * u ^ 8 + 1204 * u ^ 7 * t + 2428 * u ^ 6 * t ^ 2
      + 2494 * u ^ 5 * t ^ 3 + 1354 * u ^ 4 * t ^ 4 + 358 * u ^ 3 * t ^ 5 + 34 * u ^ 2 * t ^ 6
      + 696 * u ^ 7 + 3198 * u ^ 6 * t + 5788 * u ^ 5 * t ^ 2 + 5206 * u ^ 4 * t ^ 3
      + 2396 * u ^ 3 * t ^ 4 + 512 * u ^ 2 * t ^ 5 + 36 * u * t ^ 6 + 976 * u ^ 6 + 4054 * u ^ 5 * t
      + 6444 * u ^ 4 * t ^ 2 + 4910 * u ^ 3 * t ^ 3 + 1818 * u ^ 2 * t ^ 4 + 286 * u * t ^ 5
      + 12 * t ^ 6 + 664 * u ^ 5 + 2434 * u ^ 4 * t + 3272 * u ^ 3 * t ^ 2 + 1988 * u ^ 2 * t ^ 3
      + 532 * u * t ^ 4 + 48 * t ^ 5 + 176 * u ^ 4 + 548 * u ^ 3 * t + 584 * u ^ 2 * t ^ 2
      + 250 * u * t ^ 3 + 36 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 4)` of the box `S3B3`: a product of simple factors and a polynomial
with 33 terms and no negative coefficient. -/
theorem s3b3_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern4 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 5 * (8 * u ^ 8 + 34 * u ^ 7 * t
      + 56 * u ^ 6 * t ^ 2 + 44 * u ^ 5 * t ^ 3 + 16 * u ^ 4 * t ^ 4 + 2 * u ^ 3 * t ^ 5
      + 68 * u ^ 7 + 256 * u ^ 6 * t + 368 * u ^ 5 * t ^ 2 + 248 * u ^ 4 * t ^ 3
      + 76 * u ^ 3 * t ^ 4 + 8 * u ^ 2 * t ^ 5 + 220 * u ^ 6 + 720 * u ^ 5 * t + 882 * u ^ 4 * t ^ 2
      + 494 * u ^ 3 * t ^ 3 + 122 * u ^ 2 * t ^ 4 + 10 * u * t ^ 5 + 336 * u ^ 5 + 932 * u ^ 4 * t
      + 940 * u ^ 3 * t ^ 2 + 416 * u ^ 2 * t ^ 3 + 76 * u * t ^ 4 + 4 * t ^ 5 + 240 * u ^ 4
      + 544 * u ^ 3 * t + 426 * u ^ 2 * t ^ 2 + 134 * u * t ^ 3 + 14 * t ^ 4 + 64 * u ^ 3
      + 112 * u ^ 2 * t + 60 * u * t ^ 2 + 10 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 0)` of the box `S3B3`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s3b3_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern0 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 6 * (4 * u ^ 4 + 14 * u ^ 3 * t
      + 14 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 8 * u ^ 3 + 24 * u ^ 2 * t + 19 * u * t ^ 2 + 4 * t ^ 3
      + 4 * u ^ 2 + 10 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 1)` of the box `S3B3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b3_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern1 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (10 * u ^ 6 + 46 * u ^ 5 * t
      + 76 * u ^ 4 * t ^ 2 + 54 * u ^ 3 * t ^ 3 + 14 * u ^ 2 * t ^ 4 + 42 * u ^ 5 + 176 * u ^ 4 * t
      + 254 * u ^ 3 * t ^ 2 + 150 * u ^ 2 * t ^ 3 + 30 * u * t ^ 4 + 54 * u ^ 4 + 200 * u ^ 3 * t
      + 242 * u ^ 2 * t ^ 2 + 112 * u * t ^ 3 + 16 * t ^ 4 + 22 * u ^ 3 + 70 * u ^ 2 * t
      + 62 * u * t ^ 2 + 16 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 2)` of the box `S3B3`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b3_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern2 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (12 * u ^ 8 + 66 * u ^ 7 * t
      + 144 * u ^ 6 * t ^ 2 + 156 * u ^ 5 * t ^ 3 + 84 * u ^ 4 * t ^ 4 + 18 * u ^ 3 * t ^ 5
      + 71 * u ^ 7 + 366 * u ^ 6 * t + 733 * u ^ 5 * t ^ 2 + 712 * u ^ 4 * t ^ 3
      + 334 * u ^ 3 * t ^ 4 + 60 * u ^ 2 * t ^ 5 + 152 * u ^ 6 + 726 * u ^ 5 * t
      + 1314 * u ^ 4 * t ^ 2 + 1122 * u ^ 3 * t ^ 3 + 448 * u ^ 2 * t ^ 4 + 66 * u * t ^ 5
      + 139 * u ^ 5 + 602 * u ^ 4 * t + 958 * u ^ 3 * t ^ 2 + 692 * u ^ 2 * t ^ 3 + 222 * u * t ^ 4
      + 24 * t ^ 5 + 46 * u ^ 4 + 176 * u ^ 3 * t + 232 * u ^ 2 * t ^ 2 + 126 * u * t ^ 3
      + 24 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 3)` of the box `S3B3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b3_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern3 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 5 * (8 * u ^ 7 + 34 * u ^ 6 * t
      + 54 * u ^ 5 * t ^ 2 + 38 * u ^ 4 * t ^ 3 + 10 * u ^ 3 * t ^ 4 + 52 * u ^ 6 + 200 * u ^ 5 * t
      + 280 * u ^ 4 * t ^ 2 + 168 * u ^ 3 * t ^ 3 + 36 * u ^ 2 * t ^ 4 + 122 * u ^ 5
      + 420 * u ^ 4 * t + 506 * u ^ 3 * t ^ 2 + 250 * u ^ 2 * t ^ 3 + 42 * u * t ^ 4 + 122 * u ^ 4
      + 366 * u ^ 3 * t + 360 * u ^ 2 * t ^ 2 + 136 * u * t ^ 3 + 16 * t ^ 4 + 44 * u ^ 3
      + 106 * u ^ 2 * t + 74 * u * t ^ 2 + 16 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 4)` of the box `S3B3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b3_c44 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern4 (gS3 u (u + t)) u 0 t (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 4 * (u + t) ^ 6 * (2 * u ^ 6 + 6 * u ^ 5 * t + 6 * u ^ 4 * t ^ 2
      + 2 * u ^ 3 * t ^ 3 + 15 * u ^ 5 + 38 * u ^ 4 * t + 31 * u ^ 3 * t ^ 2 + 8 * u ^ 2 * t ^ 3
      + 40 * u ^ 4 + 82 * u ^ 3 * t + 52 * u ^ 2 * t ^ 2 + 10 * u * t ^ 3 + 44 * u ^ 3
      + 68 * u ^ 2 * t + 31 * u * t ^ 2 + 4 * t ^ 3 + 16 * u ^ 2 + 16 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- **The box `B3` of the sheet `S3`:** `x = u`, `y = u + t`, `0 ≤ x ν ≤ t` and
`0 ≤ y μ ≤ x (y + 1)`. -/
theorem gamS3_box3 {u t mu nu : ℝ} (hu : 0 < u) (ht0 : 0 < t) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (h2 : nu * u ≤ t) (h1 : mu * (u + t) ≤ u * (u + t + 1)) : 0 ≤ gamS3 u (u + t) mu nu := by
  have ht : 0 ≤ t := ht0.le
  have hy : 0 < u + t := add_pos hu ht0
  exact nonneg_bb hu ht0 (mul_nonneg hnu hu.le) h2 hy
    (mul_pos hu (by linarith only [hu, ht])) (mul_nonneg hmu hy.le) h1
    (s3b3_c00 hu.le ht) (s3b3_c01 hu.le ht) (s3b3_c02 hu.le ht) (s3b3_c03 hu.le ht)
    (s3b3_c04 hu.le ht) (s3b3_c10 hu.le ht) (s3b3_c11 hu.le ht) (s3b3_c12 hu.le ht)
    (s3b3_c13 hu.le ht) (s3b3_c14 hu.le ht) (s3b3_c20 hu.le ht) (s3b3_c21 hu.le ht)
    (s3b3_c22 hu.le ht) (s3b3_c23 hu.le ht) (s3b3_c24 hu.le ht) (s3b3_c30 hu.le ht)
    (s3b3_c31 hu.le ht) (s3b3_c32 hu.le ht) (s3b3_c33 hu.le ht) (s3b3_c34 hu.le ht)
    (s3b3_c40 hu.le ht) (s3b3_c41 hu.le ht) (s3b3_c42 hu.le ht) (s3b3_c43 hu.le ht)
    (s3b3_c44 hu.le ht)

/-! ## The box `B4` -/

/-- The coefficient `(0, 0)` of the box `S3B4`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s3b4_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern0 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 6 * (4 * u ^ 4 + 14 * u ^ 3 * t
      + 14 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 8 * u ^ 3 + 24 * u ^ 2 * t + 19 * u * t ^ 2 + 4 * t ^ 3
      + 4 * u ^ 2 + 10 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 1)` of the box `S3B4`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b4_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern1 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (10 * u ^ 6 + 46 * u ^ 5 * t
      + 76 * u ^ 4 * t ^ 2 + 54 * u ^ 3 * t ^ 3 + 14 * u ^ 2 * t ^ 4 + 42 * u ^ 5 + 176 * u ^ 4 * t
      + 254 * u ^ 3 * t ^ 2 + 150 * u ^ 2 * t ^ 3 + 30 * u * t ^ 4 + 54 * u ^ 4 + 200 * u ^ 3 * t
      + 242 * u ^ 2 * t ^ 2 + 112 * u * t ^ 3 + 16 * t ^ 4 + 22 * u ^ 3 + 70 * u ^ 2 * t
      + 62 * u * t ^ 2 + 16 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 2)` of the box `S3B4`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b4_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern2 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (12 * u ^ 8 + 66 * u ^ 7 * t
      + 144 * u ^ 6 * t ^ 2 + 156 * u ^ 5 * t ^ 3 + 84 * u ^ 4 * t ^ 4 + 18 * u ^ 3 * t ^ 5
      + 71 * u ^ 7 + 366 * u ^ 6 * t + 733 * u ^ 5 * t ^ 2 + 712 * u ^ 4 * t ^ 3
      + 334 * u ^ 3 * t ^ 4 + 60 * u ^ 2 * t ^ 5 + 152 * u ^ 6 + 726 * u ^ 5 * t
      + 1314 * u ^ 4 * t ^ 2 + 1122 * u ^ 3 * t ^ 3 + 448 * u ^ 2 * t ^ 4 + 66 * u * t ^ 5
      + 139 * u ^ 5 + 602 * u ^ 4 * t + 958 * u ^ 3 * t ^ 2 + 692 * u ^ 2 * t ^ 3 + 222 * u * t ^ 4
      + 24 * t ^ 5 + 46 * u ^ 4 + 176 * u ^ 3 * t + 232 * u ^ 2 * t ^ 2 + 126 * u * t ^ 3
      + 24 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 3)` of the box `S3B4`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b4_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern3 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 5 * (8 * u ^ 7 + 34 * u ^ 6 * t
      + 54 * u ^ 5 * t ^ 2 + 38 * u ^ 4 * t ^ 3 + 10 * u ^ 3 * t ^ 4 + 52 * u ^ 6 + 200 * u ^ 5 * t
      + 280 * u ^ 4 * t ^ 2 + 168 * u ^ 3 * t ^ 3 + 36 * u ^ 2 * t ^ 4 + 122 * u ^ 5
      + 420 * u ^ 4 * t + 506 * u ^ 3 * t ^ 2 + 250 * u ^ 2 * t ^ 3 + 42 * u * t ^ 4 + 122 * u ^ 4
      + 366 * u ^ 3 * t + 360 * u ^ 2 * t ^ 2 + 136 * u * t ^ 3 + 16 * t ^ 4 + 44 * u ^ 3
      + 106 * u ^ 2 * t + 74 * u * t ^ 2 + 16 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(0, 4)` of the box `S3B4`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b4_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern4 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 4 * (u + t) ^ 6 * (2 * u ^ 6 + 6 * u ^ 5 * t + 6 * u ^ 4 * t ^ 2
      + 2 * u ^ 3 * t ^ 3 + 15 * u ^ 5 + 38 * u ^ 4 * t + 31 * u ^ 3 * t ^ 2 + 8 * u ^ 2 * t ^ 3
      + 40 * u ^ 4 + 82 * u ^ 3 * t + 52 * u ^ 2 * t ^ 2 + 10 * u * t ^ 3 + 44 * u ^ 3
      + 68 * u ^ 2 * t + 31 * u * t ^ 2 + 4 * t ^ 3 + 16 * u ^ 2 + 16 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 0)` of the box `S3B4`: a product of simple factors and a polynomial
with 9 terms and no negative coefficient. -/
theorem s3b4_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern0 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 6 * (22 * u ^ 3 + 64 * u ^ 2 * t + 58 * u * t ^ 2
      + 16 * t ^ 3 + 32 * u ^ 2 + 60 * u * t + 26 * t ^ 2 + 10 * u + 10 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 1)` of the box `S3B4`: a product of simple factors and a polynomial
with 22 terms and no negative coefficient. -/
theorem s3b4_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern1 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (42 * u ^ 6 + 180 * u ^ 5 * t
      + 282 * u ^ 4 * t ^ 2 + 192 * u ^ 3 * t ^ 3 + 48 * u ^ 2 * t ^ 4 + 202 * u ^ 5
      + 762 * u ^ 4 * t + 1020 * u ^ 3 * t ^ 2 + 568 * u ^ 2 * t ^ 3 + 108 * u * t ^ 4 + 320 * u ^ 4
      + 1024 * u ^ 3 * t + 1114 * u ^ 2 * t ^ 2 + 470 * u * t ^ 3 + 60 * t ^ 4 + 202 * u ^ 3
      + 524 * u ^ 2 * t + 412 * u * t ^ 2 + 96 * t ^ 3 + 42 * u ^ 2 + 82 * u * t + 36 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 2)` of the box `S3B4`: a product of simple factors and a polynomial
with 33 terms and no negative coefficient. -/
theorem s3b4_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern2 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (42 * u ^ 8 + 226 * u ^ 7 * t
      + 482 * u ^ 6 * t ^ 2 + 510 * u ^ 5 * t ^ 3 + 268 * u ^ 4 * t ^ 4 + 56 * u ^ 3 * t ^ 5
      + 272 * u ^ 7 + 1354 * u ^ 6 * t + 2622 * u ^ 5 * t ^ 2 + 2464 * u ^ 4 * t ^ 3
      + 1118 * u ^ 3 * t ^ 4 + 194 * u ^ 2 * t ^ 5 + 662 * u ^ 6 + 2998 * u ^ 5 * t
      + 5166 * u ^ 4 * t ^ 2 + 4206 * u ^ 3 * t ^ 3 + 1598 * u ^ 2 * t ^ 4 + 222 * u * t ^ 5
      + 744 * u ^ 5 + 2990 * u ^ 4 * t + 4436 * u ^ 3 * t ^ 2 + 2984 * u ^ 2 * t ^ 3
      + 880 * u * t ^ 4 + 84 * t ^ 5 + 380 * u ^ 4 + 1314 * u ^ 3 * t + 1582 * u ^ 2 * t ^ 2
      + 782 * u * t ^ 3 + 132 * t ^ 4 + 68 * u ^ 3 + 194 * u ^ 2 * t + 172 * u * t ^ 2 + 48 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 3)` of the box `S3B4`: a product of simple factors and a polynomial
with 33 terms and no negative coefficient. -/
theorem s3b4_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern3 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 4 * (26 * u ^ 8 + 134 * u ^ 7 * t
      + 276 * u ^ 6 * t ^ 2 + 284 * u ^ 5 * t ^ 3 + 146 * u ^ 4 * t ^ 4 + 30 * u ^ 3 * t ^ 5
      + 180 * u ^ 7 + 852 * u ^ 6 * t + 1586 * u ^ 5 * t ^ 2 + 1446 * u ^ 4 * t ^ 3
      + 642 * u ^ 3 * t ^ 4 + 110 * u ^ 2 * t ^ 5 + 466 * u ^ 6 + 2004 * u ^ 5 * t
      + 3314 * u ^ 4 * t ^ 2 + 2612 * u ^ 3 * t ^ 3 + 968 * u ^ 2 * t ^ 4 + 132 * u * t ^ 5
      + 554 * u ^ 5 + 2116 * u ^ 4 * t + 3002 * u ^ 3 * t ^ 2 + 1942 * u ^ 2 * t ^ 3
      + 554 * u * t ^ 4 + 52 * t ^ 5 + 294 * u ^ 4 + 952 * u ^ 3 * t + 1076 * u ^ 2 * t ^ 2
      + 500 * u * t ^ 3 + 80 * t ^ 4 + 52 * u ^ 3 + 136 * u ^ 2 * t + 110 * u * t ^ 2 + 28 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(1, 4)` of the box `S3B4`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s3b4_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern4 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 4 * (u + t) ^ 5 * (6 * u ^ 7 + 24 * u ^ 6 * t
      + 36 * u ^ 5 * t ^ 2 + 24 * u ^ 4 * t ^ 3 + 6 * u ^ 3 * t ^ 4 + 48 * u ^ 6 + 168 * u ^ 5 * t
      + 216 * u ^ 4 * t ^ 2 + 120 * u ^ 3 * t ^ 3 + 24 * u ^ 2 * t ^ 4 + 140 * u ^ 5
      + 418 * u ^ 4 * t + 446 * u ^ 3 * t ^ 2 + 198 * u ^ 2 * t ^ 3 + 30 * u * t ^ 4 + 180 * u ^ 4
      + 440 * u ^ 3 * t + 368 * u ^ 2 * t ^ 2 + 120 * u * t ^ 3 + 12 * t ^ 4 + 96 * u ^ 3
      + 178 * u ^ 2 * t + 102 * u * t ^ 2 + 18 * t ^ 3 + 16 * u ^ 2 + 20 * u * t + 6 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 0)` of the box `S3B4`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s3b4_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern0 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (46 * u ^ 5 + 162 * u ^ 4 * t
      + 210 * u ^ 3 * t ^ 2 + 118 * u ^ 2 * t ^ 3 + 24 * u * t ^ 4 + 139 * u ^ 4 + 401 * u ^ 3 * t
      + 412 * u ^ 2 * t ^ 2 + 174 * u * t ^ 3 + 24 * t ^ 4 + 152 * u ^ 3 + 342 * u ^ 2 * t
      + 250 * u * t ^ 2 + 58 * t ^ 3 + 71 * u ^ 2 + 115 * u * t + 46 * t ^ 2 + 12 * u + 12 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 1)` of the box `S3B4`: a product of simple factors and a polynomial
with 30 terms and no negative coefficient. -/
theorem s3b4_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern1 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (68 * u ^ 7 + 338 * u ^ 6 * t
      + 666 * u ^ 5 * t ^ 2 + 650 * u ^ 4 * t ^ 3 + 314 * u ^ 3 * t ^ 4 + 60 * u ^ 2 * t ^ 5
      + 380 * u ^ 6 + 1678 * u ^ 5 * t + 2890 * u ^ 4 * t ^ 2 + 2410 * u ^ 3 * t ^ 3
      + 962 * u ^ 2 * t ^ 4 + 144 * u * t ^ 5 + 744 * u ^ 5 + 2842 * u ^ 4 * t
      + 4126 * u ^ 3 * t ^ 2 + 2788 * u ^ 2 * t ^ 3 + 844 * u * t ^ 4 + 84 * t ^ 5 + 662 * u ^ 4
      + 2122 * u ^ 3 * t + 2448 * u ^ 2 * t ^ 2 + 1186 * u * t ^ 3 + 198 * t ^ 4 + 272 * u ^ 3
      + 702 * u ^ 2 * t + 580 * u * t ^ 2 + 152 * t ^ 3 + 42 * u ^ 2 + 82 * u * t + 38 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 2)` of the box `S3B4`: a product of simple factors and a polynomial
with 36 terms and no negative coefficient. -/
theorem s3b4_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern2 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (52 * u ^ 8 + 272 * u ^ 7 * t
      + 564 * u ^ 6 * t ^ 2 + 580 * u ^ 5 * t ^ 3 + 296 * u ^ 4 * t ^ 4 + 60 * u ^ 3 * t ^ 5
      + 381 * u ^ 7 + 1818 * u ^ 6 * t + 3381 * u ^ 5 * t ^ 2 + 3054 * u ^ 4 * t ^ 3
      + 1332 * u ^ 3 * t ^ 4 + 222 * u ^ 2 * t ^ 5 + 1082 * u ^ 6 + 4620 * u ^ 5 * t
      + 7526 * u ^ 4 * t ^ 2 + 5796 * u ^ 3 * t ^ 3 + 2078 * u ^ 2 * t ^ 4 + 270 * u * t ^ 5
      + 1506 * u ^ 5 + 5604 * u ^ 4 * t + 7706 * u ^ 3 * t ^ 2 + 4790 * u ^ 2 * t ^ 3
      + 1289 * u * t ^ 4 + 108 * t ^ 5 + 1082 * u ^ 4 + 3392 * u ^ 3 * t + 3704 * u ^ 2 * t ^ 2
      + 1650 * u * t ^ 3 + 246 * t ^ 4 + 381 * u ^ 3 + 960 * u ^ 2 * t + 747 * u * t ^ 2
      + 180 * t ^ 3 + 52 * u ^ 2 + 98 * u * t + 42 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 3)` of the box `S3B4`: a product of simple factors and a polynomial
with 36 terms and no negative coefficient. -/
theorem s3b4_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern3 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 4 * (28 * u ^ 8 + 142 * u ^ 7 * t
      + 288 * u ^ 6 * t ^ 2 + 292 * u ^ 5 * t ^ 3 + 148 * u ^ 4 * t ^ 4 + 30 * u ^ 3 * t ^ 5
      + 210 * u ^ 7 + 972 * u ^ 6 * t + 1770 * u ^ 5 * t ^ 2 + 1578 * u ^ 4 * t ^ 3
      + 684 * u ^ 3 * t ^ 4 + 114 * u ^ 2 * t ^ 5 + 610 * u ^ 6 + 2542 * u ^ 5 * t
      + 4074 * u ^ 4 * t ^ 2 + 3106 * u ^ 3 * t ^ 3 + 1108 * u ^ 2 * t ^ 4 + 144 * u * t ^ 5
      + 864 * u ^ 5 + 3162 * u ^ 4 * t + 4294 * u ^ 3 * t ^ 2 + 2644 * u ^ 2 * t ^ 3
      + 708 * u * t ^ 4 + 60 * t ^ 5 + 618 * u ^ 4 + 1902 * u ^ 3 * t + 2034 * u ^ 2 * t ^ 2
      + 886 * u * t ^ 3 + 130 * t ^ 4 + 208 * u ^ 3 + 508 * u ^ 2 * t + 380 * u * t ^ 2 + 88 * t ^ 3
      + 26 * u ^ 2 + 46 * u * t + 18 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(2, 4)` of the box `S3B4`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b4_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern4 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 4 * (u + t) ^ 5 * (6 * u ^ 7 + 24 * u ^ 6 * t
      + 36 * u ^ 5 * t ^ 2 + 24 * u ^ 4 * t ^ 3 + 6 * u ^ 3 * t ^ 4 + 51 * u ^ 6 + 177 * u ^ 5 * t
      + 225 * u ^ 4 * t ^ 2 + 123 * u ^ 3 * t ^ 3 + 24 * u ^ 2 * t ^ 4 + 162 * u ^ 5
      + 474 * u ^ 4 * t + 492 * u ^ 3 * t ^ 2 + 210 * u ^ 2 * t ^ 3 + 30 * u * t ^ 4 + 238 * u ^ 4
      + 560 * u ^ 3 * t + 445 * u ^ 2 * t ^ 2 + 135 * u * t ^ 3 + 12 * t ^ 4 + 162 * u ^ 3
      + 282 * u ^ 2 * t + 150 * u * t ^ 2 + 24 * t ^ 3 + 46 * u ^ 2 + 52 * u * t + 14 * t ^ 2
      + 4 * u + 2 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 0)` of the box `S3B4`: a product of simple factors and a polynomial
with 10 terms and no negative coefficient. -/
theorem s3b4_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern0 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 5 * (u + t + 1) * (44 * u ^ 3 + 98 * u ^ 2 * t
      + 70 * u * t ^ 2 + 16 * t ^ 3 + 78 * u ^ 2 + 110 * u * t + 38 * t ^ 2 + 44 * u + 30 * t + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 1)` of the box `S3B4`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s3b4_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern1 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) * (52 * u ^ 6 + 188 * u ^ 5 * t
      + 252 * u ^ 4 * t ^ 2 + 148 * u ^ 3 * t ^ 3 + 32 * u ^ 2 * t ^ 4 + 294 * u ^ 5
      + 920 * u ^ 4 * t + 1042 * u ^ 3 * t ^ 2 + 500 * u ^ 2 * t ^ 3 + 84 * u * t ^ 4 + 554 * u ^ 4
      + 1450 * u ^ 3 * t + 1318 * u ^ 2 * t ^ 2 + 474 * u * t ^ 3 + 52 * t ^ 4 + 466 * u ^ 3
      + 964 * u ^ 2 * t + 618 * u * t ^ 2 + 120 * t ^ 3 + 180 * u ^ 2 + 270 * u * t + 92 * t ^ 2
      + 26 * u + 24 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 2)` of the box `S3B4`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b4_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern2 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) * (26 * u ^ 7 + 104 * u ^ 6 * t
      + 154 * u ^ 5 * t ^ 2 + 100 * u ^ 4 * t ^ 3 + 24 * u ^ 3 * t ^ 4 + 208 * u ^ 6
      + 736 * u ^ 5 * t + 946 * u ^ 4 * t ^ 2 + 520 * u ^ 3 * t ^ 3 + 102 * u ^ 2 * t ^ 4
      + 618 * u ^ 5 + 1890 * u ^ 4 * t + 2046 * u ^ 3 * t ^ 2 + 914 * u ^ 2 * t ^ 3
      + 138 * u * t ^ 4 + 864 * u ^ 4 + 2200 * u ^ 3 * t + 1898 * u ^ 2 * t ^ 2 + 628 * u * t ^ 3
      + 60 * t ^ 4 + 610 * u ^ 3 + 1218 * u ^ 2 * t + 738 * u * t ^ 2 + 132 * t ^ 3 + 210 * u ^ 2
      + 300 * u * t + 96 * t ^ 2 + 28 * u + 24 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 3)` of the box `S3B4`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s3b4_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern3 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 4 * (u + t + 1) * (10 * u ^ 7 + 40 * u ^ 6 * t
      + 60 * u ^ 5 * t ^ 2 + 40 * u ^ 4 * t ^ 3 + 10 * u ^ 3 * t ^ 4 + 76 * u ^ 6 + 274 * u ^ 5 * t
      + 362 * u ^ 4 * t ^ 2 + 206 * u ^ 3 * t ^ 3 + 42 * u ^ 2 * t ^ 4 + 224 * u ^ 5
      + 714 * u ^ 4 * t + 808 * u ^ 3 * t ^ 2 + 378 * u ^ 2 * t ^ 3 + 60 * u * t ^ 4 + 318 * u ^ 4
      + 860 * u ^ 3 * t + 784 * u ^ 2 * t ^ 2 + 274 * u * t ^ 3 + 28 * t ^ 4 + 224 * u ^ 3
      + 470 * u ^ 2 * t + 298 * u * t ^ 2 + 56 * t ^ 3 + 76 * u ^ 2 + 110 * u * t + 36 * t ^ 2
      + 10 * u + 8 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(3, 4)` of the box `S3B4`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s3b4_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern4 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 4 * (u + t) ^ 5 * (u + t + 1) * (2 * u ^ 6 + 6 * u ^ 5 * t
      + 6 * u ^ 4 * t ^ 2 + 2 * u ^ 3 * t ^ 3 + 16 * u ^ 5 + 40 * u ^ 4 * t + 32 * u ^ 3 * t ^ 2
      + 8 * u ^ 2 * t ^ 3 + 46 * u ^ 4 + 92 * u ^ 3 * t + 56 * u ^ 2 * t ^ 2 + 10 * u * t ^ 3
      + 56 * u ^ 3 + 84 * u ^ 2 * t + 36 * u * t ^ 2 + 4 * t ^ 3 + 26 * u ^ 2 + 26 * u * t
      + 6 * t ^ 2 + 4 * u + 2 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 0)` of the box `S3B4`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s3b4_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern0 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (16 * u ^ 4 + 32 * u ^ 3 * t
      + 20 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 44 * u ^ 3 + 68 * u ^ 2 * t + 31 * u * t ^ 2
      + 4 * t ^ 3 + 40 * u ^ 2 + 42 * u * t + 10 * t ^ 2 + 15 * u + 8 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern0, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 1)` of the box `S3B4`: a product of simple factors and a polynomial
with 18 terms and no negative coefficient. -/
theorem s3b4_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern1 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (16 * u ^ 5 + 36 * u ^ 4 * t
      + 26 * u ^ 3 * t ^ 2 + 6 * u ^ 2 * t ^ 3 + 96 * u ^ 4 + 178 * u ^ 3 * t + 102 * u ^ 2 * t ^ 2
      + 18 * u * t ^ 3 + 180 * u ^ 3 + 260 * u ^ 2 * t + 108 * u * t ^ 2 + 12 * t ^ 3 + 140 * u ^ 2
      + 138 * u * t + 30 * t ^ 2 + 48 * u + 24 * t + 6)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern1, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 2)` of the box `S3B4`: a product of simple factors and a polynomial
with 22 terms and no negative coefficient. -/
theorem s3b4_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern2 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (4 * u ^ 6 + 10 * u ^ 5 * t
      + 8 * u ^ 4 * t ^ 2 + 2 * u ^ 3 * t ^ 3 + 46 * u ^ 5 + 98 * u ^ 4 * t + 66 * u ^ 3 * t ^ 2
      + 14 * u ^ 2 * t ^ 3 + 162 * u ^ 4 + 282 * u ^ 3 * t + 150 * u ^ 2 * t ^ 2 + 24 * u * t ^ 3
      + 238 * u ^ 3 + 322 * u ^ 2 * t + 123 * u * t ^ 2 + 12 * t ^ 3 + 162 * u ^ 2 + 150 * u * t
      + 30 * t ^ 2 + 51 * u + 24 * t + 6)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern2, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 3)` of the box `S3B4`: a product of simple factors and a polynomial
with 18 terms and no negative coefficient. -/
theorem s3b4_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern3 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (4 * u ^ 5 + 10 * u ^ 4 * t
      + 8 * u ^ 3 * t ^ 2 + 2 * u ^ 2 * t ^ 3 + 26 * u ^ 4 + 52 * u ^ 3 * t + 32 * u ^ 2 * t ^ 2
      + 6 * u * t ^ 3 + 56 * u ^ 3 + 84 * u ^ 2 * t + 36 * u * t ^ 2 + 4 * t ^ 3 + 46 * u ^ 2
      + 46 * u * t + 10 * t ^ 2 + 16 * u + 8 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern3, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11,
      gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32,
      gS3_33, gS3_40, gS3_41, gS3_42]
    ring)

/-- The coefficient `(4, 4)` of the box `S3B4` is zero. -/
theorem s3b4_c44 (u t : ℝ) :
    0 ≤ cf bern4 bern4 (gS3 u (u + t)) u t (u + t + 1) (u + t) 0 (u * (u + t + 1)) :=
  (le_refl (0 : ℝ)).trans_eq (by
    simp only [cf, bern4, gS3, gS3_00, gS3_01, gS3_02, gS3_03, gS3_04, gS3_10, gS3_11, gS3_12,
      gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24, gS3_30, gS3_31, gS3_32, gS3_33,
      gS3_40, gS3_41, gS3_42]
    ring)

/-- **The box `B4` of the sheet `S3`:** `x = u`, `y = u + t`, `t ≤ x ν ≤ y + 1` and
`0 ≤ y μ ≤ x (y + 1)`. -/
theorem gamS3_box4 {u t mu nu : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hmu : 0 ≤ mu)
    (h2 : t ≤ nu * u) (h2' : nu * u ≤ u + t + 1) (h1 : mu * (u + t) ≤ u * (u + t + 1)) :
    0 ≤ gamS3 u (u + t) mu nu := by
  have hy : 0 < u + t := by linarith only [hu, ht]
  exact nonneg_bb hu (by linarith only [hu]) h2 h2' hy
    (mul_pos hu (by linarith only [hu, ht])) (mul_nonneg hmu hy.le) h1
    (s3b4_c00 hu.le ht) (s3b4_c01 hu.le ht) (s3b4_c02 hu.le ht) (s3b4_c03 hu.le ht)
    (s3b4_c04 hu.le ht) (s3b4_c10 hu.le ht) (s3b4_c11 hu.le ht) (s3b4_c12 hu.le ht)
    (s3b4_c13 hu.le ht) (s3b4_c14 hu.le ht) (s3b4_c20 hu.le ht) (s3b4_c21 hu.le ht)
    (s3b4_c22 hu.le ht) (s3b4_c23 hu.le ht) (s3b4_c24 hu.le ht) (s3b4_c30 hu.le ht)
    (s3b4_c31 hu.le ht) (s3b4_c32 hu.le ht) (s3b4_c33 hu.le ht) (s3b4_c34 hu.le ht)
    (s3b4_c40 hu.le ht) (s3b4_c41 hu.le ht) (s3b4_c42 hu.le ht) (s3b4_c43 hu.le ht) (s3b4_c44 u t)

/-! ## The cell -/

/-- **THEOREM A (a) OF SH1: THE POLYNOMIAL `Γ` OF THE SHEET `S3` IS NOT NEGATIVE ON THE CELL.**  For
`x, y > 0` and `μ, ν ≥ 0` with `x ν ≤ y + 1` and `y μ ≤ x (y + 1)`.  The cell is the union of
the four boxes: `y ≤ x` with `y μ < x - y` (`B1`) or `x - y ≤ y μ` (`B2`), and `x ≤ y` with
`x ν < y - x` (`B3`) or `y - x ≤ x ν` (`B4`).  Blind to the field. -/
theorem gamS3_nonneg {x y mu nu : ℝ} (hx : 0 < x) (hy : 0 < y) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (h1 : x * nu ≤ y + 1) (h2 : y * mu ≤ x * (y + 1)) : 0 ≤ gamS3 x y mu nu := by
  rcases le_total y x with hxy | hxy
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = y + t := ⟨x - y, by ring⟩
    have ht : 0 ≤ t := by linarith only [hxy]
    rcases lt_or_ge (mu * y) t with h | h
    · exact gamS3_box1 hy (lt_of_le_of_lt (mul_nonneg hmu hy.le) h) hmu hnu h.le
        (by linarith only [h1])
    · exact gamS3_box2 hy ht hnu h (by linarith only [h2]) (by linarith only [h1])
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, y = x + t := ⟨y - x, by ring⟩
    have ht : 0 ≤ t := by linarith only [hxy]
    rcases lt_or_ge (nu * x) t with h | h
    · exact gamS3_box3 hx (lt_of_le_of_lt (mul_nonneg hnu hx.le) h) hmu hnu h.le
        (by linarith only [h2])
    · exact gamS3_box4 hx ht hmu h (by linarith only [h1]) (by linarith only [h2])

end ElevenC

end Gtz
