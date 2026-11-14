/-
# The sheet `S1` of the class 97126: the definitions and three boxes (agent LA23)

## What this module does

On the sheet `S1` of the class 97126 (`r₂ = r₁`, coordinates `x = r₁`, `y = r₃`, `m = 1 + μ`,
`n = 1 + ν`, report `r7a_report.txt`, section 3.2) the gap of the generator of the weights is a
positive factor times a polynomial `Γ(x, y, μ, ν)` with 196 terms (`gamS1`).  Theorem A (b) of
agent SH1 (report `sh1_report.txt`, section 1.2) is:

    for x, y > 0 and μ, ν ≥ 0 with x ν ≤ y + 1:  Γ ≥ 0.

Only one wall of the cell is used.  The region is the union of five boxes.  This module has
the polynomial and the three boxes `O`, `I1`, `I2`.  The module `Gtz.Wave.ElevenCSheetS1b` has
the boxes `I3`, `I4` and the theorem.

    O   y μ ≥ x + 1
    I1  y ≤ x, y μ ≤ x - y               I2  y ≤ x, x - y ≤ y μ ≤ x + 1
    I3  x ≤ y, x ν ≤ y - x, y μ ≤ x + 1  I4  x ≤ y, y - x ≤ x ν ≤ y + 1, y μ ≤ x + 1

In each box the product form of `Γ` (`Gtz.ElevenC.nonneg_bb`, `Gtz.ElevenC.nonneg_bt`) has
twenty-five coefficients.  Each coefficient is a product of simple factors and a polynomial
in the base variables `u, t` with no negative coefficient.  The polynomial has the degree
three in `ν`, and the product form has the degree four.  This does not change the signs.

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

/-- The coefficient of `μ^0 ν^0` of the polynomial `Γ` of the sheet `S1`: 19 terms. -/
def gS1_00 (x y : ℝ) : ℝ :=
  2 * x ^ 6 * y - 2 * x ^ 4 * y ^ 3 + 4 * x ^ 3 * y ^ 4 + 3 * x ^ 6 + 8 * x ^ 5 * y
    - 6 * x ^ 4 * y ^ 2 + 11 * x ^ 2 * y ^ 4 + 10 * x ^ 5 + 8 * x ^ 4 * y - 12 * x ^ 3 * y ^ 2
    + 8 * x ^ 2 * y ^ 3 + 10 * x * y ^ 4 + 11 * x ^ 4 - 6 * x ^ 2 * y ^ 2 + 8 * x * y ^ 3
    + 3 * y ^ 4 + 4 * x ^ 3 - 2 * x ^ 2 * y + 2 * y ^ 3

/-- The coefficient of `μ^0 ν^1` of the polynomial `Γ` of the sheet `S1`: 21 terms. -/
def gS1_01 (x y : ℝ) : ℝ :=
  2 * x ^ 6 * y + 2 * x ^ 5 * y ^ 2 - 4 * x ^ 4 * y ^ 3 + 2 * x ^ 3 * y ^ 4 + 7 * x ^ 6
    + 10 * x ^ 5 * y - 4 * x ^ 4 * y ^ 2 - 6 * x ^ 3 * y ^ 3 + 5 * x ^ 2 * y ^ 4 + 24 * x ^ 5
    + 8 * x ^ 4 * y - 12 * x ^ 3 * y ^ 2 + 4 * x * y ^ 4 + 27 * x ^ 4 - 6 * x ^ 3 * y
    - 4 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + y ^ 4 + 10 * x ^ 3 - 6 * x ^ 2 * y + 2 * x * y ^ 2

/-- The coefficient of `μ^0 ν^2` of the polynomial `Γ` of the sheet `S1`: 15 terms. -/
def gS1_02 (x y : ℝ) : ℝ :=
  2 * x ^ 5 * y ^ 2 + 5 * x ^ 6 + 4 * x ^ 5 * y + 2 * x ^ 4 * y ^ 2 + 2 * x ^ 3 * y ^ 3 + 18 * x ^ 5
    + 4 * x ^ 4 * y + 4 * x ^ 2 * y ^ 3 + 21 * x ^ 4 - 4 * x ^ 3 * y + 2 * x ^ 2 * y ^ 2
    + 2 * x * y ^ 3 + 8 * x ^ 3 - 4 * x ^ 2 * y + 2 * x * y ^ 2

/-- The coefficient of `μ^0 ν^3` of the polynomial `Γ` of the sheet `S1`: 7 terms. -/
def gS1_03 (x y : ℝ) : ℝ :=
  x ^ 6 + 2 * x ^ 5 * y + 4 * x ^ 5 + 4 * x ^ 4 * y + 5 * x ^ 4 + 2 * x ^ 3 * y + 2 * x ^ 3

/-- The coefficient of `μ^1 ν^0` of the polynomial `Γ` of the sheet `S1`: 16 terms. -/
def gS1_10 (x y : ℝ) : ℝ :=
  -2 * x ^ 5 * y ^ 2 - 2 * x ^ 4 * y ^ 3 + 10 * x ^ 3 * y ^ 4 - 10 * x ^ 4 * y ^ 2
    + 6 * x ^ 3 * y ^ 3 + 32 * x ^ 2 * y ^ 4 + 2 * x ^ 5 - 14 * x ^ 3 * y ^ 2 + 26 * x ^ 2 * y ^ 3
    + 34 * x * y ^ 4 + 4 * x ^ 4 - 6 * x ^ 2 * y ^ 2 + 26 * x * y ^ 3 + 12 * y ^ 4 + 2 * x ^ 3
    + 8 * y ^ 3

/-- The coefficient of `μ^1 ν^1` of the polynomial `Γ` of the sheet `S1`: 20 terms. -/
def gS1_11 (x y : ℝ) : ℝ :=
  -2 * x ^ 5 * y ^ 2 - 8 * x ^ 4 * y ^ 3 + 8 * x ^ 3 * y ^ 4 - 4 * x ^ 5 * y - 14 * x ^ 4 * y ^ 2
    - 8 * x ^ 3 * y ^ 3 + 22 * x ^ 2 * y ^ 4 + 6 * x ^ 5 - 12 * x ^ 4 * y - 16 * x ^ 3 * y ^ 2
    + 8 * x ^ 2 * y ^ 3 + 20 * x * y ^ 4 + 12 * x ^ 4 - 12 * x ^ 3 * y + 10 * x * y ^ 3 + 6 * y ^ 4
    + 6 * x ^ 3 - 4 * x ^ 2 * y + 4 * x * y ^ 2 + 2 * y ^ 3

/-- The coefficient of `μ^1 ν^2` of the polynomial `Γ` of the sheet `S1`: 16 terms. -/
def gS1_12 (x y : ℝ) : ℝ :=
  2 * x ^ 5 * y ^ 2 - 2 * x ^ 4 * y ^ 3 - 4 * x ^ 5 * y + 2 * x ^ 4 * y ^ 2 + 4 * x ^ 3 * y ^ 3
    + 6 * x ^ 5 - 12 * x ^ 4 * y + 8 * x ^ 3 * y ^ 2 + 12 * x ^ 2 * y ^ 3 + 12 * x ^ 4
    - 12 * x ^ 3 * y + 14 * x ^ 2 * y ^ 2 + 6 * x * y ^ 3 + 6 * x ^ 3 - 4 * x ^ 2 * y
    + 6 * x * y ^ 2

/-- The coefficient of `μ^1 ν^3` of the polynomial `Γ` of the sheet `S1`: 5 terms. -/
def gS1_13 (x y : ℝ) : ℝ :=
  -2 * x ^ 4 * y ^ 2 + 2 * x ^ 5 - 2 * x ^ 3 * y ^ 2 + 4 * x ^ 4 + 2 * x ^ 3

/-- The coefficient of `μ^2 ν^0` of the polynomial `Γ` of the sheet `S1`: 14 terms. -/
def gS1_20 (x y : ℝ) : ℝ :=
  -2 * x ^ 4 * y ^ 3 + 6 * x ^ 3 * y ^ 4 - 6 * x ^ 4 * y ^ 2 - 2 * x ^ 3 * y ^ 3
    + 33 * x ^ 2 * y ^ 4 - 2 * x ^ 4 * y - 14 * x ^ 3 * y ^ 2 + 22 * x ^ 2 * y ^ 3 + 44 * x * y ^ 4
    - 2 * x ^ 3 * y - 7 * x ^ 2 * y ^ 2 + 32 * x * y ^ 3 + 18 * y ^ 4 + 12 * y ^ 3

/-- The coefficient of `μ^2 ν^1` of the polynomial `Γ` of the sheet `S1`: 15 terms. -/
def gS1_21 (x y : ℝ) : ℝ :=
  -2 * x ^ 4 * y ^ 3 + 8 * x ^ 3 * y ^ 4 - 6 * x ^ 4 * y ^ 2 - 4 * x ^ 3 * y ^ 3
    + 33 * x ^ 2 * y ^ 4 - 6 * x ^ 4 * y - 12 * x ^ 3 * y ^ 2 + 18 * x ^ 2 * y ^ 3 + 36 * x * y ^ 4
    - 6 * x ^ 3 * y + x ^ 2 * y ^ 2 + 22 * x * y ^ 3 + 12 * y ^ 4 + 4 * x * y ^ 2 + 6 * y ^ 3

/-- The coefficient of `μ^2 ν^2` of the polynomial `Γ` of the sheet `S1`: 10 terms. -/
def gS1_22 (x y : ℝ) : ℝ :=
  -2 * x ^ 4 * y ^ 3 + x ^ 4 * y ^ 2 - 2 * x ^ 3 * y ^ 3 - 6 * x ^ 4 * y + 6 * x ^ 3 * y ^ 2
    + 8 * x ^ 2 * y ^ 3 - 6 * x ^ 3 * y + 14 * x ^ 2 * y ^ 2 + 6 * x * y ^ 3 + 6 * x * y ^ 2

/-- The coefficient of `μ^2 ν^3` of the polynomial `Γ` of the sheet `S1`: 4 terms. -/
def gS1_23 (x y : ℝ) : ℝ :=
  -x ^ 4 * y ^ 2 - 2 * x ^ 4 * y - 2 * x ^ 3 * y ^ 2 - 2 * x ^ 3 * y

/-- The coefficient of `μ^3 ν^0` of the polynomial `Γ` of the sheet `S1`: 9 terms. -/
def gS1_30 (x y : ℝ) : ℝ :=
  2 * x ^ 3 * y ^ 4 + 16 * x ^ 2 * y ^ 4 - 2 * x ^ 3 * y ^ 2 + 10 * x ^ 2 * y ^ 3 + 26 * x * y ^ 4
    - 2 * x ^ 2 * y ^ 2 + 18 * x * y ^ 3 + 12 * y ^ 4 + 8 * y ^ 3

/-- The coefficient of `μ^3 ν^1` of the polynomial `Γ` of the sheet `S1`: 9 terms. -/
def gS1_31 (x y : ℝ) : ℝ :=
  2 * x ^ 3 * y ^ 4 + 18 * x ^ 2 * y ^ 4 - 2 * x ^ 3 * y ^ 2 + 12 * x ^ 2 * y ^ 3 + 26 * x * y ^ 4
    + 18 * x * y ^ 3 + 10 * y ^ 4 + 2 * x * y ^ 2 + 6 * y ^ 3

/-- The coefficient of `μ^3 ν^2` of the polynomial `Γ` of the sheet `S1`: 4 terms. -/
def gS1_32 (x y : ℝ) : ℝ :=
  -2 * x ^ 3 * y ^ 3 + 2 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + 2 * x * y ^ 2

/-- The coefficient of `μ^4 ν^0` of the polynomial `Γ` of the sheet `S1`: 6 terms. -/
def gS1_40 (x y : ℝ) : ℝ :=
  3 * x ^ 2 * y ^ 4 + 2 * x ^ 2 * y ^ 3 + 6 * x * y ^ 4 + 4 * x * y ^ 3 + 3 * y ^ 4 + 2 * y ^ 3

/-- The coefficient of `μ^4 ν^1` of the polynomial `Γ` of the sheet `S1`: 6 terms. -/
def gS1_41 (x y : ℝ) : ℝ :=
  3 * x ^ 2 * y ^ 4 + 2 * x ^ 2 * y ^ 3 + 6 * x * y ^ 4 + 4 * x * y ^ 3 + 3 * y ^ 4 + 2 * y ^ 3

/-- The coefficients of the polynomial `Γ` of the sheet `S1`. -/
def gS1 (x y : ℝ) : Coef :=
  ⟨(gS1_00 x y), (gS1_01 x y), (gS1_02 x y), (gS1_03 x y), 0,
    (gS1_10 x y), (gS1_11 x y), (gS1_12 x y), (gS1_13 x y), 0,
    (gS1_20 x y), (gS1_21 x y), (gS1_22 x y), (gS1_23 x y), 0,
    (gS1_30 x y), (gS1_31 x y), (gS1_32 x y), 0, 0,
    (gS1_40 x y), (gS1_41 x y), 0, 0, 0⟩


/-- **The polynomial `Γ` of the sheet `S1` of the class 97126** (the file
`gapfactors_97126.txt` of agent R7A, 196 terms): `Γ = Σ μᵏ νˡ gₖₗ(x, y)`. -/
def gamS1 (x y mu nu : ℝ) : ℝ := poly2 (gS1 x y) mu nu

/-! ## The box `O` -/

/-- The coefficient `(0, 0)` of the box `S1O`: a product of simple factors and a polynomial
with 4 terms and no negative coefficient. -/
theorem s1o_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 tay0 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 4 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) ^ 2 * (t + 1) ^ 2 * (4 * u * t + 4 * u
      + 3 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, tay0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 1)` of the box `S1O`: a product of simple factors and a polynomial
with 9 terms and no negative coefficient. -/
theorem s1o_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 tay1 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 4 * t ^ 3 * (u + 1) * (u + t + 1) * (t + 1) * (10 * u ^ 2 * t ^ 2
      + 32 * u ^ 2 * t + 22 * u * t ^ 2 + 18 * u ^ 2 + 50 * u * t + 12 * t ^ 2 + 24 * u + 20 * t
      + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern0, tay1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 2)` of the box `S1O`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1o_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 tay2 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 4 * t ^ 3 * (4 * u ^ 4 * t ^ 2 + 6 * u ^ 3 * t ^ 3 + 12 * u ^ 4 * t
      + 52 * u ^ 3 * t ^ 2 + 33 * u ^ 2 * t ^ 3 + 4 * u ^ 4 + 88 * u ^ 3 * t + 148 * u ^ 2 * t ^ 2
      + 44 * u * t ^ 3 + 34 * u ^ 3 + 185 * u ^ 2 * t + 146 * u * t ^ 2 + 18 * t ^ 3 + 66 * u ^ 2
      + 150 * u * t + 48 * t ^ 2 + 48 * u + 42 * t + 12)
    from by positivity).trans_eq (by
    simp only [cf, bern0, tay2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 3)` of the box `S1O`: a product of simple factors and a polynomial
with 9 terms and no negative coefficient. -/
theorem s1o_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 tay3 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 4 * t ^ 3 * (u + 1) * (2 * u ^ 2 * t ^ 2 + 12 * u ^ 2 * t + 14 * u * t ^ 2
      + 6 * u ^ 2 + 34 * u * t + 12 * t ^ 2 + 16 * u + 20 * t + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern0, tay3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 4)` of the box `S1O`: a product of simple factors and a polynomial
with 2 terms and no negative coefficient. -/
theorem s1o_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 tay4 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 4 * t ^ 3 * (u + 1) ^ 2 * (3 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, tay4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 0)` of the box `S1O`: a product of simple factors and a polynomial
with 8 terms and no negative coefficient. -/
theorem s1o_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 tay0 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) ^ 2 * (t + 1) ^ 2 * (16 * u ^ 2 * t
      + 2 * u * t ^ 2 + 16 * u ^ 2 + 20 * u * t + t ^ 2 + 14 * u + 3 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, tay0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 1)` of the box `S1O`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1o_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 tay1 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) * (u + t + 1) * (t + 1) * (40 * u ^ 3 * t ^ 2
      + 8 * u ^ 2 * t ^ 3 + 124 * u ^ 3 * t + 132 * u ^ 2 * t ^ 2 + 14 * u * t ^ 3 + 68 * u ^ 3
      + 260 * u ^ 2 * t + 108 * u * t ^ 2 + 6 * t ^ 3 + 120 * u ^ 2 + 156 * u * t + 20 * t ^ 2
      + 62 * u + 22 * t + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern1, tay1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 2)` of the box `S1O`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1o_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 tay2 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (16 * u ^ 5 * t ^ 2 + 28 * u ^ 4 * t ^ 3 + 8 * u ^ 3 * t ^ 4
      + 48 * u ^ 5 * t + 224 * u ^ 4 * t ^ 2 + 196 * u ^ 3 * t ^ 3 + 33 * u ^ 2 * t ^ 4 + 16 * u ^ 5
      + 364 * u ^ 4 * t + 744 * u ^ 3 * t ^ 2 + 359 * u ^ 2 * t ^ 3 + 36 * u * t ^ 4 + 136 * u ^ 4
      + 872 * u ^ 3 * t + 933 * u ^ 2 * t ^ 2 + 238 * u * t ^ 3 + 12 * t ^ 4 + 300 * u ^ 3
      + 877 * u ^ 2 * t + 470 * u * t ^ 2 + 48 * t ^ 3 + 270 * u ^ 2 + 370 * u * t + 72 * t ^ 2
      + 102 * u + 48 * t + 12)
    from by positivity).trans_eq (by
    simp only [cf, bern1, tay2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 3)` of the box `S1O`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1o_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 tay3 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) * (8 * u ^ 3 * t ^ 2 + 2 * u ^ 2 * t ^ 3 + 48 * u ^ 3 * t
      + 70 * u ^ 2 * t ^ 2 + 16 * u * t ^ 3 + 24 * u ^ 3 + 154 * u ^ 2 * t + 100 * u * t ^ 2
      + 10 * t ^ 3 + 70 * u ^ 2 + 134 * u * t + 28 * t ^ 2 + 50 * u + 26 * t + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern1, tay3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 4)` of the box `S1O`: a product of simple factors and a polynomial
with 5 terms and no negative coefficient. -/
theorem s1o_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 tay4 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (12 * u * t + 3 * t ^ 2 + 8 * u + 5 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, tay4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 0)` of the box `S1O`: a product of simple factors and a polynomial
with 8 terms and no negative coefficient. -/
theorem s1o_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 tay0 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) ^ 2 * (t + 1) ^ 2 * (24 * u ^ 2 * t
      + 6 * u * t ^ 2 + 24 * u ^ 2 + 42 * u * t + 5 * t ^ 2 + 30 * u + 13 * t + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern2, tay0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 1)` of the box `S1O`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1o_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 tay1 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) * (u + t + 1) * (t + 1) * (60 * u ^ 3 * t ^ 2
      + 22 * u ^ 2 * t ^ 3 + 180 * u ^ 3 * t + 254 * u ^ 2 * t ^ 2 + 48 * u * t ^ 3 + 96 * u ^ 3
      + 466 * u ^ 2 * t + 270 * u * t ^ 2 + 24 * t ^ 3 + 210 * u ^ 2 + 366 * u * t + 78 * t ^ 2
      + 144 * u + 84 * t + 30)
    from by positivity).trans_eq (by
    simp only [cf, bern2, tay1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 2)` of the box `S1O`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1o_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 tay2 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (24 * u ^ 5 * t ^ 2 + 48 * u ^ 4 * t ^ 3 + 22 * u ^ 3 * t ^ 4
      + 72 * u ^ 5 * t + 360 * u ^ 4 * t ^ 2 + 381 * u ^ 3 * t ^ 3 + 97 * u ^ 2 * t ^ 4 + 24 * u ^ 5
      + 564 * u ^ 4 * t + 1326 * u ^ 3 * t ^ 2 + 809 * u ^ 2 * t ^ 3 + 116 * u * t ^ 4 + 204 * u ^ 4
      + 1489 * u ^ 3 * t + 1921 * u ^ 2 * t ^ 2 + 642 * u * t ^ 3 + 42 * t ^ 4 + 498 * u ^ 3
      + 1731 * u ^ 2 * t + 1182 * u * t ^ 2 + 168 * t ^ 3 + 522 * u ^ 2 + 902 * u * t + 252 * t ^ 2
      + 246 * u + 168 * t + 42)
    from by positivity).trans_eq (by
    simp only [cf, bern2, tay2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 3)` of the box `S1O`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1o_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 tay3 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) * (12 * u ^ 3 * t ^ 2 + 6 * u ^ 2 * t ^ 3 + 72 * u ^ 3 * t
      + 126 * u ^ 2 * t ^ 2 + 46 * u * t ^ 3 + 36 * u ^ 3 + 258 * u ^ 2 * t + 224 * u * t ^ 2
      + 32 * t ^ 3 + 114 * u ^ 2 + 280 * u * t + 90 * t ^ 2 + 102 * u + 84 * t + 26)
    from by positivity).trans_eq (by
    simp only [cf, bern2, tay3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 4)` of the box `S1O`: a product of simple factors and a polynomial
with 5 terms and no negative coefficient. -/
theorem s1o_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 tay4 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (18 * u * t + 9 * t ^ 2 + 12 * u + 15 * t + 6)
    from by positivity).trans_eq (by
    simp only [cf, bern2, tay4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 0)` of the box `S1O`: a product of simple factors and a polynomial
with 8 terms and no negative coefficient. -/
theorem s1o_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 tay0 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) ^ 2 * (t + 1) ^ 2 * (16 * u ^ 2 * t
      + 6 * u * t ^ 2 + 16 * u ^ 2 + 36 * u * t + 7 * t ^ 2 + 26 * u + 17 * t + 10)
    from by positivity).trans_eq (by
    simp only [cf, bern3, tay0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 1)` of the box `S1O`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1o_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 tay1 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) * (u + t + 1) * (t + 1) * (40 * u ^ 3 * t ^ 2
      + 20 * u ^ 2 * t ^ 3 + 116 * u ^ 3 * t + 200 * u ^ 2 * t ^ 2 + 52 * u * t ^ 3 + 60 * u ^ 3
      + 352 * u ^ 2 * t + 258 * u * t ^ 2 + 30 * t ^ 3 + 156 * u ^ 2 + 338 * u * t + 96 * t ^ 2
      + 132 * u + 102 * t + 36)
    from by positivity).trans_eq (by
    simp only [cf, bern3, tay1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 2)` of the box `S1O`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1o_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 tay2 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) * (u + t + 1) * (16 * u ^ 3 * t ^ 2 + 20 * u ^ 2 * t ^ 3
      + 48 * u ^ 3 * t + 176 * u ^ 2 * t ^ 2 + 74 * u * t ^ 3 + 16 * u ^ 3 + 276 * u ^ 2 * t
      + 320 * u * t ^ 2 + 48 * t ^ 3 + 104 * u ^ 2 + 382 * u * t + 144 * t ^ 2 + 136 * u + 144 * t
      + 48)
    from by positivity).trans_eq (by
    simp only [cf, bern3, tay2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 3)` of the box `S1O`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1o_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 tay3 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) * (8 * u ^ 3 * t ^ 2 + 6 * u ^ 2 * t ^ 3 + 48 * u ^ 3 * t
      + 98 * u ^ 2 * t ^ 2 + 44 * u * t ^ 3 + 24 * u ^ 3 + 190 * u ^ 2 * t + 196 * u * t ^ 2
      + 34 * t ^ 3 + 82 * u ^ 2 + 238 * u * t + 96 * t ^ 2 + 86 * u + 90 * t + 28)
    from by positivity).trans_eq (by
    simp only [cf, bern3, tay3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 4)` of the box `S1O`: a product of simple factors and a polynomial
with 5 terms and no negative coefficient. -/
theorem s1o_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 tay4 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (12 * u * t + 9 * t ^ 2 + 8 * u + 15 * t + 6)
    from by positivity).trans_eq (by
    simp only [cf, bern3, tay4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 0)` of the box `S1O`: a product of simple factors and a polynomial
with 8 terms and no negative coefficient. -/
theorem s1o_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 tay0 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) ^ 2 * (t + 1) ^ 2 * (4 * u ^ 2 * t
      + 2 * u * t ^ 2 + 4 * u ^ 2 + 11 * u * t + 3 * t ^ 2 + 8 * u + 7 * t + 4)
    from by positivity).trans_eq (by
    simp only [cf, bern4, tay0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 1)` of the box `S1O`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s1o_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 tay1 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) * (t + 1) * (10 * u ^ 2 * t ^ 2
      + 6 * u * t ^ 3 + 28 * u ^ 2 * t + 46 * u * t ^ 2 + 12 * t ^ 3 + 14 * u ^ 2 + 68 * u * t
      + 38 * t ^ 2 + 28 * u + 40 * t + 14)
    from by positivity).trans_eq (by
    simp only [cf, bern4, tay1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 2)` of the box `S1O`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s1o_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 tay2 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) * (4 * u ^ 2 * t ^ 2 + 6 * u * t ^ 3
      + 12 * u ^ 2 * t + 44 * u * t ^ 2 + 18 * t ^ 3 + 4 * u ^ 2 + 60 * u * t + 54 * t ^ 2 + 22 * u
      + 54 * t + 18)
    from by positivity).trans_eq (by
    simp only [cf, bern4, tay2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 3)` of the box `S1O`: a product of simple factors and a polynomial
with 6 terms and no negative coefficient. -/
theorem s1o_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 tay3 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) * (2 * u * t ^ 2 + 12 * u * t
      + 12 * t ^ 2 + 6 * u + 22 * t + 10)
    from by positivity).trans_eq (by
    simp only [cf, bern4, tay3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 4)` of the box `S1O`: a product of simple factors and a polynomial
with 2 terms and no negative coefficient. -/
theorem s1o_c44 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 tay4 (gS1 u t) u 0 (t + 1) t (u + 1) 0 :=
  (show (0 : ℝ) ≤ u ^ 3 * t ^ 3 * (u + 1) ^ 2 * (u + t + 1) * (3 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, tay4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- **The box `O` of the sheet `S1`:** `x = u`, `y = t`, `x + 1 ≤ y μ` and `0 ≤ x ν ≤ y + 1`. -/
theorem gamS1_boxO {u t mu nu : ℝ} (hu : 0 < u) (ht0 : 0 < t) (hnu : 0 ≤ nu)
    (h1 : u + 1 ≤ mu * t) (h2 : nu * u ≤ t + 1) : 0 ≤ gamS1 u t mu nu := by
  have ht : 0 ≤ t := ht0.le
  exact nonneg_bt (hi := 0) hu (by linarith only [ht0]) (mul_nonneg hnu hu.le) h2 ht0 h1
    (s1o_c00 hu.le ht) (s1o_c01 hu.le ht) (s1o_c02 hu.le ht) (s1o_c03 hu.le ht) (s1o_c04 hu.le ht)
    (s1o_c10 hu.le ht) (s1o_c11 hu.le ht) (s1o_c12 hu.le ht) (s1o_c13 hu.le ht) (s1o_c14 hu.le ht)
    (s1o_c20 hu.le ht) (s1o_c21 hu.le ht) (s1o_c22 hu.le ht) (s1o_c23 hu.le ht) (s1o_c24 hu.le ht)
    (s1o_c30 hu.le ht) (s1o_c31 hu.le ht) (s1o_c32 hu.le ht) (s1o_c33 hu.le ht) (s1o_c34 hu.le ht)
    (s1o_c40 hu.le ht) (s1o_c41 hu.le ht) (s1o_c42 hu.le ht) (s1o_c43 hu.le ht) (s1o_c44 hu.le ht)

/-! ## The box `I1` -/

/-- The coefficient `(0, 0)` of the box `S1I1`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i1_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (4 * u ^ 5 + 8 * u ^ 4 * t
      + 10 * u ^ 3 * t ^ 2 + 8 * u ^ 2 * t ^ 3 + 2 * u * t ^ 4 + 8 * u ^ 4 + 16 * u ^ 3 * t
      + 24 * u ^ 2 * t ^ 2 + 16 * u * t ^ 3 + 3 * t ^ 4 + 4 * u ^ 3 + 8 * u ^ 2 * t + 10 * u * t ^ 2
      + 4 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 1)` of the box `S1I1`: a product of simple factors and a polynomial
with 12 terms and no negative coefficient. -/
theorem s1i1_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 5 * (u + t + 1) ^ 2 * (16 * u ^ 5 + 22 * u ^ 4 * t
      + 18 * u ^ 3 * t ^ 2 + 6 * u ^ 2 * t ^ 3 + 32 * u ^ 4 + 48 * u ^ 3 * t + 46 * u ^ 2 * t ^ 2
      + 12 * u * t ^ 3 + 16 * u ^ 3 + 26 * u ^ 2 * t + 20 * u * t ^ 2 + 2 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 2)` of the box `S1I1`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1i1_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 5 * (24 * u ^ 7 + 90 * u ^ 6 * t + 130 * u ^ 5 * t ^ 2
      + 90 * u ^ 4 * t ^ 3 + 30 * u ^ 3 * t ^ 4 + 4 * u ^ 2 * t ^ 5 + 96 * u ^ 6 + 324 * u ^ 5 * t
      + 427 * u ^ 4 * t ^ 2 + 275 * u ^ 3 * t ^ 3 + 88 * u ^ 2 * t ^ 4 + 12 * u * t ^ 5
      + 144 * u ^ 5 + 432 * u ^ 4 * t + 500 * u ^ 3 * t ^ 2 + 270 * u ^ 2 * t ^ 3 + 64 * u * t ^ 4
      + 4 * t ^ 5 + 96 * u ^ 4 + 252 * u ^ 3 * t + 239 * u ^ 2 * t ^ 2 + 91 * u * t ^ 3 + 10 * t ^ 4
      + 24 * u ^ 3 + 54 * u ^ 2 * t + 36 * u * t ^ 2 + 6 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 3)` of the box `S1I1`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1i1_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 6 * (16 * u ^ 5 + 50 * u ^ 4 * t + 48 * u ^ 3 * t ^ 2
      + 14 * u ^ 2 * t ^ 3 + 48 * u ^ 4 + 130 * u ^ 3 * t + 104 * u ^ 2 * t ^ 2 + 24 * u * t ^ 3
      + 48 * u ^ 3 + 110 * u ^ 2 * t + 62 * u * t ^ 2 + 6 * t ^ 3 + 16 * u ^ 2 + 30 * u * t
      + 6 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 4)` of the box `S1I1`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s1i1_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 6 * (4 * u ^ 4 + 14 * u ^ 3 * t
      + 14 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 8 * u ^ 3 + 24 * u ^ 2 * t + 19 * u * t ^ 2 + 4 * t ^ 3
      + 4 * u ^ 2 + 10 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 0)` of the box `S1I1`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s1i1_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (18 * u ^ 6 + 56 * u ^ 5 * t
      + 86 * u ^ 4 * t ^ 2 + 82 * u ^ 3 * t ^ 3 + 42 * u ^ 2 * t ^ 4 + 8 * u * t ^ 5 + 42 * u ^ 5
      + 136 * u ^ 4 * t + 226 * u ^ 3 * t ^ 2 + 204 * u ^ 2 * t ^ 3 + 85 * u * t ^ 4 + 12 * t ^ 5
      + 30 * u ^ 4 + 100 * u ^ 3 * t + 148 * u ^ 2 * t ^ 2 + 100 * u * t ^ 3 + 23 * t ^ 4
      + 6 * u ^ 3 + 20 * u ^ 2 * t + 24 * u * t ^ 2 + 10 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 1)` of the box `S1I1`: a product of simple factors and a polynomial
with 32 terms and no negative coefficient. -/
theorem s1i1_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 3 * (u + t + 1) * (72 * u ^ 8 + 318 * u ^ 7 * t
      + 600 * u ^ 6 * t ^ 2 + 636 * u ^ 5 * t ^ 3 + 408 * u ^ 4 * t ^ 4 + 150 * u ^ 3 * t ^ 5
      + 24 * u ^ 2 * t ^ 6 + 240 * u ^ 7 + 1020 * u ^ 6 * t + 1882 * u ^ 5 * t ^ 2
      + 1952 * u ^ 4 * t ^ 3 + 1184 * u ^ 3 * t ^ 4 + 382 * u ^ 2 * t ^ 5 + 48 * u * t ^ 6
      + 288 * u ^ 6 + 1174 * u ^ 5 * t + 2018 * u ^ 4 * t ^ 2 + 1836 * u ^ 3 * t ^ 3
      + 876 * u ^ 2 * t ^ 4 + 182 * u * t ^ 5 + 8 * t ^ 6 + 144 * u ^ 5 + 560 * u ^ 4 * t
      + 846 * u ^ 3 * t ^ 2 + 606 * u ^ 2 * t ^ 3 + 186 * u * t ^ 4 + 14 * t ^ 5 + 24 * u ^ 4
      + 88 * u ^ 3 * t + 110 * u ^ 2 * t ^ 2 + 54 * u * t ^ 3 + 6 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 2)` of the box `S1I1`: a product of simple factors and a polynomial
with 36 terms and no negative coefficient. -/
theorem s1i1_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 4 * (108 * u ^ 8 + 510 * u ^ 7 * t + 970 * u ^ 6 * t ^ 2
      + 950 * u ^ 5 * t ^ 3 + 506 * u ^ 4 * t ^ 4 + 140 * u ^ 3 * t ^ 5 + 16 * u ^ 2 * t ^ 6
      + 468 * u ^ 7 + 2058 * u ^ 6 * t + 3633 * u ^ 5 * t ^ 2 + 3299 * u ^ 4 * t ^ 3
      + 1636 * u ^ 3 * t ^ 4 + 428 * u ^ 2 * t ^ 5 + 48 * u * t ^ 6 + 792 * u ^ 6 + 3222 * u ^ 5 * t
      + 5131 * u ^ 4 * t ^ 2 + 4053 * u ^ 3 * t ^ 3 + 1644 * u ^ 2 * t ^ 4 + 308 * u * t ^ 5
      + 16 * t ^ 6 + 648 * u ^ 5 + 2418 * u ^ 4 * t + 3331 * u ^ 3 * t ^ 2 + 2095 * u ^ 2 * t ^ 3
      + 584 * u * t ^ 4 + 52 * t ^ 5 + 252 * u ^ 4 + 852 * u ^ 3 * t + 951 * u ^ 2 * t ^ 2
      + 409 * u * t ^ 3 + 54 * t ^ 4 + 36 * u ^ 3 + 108 * u ^ 2 * t + 88 * u * t ^ 2 + 18 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 3)` of the box `S1I1`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1i1_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 4 * (72 * u ^ 7 + 362 * u ^ 6 * t
      + 708 * u ^ 5 * t ^ 2 + 674 * u ^ 4 * t ^ 3 + 312 * u ^ 3 * t ^ 4 + 56 * u ^ 2 * t ^ 5
      + 240 * u ^ 6 + 1116 * u ^ 5 * t + 1986 * u ^ 4 * t ^ 2 + 1682 * u ^ 3 * t ^ 3
      + 672 * u ^ 2 * t ^ 4 + 100 * u * t ^ 5 + 288 * u ^ 5 + 1226 * u ^ 4 * t
      + 1908 * u ^ 3 * t ^ 2 + 1316 * u ^ 2 * t ^ 3 + 376 * u * t ^ 4 + 28 * t ^ 5 + 144 * u ^ 4
      + 552 * u ^ 3 * t + 708 * u ^ 2 * t ^ 2 + 344 * u * t ^ 3 + 48 * t ^ 4 + 24 * u ^ 3
      + 80 * u ^ 2 * t + 78 * u * t ^ 2 + 20 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 4)` of the box `S1I1`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s1i1_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (18 * u ^ 5 + 78 * u ^ 4 * t
      + 118 * u ^ 3 * t ^ 2 + 74 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 42 * u ^ 4 + 162 * u ^ 3 * t
      + 209 * u ^ 2 * t ^ 2 + 104 * u * t ^ 3 + 16 * t ^ 4 + 30 * u ^ 3 + 100 * u ^ 2 * t
      + 97 * u * t ^ 2 + 26 * t ^ 3 + 6 * u ^ 2 + 16 * u * t + 10 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 0)` of the box `S1I1`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i1_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (32 * u ^ 6 + 100 * u ^ 5 * t
      + 152 * u ^ 4 * t ^ 2 + 138 * u ^ 3 * t ^ 3 + 66 * u ^ 2 * t ^ 4 + 12 * u * t ^ 5 + 91 * u ^ 5
      + 293 * u ^ 4 * t + 461 * u ^ 3 * t ^ 2 + 377 * u ^ 2 * t ^ 3 + 141 * u * t ^ 4 + 18 * t ^ 5
      + 92 * u ^ 4 + 286 * u ^ 3 * t + 384 * u ^ 2 * t ^ 2 + 226 * u * t ^ 3 + 45 * t ^ 4
      + 39 * u ^ 3 + 105 * u ^ 2 * t + 107 * u * t ^ 2 + 35 * t ^ 3 + 6 * u ^ 2 + 12 * u * t
      + 8 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 1)` of the box `S1I1`: a product of simple factors and a polynomial
with 36 terms and no negative coefficient. -/
theorem s1i1_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 3 * (u + t + 1) * (128 * u ^ 8 + 558 * u ^ 7 * t
      + 1034 * u ^ 6 * t ^ 2 + 1068 * u ^ 5 * t ^ 3 + 662 * u ^ 4 * t ^ 4 + 234 * u ^ 3 * t ^ 5
      + 36 * u ^ 2 * t ^ 6 + 492 * u ^ 7 + 2058 * u ^ 6 * t + 3676 * u ^ 5 * t ^ 2
      + 3624 * u ^ 4 * t ^ 3 + 2060 * u ^ 3 * t ^ 4 + 618 * u ^ 2 * t ^ 5 + 72 * u * t ^ 6
      + 732 * u ^ 6 + 2874 * u ^ 5 * t + 4650 * u ^ 4 * t ^ 2 + 3902 * u ^ 3 * t ^ 3
      + 1696 * u ^ 2 * t ^ 4 + 318 * u * t ^ 5 + 12 * t ^ 6 + 524 * u ^ 5 + 1862 * u ^ 4 * t
      + 2544 * u ^ 3 * t ^ 2 + 1624 * u ^ 2 * t ^ 3 + 442 * u * t ^ 4 + 30 * t ^ 5 + 180 * u ^ 4
      + 544 * u ^ 3 * t + 576 * u ^ 2 * t ^ 2 + 236 * u * t ^ 3 + 24 * t ^ 4 + 24 * u ^ 3
      + 56 * u ^ 2 * t + 40 * u * t ^ 2 + 6 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 2)` of the box `S1I1`: a product of simple factors and a polynomial
with 39 terms and no negative coefficient. -/
theorem s1i1_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 4 * (192 * u ^ 8 + 882 * u ^ 7 * t + 1630 * u ^ 6 * t ^ 2
      + 1550 * u ^ 5 * t ^ 3 + 802 * u ^ 4 * t ^ 4 + 216 * u ^ 3 * t ^ 5 + 24 * u ^ 2 * t ^ 6
      + 930 * u ^ 7 + 3960 * u ^ 6 * t + 6724 * u ^ 5 * t ^ 2 + 5839 * u ^ 4 * t ^ 3
      + 2757 * u ^ 3 * t ^ 4 + 684 * u ^ 2 * t ^ 5 + 72 * u * t ^ 6 + 1836 * u ^ 6
      + 7128 * u ^ 5 * t + 10705 * u ^ 4 * t ^ 2 + 7907 * u ^ 3 * t ^ 3 + 2982 * u ^ 2 * t ^ 4
      + 516 * u * t ^ 5 + 24 * t ^ 6 + 1884 * u ^ 5 + 6504 * u ^ 4 * t + 8192 * u ^ 3 * t ^ 2
      + 4689 * u ^ 2 * t ^ 3 + 1189 * u * t ^ 4 + 96 * t ^ 5 + 1056 * u ^ 4 + 3114 * u ^ 3 * t
      + 3033 * u ^ 2 * t ^ 2 + 1155 * u * t ^ 3 + 138 * t ^ 4 + 306 * u ^ 3 + 720 * u ^ 2 * t
      + 470 * u * t ^ 2 + 84 * t ^ 3 + 36 * u ^ 2 + 60 * u * t + 18 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 3)` of the box `S1I1`: a product of simple factors and a polynomial
with 30 terms and no negative coefficient. -/
theorem s1i1_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 4 * (128 * u ^ 7 + 618 * u ^ 6 * t
      + 1166 * u ^ 5 * t ^ 2 + 1074 * u ^ 4 * t ^ 3 + 482 * u ^ 3 * t ^ 4 + 84 * u ^ 2 * t ^ 5
      + 492 * u ^ 6 + 2174 * u ^ 5 * t + 3674 * u ^ 4 * t ^ 2 + 2950 * u ^ 3 * t ^ 3
      + 1114 * u ^ 2 * t ^ 4 + 156 * u * t ^ 5 + 732 * u ^ 5 + 2890 * u ^ 4 * t
      + 4160 * u ^ 3 * t ^ 2 + 2650 * u ^ 2 * t ^ 3 + 698 * u * t ^ 4 + 48 * t ^ 5 + 524 * u ^ 4
      + 1778 * u ^ 3 * t + 2024 * u ^ 2 * t ^ 2 + 884 * u * t ^ 3 + 114 * t ^ 4 + 180 * u ^ 3
      + 492 * u ^ 2 * t + 392 * u * t ^ 2 + 86 * t ^ 3 + 24 * u ^ 2 + 48 * u * t + 20 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 4)` of the box `S1I1`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i1_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (32 * u ^ 5 + 130 * u ^ 4 * t
      + 188 * u ^ 3 * t ^ 2 + 114 * u ^ 2 * t ^ 3 + 24 * u * t ^ 4 + 91 * u ^ 4 + 321 * u ^ 3 * t
      + 381 * u ^ 2 * t ^ 2 + 174 * u * t ^ 3 + 24 * t ^ 4 + 92 * u ^ 3 + 266 * u ^ 2 * t
      + 225 * u * t ^ 2 + 54 * t ^ 3 + 39 * u ^ 2 + 83 * u * t + 38 * t ^ 2 + 6 * u + 8 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 0)` of the box `S1I1`: a product of simple factors and a polynomial
with 26 terms and no negative coefficient. -/
theorem s1i1_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (26 * u ^ 6 + 80 * u ^ 5 * t
      + 118 * u ^ 4 * t ^ 2 + 102 * u ^ 3 * t ^ 3 + 46 * u ^ 2 * t ^ 4 + 8 * u * t ^ 5 + 91 * u ^ 5
      + 278 * u ^ 4 * t + 405 * u ^ 3 * t ^ 2 + 302 * u ^ 2 * t ^ 3 + 103 * u * t ^ 4 + 12 * t ^ 5
      + 121 * u ^ 4 + 334 * u ^ 3 * t + 399 * u ^ 2 * t ^ 2 + 208 * u * t ^ 3 + 37 * t ^ 4
      + 75 * u ^ 3 + 168 * u ^ 2 * t + 145 * u * t ^ 2 + 40 * t ^ 3 + 21 * u ^ 2 + 34 * u * t
      + 17 * t ^ 2 + 2 * u + 2 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 1)` of the box `S1I1`: a product of simple factors and a polynomial
with 39 terms and no negative coefficient. -/
theorem s1i1_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 3 * (u + t + 1) * (104 * u ^ 8 + 442 * u ^ 7 * t
      + 796 * u ^ 6 * t ^ 2 + 796 * u ^ 5 * t ^ 3 + 476 * u ^ 4 * t ^ 4 + 162 * u ^ 3 * t ^ 5
      + 24 * u ^ 2 * t ^ 6 + 468 * u ^ 7 + 1874 * u ^ 6 * t + 3180 * u ^ 5 * t ^ 2
      + 2956 * u ^ 4 * t ^ 3 + 1576 * u ^ 3 * t ^ 4 + 442 * u ^ 2 * t ^ 5 + 48 * u * t ^ 6
      + 848 * u ^ 6 + 3082 * u ^ 5 * t + 4596 * u ^ 4 * t ^ 2 + 3542 * u ^ 3 * t ^ 3
      + 1412 * u ^ 2 * t ^ 4 + 242 * u * t ^ 5 + 8 * t ^ 6 + 784 * u ^ 5 + 2466 * u ^ 4 * t
      + 3006 * u ^ 3 * t ^ 2 + 1720 * u ^ 2 * t ^ 3 + 422 * u * t ^ 4 + 26 * t ^ 5 + 384 * u ^ 4
      + 982 * u ^ 3 * t + 894 * u ^ 2 * t ^ 2 + 320 * u * t ^ 3 + 30 * t ^ 4 + 92 * u ^ 3
      + 176 * u ^ 2 * t + 102 * u * t ^ 2 + 14 * t ^ 3 + 8 * u ^ 2 + 10 * u * t + 2 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 2)` of the box `S1I1`: a product of simple factors and a polynomial
with 32 terms and no negative coefficient. -/
theorem s1i1_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 4 * (u + t + 1) * (156 * u ^ 7 + 534 * u ^ 6 * t
      + 696 * u ^ 5 * t ^ 2 + 434 * u ^ 4 * t ^ 3 + 132 * u ^ 3 * t ^ 4 + 16 * u ^ 2 * t ^ 5
      + 702 * u ^ 6 + 2226 * u ^ 5 * t + 2654 * u ^ 4 * t ^ 2 + 1506 * u ^ 3 * t ^ 3
      + 420 * u ^ 2 * t ^ 4 + 48 * u * t ^ 5 + 1272 * u ^ 5 + 3576 * u ^ 4 * t
      + 3616 * u ^ 3 * t ^ 2 + 1632 * u ^ 2 * t ^ 3 + 316 * u * t ^ 4 + 16 * t ^ 5 + 1176 * u ^ 4
      + 2760 * u ^ 3 * t + 2154 * u ^ 2 * t ^ 2 + 654 * u * t ^ 3 + 60 * t ^ 4 + 576 * u ^ 3
      + 1032 * u ^ 2 * t + 536 * u * t ^ 2 + 78 * t ^ 3 + 138 * u ^ 2 + 162 * u * t + 40 * t ^ 2
      + 12 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 3)` of the box `S1I1`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i1_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 4 * (u + t + 1) * (104 * u ^ 6 + 374 * u ^ 5 * t
      + 490 * u ^ 4 * t ^ 2 + 276 * u ^ 3 * t ^ 3 + 56 * u ^ 2 * t ^ 4 + 364 * u ^ 5
      + 1188 * u ^ 4 * t + 1372 * u ^ 3 * t ^ 2 + 656 * u ^ 2 * t ^ 3 + 108 * u * t ^ 4
      + 484 * u ^ 4 + 1346 * u ^ 3 * t + 1242 * u ^ 2 * t ^ 2 + 420 * u * t ^ 3 + 36 * t ^ 4
      + 300 * u ^ 3 + 652 * u ^ 2 * t + 418 * u * t ^ 2 + 72 * t ^ 3 + 84 * u ^ 2 + 126 * u * t
      + 42 * t ^ 2 + 8 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 4)` of the box `S1I1`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i1_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (u + t + 1) * (26 * u ^ 4 + 72 * u ^ 3 * t
      + 62 * u ^ 2 * t ^ 2 + 16 * u * t ^ 3 + 65 * u ^ 3 + 149 * u ^ 2 * t + 96 * u * t ^ 2
      + 16 * t ^ 3 + 56 * u ^ 2 + 89 * u * t + 30 * t ^ 2 + 19 * u + 16 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 0)` of the box `S1I1`: a product of simple factors and a polynomial
with 26 terms and no negative coefficient. -/
theorem s1i1_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (8 * u ^ 6 + 24 * u ^ 5 * t
      + 34 * u ^ 4 * t ^ 2 + 28 * u ^ 3 * t ^ 3 + 12 * u ^ 2 * t ^ 4 + 2 * u * t ^ 5 + 34 * u ^ 5
      + 97 * u ^ 4 * t + 130 * u ^ 3 * t ^ 2 + 89 * u ^ 2 * t ^ 3 + 28 * u * t ^ 4 + 3 * t ^ 5
      + 55 * u ^ 4 + 136 * u ^ 3 * t + 145 * u ^ 2 * t ^ 2 + 68 * u * t ^ 3 + 11 * t ^ 4
      + 42 * u ^ 3 + 83 * u ^ 2 * t + 62 * u * t ^ 2 + 15 * t ^ 3 + 15 * u ^ 2 + 22 * u * t
      + 9 * t ^ 2 + 2 * u + 2 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 1)` of the box `S1I1`: a product of simple factors and a polynomial
with 30 terms and no negative coefficient. -/
theorem s1i1_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (32 * u ^ 7 + 100 * u ^ 6 * t
      + 130 * u ^ 5 * t ^ 2 + 92 * u ^ 4 * t ^ 3 + 36 * u ^ 3 * t ^ 4 + 6 * u ^ 2 * t ^ 5
      + 136 * u ^ 6 + 402 * u ^ 5 * t + 490 * u ^ 4 * t ^ 2 + 312 * u ^ 3 * t ^ 3
      + 100 * u ^ 2 * t ^ 4 + 12 * u * t ^ 5 + 220 * u ^ 5 + 574 * u ^ 4 * t + 580 * u ^ 3 * t ^ 2
      + 276 * u ^ 2 * t ^ 3 + 54 * u * t ^ 4 + 2 * t ^ 5 + 168 * u ^ 4 + 364 * u ^ 3 * t
      + 276 * u ^ 2 * t ^ 2 + 82 * u * t ^ 3 + 6 * t ^ 4 + 60 * u ^ 3 + 102 * u ^ 2 * t
      + 50 * u * t ^ 2 + 6 * t ^ 3 + 8 * u ^ 2 + 10 * u * t + 2 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 2)` of the box `S1I1`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i1_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (48 * u ^ 6 + 108 * u ^ 5 * t
      + 86 * u ^ 4 * t ^ 2 + 30 * u ^ 3 * t ^ 3 + 4 * u ^ 2 * t ^ 4 + 204 * u ^ 5 + 420 * u ^ 4 * t
      + 302 * u ^ 3 * t ^ 2 + 96 * u ^ 2 * t ^ 3 + 12 * u * t ^ 4 + 330 * u ^ 4 + 576 * u ^ 3 * t
      + 328 * u ^ 2 * t ^ 2 + 72 * u * t ^ 3 + 4 * t ^ 4 + 252 * u ^ 3 + 342 * u ^ 2 * t
      + 132 * u * t ^ 2 + 14 * t ^ 3 + 90 * u ^ 2 + 84 * u * t + 16 * t ^ 2 + 12 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 3)` of the box `S1I1`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s1i1_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) * (u + t) ^ 4 * (u + t + 1) ^ 2 * (32 * u ^ 5 + 76 * u ^ 4 * t
      + 58 * u ^ 3 * t ^ 2 + 14 * u ^ 2 * t ^ 3 + 104 * u ^ 4 + 218 * u ^ 3 * t
      + 142 * u ^ 2 * t ^ 2 + 28 * u * t ^ 3 + 116 * u ^ 3 + 196 * u ^ 2 * t + 92 * u * t ^ 2
      + 10 * t ^ 3 + 52 * u ^ 2 + 64 * u * t + 16 * t ^ 2 + 8 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 4)` of the box `S1I1`: a product of simple factors and a polynomial
with 9 terms and no negative coefficient. -/
theorem s1i1_c44 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u 0 t :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (u + t + 1) ^ 2 * (8 * u ^ 3 + 12 * u ^ 2 * t
      + 4 * u * t ^ 2 + 18 * u ^ 2 + 19 * u * t + 4 * t ^ 2 + 11 * u + 6 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- **The box `I1` of the sheet `S1`:** `x = u + t`, `y = u`, `0 ≤ y μ ≤ t` and
`0 ≤ x ν ≤ y + 1`. -/
theorem gamS1_boxI1 {u t mu nu : ℝ} (hu : 0 < u) (ht0 : 0 < t) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (h1 : mu * u ≤ t) (h2 : nu * (u + t) ≤ u + 1) : 0 ≤ gamS1 (u + t) u mu nu := by
  have ht : 0 ≤ t := ht0.le
  exact nonneg_bb (add_pos hu ht0) (by linarith only [hu]) (mul_nonneg hnu (add_pos hu ht0).le) h2
    hu ht0 (mul_nonneg hmu hu.le) h1
    (s1i1_c00 hu.le ht) (s1i1_c01 hu.le ht) (s1i1_c02 hu.le ht) (s1i1_c03 hu.le ht)
    (s1i1_c04 hu.le ht) (s1i1_c10 hu.le ht) (s1i1_c11 hu.le ht) (s1i1_c12 hu.le ht)
    (s1i1_c13 hu.le ht) (s1i1_c14 hu.le ht) (s1i1_c20 hu.le ht) (s1i1_c21 hu.le ht)
    (s1i1_c22 hu.le ht) (s1i1_c23 hu.le ht) (s1i1_c24 hu.le ht) (s1i1_c30 hu.le ht)
    (s1i1_c31 hu.le ht) (s1i1_c32 hu.le ht) (s1i1_c33 hu.le ht) (s1i1_c34 hu.le ht)
    (s1i1_c40 hu.le ht) (s1i1_c41 hu.le ht) (s1i1_c42 hu.le ht) (s1i1_c43 hu.le ht)
    (s1i1_c44 hu.le ht)

/-! ## The box `I2` -/

/-- The coefficient `(0, 0)` of the box `S1I2`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s1i2_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 6 * (4 * u ^ 4 + 14 * u ^ 3 * t
      + 14 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 8 * u ^ 3 + 24 * u ^ 2 * t + 19 * u * t ^ 2 + 4 * t ^ 3
      + 4 * u ^ 2 + 10 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 1)` of the box `S1I2`: a product of simple factors and a polynomial
with 9 terms and no negative coefficient. -/
theorem s1i2_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 6 * (22 * u ^ 3 + 64 * u ^ 2 * t + 58 * u * t ^ 2
      + 16 * t ^ 3 + 32 * u ^ 2 + 60 * u * t + 26 * t ^ 2 + 10 * u + 10 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 2)` of the box `S1I2`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i2_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (46 * u ^ 5 + 162 * u ^ 4 * t
      + 210 * u ^ 3 * t ^ 2 + 118 * u ^ 2 * t ^ 3 + 24 * u * t ^ 4 + 139 * u ^ 4 + 401 * u ^ 3 * t
      + 412 * u ^ 2 * t ^ 2 + 174 * u * t ^ 3 + 24 * t ^ 4 + 152 * u ^ 3 + 342 * u ^ 2 * t
      + 250 * u * t ^ 2 + 58 * t ^ 3 + 71 * u ^ 2 + 115 * u * t + 46 * t ^ 2 + 12 * u + 12 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 3)` of the box `S1I2`: a product of simple factors and a polynomial
with 10 terms and no negative coefficient. -/
theorem s1i2_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 5 * (u + t + 1) * (44 * u ^ 3 + 98 * u ^ 2 * t
      + 70 * u * t ^ 2 + 16 * t ^ 3 + 78 * u ^ 2 + 110 * u * t + 38 * t ^ 2 + 44 * u + 30 * t + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 4)` of the box `S1I2`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i2_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (16 * u ^ 4 + 32 * u ^ 3 * t
      + 20 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 44 * u ^ 3 + 68 * u ^ 2 * t + 31 * u * t ^ 2
      + 4 * t ^ 3 + 40 * u ^ 2 + 42 * u * t + 10 * t ^ 2 + 15 * u + 8 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 0)` of the box `S1I2`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s1i2_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (18 * u ^ 5 + 78 * u ^ 4 * t
      + 118 * u ^ 3 * t ^ 2 + 74 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 42 * u ^ 4 + 162 * u ^ 3 * t
      + 209 * u ^ 2 * t ^ 2 + 104 * u * t ^ 3 + 16 * t ^ 4 + 30 * u ^ 3 + 100 * u ^ 2 * t
      + 97 * u * t ^ 2 + 26 * t ^ 3 + 6 * u ^ 2 + 16 * u * t + 10 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 1)` of the box `S1I2`: a product of simple factors and a polynomial
with 18 terms and no negative coefficient. -/
theorem s1i2_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 4 * (94 * u ^ 5 + 460 * u ^ 4 * t
      + 878 * u ^ 3 * t ^ 2 + 816 * u ^ 2 * t ^ 3 + 368 * u * t ^ 4 + 64 * t ^ 5 + 158 * u ^ 4
      + 638 * u ^ 3 * t + 944 * u ^ 2 * t ^ 2 + 604 * u * t ^ 3 + 140 * t ^ 4 + 72 * u ^ 3
      + 246 * u ^ 2 * t + 272 * u * t ^ 2 + 96 * t ^ 3 + 8 * u ^ 2 + 26 * u * t + 20 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 2)` of the box `S1I2`: a product of simple factors and a polynomial
with 26 terms and no negative coefficient. -/
theorem s1i2_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (196 * u ^ 6 + 884 * u ^ 5 * t
      + 1568 * u ^ 4 * t ^ 2 + 1364 * u ^ 3 * t ^ 3 + 580 * u ^ 2 * t ^ 4 + 96 * u * t ^ 5
      + 633 * u ^ 5 + 2483 * u ^ 4 * t + 3724 * u ^ 3 * t ^ 2 + 2630 * u ^ 2 * t ^ 3
      + 852 * u * t ^ 4 + 96 * t ^ 5 + 769 * u ^ 4 + 2577 * u ^ 3 * t + 3102 * u ^ 2 * t ^ 2
      + 1574 * u * t ^ 3 + 280 * t ^ 4 + 433 * u ^ 3 + 1213 * u ^ 2 * t + 1064 * u * t ^ 2
      + 292 * t ^ 3 + 111 * u ^ 2 + 253 * u * t + 126 * t ^ 2 + 10 * u + 18 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 3)` of the box `S1I2`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i2_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 3 * (u + t + 1) * (192 * u ^ 5 + 800 * u ^ 4 * t
      + 1312 * u ^ 3 * t ^ 2 + 1056 * u ^ 2 * t ^ 3 + 416 * u * t ^ 4 + 64 * t ^ 5 + 388 * u ^ 4
      + 1318 * u ^ 3 * t + 1650 * u ^ 2 * t ^ 2 + 900 * u * t ^ 3 + 180 * t ^ 4 + 274 * u ^ 3
      + 734 * u ^ 2 * t + 638 * u * t ^ 2 + 180 * t ^ 3 + 80 * u ^ 2 + 158 * u * t + 74 * t ^ 2
      + 8 * u + 10 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 4)` of the box `S1I2`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i2_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (72 * u ^ 5
      + 208 * u ^ 4 * t + 218 * u ^ 3 * t ^ 2 + 98 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 220 * u ^ 4
      + 528 * u ^ 3 * t + 441 * u ^ 2 * t ^ 2 + 148 * u * t ^ 3 + 16 * t ^ 4 + 234 * u ^ 3
      + 440 * u ^ 2 * t + 257 * u * t ^ 2 + 46 * t ^ 3 + 113 * u ^ 2 + 150 * u * t + 46 * t ^ 2
      + 25 * u + 18 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 0)` of the box `S1I2`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i2_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (32 * u ^ 5 + 130 * u ^ 4 * t
      + 188 * u ^ 3 * t ^ 2 + 114 * u ^ 2 * t ^ 3 + 24 * u * t ^ 4 + 91 * u ^ 4 + 321 * u ^ 3 * t
      + 381 * u ^ 2 * t ^ 2 + 174 * u * t ^ 3 + 24 * t ^ 4 + 92 * u ^ 3 + 266 * u ^ 2 * t
      + 225 * u * t ^ 2 + 54 * t ^ 3 + 39 * u ^ 2 + 83 * u * t + 38 * t ^ 2 + 6 * u + 8 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 1)` of the box `S1I2`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i2_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 4 * (158 * u ^ 5 + 754 * u ^ 4 * t
      + 1406 * u ^ 3 * t ^ 2 + 1278 * u ^ 2 * t ^ 3 + 564 * u * t ^ 4 + 96 * t ^ 5 + 328 * u ^ 4
      + 1300 * u ^ 3 * t + 1880 * u ^ 2 * t ^ 2 + 1172 * u * t ^ 3 + 264 * t ^ 4 + 230 * u ^ 3
      + 744 * u ^ 2 * t + 770 * u * t ^ 2 + 254 * t ^ 3 + 68 * u ^ 2 + 168 * u * t + 98 * t ^ 2
      + 8 * u + 12 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 2)` of the box `S1I2`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1i2_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (322 * u ^ 6 + 1430 * u ^ 5 * t
      + 2494 * u ^ 4 * t ^ 2 + 2130 * u ^ 3 * t ^ 3 + 888 * u ^ 2 * t ^ 4 + 144 * u * t ^ 5
      + 1144 * u ^ 5 + 4411 * u ^ 4 * t + 6459 * u ^ 3 * t ^ 2 + 4416 * u ^ 2 * t ^ 3
      + 1368 * u * t ^ 4 + 144 * t ^ 5 + 1603 * u ^ 4 + 5237 * u ^ 3 * t + 6078 * u ^ 2 * t ^ 2
      + 2940 * u * t ^ 3 + 492 * t ^ 4 + 1130 * u ^ 3 + 2997 * u ^ 2 * t + 2467 * u * t ^ 2
      + 630 * t ^ 3 + 423 * u ^ 2 + 831 * u * t + 366 * t ^ 2 + 80 * u + 90 * t + 6)
    from by positivity).trans_eq (by
    simp only [cf, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 3)` of the box `S1I2`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s1i2_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 3 * (u + t + 1) * (316 * u ^ 5 + 1294 * u ^ 4 * t
      + 2084 * u ^ 3 * t ^ 2 + 1646 * u ^ 2 * t ^ 3 + 636 * u * t ^ 4 + 96 * t ^ 5 + 734 * u ^ 4
      + 2448 * u ^ 3 * t + 3002 * u ^ 2 * t ^ 2 + 1600 * u * t ^ 3 + 312 * t ^ 4 + 632 * u ^ 3
      + 1636 * u ^ 2 * t + 1374 * u * t ^ 2 + 374 * t ^ 3 + 248 * u ^ 2 + 452 * u * t + 198 * t ^ 2
      + 42 * u + 42 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 4)` of the box `S1I2`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i2_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (120 * u ^ 5
      + 336 * u ^ 4 * t + 342 * u ^ 3 * t ^ 2 + 150 * u ^ 2 * t ^ 3 + 24 * u * t ^ 4 + 404 * u ^ 4
      + 920 * u ^ 3 * t + 731 * u ^ 2 * t ^ 2 + 234 * u * t ^ 3 + 24 * t ^ 4 + 486 * u ^ 3
      + 848 * u ^ 2 * t + 463 * u * t ^ 2 + 78 * t ^ 3 + 275 * u ^ 2 + 328 * u * t + 92 * t ^ 2
      + 75 * u + 46 * t + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 0)` of the box `S1I2`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i2_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (u + t + 1) * (26 * u ^ 4 + 72 * u ^ 3 * t
      + 62 * u ^ 2 * t ^ 2 + 16 * u * t ^ 3 + 65 * u ^ 3 + 149 * u ^ 2 * t + 96 * u * t ^ 2
      + 16 * t ^ 3 + 56 * u ^ 2 + 89 * u * t + 30 * t ^ 2 + 19 * u + 16 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 1)` of the box `S1I2`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1i2_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 4 * (u + t + 1) * (122 * u ^ 4 + 438 * u ^ 3 * t
      + 572 * u ^ 2 * t ^ 2 + 320 * u * t ^ 3 + 64 * t ^ 4 + 198 * u ^ 3 + 562 * u ^ 2 * t
      + 512 * u * t ^ 2 + 148 * t ^ 3 + 116 * u ^ 2 + 232 * u * t + 112 * t ^ 2 + 28 * u + 30 * t
      + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 2)` of the box `S1I2`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i2_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) * (240 * u ^ 5 + 800 * u ^ 4 * t
      + 972 * u ^ 3 * t ^ 2 + 508 * u ^ 2 * t ^ 3 + 96 * u * t ^ 4 + 716 * u ^ 4 + 2034 * u ^ 3 * t
      + 1998 * u ^ 2 * t ^ 2 + 780 * u * t ^ 3 + 96 * t ^ 4 + 838 * u ^ 3 + 1908 * u ^ 2 * t
      + 1330 * u * t ^ 2 + 280 * t ^ 3 + 486 * u ^ 2 + 786 * u * t + 288 * t ^ 2 + 140 * u + 120 * t
      + 16)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 3)` of the box `S1I2`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s1i2_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 3 * (u + t + 1) * (232 * u ^ 5 + 932 * u ^ 4 * t
      + 1472 * u ^ 3 * t ^ 2 + 1140 * u ^ 2 * t ^ 3 + 432 * u * t ^ 4 + 64 * t ^ 5 + 620 * u ^ 4
      + 2012 * u ^ 3 * t + 2400 * u ^ 2 * t ^ 2 + 1244 * u * t ^ 3 + 236 * t ^ 4 + 628 * u ^ 3
      + 1556 * u ^ 2 * t + 1254 * u * t ^ 2 + 328 * t ^ 3 + 296 * u ^ 2 + 504 * u * t + 208 * t ^ 2
      + 62 * u + 56 * t + 4)
    from by positivity).trans_eq (by
    simp only [cf, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 4)` of the box `S1I2`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i2_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (88 * u ^ 5
      + 240 * u ^ 4 * t + 238 * u ^ 3 * t ^ 2 + 102 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 324 * u ^ 4
      + 704 * u ^ 3 * t + 535 * u ^ 2 * t ^ 2 + 164 * u * t ^ 3 + 16 * t ^ 4 + 430 * u ^ 3
      + 704 * u ^ 2 * t + 363 * u * t ^ 2 + 58 * t ^ 3 + 271 * u ^ 2 + 298 * u * t + 78 * t ^ 2
      + 83 * u + 46 * t + 10)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 0)` of the box `S1I2`: a product of simple factors and a polynomial
with 9 terms and no negative coefficient. -/
theorem s1i2_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern0 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (u + t + 1) ^ 2 * (8 * u ^ 3 + 12 * u ^ 2 * t
      + 4 * u * t ^ 2 + 18 * u ^ 2 + 19 * u * t + 4 * t ^ 2 + 11 * u + 6 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 1)` of the box `S1I2`: a product of simple factors and a polynomial
with 10 terms and no negative coefficient. -/
theorem s1i2_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern1 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (36 * u ^ 3 + 86 * u ^ 2 * t
      + 66 * u * t ^ 2 + 16 * t ^ 3 + 46 * u ^ 2 + 76 * u * t + 30 * t ^ 2 + 18 * u + 16 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 2)` of the box `S1I2`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i2_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern2 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (68 * u ^ 4
      + 150 * u ^ 3 * t + 106 * u ^ 2 * t ^ 2 + 24 * u * t ^ 3 + 170 * u ^ 3 + 306 * u ^ 2 * t
      + 162 * u * t ^ 2 + 24 * t ^ 3 + 160 * u ^ 2 + 204 * u * t + 58 * t ^ 2 + 66 * u + 44 * t
      + 10)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 3)` of the box `S1I2`: a product of simple factors and a polynomial
with 15 terms and no negative coefficient. -/
theorem s1i2_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern3 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 3 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (64 * u ^ 4
      + 188 * u ^ 3 * t + 202 * u ^ 2 * t ^ 2 + 94 * u * t ^ 3 + 16 * t ^ 4 + 132 * u ^ 3
      + 296 * u ^ 2 * t + 214 * u * t ^ 2 + 50 * t ^ 3 + 94 * u ^ 2 + 146 * u * t + 54 * t ^ 2
      + 26 * u + 22 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 4)` of the box `S1I2`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i2_c44 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern4 (gS1 (u + t) u) (u + t) 0 (u + 1) u t (u + t + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (24 * u ^ 5 + 64 * u ^ 4 * t
      + 62 * u ^ 3 * t ^ 2 + 26 * u ^ 2 * t ^ 3 + 4 * u * t ^ 4 + 96 * u ^ 4 + 200 * u ^ 3 * t
      + 146 * u ^ 2 * t ^ 2 + 43 * u * t ^ 3 + 4 * t ^ 4 + 138 * u ^ 3 + 214 * u ^ 2 * t
      + 105 * u * t ^ 2 + 16 * t ^ 3 + 94 * u ^ 2 + 97 * u * t + 24 * t ^ 2 + 31 * u + 16 * t + 4)
    from by positivity).trans_eq (by
    simp only [cf, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- **The box `I2` of the sheet `S1`:** `x = u + t`, `y = u`, `t ≤ y μ ≤ x + 1` and
`0 ≤ x ν ≤ y + 1`. -/
theorem gamS1_boxI2 {u t mu nu : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hnu : 0 ≤ nu)
    (h1 : t ≤ mu * u) (h1' : mu * u ≤ u + t + 1) (h2 : nu * (u + t) ≤ u + 1) :
    0 ≤ gamS1 (u + t) u mu nu := by
  have hx : 0 < u + t := by linarith only [hu, ht]
  exact nonneg_bb hx (by linarith only [hu]) (mul_nonneg hnu hx.le) h2 hu
    (by linarith only [hu]) h1 h1'
    (s1i2_c00 hu.le ht) (s1i2_c01 hu.le ht) (s1i2_c02 hu.le ht) (s1i2_c03 hu.le ht)
    (s1i2_c04 hu.le ht) (s1i2_c10 hu.le ht) (s1i2_c11 hu.le ht) (s1i2_c12 hu.le ht)
    (s1i2_c13 hu.le ht) (s1i2_c14 hu.le ht) (s1i2_c20 hu.le ht) (s1i2_c21 hu.le ht)
    (s1i2_c22 hu.le ht) (s1i2_c23 hu.le ht) (s1i2_c24 hu.le ht) (s1i2_c30 hu.le ht)
    (s1i2_c31 hu.le ht) (s1i2_c32 hu.le ht) (s1i2_c33 hu.le ht) (s1i2_c34 hu.le ht)
    (s1i2_c40 hu.le ht) (s1i2_c41 hu.le ht) (s1i2_c42 hu.le ht) (s1i2_c43 hu.le ht)
    (s1i2_c44 hu.le ht)

end ElevenC

end Gtz
