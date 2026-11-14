/-
# Bernstein forms of degree four on real numbers (agent LA23)

## What this module does

A polynomial `A(μ) = G₀ + G₁ μ + G₂ μ² + G₃ μ³ + G₄ μ⁴` and a scale `s > 0`.  On an interval
`lo ≤ μ s ≤ hi` the product `(hi - lo)⁴ s⁴ A(μ)` is a sum of the five products
`(μ s - lo)ʲ (hi - μ s)⁴⁻ʲ` with the coefficients `bern0 … bern4`.  On a half line `lo ≤ μ s`
the product `s⁴ A(μ)` is a sum of the powers `(μ s - lo)ʲ` with the coefficients
`tay0 … tay4`.  If the coefficients are not negative, then `A(μ)` is not negative.

The module has the same statement for a polynomial of two variables with twenty-five
coefficients (`Coef`, `poly2`, `nonneg_bb`, `nonneg_bt`).  The sheet inequalities of the class
97126 (hand text of agent SH1, report `sh1_report.txt`, Theorem A) use these lemmas: each box of
a sheet is one product of two intervals.

## Field status

Each identity is a polynomial identity.  The inequalities use the order of `ℝ`.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

namespace ElevenC

/-! ## One variable -/

/-- The Bernstein coefficient `0` of degree four on the interval `[lo, hi]` with the scale `s`:
the coefficient of `(μ s - lo)^0 (hi - μ s)^4`. -/
def bern0 (G0 G1 G2 G3 G4 s lo _hi : ℝ) : ℝ :=
  G0 * s ^ 4 + G1 * s ^ 3 * lo + G2 * s ^ 2 * lo ^ 2 + G3 * s * lo ^ 3 + G4 * lo ^ 4

/-- The Bernstein coefficient `1` of degree four on the interval `[lo, hi]` with the scale `s`:
the coefficient of `(μ s - lo)^1 (hi - μ s)^3`. -/
def bern1 (G0 G1 G2 G3 G4 s lo hi : ℝ) : ℝ :=
  G0 * s ^ 4 * 4 + G1 * s ^ 3 * (3 * lo + hi) + G2 * s ^ 2 * (2 * lo ^ 2 + 2 * hi * lo) + G3 * s *
    (lo ^ 3 + 3 * hi * lo ^ 2) + G4 * 4 * hi * lo ^ 3

/-- The Bernstein coefficient `2` of degree four on the interval `[lo, hi]` with the scale `s`:
the coefficient of `(μ s - lo)^2 (hi - μ s)^2`. -/
def bern2 (G0 G1 G2 G3 G4 s lo hi : ℝ) : ℝ :=
  G0 * s ^ 4 * 6 + G1 * s ^ 3 * (3 * lo + 3 * hi) + G2 * s ^ 2 * (lo ^ 2 + 4 * hi * lo + hi ^ 2) +
    G3 * s * (3 * hi * lo ^ 2 + 3 * hi ^ 2 * lo) + G4 * 6 * hi ^ 2 * lo ^ 2

/-- The Bernstein coefficient `3` of degree four on the interval `[lo, hi]` with the scale `s`:
the coefficient of `(μ s - lo)^3 (hi - μ s)^1`. -/
def bern3 (G0 G1 G2 G3 G4 s lo hi : ℝ) : ℝ :=
  G0 * s ^ 4 * 4 + G1 * s ^ 3 * (lo + 3 * hi) + G2 * s ^ 2 * (2 * hi * lo + 2 * hi ^ 2) + G3 * s *
    (3 * hi ^ 2 * lo + hi ^ 3) + G4 * 4 * hi ^ 3 * lo

/-- The Bernstein coefficient `4` of degree four on the interval `[lo, hi]` with the scale `s`:
the coefficient of `(μ s - lo)^4 (hi - μ s)^0`. -/
def bern4 (G0 G1 G2 G3 G4 s _lo hi : ℝ) : ℝ :=
  G0 * s ^ 4 + G1 * s ^ 3 * hi + G2 * s ^ 2 * hi ^ 2 + G3 * s * hi ^ 3 + G4 * hi ^ 4

/-- The Taylor coefficient `0` of degree four at the point `lo` with the scale `s`: the
coefficient of `(μ s - lo)^0`.  The last argument is not used.  It gives the function the
signature of the Bernstein coefficients. -/
def tay0 (G0 G1 G2 G3 G4 s lo _hi : ℝ) : ℝ :=
  G0 * s ^ 4 + G1 * s ^ 3 * lo + G2 * s ^ 2 * lo ^ 2 + G3 * s * lo ^ 3 + G4 * lo ^ 4

/-- The Taylor coefficient `1` of degree four at the point `lo` with the scale `s`: the
coefficient of `(μ s - lo)^1`.  The last argument is not used.  It gives the function the
signature of the Bernstein coefficients. -/
def tay1 (_G0 G1 G2 G3 G4 s lo _hi : ℝ) : ℝ :=
  G1 * s ^ 3 + 2 * G2 * s ^ 2 * lo + 3 * G3 * s * lo ^ 2 + 4 * G4 * lo ^ 3

/-- The Taylor coefficient `2` of degree four at the point `lo` with the scale `s`: the
coefficient of `(μ s - lo)^2`.  The last argument is not used.  It gives the function the
signature of the Bernstein coefficients. -/
def tay2 (_G0 _G1 G2 G3 G4 s lo _hi : ℝ) : ℝ :=
  G2 * s ^ 2 + 3 * G3 * s * lo + 6 * G4 * lo ^ 2

/-- The Taylor coefficient `3` of degree four at the point `lo` with the scale `s`: the
coefficient of `(μ s - lo)^3`.  The last argument is not used.  It gives the function the
signature of the Bernstein coefficients. -/
def tay3 (_G0 _G1 _G2 G3 G4 s lo _hi : ℝ) : ℝ :=
  G3 * s + 4 * G4 * lo

/-- The Taylor coefficient `4` of degree four at the point `lo` with the scale `s`: the
coefficient of `(μ s - lo)^4`.  The last argument is not used.  It gives the function the
signature of the Bernstein coefficients. -/
def tay4 (_G0 _G1 _G2 _G3 G4 _s _lo _hi : ℝ) : ℝ :=
  G4

/-- **The Bernstein identity of degree four.**  Blind to the field. -/
theorem bern_identity (G0 G1 G2 G3 G4 s lo hi μ : ℝ) :
    (hi - lo) ^ 4 * s ^ 4 * (G0 + G1 * μ + G2 * μ ^ 2 + G3 * μ ^ 3 + G4 * μ ^ 4)
      = (hi - μ * s) ^ 4 * bern0 G0 G1 G2 G3 G4 s lo hi
        + (μ * s - lo) * (hi - μ * s) ^ 3 * bern1 G0 G1 G2 G3 G4 s lo hi
        + (μ * s - lo) ^ 2 * (hi - μ * s) ^ 2 * bern2 G0 G1 G2 G3 G4 s lo hi
        + (μ * s - lo) ^ 3 * (hi - μ * s) * bern3 G0 G1 G2 G3 G4 s lo hi
        + (μ * s - lo) ^ 4 * bern4 G0 G1 G2 G3 G4 s lo hi := by
  unfold bern0 bern1 bern2 bern3 bern4
  ring

/-- **The Taylor identity of degree four.**  Blind to the field. -/
theorem tay_identity (G0 G1 G2 G3 G4 s lo hi μ : ℝ) :
    s ^ 4 * (G0 + G1 * μ + G2 * μ ^ 2 + G3 * μ ^ 3 + G4 * μ ^ 4)
      = tay0 G0 G1 G2 G3 G4 s lo hi + (μ * s - lo) * tay1 G0 G1 G2 G3 G4 s lo hi
        + (μ * s - lo) ^ 2 * tay2 G0 G1 G2 G3 G4 s lo hi
        + (μ * s - lo) ^ 3 * tay3 G0 G1 G2 G3 G4 s lo hi
        + (μ * s - lo) ^ 4 * tay4 G0 G1 G2 G3 G4 s lo hi := by
  unfold tay0 tay1 tay2 tay3 tay4
  ring

/-- **A polynomial of degree four is not negative on an interval if its five Bernstein
coefficients are not negative.**  The scale is `s > 0` and the interval is `lo ≤ μ s ≤ hi` with
`lo < hi`. -/
theorem nonneg_of_bern {G0 G1 G2 G3 G4 s lo hi μ : ℝ} (hs : 0 < s) (hw : lo < hi)
    (h1 : lo ≤ μ * s) (h2 : μ * s ≤ hi) (b0 : 0 ≤ bern0 G0 G1 G2 G3 G4 s lo hi)
    (b1 : 0 ≤ bern1 G0 G1 G2 G3 G4 s lo hi) (b2 : 0 ≤ bern2 G0 G1 G2 G3 G4 s lo hi)
    (b3 : 0 ≤ bern3 G0 G1 G2 G3 G4 s lo hi) (b4 : 0 ≤ bern4 G0 G1 G2 G3 G4 s lo hi) :
    0 ≤ G0 + G1 * μ + G2 * μ ^ 2 + G3 * μ ^ 3 + G4 * μ ^ 4 := by
  have hp : 0 ≤ μ * s - lo := sub_nonneg.mpr h1
  have hq : 0 ≤ hi - μ * s := sub_nonneg.mpr h2
  have hc : 0 < (hi - lo) ^ 4 * s ^ 4 := mul_pos (pow_pos (sub_pos.mpr hw) 4) (pow_pos hs 4)
  refine (mul_nonneg_iff_of_pos_left hc).mp ?_
  rw [bern_identity]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hq 4) b0)
    (mul_nonneg (mul_nonneg hp (pow_nonneg hq 3)) b1))
    (mul_nonneg (mul_nonneg (pow_nonneg hp 2) (pow_nonneg hq 2)) b2))
    (mul_nonneg (mul_nonneg (pow_nonneg hp 3) hq) b3)) (mul_nonneg (pow_nonneg hp 4) b4)

/-- **A polynomial of degree four is not negative on a half line if its five Taylor coefficients
are not negative.**  The scale is `s > 0` and the half line is `lo ≤ μ s`. -/
theorem nonneg_of_tay {G0 G1 G2 G3 G4 s lo hi μ : ℝ} (hs : 0 < s) (h1 : lo ≤ μ * s)
    (b0 : 0 ≤ tay0 G0 G1 G2 G3 G4 s lo hi) (b1 : 0 ≤ tay1 G0 G1 G2 G3 G4 s lo hi)
    (b2 : 0 ≤ tay2 G0 G1 G2 G3 G4 s lo hi) (b3 : 0 ≤ tay3 G0 G1 G2 G3 G4 s lo hi)
    (b4 : 0 ≤ tay4 G0 G1 G2 G3 G4 s lo hi) :
    0 ≤ G0 + G1 * μ + G2 * μ ^ 2 + G3 * μ ^ 3 + G4 * μ ^ 4 := by
  have hp : 0 ≤ μ * s - lo := sub_nonneg.mpr h1
  refine (mul_nonneg_iff_of_pos_left (pow_pos hs 4)).mp ?_
  rw [tay_identity G0 G1 G2 G3 G4 s lo hi μ]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg b0 (mul_nonneg hp b1))
    (mul_nonneg (pow_nonneg hp 2) b2)) (mul_nonneg (pow_nonneg hp 3) b3))
    (mul_nonneg (pow_nonneg hp 4) b4)

/-! ## Two variables -/

/-- The twenty-five coefficients of a polynomial of degree four in each of two variables `μ, ν`:
the field `gkl` is the coefficient of `μ^k ν^l`. -/
structure Coef where
  /-- The coefficient of `μ^0 ν^0`. -/
  g00 : ℝ
  /-- The coefficient of `μ^0 ν^1`. -/
  g01 : ℝ
  /-- The coefficient of `μ^0 ν^2`. -/
  g02 : ℝ
  /-- The coefficient of `μ^0 ν^3`. -/
  g03 : ℝ
  /-- The coefficient of `μ^0 ν^4`. -/
  g04 : ℝ
  /-- The coefficient of `μ^1 ν^0`. -/
  g10 : ℝ
  /-- The coefficient of `μ^1 ν^1`. -/
  g11 : ℝ
  /-- The coefficient of `μ^1 ν^2`. -/
  g12 : ℝ
  /-- The coefficient of `μ^1 ν^3`. -/
  g13 : ℝ
  /-- The coefficient of `μ^1 ν^4`. -/
  g14 : ℝ
  /-- The coefficient of `μ^2 ν^0`. -/
  g20 : ℝ
  /-- The coefficient of `μ^2 ν^1`. -/
  g21 : ℝ
  /-- The coefficient of `μ^2 ν^2`. -/
  g22 : ℝ
  /-- The coefficient of `μ^2 ν^3`. -/
  g23 : ℝ
  /-- The coefficient of `μ^2 ν^4`. -/
  g24 : ℝ
  /-- The coefficient of `μ^3 ν^0`. -/
  g30 : ℝ
  /-- The coefficient of `μ^3 ν^1`. -/
  g31 : ℝ
  /-- The coefficient of `μ^3 ν^2`. -/
  g32 : ℝ
  /-- The coefficient of `μ^3 ν^3`. -/
  g33 : ℝ
  /-- The coefficient of `μ^3 ν^4`. -/
  g34 : ℝ
  /-- The coefficient of `μ^4 ν^0`. -/
  g40 : ℝ
  /-- The coefficient of `μ^4 ν^1`. -/
  g41 : ℝ
  /-- The coefficient of `μ^4 ν^2`. -/
  g42 : ℝ
  /-- The coefficient of `μ^4 ν^3`. -/
  g43 : ℝ
  /-- The coefficient of `μ^4 ν^4`. -/
  g44 : ℝ

/-- The polynomial of two variables with the coefficients `g`: a polynomial in `ν` with
coefficients that are polynomials in `μ`. -/
def poly2 (g : Coef) (μ ν : ℝ) : ℝ :=
  (g.g00 + g.g10 * μ + g.g20 * μ ^ 2 + g.g30 * μ ^ 3 + g.g40 * μ ^ 4)
    + (g.g01 + g.g11 * μ + g.g21 * μ ^ 2 + g.g31 * μ ^ 3 + g.g41 * μ ^ 4) * ν
    + (g.g02 + g.g12 * μ + g.g22 * μ ^ 2 + g.g32 * μ ^ 3 + g.g42 * μ ^ 4) * ν ^ 2
    + (g.g03 + g.g13 * μ + g.g23 * μ ^ 2 + g.g33 * μ ^ 3 + g.g43 * μ ^ 4) * ν ^ 3
    + (g.g04 + g.g14 * μ + g.g24 * μ ^ 2 + g.g34 * μ ^ 3 + g.g44 * μ ^ 4) * ν ^ 4

/-- **A coefficient of the product form of a polynomial of two variables.**  The function `bi`
gives a coefficient in the variable `ν` (scale `S`, interval `[LO, HI]`) for each power of `μ`,
and the function `bj` gives a coefficient in the variable `μ` (scale `s`, interval
`[lo, hi]`). -/
def cf (bi bj : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (g : Coef) (S LO HI s lo hi : ℝ) : ℝ :=
  bj (bi g.g00 g.g01 g.g02 g.g03 g.g04 S LO HI)
      (bi g.g10 g.g11 g.g12 g.g13 g.g14 S LO HI)
      (bi g.g20 g.g21 g.g22 g.g23 g.g24 S LO HI)
      (bi g.g30 g.g31 g.g32 g.g33 g.g34 S LO HI)
      (bi g.g40 g.g41 g.g42 g.g43 g.g44 S LO HI) s lo hi

/-- The Bernstein coefficient `0` in `ν` of a polynomial of two variables is a polynomial in `μ`. -/
theorem bern0_rows (g : Coef) (S LO HI μ : ℝ) :
    bern0 
        (g.g00 + g.g10 * μ + g.g20 * μ ^ 2 + g.g30 * μ ^ 3 + g.g40 * μ ^ 4)
        (g.g01 + g.g11 * μ + g.g21 * μ ^ 2 + g.g31 * μ ^ 3 + g.g41 * μ ^ 4)
        (g.g02 + g.g12 * μ + g.g22 * μ ^ 2 + g.g32 * μ ^ 3 + g.g42 * μ ^ 4)
        (g.g03 + g.g13 * μ + g.g23 * μ ^ 2 + g.g33 * μ ^ 3 + g.g43 * μ ^ 4)
        (g.g04 + g.g14 * μ + g.g24 * μ ^ 2 + g.g34 * μ ^ 3 + g.g44 * μ ^ 4)
        S LO HI
      = bern0 g.g00 g.g01 g.g02 g.g03 g.g04 S LO HI + bern0 g.g10 g.g11 g.g12 g.g13 g.g14 S LO HI *
          μ + bern0 g.g20 g.g21 g.g22 g.g23 g.g24 S LO HI * μ ^ 2 + bern0 g.g30 g.g31 g.g32 g.g33
          g.g34 S LO HI * μ ^ 3 + bern0 g.g40 g.g41 g.g42 g.g43 g.g44 S LO HI * μ ^ 4 := by
  unfold bern0
  ring

/-- The Bernstein coefficient `1` in `ν` of a polynomial of two variables is a polynomial in `μ`. -/
theorem bern1_rows (g : Coef) (S LO HI μ : ℝ) :
    bern1 
        (g.g00 + g.g10 * μ + g.g20 * μ ^ 2 + g.g30 * μ ^ 3 + g.g40 * μ ^ 4)
        (g.g01 + g.g11 * μ + g.g21 * μ ^ 2 + g.g31 * μ ^ 3 + g.g41 * μ ^ 4)
        (g.g02 + g.g12 * μ + g.g22 * μ ^ 2 + g.g32 * μ ^ 3 + g.g42 * μ ^ 4)
        (g.g03 + g.g13 * μ + g.g23 * μ ^ 2 + g.g33 * μ ^ 3 + g.g43 * μ ^ 4)
        (g.g04 + g.g14 * μ + g.g24 * μ ^ 2 + g.g34 * μ ^ 3 + g.g44 * μ ^ 4)
        S LO HI
      = bern1 g.g00 g.g01 g.g02 g.g03 g.g04 S LO HI + bern1 g.g10 g.g11 g.g12 g.g13 g.g14 S LO HI *
          μ + bern1 g.g20 g.g21 g.g22 g.g23 g.g24 S LO HI * μ ^ 2 + bern1 g.g30 g.g31 g.g32 g.g33
          g.g34 S LO HI * μ ^ 3 + bern1 g.g40 g.g41 g.g42 g.g43 g.g44 S LO HI * μ ^ 4 := by
  unfold bern1
  ring

/-- The Bernstein coefficient `2` in `ν` of a polynomial of two variables is a polynomial in `μ`. -/
theorem bern2_rows (g : Coef) (S LO HI μ : ℝ) :
    bern2 
        (g.g00 + g.g10 * μ + g.g20 * μ ^ 2 + g.g30 * μ ^ 3 + g.g40 * μ ^ 4)
        (g.g01 + g.g11 * μ + g.g21 * μ ^ 2 + g.g31 * μ ^ 3 + g.g41 * μ ^ 4)
        (g.g02 + g.g12 * μ + g.g22 * μ ^ 2 + g.g32 * μ ^ 3 + g.g42 * μ ^ 4)
        (g.g03 + g.g13 * μ + g.g23 * μ ^ 2 + g.g33 * μ ^ 3 + g.g43 * μ ^ 4)
        (g.g04 + g.g14 * μ + g.g24 * μ ^ 2 + g.g34 * μ ^ 3 + g.g44 * μ ^ 4)
        S LO HI
      = bern2 g.g00 g.g01 g.g02 g.g03 g.g04 S LO HI + bern2 g.g10 g.g11 g.g12 g.g13 g.g14 S LO HI *
          μ + bern2 g.g20 g.g21 g.g22 g.g23 g.g24 S LO HI * μ ^ 2 + bern2 g.g30 g.g31 g.g32 g.g33
          g.g34 S LO HI * μ ^ 3 + bern2 g.g40 g.g41 g.g42 g.g43 g.g44 S LO HI * μ ^ 4 := by
  unfold bern2
  ring

/-- The Bernstein coefficient `3` in `ν` of a polynomial of two variables is a polynomial in `μ`. -/
theorem bern3_rows (g : Coef) (S LO HI μ : ℝ) :
    bern3 
        (g.g00 + g.g10 * μ + g.g20 * μ ^ 2 + g.g30 * μ ^ 3 + g.g40 * μ ^ 4)
        (g.g01 + g.g11 * μ + g.g21 * μ ^ 2 + g.g31 * μ ^ 3 + g.g41 * μ ^ 4)
        (g.g02 + g.g12 * μ + g.g22 * μ ^ 2 + g.g32 * μ ^ 3 + g.g42 * μ ^ 4)
        (g.g03 + g.g13 * μ + g.g23 * μ ^ 2 + g.g33 * μ ^ 3 + g.g43 * μ ^ 4)
        (g.g04 + g.g14 * μ + g.g24 * μ ^ 2 + g.g34 * μ ^ 3 + g.g44 * μ ^ 4)
        S LO HI
      = bern3 g.g00 g.g01 g.g02 g.g03 g.g04 S LO HI + bern3 g.g10 g.g11 g.g12 g.g13 g.g14 S LO HI *
          μ + bern3 g.g20 g.g21 g.g22 g.g23 g.g24 S LO HI * μ ^ 2 + bern3 g.g30 g.g31 g.g32 g.g33
          g.g34 S LO HI * μ ^ 3 + bern3 g.g40 g.g41 g.g42 g.g43 g.g44 S LO HI * μ ^ 4 := by
  unfold bern3
  ring

/-- The Bernstein coefficient `4` in `ν` of a polynomial of two variables is a polynomial in `μ`. -/
theorem bern4_rows (g : Coef) (S LO HI μ : ℝ) :
    bern4 
        (g.g00 + g.g10 * μ + g.g20 * μ ^ 2 + g.g30 * μ ^ 3 + g.g40 * μ ^ 4)
        (g.g01 + g.g11 * μ + g.g21 * μ ^ 2 + g.g31 * μ ^ 3 + g.g41 * μ ^ 4)
        (g.g02 + g.g12 * μ + g.g22 * μ ^ 2 + g.g32 * μ ^ 3 + g.g42 * μ ^ 4)
        (g.g03 + g.g13 * μ + g.g23 * μ ^ 2 + g.g33 * μ ^ 3 + g.g43 * μ ^ 4)
        (g.g04 + g.g14 * μ + g.g24 * μ ^ 2 + g.g34 * μ ^ 3 + g.g44 * μ ^ 4)
        S LO HI
      = bern4 g.g00 g.g01 g.g02 g.g03 g.g04 S LO HI + bern4 g.g10 g.g11 g.g12 g.g13 g.g14 S LO HI *
          μ + bern4 g.g20 g.g21 g.g22 g.g23 g.g24 S LO HI * μ ^ 2 + bern4 g.g30 g.g31 g.g32 g.g33
          g.g34 S LO HI * μ ^ 3 + bern4 g.g40 g.g41 g.g42 g.g43 g.g44 S LO HI * μ ^ 4 := by
  unfold bern4
  ring

/-- **A polynomial of two variables is not negative on a box if its twenty-five coefficients of
the product form are not negative.**  The variable `ν` is in the interval `LO ≤ ν S ≤ HI` with
`LO < HI`.  The variable `μ` is in the interval `lo ≤ μ s ≤ hi` with `lo < hi`.
The hypothesis `cij` is the coefficient `i` in `ν` and `j` in `μ`. -/
theorem nonneg_bb {g : Coef} {S LO HI s lo hi μ ν : ℝ} (hS : 0 < S) (hW : LO < HI)
    (H1 : LO ≤ ν * S) (H2 : ν * S ≤ HI) (hs : 0 < s)
    (hw : lo < hi) (h1 : lo ≤ μ * s) (h2 : μ * s ≤ hi)
    (c00 : 0 ≤ cf bern0 bern0 g S LO HI s lo hi) (c01 : 0 ≤ cf bern0 bern1 g S LO HI s lo hi)
    (c02 : 0 ≤ cf bern0 bern2 g S LO HI s lo hi) (c03 : 0 ≤ cf bern0 bern3 g S LO HI s lo hi)
    (c04 : 0 ≤ cf bern0 bern4 g S LO HI s lo hi) (c10 : 0 ≤ cf bern1 bern0 g S LO HI s lo hi)
    (c11 : 0 ≤ cf bern1 bern1 g S LO HI s lo hi) (c12 : 0 ≤ cf bern1 bern2 g S LO HI s lo hi)
    (c13 : 0 ≤ cf bern1 bern3 g S LO HI s lo hi) (c14 : 0 ≤ cf bern1 bern4 g S LO HI s lo hi)
    (c20 : 0 ≤ cf bern2 bern0 g S LO HI s lo hi) (c21 : 0 ≤ cf bern2 bern1 g S LO HI s lo hi)
    (c22 : 0 ≤ cf bern2 bern2 g S LO HI s lo hi) (c23 : 0 ≤ cf bern2 bern3 g S LO HI s lo hi)
    (c24 : 0 ≤ cf bern2 bern4 g S LO HI s lo hi) (c30 : 0 ≤ cf bern3 bern0 g S LO HI s lo hi)
    (c31 : 0 ≤ cf bern3 bern1 g S LO HI s lo hi) (c32 : 0 ≤ cf bern3 bern2 g S LO HI s lo hi)
    (c33 : 0 ≤ cf bern3 bern3 g S LO HI s lo hi) (c34 : 0 ≤ cf bern3 bern4 g S LO HI s lo hi)
    (c40 : 0 ≤ cf bern4 bern0 g S LO HI s lo hi) (c41 : 0 ≤ cf bern4 bern1 g S LO HI s lo hi)
    (c42 : 0 ≤ cf bern4 bern2 g S LO HI s lo hi) (c43 : 0 ≤ cf bern4 bern3 g S LO HI s lo hi)
    (c44 : 0 ≤ cf bern4 bern4 g S LO HI s lo hi) :
    0 ≤ poly2 g μ ν := by
  unfold poly2
  refine nonneg_of_bern hS hW H1 H2 ?_ ?_ ?_ ?_ ?_
  · rw [bern0_rows]
    exact nonneg_of_bern hs hw h1 h2 c00 c01 c02 c03 c04
  · rw [bern1_rows]
    exact nonneg_of_bern hs hw h1 h2 c10 c11 c12 c13 c14
  · rw [bern2_rows]
    exact nonneg_of_bern hs hw h1 h2 c20 c21 c22 c23 c24
  · rw [bern3_rows]
    exact nonneg_of_bern hs hw h1 h2 c30 c31 c32 c33 c34
  · rw [bern4_rows]
    exact nonneg_of_bern hs hw h1 h2 c40 c41 c42 c43 c44

/-- **A polynomial of two variables is not negative on a box if its twenty-five coefficients of
the product form are not negative.**  The variable `ν` is in the interval `LO ≤ ν S ≤ HI` with
`LO < HI`.  The variable `μ` is in the half line `lo ≤ μ s`.
The hypothesis `cij` is the coefficient `i` in `ν` and `j` in `μ`. -/
theorem nonneg_bt {g : Coef} {S LO HI s lo hi μ ν : ℝ} (hS : 0 < S) (hW : LO < HI)
    (H1 : LO ≤ ν * S) (H2 : ν * S ≤ HI) (hs : 0 < s)
    (h1 : lo ≤ μ * s)
    (c00 : 0 ≤ cf bern0 tay0 g S LO HI s lo hi) (c01 : 0 ≤ cf bern0 tay1 g S LO HI s lo hi)
    (c02 : 0 ≤ cf bern0 tay2 g S LO HI s lo hi) (c03 : 0 ≤ cf bern0 tay3 g S LO HI s lo hi)
    (c04 : 0 ≤ cf bern0 tay4 g S LO HI s lo hi) (c10 : 0 ≤ cf bern1 tay0 g S LO HI s lo hi)
    (c11 : 0 ≤ cf bern1 tay1 g S LO HI s lo hi) (c12 : 0 ≤ cf bern1 tay2 g S LO HI s lo hi)
    (c13 : 0 ≤ cf bern1 tay3 g S LO HI s lo hi) (c14 : 0 ≤ cf bern1 tay4 g S LO HI s lo hi)
    (c20 : 0 ≤ cf bern2 tay0 g S LO HI s lo hi) (c21 : 0 ≤ cf bern2 tay1 g S LO HI s lo hi)
    (c22 : 0 ≤ cf bern2 tay2 g S LO HI s lo hi) (c23 : 0 ≤ cf bern2 tay3 g S LO HI s lo hi)
    (c24 : 0 ≤ cf bern2 tay4 g S LO HI s lo hi) (c30 : 0 ≤ cf bern3 tay0 g S LO HI s lo hi)
    (c31 : 0 ≤ cf bern3 tay1 g S LO HI s lo hi) (c32 : 0 ≤ cf bern3 tay2 g S LO HI s lo hi)
    (c33 : 0 ≤ cf bern3 tay3 g S LO HI s lo hi) (c34 : 0 ≤ cf bern3 tay4 g S LO HI s lo hi)
    (c40 : 0 ≤ cf bern4 tay0 g S LO HI s lo hi) (c41 : 0 ≤ cf bern4 tay1 g S LO HI s lo hi)
    (c42 : 0 ≤ cf bern4 tay2 g S LO HI s lo hi) (c43 : 0 ≤ cf bern4 tay3 g S LO HI s lo hi)
    (c44 : 0 ≤ cf bern4 tay4 g S LO HI s lo hi) :
    0 ≤ poly2 g μ ν := by
  unfold poly2
  refine nonneg_of_bern hS hW H1 H2 ?_ ?_ ?_ ?_ ?_
  · rw [bern0_rows]
    exact nonneg_of_tay hs h1 c00 c01 c02 c03 c04
  · rw [bern1_rows]
    exact nonneg_of_tay hs h1 c10 c11 c12 c13 c14
  · rw [bern2_rows]
    exact nonneg_of_tay hs h1 c20 c21 c22 c23 c24
  · rw [bern3_rows]
    exact nonneg_of_tay hs h1 c30 c31 c32 c33 c34
  · rw [bern4_rows]
    exact nonneg_of_tay hs h1 c40 c41 c42 c43 c44

end ElevenC

end Gtz
