/-
# The gap of the generator of the class 97126 on its three sheets (agent LA23)

## What this module does

The frame of the class 97126 has the cross block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`
(module `Gtz.Wave.ElevenCLine`).  On the canonical stratum (`A₁ B₁ = 1`, `A₂ B₂ = m`,
`A₃ B₃ = n` for the half entries `Pₖ = 1 + 2 Aₖ`, `Qₖ = 1 + 2 Bₖ`, `f = 2 m - 1`, `e = 2 n - 1`)
the light triple gives three sheets (report `r7a_report.txt`, section 3.2).  This module has:

1. for each sheet the forms `μ`, `Ω`, `F₀` and `θ₀(h₁)` of the generator in the coordinates of
   the sheet (`face_m_*`, `face_o_*`, `face_f_*`, `face_th1_*`), and the identity
   `gap_*`: the gap `16 N₀ - F₀²` is a positive factor times the polynomial `Γ` of the sheet
   (the polynomials `gamS1`, `gamS3`, `gamSn` of the sheet modules).  R7A and SH1 have these
   factor forms as exact machine identities.  The kernel checks them here;
2. the theorem `gap_nonneg`: on the canonical stratum, on one of the three sheets, with the
   two walls of the cell (the outside triples `h₁ x₁ x₂` and `h₂ x₂ x₃`), the gap of the generator
   is not negative.  This is Theorem A of agent SH1 (report `sh1_report.txt`, section 1.2) in
   the entries of the frame.

## Field status

Each identity is an identity of rational functions.  The inequalities use the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.ElevenCLine
import Gtz.Wave.ElevenCSheetS3
import Gtz.Wave.ElevenCSheetS1b

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

namespace ElevenC

/-! ## The sheet `S1` -/

/-- The core of the numerator of the form `μ` of the generator on the sheet `S1`. -/
def mS1 (x y mu nu : ℝ) : ℝ :=
  -x ^ 2 * y ^ 2 * mu * nu - 2 * x * y ^ 2 * mu ^ 2 * nu + x ^ 3 * y * nu + x ^ 3 * nu ^ 2
    - x ^ 2 * y ^ 2 * mu + x ^ 2 * y * mu * nu + x ^ 2 * y * nu ^ 2 + x ^ 2 * mu * nu ^ 2
    - 2 * x * y ^ 2 * mu ^ 2 - 3 * x * y ^ 2 * mu * nu - x * y * mu ^ 2 * nu + x * y * mu * nu ^ 2
    - 2 * y ^ 2 * mu ^ 2 * nu + x ^ 3 * nu - x ^ 2 * y ^ 2 + 3 * x ^ 2 * y * nu
    + 2 * x ^ 2 * mu * nu + 2 * x ^ 2 * nu ^ 2 - 4 * x * y ^ 2 * mu - x * y ^ 2 * nu
    - x * y * mu ^ 2 + 2 * x * y * mu * nu + x * y * nu ^ 2 + x * mu * nu ^ 2 - 2 * y ^ 2 * mu ^ 2
    - 3 * y ^ 2 * mu * nu - y * mu ^ 2 * nu - x ^ 2 * y + x ^ 2 * mu + 2 * x ^ 2 * nu
    - 3 * x * y ^ 2 - x * y * mu + 2 * x * y * nu + 2 * x * mu * nu + x * nu ^ 2 - 4 * y ^ 2 * mu
    - y ^ 2 * nu - y * mu ^ 2 - y * mu * nu - 2 * x * y + x * mu + x * nu - 2 * y ^ 2 - 2 * y * mu
    - y

/-- The core of the numerator of the form `Ω` of the generator on the sheet `S1`.  Part 1 of 2. -/
def oS1a (x y mu nu : ℝ) : ℝ :=
  -2 * x ^ 2 * y ^ 3 * mu * nu - 4 * x ^ 2 * y ^ 2 * mu * nu ^ 2 - 8 * x * y ^ 3 * mu ^ 2 * nu
    - 12 * x * y ^ 2 * mu ^ 2 * nu ^ 2 - 8 * y ^ 3 * mu ^ 3 * nu - 8 * y ^ 2 * mu ^ 3 * nu ^ 2
    + x ^ 3 * y ^ 2 * nu + 2 * x ^ 3 * y * nu ^ 2 - 2 * x ^ 2 * y ^ 3 * mu - x ^ 2 * y ^ 3 * nu
    - 2 * x ^ 2 * y ^ 2 * mu * nu - 2 * x ^ 2 * y ^ 2 * nu ^ 2 + 6 * x ^ 2 * y * mu * nu ^ 2
    - 4 * x * y ^ 3 * mu ^ 2 - 10 * x * y ^ 3 * mu * nu - 14 * x * y ^ 2 * mu ^ 2 * nu
    - 18 * x * y ^ 2 * mu * nu ^ 2 - 4 * y ^ 3 * mu ^ 3 - 16 * y ^ 3 * mu ^ 2 * nu
    - 16 * y ^ 2 * mu ^ 3 * nu - 20 * y ^ 2 * mu ^ 2 * nu ^ 2 - 4 * y * mu ^ 3 * nu ^ 2
    - x ^ 3 * y ^ 2 - 2 * x ^ 3 * y * nu - 4 * x ^ 3 * nu ^ 2 - 3 * x ^ 2 * y ^ 3
    - 4 * x ^ 2 * y ^ 2 * mu - 4 * x ^ 2 * y ^ 2 * nu + 4 * x ^ 2 * y * nu ^ 2
    - 4 * x ^ 2 * mu * nu ^ 2 - 12 * x * y ^ 3 * mu - 3 * x * y ^ 3 * nu - 6 * x * y ^ 2 * mu ^ 2
    - 28 * x * y ^ 2 * mu * nu - 6 * x * y ^ 2 * nu ^ 2 - 4 * x * y * mu ^ 2 * nu
    + 2 * x * y * mu * nu ^ 2 - 12 * y ^ 3 * mu ^ 2 - 10 * y ^ 3 * mu * nu - 8 * y ^ 2 * mu ^ 3
    - 38 * y ^ 2 * mu ^ 2 * nu - 16 * y ^ 2 * mu * nu ^ 2 - 8 * y * mu ^ 3 * nu
    - 8 * y * mu ^ 2 * nu ^ 2 - 4 * x ^ 3 * y

/-- The core of the numerator of the form `Ω` of the generator on the sheet `S1`.  Part 2 of 2. -/
def oS1b (x y mu nu : ℝ) : ℝ :=
  -8 * x ^ 3 * nu - 8 * x ^ 2 * y ^ 2 - 6 * x ^ 2 * y * mu - 8 * x ^ 2 * y * nu
    - 8 * x ^ 2 * mu * nu - 8 * x ^ 2 * nu ^ 2 - 7 * x * y ^ 3 - 22 * x * y ^ 2 * mu
    - 13 * x * y ^ 2 * nu - 4 * x * y * mu ^ 2 - 16 * x * y * mu * nu + 2 * x * y * nu ^ 2
    - 4 * x * mu * nu ^ 2 - 12 * y ^ 3 * mu - 2 * y ^ 3 * nu - 22 * y ^ 2 * mu ^ 2
    - 30 * y ^ 2 * mu * nu - 4 * y ^ 2 * nu ^ 2 - 4 * y * mu ^ 3 - 20 * y * mu ^ 2 * nu
    - 4 * y * mu * nu ^ 2 - 4 * x ^ 3 - 12 * x ^ 2 * y - 4 * x ^ 2 * mu - 16 * x ^ 2 * nu
    - 13 * x * y ^ 2 - 18 * x * y * mu - 10 * x * y * nu - 8 * x * mu * nu - 4 * x * nu ^ 2
    - 4 * y ^ 3 - 20 * y ^ 2 * mu - 8 * y ^ 2 * nu - 12 * y * mu ^ 2 - 16 * y * mu * nu - 8 * x ^ 2
    - 12 * x * y - 4 * x * mu - 8 * x * nu - 6 * y ^ 2 - 12 * y * mu - 4 * y * nu - 4 * x - 4 * y

/-- The core of the numerator of the form `Ω` of the generator on the sheet `S1`.  89 terms. -/
def oS1 (x y mu nu : ℝ) : ℝ := oS1a x y mu nu + oS1b x y mu nu

/-- The core of the numerator of the form `F₀` of the generator on the sheet `S1`. -/
def fS1 (x y mu nu : ℝ) : ℝ :=
  x * y ^ 2 * mu * nu + x * y * mu * nu ^ 2 + y ^ 2 * mu ^ 2 * nu + x * y ^ 2 * mu + x * y ^ 2 * nu
    + 2 * x * y * mu * nu + x * y * nu ^ 2 + x * mu * nu ^ 2 + y ^ 2 * mu ^ 2 + y ^ 2 * mu * nu
    + y * mu ^ 2 * nu + x ^ 2 * y + x ^ 2 * nu + 2 * x * y ^ 2 + 2 * x * y * mu + 3 * x * y * nu
    + 2 * x * mu * nu + x * nu ^ 2 + 2 * y ^ 2 * mu + y * mu ^ 2 + y * mu * nu + x ^ 2 + 4 * x * y
    + x * mu + 3 * x * nu + y ^ 2 + 2 * y * mu + 2 * x + y

/-- **THE GAP POLYNOMIAL OF THE SHEET `S1` (R7A 3.4).**  The polynomial `Γ` of the sheet is a
combination of the three cores (45, 89 and 29 terms).  Blind to the field. -/
theorem poly_S1 (x y mu nu : ℝ) :
    mS1 x y mu nu ^ 2 + (-1) * (nu + 1) * x * (x + 1) * (x + y + 1) * oS1 x y mu nu + (-1) * (x
      + 1) ^ 2 * fS1 x y mu nu ^ 2
      = (nu + 1) * gamS1 x y mu nu := by
  simp only [mS1, oS1, oS1a, oS1b, fS1, gamS1, poly2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10,
    gS1_11, gS1_12, gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
  ring

/-- The number `θ₀(h₁)` of the generator on the sheet `S1`. -/
theorem face_th1_S1 {x y nu P1 Q1 Q2 Q3 e : ℝ} (hx : x ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hQ1 : Q1 = 1 + 2 * x)
    (hQ2 : Q2 = 1 + 2 * x) (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) :
    x * th1 P1 Q1 Q2 Q3 e = 8 * (nu + 1) * (x + y + 1) * (x + 1) ^ 2 := by
  subst hP1 hQ1 hQ2 hQ3 he
  unfold th1
  field_simp
  ring

/-- The form `μ` of the generator on the sheet `S1`. -/
theorem face_m_S1 {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 * (1 + mu) / x)
    (hP3 : P3 = 1 + 2 * (1 + nu) / y) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * x)
    (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    y * x ^ 2 * lineM P1 P2 P3 Q1 Q2 Q3 e f = (-8) * (x + 1) * mS1 x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineM, ps12, ps13, ps23, th1]
  field_simp
  simp only [mS1]
  ring

/-- The form `Ω` of the generator on the sheet `S1`. -/
theorem face_o_S1 {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 * (1 + mu) / x)
    (hP3 : P3 = 1 + 2 * (1 + nu) / y) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * x)
    (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    x ^ 2 * y ^ 2 * lineOm P1 P2 P3 Q1 Q2 Q3 e f = (-8) * (x + 1) * oS1 x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineOm, th2, th3, th4, th5, th6]
  field_simp
  simp only [oS1, oS1a, oS1b]
  ring

/-- The form `F₀` of the generator on the sheet `S1`. -/
theorem face_f_S1 {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 * (1 + mu) / x)
    (hP3 : P3 = 1 + 2 * (1 + nu) / y) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * x)
    (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    y * x ^ 2 * lineF P1 P2 P3 Q1 Q2 Q3 e f = 32 * (x + 1) ^ 2 * fS1 x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineF, ps12, ps13, ps23, ps14, ps15, ps16]
  field_simp
  simp only [fS1]
  ring

/-- **THE GAP OF THE GENERATOR ON THE SHEET `S1` (R7A 3.4).**  The gap `16 N₀ - F₀²` times
`y ^ 2 * x ^ 4` is `1024 * (nu + 1) * (x + 1) ^ 2` times the polynomial `Γ` of the sheet.
Blind to the field. -/
theorem gap_S1 {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 * (1 + mu) / x)
    (hP3 : P3 = 1 + 2 * (1 + nu) / y) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * x)
    (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    (y * x ^ 2) ^ 2 * (16 * lineN P1 P2 P3 Q1 Q2 Q3 e f - lineF P1 P2 P3 Q1 Q2 Q3 e f ^ 2)
      = 1024 * (nu + 1) * (x + 1) ^ 2 * gamS1 x y mu nu := by
  have eA := face_th1_S1 hx hP1 hQ1 hQ2 hQ3 he
  have eM := face_m_S1 hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eO := face_o_S1 hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eF := face_f_S1 hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eP := poly_S1 x y mu nu
  unfold lineN
  linear_combination
    (16 * (y * x ^ 2 * lineM P1 P2 P3 Q1 Q2 Q3 e f
      + (-8) * (x + 1) * mS1 x y mu nu)) * eM
    + (16 * (x) * (x ^ 2 * y ^ 2 * lineOm P1 P2 P3 Q1 Q2 Q3 e f)) * eA
    + (16 * (x) * (8 * (nu + 1) * (x + y + 1) * (x + 1) ^ 2)) * eO
    - (y * x ^ 2 * lineF P1 P2 P3 Q1 Q2 Q3 e f
      + 32 * (x + 1) ^ 2 * fS1 x y mu nu) * eF
    + (1024 * (x + 1) ^ 2) * eP

/-! ## The sheet `S3` -/

/-- The core of the numerator of the form `μ` of the generator on the sheet `S3`.  Part 1 of 2. -/
def mS3a (x y mu nu : ℝ) : ℝ :=
  x ^ 2 * y ^ 2 * mu * nu ^ 2 - x * y ^ 4 * mu ^ 2 + x ^ 2 * y ^ 3 * nu + 2 * x ^ 2 * y ^ 2 * nu ^ 2
    + x ^ 2 * y * mu * nu ^ 2 - 2 * x * y ^ 4 * mu - 2 * x * y ^ 3 * mu ^ 2 - x * y ^ 3 * mu * nu
    - 2 * y ^ 4 * mu ^ 2 - y ^ 3 * mu ^ 2 * nu + 4 * x ^ 2 * y ^ 2 * nu + x ^ 2 * y * mu * nu
    + 4 * x ^ 2 * y * nu ^ 2 - x * y ^ 4 - 5 * x * y ^ 3 * mu - x * y ^ 2 * mu ^ 2
    - 4 * x * y ^ 2 * mu * nu + x * y ^ 2 * nu ^ 2 - 4 * y ^ 4 * mu - 4 * y ^ 3 * mu ^ 2
    - 2 * y ^ 3 * mu * nu - y ^ 2 * mu ^ 2 * nu + x ^ 2 * y ^ 2 + x ^ 2 * y * mu
    + 8 * x ^ 2 * y * nu + 2 * x ^ 2 * nu ^ 2

/-- The core of the numerator of the form `μ` of the generator on the sheet `S3`.  Part 2 of 2. -/
def mS3b (x y mu nu : ℝ) : ℝ :=
  -4 * x * y ^ 3 - 5 * x * y ^ 2 * mu - x * y ^ 2 * nu - x * y * mu * nu + 2 * x * y * nu ^ 2
    - 2 * y ^ 4 - 9 * y ^ 3 * mu - y ^ 3 * nu - 2 * y ^ 2 * mu ^ 2 - 4 * y ^ 2 * mu * nu
    + 4 * x ^ 2 * y + 4 * x ^ 2 * nu - 6 * x * y ^ 2 + 3 * x * y * nu + x * nu ^ 2 - 6 * y ^ 3
    - 7 * y ^ 2 * mu - 3 * y ^ 2 * nu - y * mu * nu + 2 * x ^ 2 + 2 * x * nu - 7 * y ^ 2 - y * mu
    - y * nu + x - 2 * y

/-- The core of the numerator of the form `μ` of the generator on the sheet `S3`.  52 terms. -/
def mS3 (x y mu nu : ℝ) : ℝ := mS3a x y mu nu + mS3b x y mu nu

/-- The core of the numerator of the form `Ω` of the generator on the sheet `S3`.  Part 1 of 2. -/
def oS3a (x y mu nu : ℝ) : ℝ :=
  x ^ 2 * y ^ 4 * mu * nu + 2 * x ^ 2 * y ^ 3 * mu * nu ^ 2 + 2 * x * y ^ 5 * mu ^ 2
    + 4 * x * y ^ 4 * mu ^ 2 * nu + x ^ 2 * y ^ 4 * mu + 8 * x ^ 2 * y ^ 3 * mu * nu
    + 10 * x ^ 2 * y ^ 2 * mu * nu ^ 2 + 4 * x * y ^ 5 * mu + 8 * x * y ^ 4 * mu ^ 2
    + 8 * x * y ^ 4 * mu * nu + 12 * x * y ^ 3 * mu ^ 2 * nu + 4 * x * y ^ 3 * mu * nu ^ 2
    + 2 * y ^ 4 * mu ^ 2 * nu + 2 * x ^ 2 * y ^ 4 + 4 * x ^ 2 * y ^ 3 * mu + 5 * x ^ 2 * y ^ 3 * nu
    + 18 * x ^ 2 * y ^ 2 * mu * nu + 4 * x ^ 2 * y ^ 2 * nu ^ 2 + 12 * x ^ 2 * y * mu * nu ^ 2
    + 2 * x * y ^ 5 + 20 * x * y ^ 4 * mu + 4 * x * y ^ 4 * nu + 14 * x * y ^ 3 * mu ^ 2
    + 32 * x * y ^ 3 * mu * nu + 2 * x * y ^ 3 * nu ^ 2 + 12 * x * y ^ 2 * mu ^ 2 * nu
    + 12 * x * y ^ 2 * mu * nu ^ 2 - 4 * y ^ 4 * mu ^ 2 + y ^ 4 * mu * nu + 2 * y ^ 3 * mu ^ 2 * nu
    + 11 * x ^ 2 * y ^ 3 + 6 * x ^ 2 * y ^ 2 * mu + 20 * x ^ 2 * y ^ 2 * nu
    + 16 * x ^ 2 * y * mu * nu + 8 * x ^ 2 * y * nu ^ 2 + 4 * x ^ 2 * mu * nu ^ 2 + 12 * x * y ^ 4
    + 42 * x * y ^ 3 * mu + 20 * x * y ^ 3 * nu + 12 * x * y ^ 2 * mu ^ 2

/-- The core of the numerator of the form `Ω` of the generator on the sheet `S3`.  Part 2 of 2. -/
def oS3b (x y mu nu : ℝ) : ℝ :=
  46 * x * y ^ 2 * mu * nu + 8 * x * y ^ 2 * nu ^ 2 + 4 * x * y * mu ^ 2 * nu
    + 12 * x * y * mu * nu ^ 2 - 5 * y ^ 4 * mu - 8 * y ^ 3 * mu ^ 2 + 24 * x ^ 2 * y ^ 2
    + 4 * x ^ 2 * y * mu + 28 * x ^ 2 * y * nu + 4 * x ^ 2 * mu * nu + 4 * x ^ 2 * nu ^ 2
    + 30 * x * y ^ 3 + 44 * x * y ^ 2 * mu + 38 * x * y ^ 2 * nu + 4 * x * y * mu ^ 2
    + 32 * x * y * mu * nu + 10 * x * y * nu ^ 2 + 4 * x * mu * nu ^ 2 - 2 * y ^ 4 - 10 * y ^ 3 * mu
    - y ^ 3 * nu - 4 * y ^ 2 * mu ^ 2 - 2 * y ^ 2 * mu * nu + 24 * x ^ 2 * y + 12 * x ^ 2 * nu
    + 40 * x * y ^ 2 + 24 * x * y * mu + 36 * x * y * nu + 8 * x * mu * nu + 4 * x * nu ^ 2
    - 5 * y ^ 3 - 6 * y ^ 2 * mu - 2 * y ^ 2 * nu + 8 * x ^ 2 + 30 * x * y + 4 * x * mu
    + 12 * x * nu - 4 * y ^ 2 + 8 * x

/-- The core of the numerator of the form `Ω` of the generator on the sheet `S3`.  79 terms. -/
def oS3 (x y mu nu : ℝ) : ℝ := oS3a x y mu nu + oS3b x y mu nu

/-- The core of the numerator of the form `F₀` of the generator on the sheet `S3`. -/
def fS3 (x y mu nu : ℝ) : ℝ :=
  x * y ^ 2 * mu * nu + x * y * mu * nu ^ 2 + y ^ 3 * mu ^ 2 + y ^ 2 * mu ^ 2 * nu + x * y ^ 2 * mu
    + x * y ^ 2 * nu + 2 * x * y * mu * nu + x * y * nu ^ 2 + 2 * y ^ 3 * mu + y ^ 2 * mu ^ 2
    + 2 * y ^ 2 * mu * nu + 2 * x * y ^ 2 + x * y * mu + 3 * x * y * nu + x * nu ^ 2 + y ^ 3
    + 3 * y ^ 2 * mu + y ^ 2 * nu + y * mu * nu + 3 * x * y + 2 * x * nu + 3 * y ^ 2 + y * mu
    + y * nu + x + 2 * y

/-- **THE GAP POLYNOMIAL OF THE SHEET `S3` (R7A 3.4).**  The polynomial `Γ` of the sheet is a
combination of the three cores (52, 79 and 26 terms).  Blind to the field. -/
theorem poly_S3 (x y mu nu : ℝ) :
    mS3 x y mu nu ^ 2 + (y * mu + 2 * y + 1) * (nu + 1) * y * (x + 1) ^ 2 * oS3 x y mu nu
      + (-1) * (y + 1) ^ 2 * (x + 1) ^ 2 * fS3 x y mu nu ^ 2
      = (y + 1) ^ 2 * gamS3 x y mu nu := by
  simp only [mS3, mS3a, mS3b, oS3, oS3a, oS3b, fS3, gamS3, poly2, gS3, gS3_00, gS3_01, gS3_02,
    gS3_03, gS3_04, gS3_10, gS3_11, gS3_12, gS3_13, gS3_14, gS3_20, gS3_21, gS3_22, gS3_23, gS3_24,
    gS3_30, gS3_31, gS3_32, gS3_33, gS3_40, gS3_41, gS3_42]
  ring

/-- The number `θ₀(h₁)` of the generator on the sheet `S3`. -/
theorem face_th1_S3 {x y mu nu P1 Q1 Q2 Q3 e : ℝ} (hx : x ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hQ1 : Q1 = 1 + 2 * x)
    (hQ2 : Q2 = 1 + 2 * ((1 + mu) * y)) (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) :
    x * th1 P1 Q1 Q2 Q3 e = 8 * (y * mu + 2 * y + 1) * (nu + 1) * (x + 1) ^ 2 := by
  subst hP1 hQ1 hQ2 hQ3 he
  unfold th1
  field_simp
  ring

/-- The form `μ` of the generator on the sheet `S3`. -/
theorem face_m_S3 {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 / y)
    (hP3 : P3 = 1 + 2 * (1 + nu) / y) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * ((1 + mu) * y))
    (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    x * y ^ 2 * lineM P1 P2 P3 Q1 Q2 Q3 e f = (-8) * mS3 x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineM, ps12, ps13, ps23, th1]
  field_simp
  simp only [mS3, mS3a, mS3b]
  ring

/-- The form `Ω` of the generator on the sheet `S3`. -/
theorem face_o_S3 {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 / y)
    (hP3 : P3 = 1 + 2 * (1 + nu) / y) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * ((1 + mu) * y))
    (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    x * y ^ 3 * lineOm P1 P2 P3 Q1 Q2 Q3 e f = 8 * oS3 x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineOm, th2, th3, th4, th5, th6]
  field_simp
  simp only [oS3, oS3a, oS3b]
  ring

/-- The form `F₀` of the generator on the sheet `S3`. -/
theorem face_f_S3 {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 / y)
    (hP3 : P3 = 1 + 2 * (1 + nu) / y) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * ((1 + mu) * y))
    (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    x * y ^ 2 * lineF P1 P2 P3 Q1 Q2 Q3 e f = 32 * (y + 1) * (x + 1) * fS3 x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineF, ps12, ps13, ps23, ps14, ps15, ps16]
  field_simp
  simp only [fS3]
  ring

/-- **THE GAP OF THE GENERATOR ON THE SHEET `S3` (R7A 3.4).**  The gap `16 N₀ - F₀²` times
`x ^ 2 * y ^ 4` is `1024 * (y + 1) ^ 2` times the polynomial `Γ` of the sheet.
Blind to the field. -/
theorem gap_S3 {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 / y)
    (hP3 : P3 = 1 + 2 * (1 + nu) / y) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * ((1 + mu) * y))
    (hQ3 : Q3 = 1 + 2 * y) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    (x * y ^ 2) ^ 2 * (16 * lineN P1 P2 P3 Q1 Q2 Q3 e f - lineF P1 P2 P3 Q1 Q2 Q3 e f ^ 2)
      = 1024 * (y + 1) ^ 2 * gamS3 x y mu nu := by
  have eA := face_th1_S3 hx hP1 hQ1 hQ2 hQ3 he
  have eM := face_m_S3 hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eO := face_o_S3 hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eF := face_f_S3 hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eP := poly_S3 x y mu nu
  unfold lineN
  linear_combination
    (16 * (x * y ^ 2 * lineM P1 P2 P3 Q1 Q2 Q3 e f
      + (-8) * mS3 x y mu nu)) * eM
    + (16 * (y) * (x * y ^ 3 * lineOm P1 P2 P3 Q1 Q2 Q3 e f)) * eA
    + (16 * (y) * (8 * (y * mu + 2 * y + 1) * (nu + 1) * (x + 1) ^ 2)) * eO
    - (x * y ^ 2 * lineF P1 P2 P3 Q1 Q2 Q3 e f
      + 32 * (y + 1) * (x + 1) * fS3 x y mu nu) * eF
    + (1024) * eP

/-! ## The sheet `Sn` -/

/-- The core of the numerator of the form `μ` of the generator on the sheet `Sn`. -/
def mSn (x y mu nu : ℝ) : ℝ :=
  x ^ 3 * y * mu * nu ^ 2 + 2 * x ^ 3 * mu ^ 2 * nu ^ 2 + x ^ 3 * y * mu * nu
    + 3 * x ^ 3 * mu ^ 2 * nu + 2 * x ^ 3 * mu * nu ^ 2 + x ^ 2 * y ^ 2 * mu * nu
    + x ^ 2 * y * mu ^ 2 * nu + x ^ 2 * y * mu * nu ^ 2 + 2 * x ^ 2 * mu ^ 2 * nu ^ 2
    + x ^ 3 * mu ^ 2 + 3 * x ^ 3 * mu * nu + x ^ 2 * y ^ 2 * mu + x ^ 2 * y * mu ^ 2
    + 2 * x ^ 2 * y * mu * nu + 5 * x ^ 2 * mu ^ 2 * nu + 2 * x ^ 2 * mu * nu ^ 2
    + x * y ^ 2 * mu * nu + x ^ 3 * mu + x ^ 2 * y ^ 2 + x ^ 2 * y * mu + 2 * x ^ 2 * mu ^ 2
    + 5 * x ^ 2 * mu * nu + 2 * x * y ^ 2 * mu + x * y * mu ^ 2 - x * y * mu * nu + x * mu ^ 2 * nu
    + x ^ 2 * y + 2 * x ^ 2 * mu + 3 * x * y ^ 2 + x * y * mu - x * y * nu + x * mu ^ 2 + y ^ 2 * mu
    + 2 * x * y + x * mu - x * nu + 2 * y ^ 2 + y

/-- The core of the numerator of the form `Ω` of the generator on the sheet `Sn`.  Part 1 of 2. -/
def oSna (x y mu nu : ℝ) : ℝ :=
  2 * x ^ 3 * y ^ 2 * mu * nu ^ 2 + 8 * x ^ 3 * y * mu ^ 2 * nu ^ 2 + 8 * x ^ 3 * mu ^ 3 * nu ^ 2
    + 2 * x ^ 3 * y ^ 2 * mu * nu + x ^ 3 * y ^ 2 * nu ^ 2 + 10 * x ^ 3 * y * mu ^ 2 * nu
    + 12 * x ^ 3 * y * mu * nu ^ 2 + 12 * x ^ 3 * mu ^ 3 * nu + 20 * x ^ 3 * mu ^ 2 * nu ^ 2
    + 2 * x ^ 2 * y ^ 3 * mu * nu + 2 * x ^ 2 * y ^ 2 * mu ^ 2 * nu
    + 2 * x ^ 2 * y ^ 2 * mu * nu ^ 2 + 8 * x ^ 2 * y * mu ^ 2 * nu ^ 2
    + 8 * x ^ 2 * mu ^ 3 * nu ^ 2 + 2 * x ^ 3 * y ^ 2 * nu + 2 * x ^ 3 * y * mu ^ 2
    + 18 * x ^ 3 * y * mu * nu + 4 * x ^ 3 * y * nu ^ 2 + 4 * x ^ 3 * mu ^ 3
    + 32 * x ^ 3 * mu ^ 2 * nu + 16 * x ^ 3 * mu * nu ^ 2 + 2 * x ^ 2 * y ^ 3 * mu
    + x ^ 2 * y ^ 3 * nu + 2 * x ^ 2 * y ^ 2 * mu ^ 2 + 4 * x ^ 2 * y ^ 2 * mu * nu
    + x ^ 2 * y ^ 2 * nu ^ 2 + 10 * x ^ 2 * y * mu ^ 2 * nu + 12 * x ^ 2 * y * mu * nu ^ 2
    + 16 * x ^ 2 * mu ^ 3 * nu + 20 * x ^ 2 * mu ^ 2 * nu ^ 2 + 2 * x * y ^ 3 * mu * nu
    + x ^ 3 * y ^ 2 + 6 * x ^ 3 * y * mu + 8 * x ^ 3 * y * nu + 12 * x ^ 3 * mu ^ 2
    + 28 * x ^ 3 * mu * nu + 4 * x ^ 3 * nu ^ 2 + 3 * x ^ 2 * y ^ 3 + 6 * x ^ 2 * y ^ 2 * mu
    + 3 * x ^ 2 * y ^ 2 * nu + 4 * x ^ 2 * y * mu ^ 2 + 18 * x ^ 2 * y * mu * nu
    + 4 * x ^ 2 * y * nu ^ 2 + 8 * x ^ 2 * mu ^ 3

/-- The core of the numerator of the form `Ω` of the generator on the sheet `Sn`.  Part 2 of 2. -/
def oSnb (x y mu nu : ℝ) : ℝ :=
  40 * x ^ 2 * mu ^ 2 * nu + 16 * x ^ 2 * mu * nu ^ 2 + 4 * x * y ^ 3 * mu + x * y ^ 3 * nu
    + 2 * x * y ^ 2 * mu ^ 2 - 2 * x * y ^ 2 * mu * nu - 2 * x * y * mu ^ 2 * nu
    + 4 * x * mu ^ 3 * nu + 4 * x ^ 3 * y + 12 * x ^ 3 * mu + 8 * x ^ 3 * nu + 8 * x ^ 2 * y ^ 2
    + 16 * x ^ 2 * y * mu + 8 * x ^ 2 * y * nu + 24 * x ^ 2 * mu ^ 2 + 32 * x ^ 2 * mu * nu
    + 4 * x ^ 2 * nu ^ 2 + 7 * x * y ^ 3 + 10 * x * y ^ 2 * mu - x * y ^ 2 * nu + 2 * x * y * mu ^ 2
    - 4 * x * y * mu * nu + 4 * x * mu ^ 3 + 8 * x * mu ^ 2 * nu + 2 * y ^ 3 * mu + 4 * x ^ 3
    + 12 * x ^ 2 * y + 24 * x ^ 2 * mu + 8 * x ^ 2 * nu + 13 * x * y ^ 2 + 14 * x * y * mu
    - 2 * x * y * nu + 12 * x * mu ^ 2 + 4 * x * mu * nu + 4 * y ^ 3 + 4 * y ^ 2 * mu + 8 * x ^ 2
    + 12 * x * y + 12 * x * mu + 6 * y ^ 2 + 4 * y * mu + 4 * x + 4 * y

/-- The core of the numerator of the form `Ω` of the generator on the sheet `Sn`.  87 terms. -/
def oSn (x y mu nu : ℝ) : ℝ := oSna x y mu nu + oSnb x y mu nu

/-- The core of the numerator of the form `F₀` of the generator on the sheet `Sn`. -/
def fSn (x y mu nu : ℝ) : ℝ :=
  x ^ 2 * y * mu * nu ^ 2 + x ^ 2 * mu ^ 2 * nu ^ 2 + x ^ 2 * y * mu * nu + x ^ 2 * y * nu ^ 2
    + x ^ 2 * mu ^ 2 * nu + 2 * x ^ 2 * mu * nu ^ 2 + x * y ^ 2 * mu * nu + x * y * mu ^ 2 * nu
    + 2 * x ^ 2 * y * nu + 3 * x ^ 2 * mu * nu + x ^ 2 * nu ^ 2 + x * y ^ 2 * mu + x * y ^ 2 * nu
    + x * y * mu ^ 2 + 2 * x * y * mu * nu + x * mu ^ 2 * nu + x ^ 2 * y + x ^ 2 * mu
    + 2 * x ^ 2 * nu + 2 * x * y ^ 2 + 3 * x * y * mu + 2 * x * y * nu + x * mu ^ 2
    + 2 * x * mu * nu + x ^ 2 + 4 * x * y + 3 * x * mu + x * nu + y ^ 2 + 2 * x + y

/-- **THE GAP POLYNOMIAL OF THE SHEET `Sn` (R7A 3.4).**  The polynomial `Γ` of the sheet is a
combination of the three cores (38, 87 and 31 terms).  Blind to the field. -/
theorem poly_Sn (x y mu nu : ℝ) :
    mSn x y mu nu ^ 2 + (nu + 1) * x * (x + 1) * (x * nu + x + y + 1) * oSn x y mu nu + (-1) * (x
      + 1) ^ 2 * fSn x y mu nu ^ 2
      = (mu + 1) * gamSn x y mu nu := by
  simp only [mSn, oSn, oSna, oSnb, fSn, gamSn, poly2, gSn, gSn_00, gSn_01, gSn_02, gSn_03, gSn_04,
    gSn_10, gSn_11, gSn_12, gSn_13, gSn_14, gSn_20, gSn_21, gSn_22, gSn_23, gSn_24, gSn_30, gSn_31,
    gSn_32, gSn_33, gSn_34]
  ring

/-- The number `θ₀(h₁)` of the generator on the sheet `Sn`. -/
theorem face_th1_Sn {x y nu P1 Q1 Q2 Q3 e : ℝ} (hx : x ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hQ1 : Q1 = 1 + 2 * x)
    (hQ2 : Q2 = 1 + 2 * y) (hQ3 : Q3 = 1 + 2 * ((1 + nu) * x)) (he : e = 1 + 2 * nu) :
    x * th1 P1 Q1 Q2 Q3 e = 8 * (nu + 1) * (x * nu + x + y + 1) * (x + 1) ^ 2 := by
  subst hP1 hQ1 hQ2 hQ3 he
  unfold th1
  field_simp
  ring

/-- The form `μ` of the generator on the sheet `Sn`. -/
theorem face_m_Sn {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 * (1 + mu) / y)
    (hP3 : P3 = 1 + 2 / x) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * y)
    (hQ3 : Q3 = 1 + 2 * ((1 + nu) * x)) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    y * x ^ 2 * lineM P1 P2 P3 Q1 Q2 Q3 e f = 8 * (x + 1) * mSn x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineM, ps12, ps13, ps23, th1]
  field_simp
  simp only [mSn]
  ring

/-- The form `Ω` of the generator on the sheet `Sn`. -/
theorem face_o_Sn {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 * (1 + mu) / y)
    (hP3 : P3 = 1 + 2 / x) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * y)
    (hQ3 : Q3 = 1 + 2 * ((1 + nu) * x)) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    x ^ 2 * y ^ 2 * lineOm P1 P2 P3 Q1 Q2 Q3 e f = 8 * (x + 1) * oSn x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineOm, th2, th3, th4, th5, th6]
  field_simp
  simp only [oSn, oSna, oSnb]
  ring

/-- The form `F₀` of the generator on the sheet `Sn`. -/
theorem face_f_Sn {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 * (1 + mu) / y)
    (hP3 : P3 = 1 + 2 / x) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * y)
    (hQ3 : Q3 = 1 + 2 * ((1 + nu) * x)) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    y * x ^ 2 * lineF P1 P2 P3 Q1 Q2 Q3 e f = 32 * (x + 1) ^ 2 * fSn x y mu nu := by
  subst hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  simp only [lineF, ps12, ps13, ps23, ps14, ps15, ps16]
  field_simp
  simp only [fSn]
  ring

/-- **THE GAP OF THE GENERATOR ON THE SHEET `Sn` (R7A 3.4).**  The gap `16 N₀ - F₀²` times
`y ^ 2 * x ^ 4` is `1024 * (mu + 1) * (x + 1) ^ 2` times the polynomial `Γ` of the sheet.
Blind to the field. -/
theorem gap_Sn {x y mu nu P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hP1 : P1 = 1 + 2 / x) (hP2 : P2 = 1 + 2 * (1 + mu) / y)
    (hP3 : P3 = 1 + 2 / x) (hQ1 : Q1 = 1 + 2 * x) (hQ2 : Q2 = 1 + 2 * y)
    (hQ3 : Q3 = 1 + 2 * ((1 + nu) * x)) (he : e = 1 + 2 * nu) (hf : f = 1 + 2 * mu) :
    (y * x ^ 2) ^ 2 * (16 * lineN P1 P2 P3 Q1 Q2 Q3 e f - lineF P1 P2 P3 Q1 Q2 Q3 e f ^ 2)
      = 1024 * (mu + 1) * (x + 1) ^ 2 * gamSn x y mu nu := by
  have eA := face_th1_Sn hx hP1 hQ1 hQ2 hQ3 he
  have eM := face_m_Sn hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eO := face_o_Sn hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eF := face_f_Sn hx hy hP1 hP2 hP3 hQ1 hQ2 hQ3 he hf
  have eP := poly_Sn x y mu nu
  unfold lineN
  linear_combination
    (16 * (y * x ^ 2 * lineM P1 P2 P3 Q1 Q2 Q3 e f
      + 8 * (x + 1) * mSn x y mu nu)) * eM
    + (16 * (x) * (x ^ 2 * y ^ 2 * lineOm P1 P2 P3 Q1 Q2 Q3 e f)) * eA
    + (16 * (x) * (8 * (nu + 1) * (x * nu + x + y + 1) * (x + 1) ^ 2)) * eO
    - (y * x ^ 2 * lineF P1 P2 P3 Q1 Q2 Q3 e f
      + 32 * (x + 1) ^ 2 * fSn x y mu nu) * eF
    + (1024 * (x + 1) ^ 2) * eP

/-! ## The gap on the canonical stratum -/

/-- **THEOREM A OF SH1 IN THE ENTRIES OF THE FRAME: THE GAP OF THE GENERATOR IS NOT NEGATIVE ON THE
CELL OF EACH SHEET.**  The entries `Qₖ` and the free entries `e, f` are above one.  The entries
are on the canonical stratum: `(P₁ - 1) (Q₁ - 1) = 4`, `(P₂ - 1) (Q₂ - 1) = 2 (1 + f)`,
`(P₃ - 1) (Q₃ - 1) = 2 (1 + e)`.  The two walls of the cell hold (the outside triples `h₁ x₁ x₂`
and `h₂ x₂ x₃` are not above): `2 (e - 1) ≤ (P₁ - 1) (Q₃ + 1)` and
`2 (f - 1) ≤ (Q₁ - 1) (P₂ + 1)`.  The point is on one of the three sheets `S1` (`Q₁ = Q₂`), `S3`
(`(P₂ - 1) (Q₃ - 1) = 4`) or `Sn` (`(P₃ - 1) (Q₁ - 1) = 4`).  Then `16 N₀ - F₀² ≥ 0`.

The proof.  With `x = B₁`, `μ = m - 1`, `ν = n - 1` and `y = B₃` (or `y = B₂` on `Sn`) the gap is a
positive factor times the polynomial `Γ` of the sheet (`gap_S1`, `gap_S3`, `gap_Sn`), and the
walls are the hypotheses of `gamS1_nonneg`, `gamS3_nonneg`, `gamSn_nonneg`.  The sheet `S1` uses
the first wall only, and the sheet `Sn` uses the second wall only.  No weight. -/
theorem gap_nonneg {P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hQ1 : 1 < Q1) (hQ2 : 1 < Q2) (hQ3 : 1 < Q3)
    (he : 1 < e) (hf : 1 < f) (ha : (P1 - 1) * (Q1 - 1) = 4)
    (hb : (P2 - 1) * (Q2 - 1) = 2 * (1 + f)) (hc : (P3 - 1) * (Q3 - 1) = 2 * (1 + e))
    (w1 : 2 * (e - 1) ≤ (P1 - 1) * (Q3 + 1)) (w2 : 2 * (f - 1) ≤ (Q1 - 1) * (P2 + 1))
    (hsheet : (Q1 - Q2) * ((P2 - 1) * (Q3 - 1) - 4) * ((P3 - 1) * (Q1 - 1) - 4) = 0) :
    0 ≤ 16 * lineN P1 P2 P3 Q1 Q2 Q3 e f - lineF P1 P2 P3 Q1 Q2 Q3 e f ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (Q1 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu : ℝ, mu = (f - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨nu, hnu⟩ : ∃ nu : ℝ, nu = (e - 1) / 2 := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    linarith only [hQ1]
  have hmu0 : 0 < mu := by
    rw [hmu]
    linarith only [hf]
  have hnu0 : 0 < nu := by
    rw [hnu]
    linarith only [he]
  have eQ1 : Q1 = 1 + 2 * x := by
    rw [hx]
    ring
  have ee : e = 1 + 2 * nu := by
    rw [hnu]
    ring
  have ef : f = 1 + 2 * mu := by
    rw [hmu]
    ring
  have hP1x : (P1 - 1) * x = 2 := by
    rw [hx]
    linear_combination ha / 2
  have eP1 : P1 = 1 + 2 / x := by
    have h' : P1 - 1 = 2 / x := (eq_div_iff hx0.ne').mpr hP1x
    linarith only [h']
  rcases mul_eq_zero.mp hsheet with h12 | hSn
  · obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (Q3 - 1) / 2 := ⟨_, rfl⟩
    have hy0 : 0 < y := by
      rw [hy]
      linarith only [hQ3]
    have eQ3 : Q3 = 1 + 2 * y := by
      rw [hy]
      ring
    have hP3y : (P3 - 1) * y = 2 * (1 + nu) := by
      rw [hy, hnu]
      linear_combination hc / 2
    have eP3 : P3 = 1 + 2 * (1 + nu) / y := by
      have h' : P3 - 1 = 2 * (1 + nu) / y := (eq_div_iff hy0.ne').mpr hP3y
      linarith only [h']
    have hwall1 : x * nu ≤ y + 1 := by
      have h0 := mul_le_mul_of_nonneg_right w1 hx0.le
      have e1 : (P1 - 1) * (Q3 + 1) * x = 2 * (Q3 + 1) := by linear_combination (Q3 + 1) * hP1x
      rw [e1] at h0
      rw [hnu, hy]
      linarith only [h0]
    rcases mul_eq_zero.mp h12 with hS1 | hS3
    · -- the sheet `S1`
      have eQ2 : Q2 = 1 + 2 * x := by
        rw [hx]
        linarith only [hS1]
      have hP2x : (P2 - 1) * x = 2 * (1 + mu) := by
        rw [hx, hmu]
        linear_combination hb / 2 + ((P2 - 1) / 2) * hS1
      have eP2 : P2 = 1 + 2 * (1 + mu) / x := by
        have h' : P2 - 1 = 2 * (1 + mu) / x := (eq_div_iff hx0.ne').mpr hP2x
        linarith only [h']
      have key := gap_S1 hx0.ne' hy0.ne' eP1 eP2 eP3 eQ1 eQ2 eQ3 ee ef
      have hΓ := gamS1_nonneg hx0 hy0 hmu0.le hnu0.le hwall1
      have hnn : 0 ≤ (y * x ^ 2) ^ 2
          * (16 * lineN P1 P2 P3 Q1 Q2 Q3 e f - lineF P1 P2 P3 Q1 Q2 Q3 e f ^ 2) := by
        rw [key]
        exact mul_nonneg (by positivity) hΓ
      exact nonneg_of_mul_nonneg_right hnn (by positivity)
    · -- the sheet `S3`
      have hP2y : (P2 - 1) * y = 2 := by
        rw [hy]
        linear_combination hS3 / 2
      have eP2 : P2 = 1 + 2 / y := by
        have h' : P2 - 1 = 2 / y := (eq_div_iff hy0.ne').mpr hP2y
        linarith only [h']
      have eQ2 : Q2 = 1 + 2 * ((1 + mu) * y) := by
        rw [hmu]
        linear_combination (-(Q2 - 1) / 2) * hP2y + (y / 2) * hb
      have hwall2 : y * mu ≤ x * (y + 1) := by
        have h0 := mul_le_mul_of_nonneg_right w2 hy0.le
        have e2 : (Q1 - 1) * (P2 + 1) * y = (Q1 - 1) * (2 * y + 2) := by
          linear_combination (Q1 - 1) * hP2y
        rw [e2] at h0
        rw [hmu, hx]
        linarith only [h0]
      have key := gap_S3 hx0.ne' hy0.ne' eP1 eP2 eP3 eQ1 eQ2 eQ3 ee ef
      have hΓ := gamS3_nonneg hx0 hy0 hmu0.le hnu0.le hwall1 hwall2
      have hnn : 0 ≤ (x * y ^ 2) ^ 2
          * (16 * lineN P1 P2 P3 Q1 Q2 Q3 e f - lineF P1 P2 P3 Q1 Q2 Q3 e f ^ 2) := by
        rw [key]
        exact mul_nonneg (by positivity) hΓ
      exact nonneg_of_mul_nonneg_right hnn (by positivity)
  · -- the sheet `Sn`
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (Q2 - 1) / 2 := ⟨_, rfl⟩
    have hy0 : 0 < y := by
      rw [hy]
      linarith only [hQ2]
    have eQ2 : Q2 = 1 + 2 * y := by
      rw [hy]
      ring
    have hP3x : (P3 - 1) * x = 2 := by
      rw [hx]
      linear_combination hSn / 2
    have eP3 : P3 = 1 + 2 / x := by
      have h' : P3 - 1 = 2 / x := (eq_div_iff hx0.ne').mpr hP3x
      linarith only [h']
    have eQ3 : Q3 = 1 + 2 * ((1 + nu) * x) := by
      rw [hnu]
      linear_combination (-(Q3 - 1) / 2) * hP3x + (x / 2) * hc
    have hP2y : (P2 - 1) * y = 2 * (1 + mu) := by
      rw [hy, hmu]
      linear_combination hb / 2
    have eP2 : P2 = 1 + 2 * (1 + mu) / y := by
      have h' : P2 - 1 = 2 * (1 + mu) / y := (eq_div_iff hy0.ne').mpr hP2y
      linarith only [h']
    have hwall2 : y * mu ≤ x * (y + 1 + mu) := by
      have h0 := mul_le_mul_of_nonneg_right w2 hy0.le
      have e2 : (Q1 - 1) * (P2 + 1) * y = (Q1 - 1) * (2 * (1 + mu) + 2 * y) := by
        linear_combination (Q1 - 1) * hP2y
      rw [e2] at h0
      rw [hmu] at h0
      rw [hx, hmu]
      linarith only [h0]
    have key := gap_Sn hx0.ne' hy0.ne' eP1 eP2 eP3 eQ1 eQ2 eQ3 ee ef
    have hΓ := gamSn_nonneg hx0 hy0 hmu0.le hnu0.le hwall2
    have hnn : 0 ≤ (y * x ^ 2) ^ 2
        * (16 * lineN P1 P2 P3 Q1 Q2 Q3 e f - lineF P1 P2 P3 Q1 Q2 Q3 e f ^ 2) := by
      rw [key]
      exact mul_nonneg (by positivity) hΓ
    exact nonneg_of_mul_nonneg_right hnn (by positivity)


end ElevenC

end Gtz
