/-
# The classes 88791 and 13694: Theorem K10 (agent LA20)

## What this module does

Six vectors of `ℝ³` are three pivot atoms `h₁, h₂, h₃` and three light atoms `x₁, x₂, x₃`.
The light atom `xⱼ` is the partner of `hⱼ`.  Ten triples are tight:

* the eight triples of two pivot atoms and one light atom other than `h₂ h₃ x₁`,
* the two matching triples `h₁ x₂ x₃` and `h₂ x₁ x₃`.

The gaps of `h₁ h₂ h₃` and `h₂ h₃ x₁` are not positive semidefinite, and the gap of the third
matching triple `h₃ x₁ x₂` is not positive definite.  There is no hypothesis on the light
triple `x₁ x₂ x₃`.  In the labels `1 … 6` with `(h₁, h₂, h₃) = (1, 3, 5)` and
`(x₁, x₂, x₃) = (6, 4, 2)` the ten triples are `123 124 125 134 136 145 156 235 236 345`.
This is the class with the mask 13694 of the campaign reports, and with the triple `246` it
is the class with the mask 88791.  The module gives a kernel proof of Theorem K10 of agent PS1
(report `ps1_report.txt`, section 2): the weight sum of a Parseval identity is above one.
The source of the proof is Theorem K11 and Theorem F of agent CF20 (`cf20_report.txt`), with
the second read and the shorter route of agent VR6 (`vr6_report.txt`, sections A and E), and
the generator of the type H of agent CF21 (`cf21_report.txt`, section 2).

## The contents

1. **The face polynomials** (`cM00` to `cF11`): on the face `A₁ B₁ = 1`, `A₂ B₂ = n²` the four
   forms `μ`, `a₃`, `Ω`, `F₀` of VR6 E.1 are bilinear in `(A₃, B₃)`, with sixteen short
   coefficient polynomials in `(w, y, n) = (B₁, B₂ / n, n)`.
2. **The eight sign facts** (`key_q22` to `key_t10`): each one is a sum of monomials with
   coefficients that are not negative and of monomials times `(w - y)²`.
3. **Theorem F** (`path_mono`, `stratum_pos`, `face_pos`, `gap_pos`): the gap `16 N₀ - F₀²` is
   positive on the face.  The part with no slack is the kernel theorem of the class 12.H.
4. **The weights line** (`IsLine`, `elim_pair`, `IsLine.lt_four`): eleven pair identities and
   one diagonal equation give `W = 3 - F₀ / (2 √N₀)`.
5. **The sheet** (`sheet`): the entries `Pₖ, Qₖ` of the two sides are above one, and `m > 1`.
6. **The geometry** (`isLine_of_frame`, `heavy_triangle`, `matching_slack`, `frame_line`,
   `one_lt_sum_of_gauge`, `one_lt_sum_of_tenK_pivot`).
7. **Theorem K10** (`Gtz.one_lt_sum_of_tenK`) and the crux form
   (`Gtz.SixThreeCrux.false_of_tenK_mem_chartArgmaxFamily`) with the two class corollaries.

## Field status

The statements are real-only: the proofs use the signs of the readings and the order of `ℝ`.
The polynomial identities of the parts 1 to 4 are blind to the field.
-/
import Mathlib
import Gtz.Wave.TwinEleven
import Gtz.Wave.PairIdentity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace TenK

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The face polynomials -/

/-- The coefficient of `x^0 z^0` of the form `μ` (times `w y / 4`) on the face. -/
def cM00 (w y n : ℝ) : ℝ :=
  w^2*y^2*n - w^2*y*n^4 + 2*w^2*y*n^2 - w^2*n^3 + w^2*n + w*y^2*n - 2*w*y*n^4 + 2*w*y*n^2
    - 2*w*n^3 + w*n - y^2*n^3 + y^2*n - y*n^4 - n^3

/-- The coefficient of `x^1 z^0` of the form `μ` (times `w y / 4`) on the face. -/
def cM10 (w y n : ℝ) : ℝ :=
  w^2*y^2*n^3 + w^2*y^2*n + 3*w^2*y*n^2 + 2*w^2*n + 3*w*y^2*n^3 + 4*w*y*n^2 - w*y + w*n + y^2*n^3
    + y^2*n + y*n^2

/-- The coefficient of `x^0 z^1` of the form `μ` (times `w y / 4`) on the face. -/
def cM01 (w y n : ℝ) : ℝ :=
  -w^2*n^3 + w^2*n - w*y - 2*w*n^3 - y*n^2 - y - n^3 - n

/-- The coefficient of `x^1 z^1` of the form `μ` (times `w y / 4`) on the face. -/
def cM11 (w y n : ℝ) : ℝ :=
  w^2*y*n^2 + 2*w^2*n + w*y^2*n + 3*w*y*n^2 - w*y + w*n + 2*y^2*n + y*n^2

/-- The coefficient of `x^0 z^0` of the form `a₃` (divided by `4`) on the face. -/
def cA00 (w y n : ℝ) : ℝ :=
  w*y*n^3 - w*y*n

/-- The coefficient of `x^1 z^0` of the form `a₃` (divided by `4`) on the face. -/
def cA10 (w y n : ℝ) : ℝ :=
  2*w*y*n^3 - 2*w*y*n + 2*w*n^2 - w + y*n^3 + n^2

/-- The coefficient of `x^0 z^1` of the form `a₃` (divided by `4`) on the face. -/
def cA01 (w y n : ℝ) : ℝ :=
  w*n^2 + y*n + n^2

/-- The coefficient of `x^1 z^1` of the form `a₃` (divided by `4`) on the face. -/
def cA11 (w y n : ℝ) : ℝ :=
  2*w*n^2 + 2*y*n + n^2 + 1

/-- The coefficient of `x^0 z^0` of the form `Ω` (times `(w y)² / 4`) on the face. -/
def cO00 (w y n : ℝ) : ℝ :=
  w^3*y^3*n^3 + w^3*y^3*n + 2*w^3*y^2*n^4 + 4*w^3*y^2*n^2 + 6*w^3*y*n^3 + 2*w^3*y*n + 4*w^3*n^2
    + 4*w^2*y^3*n^3 + 2*w^2*y^3*n + 8*w^2*y^2*n^4 + 8*w^2*y^2*n^2 + 16*w^2*y*n^3 + 2*w^2*y*n
    + 8*w^2*n^2 + 6*w*y^3*n^3 + 2*w*y^3*n + 10*w*y^2*n^4 + 8*w*y^2*n^2 + 14*w*y*n^3 + 4*w*n^2
    + 4*y^3*n^3 + 4*y^2*n^4 + 4*y^2*n^2 + 4*y*n^3

/-- The coefficient of `x^1 z^0` of the form `Ω` (times `(w y)² / 4`) on the face. -/
def cO10 (w y n : ℝ) : ℝ :=
  -w^3*y^2 - w^2*y^3*n^3 - 3*w^2*y^2*n^2 - 2*w^2*y^2 - 2*w^2*y*n - 2*w*y^3*n^3 + 2*w*y^3*n
    - 2*w*y^2*n^2

/-- The coefficient of `x^0 z^1` of the form `Ω` (times `(w y)² / 4`) on the face. -/
def cO01 (w y n : ℝ) : ℝ :=
  w^3*y^2*n^2 + 2*w^3*y*n^3 + 2*w^3*y*n + 4*w^3*n^2 + w^2*y^3*n + 5*w^2*y^2*n^2 - 2*w^2*y^2
    + 8*w^2*y*n^3 + 8*w^2*n^2 + 4*w*y^3*n + 10*w*y^2*n^2 - 2*w*y^2 + 10*w*y*n^3 - 2*w*y*n
    + 4*w*n^2 + 4*y^3*n + 8*y^2*n^2 + 4*y*n^3

/-- The coefficient of `x^1 z^1` of the form `Ω` (times `(w y)² / 4`) on the face. -/
def cO11 (w y n : ℝ) : ℝ :=
  -w^2*y^2*n^2 - w^2*y^2 - 2*w^2*y*n - 2*w*y^2*n^2

/-- The coefficient of `x^0 z^0` of the form `F₀` (times `w y / 16`) on the face. -/
def cF00 (w y n : ℝ) : ℝ :=
  w^2*y^2*n^3 + w^2*y*n^4 + w^2*y*n^2 + w^2*n^3 + 2*w*y^2*n^3 + 2*w*y*n^4 + 2*w*y*n^2 + 2*w*n^3
    + y^2*n^3 + y*n^4 + y*n^2 + n^3

/-- The coefficient of `x^1 z^0` of the form `F₀` (times `w y / 16`) on the face. -/
def cF10 (w y n : ℝ) : ℝ :=
  w^2*y^2*n^3 + 2*w^2*y*n^2 + w^2*n + 2*w*y^2*n^3 + 3*w*y*n^2 + w*n + y^2*n^3 + y*n^2

/-- The coefficient of `x^0 z^1` of the form `F₀` (times `w y / 16`) on the face. -/
def cF01 (w y n : ℝ) : ℝ :=
  w^2*y*n^2 + w^2*n^3 + w*y^2*n + 3*w*y*n^2 + 2*w*n^3 + y^2*n + 2*y*n^2 + n^3

/-- The coefficient of `x^1 z^1` of the form `F₀` (times `w y / 16`) on the face. -/
def cF11 (w y n : ℝ) : ℝ :=
  w^2*y*n^2 + w^2*n + w*y^2*n + 2*w*y*n^2 + w*n + y^2*n + y*n^2

/-! ## The eight sign facts of Theorem F -/

/-- The part with the factor `(w - y)²` of the certificate of the key of the coefficient of `x^2
    z^2`. -/
def certQ22_1 (w y ν : ℝ) : ℝ :=
  (w - y) ^ 2 * (
      w^2*y*ν^2 + 2*w^2*y*ν + 2*w^2*y + 3*w^2 + 2*w*y^2 + 3*w*y*ν^2 + 6*w*y*ν + 6*w*y + 2*w
        + 3*y^2 + y*ν^2 + 2*y*ν + 2*y)

/-- Part 2 of the certificate of the key of the coefficient of `x^2 z^2`. -/
def certQ22_2 (w y ν : ℝ) : ℝ :=
  2*w^4*y*ν^3 + 4*w^4*y*ν + 6*w^4*ν + 9*w^3*y*ν^2 + 2*w^3*ν^2 + 2*w^2*y^3*ν^3 + 2*w^2*y*ν^3
    + 2*w*y^4*ν^2 + 4*w*y^3*ν^3 + 2*w*y^3*ν + 6*y^4*ν + 5*y^3*ν^2

/-- Part 3 of the certificate of the key of the coefficient of `x^2 z^2`. -/
def certQ22_3 (w y ν : ℝ) : ℝ :=
  5*w^4*y*ν^2 + 3*w^4*ν^2 + 4*w^3*y*ν^3 + 2*w^3*y*ν + 4*w^3*ν + 5*w^2*y^3*ν^2 + 5*w^2*y*ν^2
    + 4*w*y^4*ν + 9*w*y^3*ν^2 + 3*y^4*ν^2 + 2*y^3*ν^3 + 4*y^3*ν

/-- The key of the coefficient of `x^2 z^2` of the gap on the face at `n = 1 + ν` is the sum of the
parts of its certificate.  Blind to the field. -/
theorem key_q22_eq (w y ν : ℝ) :
    cM11 w y (1 + ν) ^ 2 + cA11 w y (1 + ν) * cO11 w y (1 + ν) - cF11 w y (1 + ν) ^ 2
      = certQ22_1 w y ν + certQ22_2 w y ν + certQ22_3 w y ν := by
  unfold certQ22_1 certQ22_2 certQ22_3 cM11 cA11 cO11 cF11
  ring

/-- **A sign fact of Theorem F (VR6 E.3, E.5, E.7).**  For `w, y > 0` and `n = 1 + ν ≥ 1`
the coefficient of `x^2 z^2` of the gap on the face is not negative.  The certificate is a sum of
monomials with coefficients that are not negative and of monomials times `(w - y)²`. -/
theorem key_q22 {w y ν : ℝ} (hw : 0 < w) (hy : 0 < y) (hν : 0 ≤ ν) :
    0 ≤ cM11 w y (1 + ν) ^ 2 + cA11 w y (1 + ν) * cO11 w y (1 + ν) - cF11 w y (1 + ν) ^ 2 := by
  have p1 : 0 ≤ certQ22_1 w y ν := by
    unfold certQ22_1
    positivity
  have p2 : 0 ≤ certQ22_2 w y ν := by
    unfold certQ22_2
    positivity
  have p3 : 0 ≤ certQ22_3 w y ν := by
    unfold certQ22_3
    positivity
  rw [key_q22_eq]
  linarith only [p1, p2, p3]

/-- The part with the factor `(w - y)²` of the certificate of the key of the coefficient of `x
    z^2`. -/
def certQ12_1 (w y ν : ℝ) : ℝ :=
  (w - y) ^ 2 * (
      w^2*y*ν^2 + 2*w^2*y*ν + 2*w^2*y + 2*w*y^2 + 4*w*y*ν + 4*w*y)

/-- Part 2 of the certificate of the key of the coefficient of `x z^2`. -/
def certQ12_2 (w y ν : ℝ) : ℝ :=
  4*w^4*y*ν^3 + 2*w^4*ν^4 + 6*w^4 + 2*w^3*y + 28*w^3*ν + 4*w^2*y^3*ν + 8*w^2*y*ν^3 + 2*w^2*ν^4
    + 6*w^2 + 12*w*y^3*ν^3 + 8*w*y^2*ν^4 + 2*w*y^2 + 4*w*y + 6*y^4*ν^2 + 30*y^3*ν^2 + 16*y^2*ν^3
    + 2*y*ν^3

/-- Part 3 of the certificate of the key of the coefficient of `x z^2`. -/
def certQ12_3 (w y ν : ℝ) : ℝ :=
  11*w^4*y*ν^2 + 8*w^4*ν^3 + 10*w^3*y*ν^3 + 4*w^3*ν^4 + 10*w^3 + 4*w^2*y^2*ν^4 + 24*w^2*y*ν^2
    + 8*w^2*ν^3 + 4*w*y^4*ν^2 + 36*w*y^3*ν^2 + 32*w*y^2*ν^3 + 6*w*y*ν^3 + 2*w*ν^2 + 12*y^4*ν
    + 30*y^3*ν + 26*y^2*ν^2 + 6*y*ν^2

/-- Part 4 of the certificate of the key of the coefficient of `x z^2`. -/
def certQ12_4 (w y ν : ℝ) : ℝ :=
  10*w^4*y*ν + 16*w^4*ν^2 + 30*w^3*y*ν^2 + 16*w^3*ν^3 + 4*w^2*y^3*ν^3 + 16*w^2*y^2*ν^3
    + 18*w^2*y*ν + 16*w^2*ν^2 + 8*w*y^4*ν + 26*w*y^3*ν + 42*w*y^2*ν^2 + 18*w*y*ν^2 + 4*w*ν + 6*y^4
    + 10*y^3 + 20*y^2*ν + 6*y*ν

/-- Part 5 of the certificate of the key of the coefficient of `x z^2`. -/
def certQ12_5 (w y ν : ℝ) : ℝ :=
  2*w^4*y + 16*w^4*ν + 22*w^3*y*ν + 30*w^3*ν^2 + 11*w^2*y^3*ν^2 + 12*w^2*y^2*ν^2 + 2*w^2*y
    + 16*w^2*ν + 2*w*y^4 + 2*w*y^3 + 20*w*y^2*ν + 16*w*y*ν + 2*w + 10*y^3*ν^3 + 4*y^2*ν^4 + 6*y^2
    + 2*y

/-- The key of the coefficient of `x z^2` of the gap on the face at `n = 1 + ν` is the sum of the
parts of its certificate.  Blind to the field. -/
theorem key_q12_eq (w y ν : ℝ) :
    2 * cM01 w y (1 + ν) * cM11 w y (1 + ν) + cA01 w y (1 + ν) * cO11 w y (1 + ν) + cA11 w y (1 +
      ν) * cO01 w y (1 + ν) - 2 * cF01 w y (1 + ν) * cF11 w y (1 + ν)
      = certQ12_1 w y ν + certQ12_2 w y ν + certQ12_3 w y ν + certQ12_4 w y ν + certQ12_5 w y ν
        := by
  unfold certQ12_1 certQ12_2 certQ12_3 certQ12_4 certQ12_5 cM01 cM11 cA01 cA11 cO01 cO11 cF01
    cF11
  ring

/-- **A sign fact of Theorem F (VR6 E.3, E.5, E.7).**  For `w, y > 0` and `n = 1 + ν ≥ 1`
the coefficient of `x z^2` of the gap on the face is not negative.  The certificate is a sum of
monomials with coefficients that are not negative and of monomials times `(w - y)²`. -/
theorem key_q12 {w y ν : ℝ} (hw : 0 < w) (hy : 0 < y) (hν : 0 ≤ ν) :
    0 ≤ 2 * cM01 w y (1 + ν) * cM11 w y (1 + ν) + cA01 w y (1 + ν) * cO11 w y (1 + ν) + cA11 w y
      (1 + ν) * cO01 w y (1 + ν) - 2 * cF01 w y (1 + ν) * cF11 w y (1 + ν) := by
  have p1 : 0 ≤ certQ12_1 w y ν := by
    unfold certQ12_1
    positivity
  have p2 : 0 ≤ certQ12_2 w y ν := by
    unfold certQ12_2
    positivity
  have p3 : 0 ≤ certQ12_3 w y ν := by
    unfold certQ12_3
    positivity
  have p4 : 0 ≤ certQ12_4 w y ν := by
    unfold certQ12_4
    positivity
  have p5 : 0 ≤ certQ12_5 w y ν := by
    unfold certQ12_5
    positivity
  rw [key_q12_eq]
  linarith only [p1, p2, p3, p4, p5]

/-- The part with the factor `(w - y)²` of the certificate of the key of the coefficient of `x^2
    z`. -/
def certQ21_1 (w y ν : ℝ) : ℝ :=
  (w - y) ^ 2 * (
      4*w*y*ν + 4*w*y + 2*w + y*ν^2 + 2*y*ν + 2*y)

/-- Part 2 of the certificate of the key of the coefficient of `x^2 z`. -/
def certQ21_2 (w y ν : ℝ) : ℝ :=
  2*w^4*y^3*ν^3 + 4*w^4*y^2*ν^4 + 6*w^4*y^2 + 10*w^4*y + 2*w^3*y^4*ν^2 + 18*w^3*y^3*ν^2
    + 32*w^3*y^2*ν^3 + 12*w^3*y*ν^3 + 4*w^3*ν^2 + 8*w^2*y^4*ν^3 + 8*w^2*y^3*ν^3 + 4*w^2*y^2*ν^4
    + 11*w^2*y*ν^2 + 30*w*y^4*ν^2 + 30*w*y^3*ν^2 + 8*y^4*ν^3 + 4*y^3*ν^3

/-- Part 3 of the certificate of the key of the coefficient of `x^2 z`. -/
def certQ21_3 (w y ν : ℝ) : ℝ :=
  6*w^4*y^3*ν^2 + 16*w^4*y^2*ν^3 + 10*w^4*y*ν^3 + 6*w^4*ν^2 + 4*w^3*y^4*ν + 16*w^3*y^3*ν
    + 42*w^3*y^2*ν^2 + 36*w^3*y*ν^2 + 8*w^3*ν + 16*w^2*y^4*ν^2 + 24*w^2*y^3*ν^2 + 16*w^2*y^2*ν^3
    + 4*w^2*y*ν + 28*w*y^4*ν + 22*w*y^3*ν + 16*y^4*ν^2 + 11*y^3*ν^2

/-- Part 4 of the certificate of the key of the coefficient of `x^2 z`. -/
def certQ21_4 (w y ν : ℝ) : ℝ :=
  6*w^4*y^3*ν + 26*w^4*y^2*ν^2 + 30*w^4*y*ν^2 + 12*w^4*ν + 2*w^3*y^4 + 4*w^3*y^3 + 20*w^3*y^2*ν
    + 26*w^3*y*ν + 2*w^3 + 16*w^2*y^4*ν + 18*w^2*y^3*ν + 12*w^2*y^2*ν^2 + 4*w*y^4*ν^4 + 10*w*y^4
    + 2*w*y^3 + 16*y^4*ν + 10*y^3*ν

/-- Part 5 of the certificate of the key of the coefficient of `x^2 z`. -/
def certQ21_5 (w y ν : ℝ) : ℝ :=
  2*w^4*y^3 + 20*w^4*y^2*ν + 30*w^4*y*ν + 6*w^4 + 6*w^3*y^3*ν^3 + 8*w^3*y^2*ν^4 + 2*w^3*y^2
    + 2*w^3*y + 2*w^2*y^4*ν^4 + 6*w^2*y^4 + 2*w^2*y^3 + 4*w^2*y*ν^3 + 16*w*y^4*ν^3 + 10*w*y^3*ν^3
    + 2*y^4*ν^4 + 6*y^4 + 2*y^3

/-- The key of the coefficient of `x^2 z` of the gap on the face at `n = 1 + ν` is the sum of the
parts of its certificate.  Blind to the field. -/
theorem key_q21_eq (w y ν : ℝ) :
    2 * cM10 w y (1 + ν) * cM11 w y (1 + ν) + cA10 w y (1 + ν) * cO11 w y (1 + ν) + cA11 w y (1 +
      ν) * cO10 w y (1 + ν) - 2 * cF10 w y (1 + ν) * cF11 w y (1 + ν)
      = certQ21_1 w y ν + certQ21_2 w y ν + certQ21_3 w y ν + certQ21_4 w y ν + certQ21_5 w y ν
        := by
  unfold certQ21_1 certQ21_2 certQ21_3 certQ21_4 certQ21_5 cM10 cM11 cA10 cA11 cO10 cO11 cF10
    cF11
  ring

/-- **A sign fact of Theorem F (VR6 E.3, E.5, E.7).**  For `w, y > 0` and `n = 1 + ν ≥ 1`
the coefficient of `x^2 z` of the gap on the face is not negative.  The certificate is a sum of
monomials with coefficients that are not negative and of monomials times `(w - y)²`. -/
theorem key_q21 {w y ν : ℝ} (hw : 0 < w) (hy : 0 < y) (hν : 0 ≤ ν) :
    0 ≤ 2 * cM10 w y (1 + ν) * cM11 w y (1 + ν) + cA10 w y (1 + ν) * cO11 w y (1 + ν) + cA11 w y
      (1 + ν) * cO10 w y (1 + ν) - 2 * cF10 w y (1 + ν) * cF11 w y (1 + ν) := by
  have p1 : 0 ≤ certQ21_1 w y ν := by
    unfold certQ21_1
    positivity
  have p2 : 0 ≤ certQ21_2 w y ν := by
    unfold certQ21_2
    positivity
  have p3 : 0 ≤ certQ21_3 w y ν := by
    unfold certQ21_3
    positivity
  have p4 : 0 ≤ certQ21_4 w y ν := by
    unfold certQ21_4
    positivity
  have p5 : 0 ≤ certQ21_5 w y ν := by
    unfold certQ21_5
    positivity
  rw [key_q21_eq]
  linarith only [p1, p2, p3, p4, p5]

/-- Part 1 of the certificate of the key of the coefficient of `z^2`. -/
def certQ02_1 (w y ν : ℝ) : ℝ :=
  2*w^4*y*ν^3 + 8*w^4*ν^3 + 24*w^3*y*ν^2 + 48*w^3*ν^2 + 4*w^2*y^3*ν + w^2*y^2 + 38*w^2*y*ν
    + 44*w^2*ν + 8*w*y^3*ν^3 + 40*w*y^2*ν^3 + 20*w*y*ν^4 + 8*w*ν^4 + 3*y^4*ν^2 + 24*y^3*ν
    + 32*y^2*ν + 32*y*ν^2 + 13*ν^2

/-- Part 2 of the certificate of the key of the coefficient of `z^2`. -/
def certQ02_2 (w y ν : ℝ) : ℝ :=
  6*w^4*y*ν^2 + 13*w^4*ν^2 + 22*w^3*y*ν + 32*w^3*ν + 4*w^2*y^2*ν^4 + 2*w^2*y*ν^5 + 10*w^2*y
    + 10*w^2 + 24*w*y^3*ν^2 + 58*w*y^2*ν^2 + 48*w*y*ν^3 + 32*w*ν^3 + 6*y^4*ν + 8*y^3 + 10*y^2
    + 24*y*ν + 10*ν

/-- Part 3 of the certificate of the key of the coefficient of `z^2`. -/
def certQ02_3 (w y ν : ℝ) : ℝ :=
  6*w^4*y*ν + 10*w^4*ν + 6*w^3*y + 8*w^3 + 16*w^2*y^2*ν^3 + 10*w^2*y*ν^4 + 12*w^2*ν^4
    + 2*w*y^4*ν^2 + 22*w*y^3*ν + 36*w*y^2*ν + 64*w*y*ν^2 + 48*w*ν^2 + 3*y^4 + 7*y^2*ν^4 + 2*y*ν^5
    + 8*y + 3

/-- Part 4 of the certificate of the key of the coefficient of `z^2`. -/
def certQ02_4 (w y ν : ℝ) : ℝ :=
  2*w^4*y + 3*w^4 + 8*w^3*ν^4 + 2*w^2*y^3*ν^3 + 20*w^2*y^2*ν^2 + 30*w^2*y*ν^3 + 48*w^2*ν^3
    + 4*w*y^4*ν + 6*w*y^3 + 10*w*y^2 + 46*w*y*ν + 32*w*ν + 8*y^3*ν^3 + 28*y^2*ν^3 + 10*y*ν^4
    + 2*ν^4

/-- Part 5 of the certificate of the key of the coefficient of `z^2`. -/
def certQ02_5 (w y ν : ℝ) : ℝ :=
  2*w^4*ν^4 + 8*w^3*y*ν^3 + 32*w^3*ν^3 + 6*w^2*y^3*ν^2 + 8*w^2*y^2*ν + 50*w^2*y*ν^2 + 70*w^2*ν^2
    + 2*w*y^4 + 10*w*y^2*ν^4 + 4*w*y*ν^5 + 14*w*y + 8*w + 24*y^3*ν^2 + 44*y^2*ν^2 + 24*y*ν^3
    + 8*ν^3

/-- The key of the coefficient of `z^2` of the gap on the face at `n = 1 + ν` is the sum of the
parts of its certificate.  Blind to the field. -/
theorem key_q02_eq (w y ν : ℝ) :
    cM01 w y (1 + ν) ^ 2 + cA01 w y (1 + ν) * cO01 w y (1 + ν) - cF01 w y (1 + ν) ^ 2
      = certQ02_1 w y ν + certQ02_2 w y ν + certQ02_3 w y ν + certQ02_4 w y ν + certQ02_5 w y ν
        := by
  unfold certQ02_1 certQ02_2 certQ02_3 certQ02_4 certQ02_5 cM01 cA01 cO01 cF01
  ring

/-- **A sign fact of Theorem F (VR6 E.3, E.5, E.7).**  For `w, y > 0` and `n = 1 + ν ≥ 1`
the coefficient of `z^2` of the gap on the face is not negative.  The certificate is a sum of
monomials with coefficients that are not negative and of monomials times `(w - y)²`. -/
theorem key_q02 {w y ν : ℝ} (hw : 0 < w) (hy : 0 < y) (hν : 0 ≤ ν) :
    0 ≤ cM01 w y (1 + ν) ^ 2 + cA01 w y (1 + ν) * cO01 w y (1 + ν) - cF01 w y (1 + ν) ^ 2 := by
  have p1 : 0 ≤ certQ02_1 w y ν := by
    unfold certQ02_1
    positivity
  have p2 : 0 ≤ certQ02_2 w y ν := by
    unfold certQ02_2
    positivity
  have p3 : 0 ≤ certQ02_3 w y ν := by
    unfold certQ02_3
    positivity
  have p4 : 0 ≤ certQ02_4 w y ν := by
    unfold certQ02_4
    positivity
  have p5 : 0 ≤ certQ02_5 w y ν := by
    unfold certQ02_5
    positivity
  rw [key_q02_eq]
  linarith only [p1, p2, p3, p4, p5]

/-- Part 1 of the certificate of the key of the coefficient of `x^2`. -/
def certQ20_1 (w y ν : ℝ) : ℝ :=
  2*w^4*y^4*ν^4 + 2*w^4*y^3*ν^5 + 8*w^4*y^3 + 10*w^4*y^2 + 3*w^4*ν^2 + 48*w^3*y^4*ν^2
    + 48*w^3*y^3*ν^3 + 40*w^3*y^2*ν^3 + 24*w^3*y*ν^2 + 2*w^3 + 10*w^2*y^4 + 38*w^2*y^3*ν
    + 8*w^2*y^2*ν + 8*w*y^4*ν^4 + 8*w*y^3*ν^3 + 8*y^4*ν^3 + 6*y^3*ν^2

/-- Part 2 of the certificate of the key of the coefficient of `x^2`. -/
def certQ20_2 (w y ν : ℝ) : ℝ :=
  8*w^4*y^4*ν^3 + 10*w^4*y^3*ν^4 + 7*w^4*y^2*ν^4 + 8*w^4*y*ν^3 + 6*w^4*ν + 32*w^3*y^4*ν
    + 64*w^3*y^3*ν^2 + 58*w^3*y^2*ν^2 + 22*w^3*y*ν + 12*w^2*y^4*ν^4 + 2*w^2*y^3*ν^5 + 10*w^2*y^3
    + w^2*y^2 + 32*w*y^4*ν^3 + 24*w*y^3*ν^2 + 13*y^4*ν^2 + 6*y^3*ν

/-- Part 3 of the certificate of the key of the coefficient of `x^2`. -/
def certQ20_3 (w y ν : ℝ) : ℝ :=
  13*w^4*y^4*ν^2 + 24*w^4*y^3*ν^3 + 28*w^4*y^2*ν^3 + 24*w^4*y*ν^2 + 3*w^4 + 8*w^3*y^4
    + 46*w^3*y^3*ν + 36*w^3*y^2*ν + 6*w^3*y + 48*w^2*y^4*ν^3 + 10*w^2*y^3*ν^4 + 4*w^2*y^2*ν^4
    + 2*w^2*y*ν^3 + 48*w*y^4*ν^2 + 22*w*y^3*ν + 10*y^4*ν + 2*y^3

/-- Part 4 of the certificate of the key of the coefficient of `x^2`. -/
def certQ20_4 (w y ν : ℝ) : ℝ :=
  10*w^4*y^4*ν + 32*w^4*y^3*ν^2 + 44*w^4*y^2*ν^2 + 24*w^4*y*ν + 8*w^3*y^4*ν^4 + 4*w^3*y^3*ν^5
    + 14*w^3*y^3 + 10*w^3*y^2 + 2*w^3*ν^2 + 70*w^2*y^4*ν^2 + 30*w^2*y^3*ν^3 + 16*w^2*y^2*ν^3
    + 6*w^2*y*ν^2 + 32*w*y^4*ν + 6*w*y^3 + 3*y^4

/-- Part 5 of the certificate of the key of the coefficient of `x^2`. -/
def certQ20_5 (w y ν : ℝ) : ℝ :=
  3*w^4*y^4 + 24*w^4*y^3*ν + 32*w^4*y^2*ν + 8*w^4*y + 32*w^3*y^4*ν^3 + 20*w^3*y^3*ν^4
    + 10*w^3*y^2*ν^4 + 8*w^3*y*ν^3 + 4*w^3*ν + 44*w^2*y^4*ν + 50*w^2*y^3*ν^2 + 20*w^2*y^2*ν^2
    + 4*w^2*y*ν + 8*w*y^4 + 2*y^4*ν^4 + 2*y^3*ν^3

/-- The key of the coefficient of `x^2` of the gap on the face at `n = 1 + ν` is the sum of the
parts of its certificate.  Blind to the field. -/
theorem key_q20_eq (w y ν : ℝ) :
    cM10 w y (1 + ν) ^ 2 + cA10 w y (1 + ν) * cO10 w y (1 + ν) - cF10 w y (1 + ν) ^ 2
      = certQ20_1 w y ν + certQ20_2 w y ν + certQ20_3 w y ν + certQ20_4 w y ν + certQ20_5 w y ν
        := by
  unfold certQ20_1 certQ20_2 certQ20_3 certQ20_4 certQ20_5 cM10 cA10 cO10 cF10
  ring

/-- **A sign fact of Theorem F (VR6 E.3, E.5, E.7).**  For `w, y > 0` and `n = 1 + ν ≥ 1`
the coefficient of `x^2` of the gap on the face is not negative.  The certificate is a sum of
monomials with coefficients that are not negative and of monomials times `(w - y)²`. -/
theorem key_q20 {w y ν : ℝ} (hw : 0 < w) (hy : 0 < y) (hν : 0 ≤ ν) :
    0 ≤ cM10 w y (1 + ν) ^ 2 + cA10 w y (1 + ν) * cO10 w y (1 + ν) - cF10 w y (1 + ν) ^ 2 := by
  have p1 : 0 ≤ certQ20_1 w y ν := by
    unfold certQ20_1
    positivity
  have p2 : 0 ≤ certQ20_2 w y ν := by
    unfold certQ20_2
    positivity
  have p3 : 0 ≤ certQ20_3 w y ν := by
    unfold certQ20_3
    positivity
  have p4 : 0 ≤ certQ20_4 w y ν := by
    unfold certQ20_4
    positivity
  have p5 : 0 ≤ certQ20_5 w y ν := by
    unfold certQ20_5
    positivity
  rw [key_q20_eq]
  linarith only [p1, p2, p3, p4, p5]

/-- The part with the factor `(w - y)²` of the certificate of the key of the coefficient of `x z`.
    -/
def certQ11_1 (w y ν : ℝ) : ℝ :=
  (w - y) ^ 2 * (
      2*w*y*ν + 2*w*y)

/-- Part 2 of the certificate of the key of the coefficient of `x z`. -/
def certQ11_2 (w y ν : ℝ) : ℝ :=
  2*w^4*y^3*ν^3 + 36*w^4*y^2*ν^2 + 70*w^4*y*ν^2 + 24*w^4*ν + 18*w^3*y^3*ν^2 + 28*w^3*y^2*ν
    + 74*w^3*y*ν + 12*w^3 + 4*w^2*y^3*ν^5 + 6*w^2*y^2*ν^4 + 58*w^2*y*ν^2 + 20*w^2*ν + 12*w*y^4
    + 14*w*y^3 + 6*w*y*ν^3 + 2*w + 4*y^3*ν^5 + 6*y^2*ν^4 + 6*y*ν^2

/-- Part 3 of the certificate of the key of the coefficient of `x z`. -/
def certQ11_3 (w y ν : ℝ) : ℝ :=
  6*w^4*y^3*ν^2 + 24*w^4*y^2*ν + 48*w^4*y*ν + 8*w^4 + 18*w^3*y^3*ν + 6*w^3*y^2 + 14*w^3*y
    + 4*w^2*y^4*ν^4 + 20*w^2*y^3*ν^4 + 24*w^2*y^2*ν^3 + 34*w^2*y*ν + 6*w^2 + 8*w*y^3*ν^5
    + 10*w*y^2*ν^4 + 18*w*y*ν^2 + 4*y^4*ν^4 + 20*y^3*ν^4 + 24*y^2*ν^3 + 6*y*ν

/-- Part 4 of the certificate of the key of the coefficient of `x z`. -/
def certQ11_4 (w y ν : ℝ) : ℝ :=
  6*w^4*y^3*ν + 6*w^4*y^2 + 12*w^4*y + 2*w^3*y^4*ν^2 + 6*w^3*y^3 + 8*w^3*y*ν^5 + 8*w^3*ν^4
    + 16*w^2*y^4*ν^3 + 46*w^2*y^3*ν^3 + 22*w^2*y^2*ν^2 + 6*w^2*y + 8*w*y^4*ν^4 + 40*w*y^3*ν^4
    + 40*w*y^2*ν^3 + 18*w*y*ν + 16*y^4*ν^3 + 50*y^3*ν^3 + 36*y^2*ν^2 + 2*y

/-- Part 5 of the certificate of the key of the coefficient of `x z`. -/
def certQ11_5 (w y ν : ℝ) : ℝ :=
  2*w^4*y^3 + 4*w^4*y*ν^5 + 4*w^4*ν^4 + 4*w^3*y^4*ν + 10*w^3*y^2*ν^4 + 40*w^3*y*ν^4 + 32*w^3*ν^3
    + 26*w^2*y^4*ν^2 + 58*w^2*y^3*ν^2 + 4*w^2*y*ν^5 + 4*w^2*ν^4 + 32*w*y^4*ν^3 + 94*w*y^3*ν^3
    + 54*w*y^2*ν^2 + 6*w*y + 28*y^4*ν^2 + 70*y^3*ν^2 + 24*y^2*ν

/-- Part 6 of the certificate of the key of the coefficient of `x z`. -/
def certQ11_6 (w y ν : ℝ) : ℝ :=
  6*w^4*y^2*ν^4 + 20*w^4*y*ν^4 + 16*w^4*ν^3 + 2*w^3*y^4 + 40*w^3*y^2*ν^3 + 94*w^3*y*ν^3
    + 52*w^3*ν^2 + 20*w^2*y^4*ν + 34*w^2*y^3*ν + 20*w^2*y*ν^4 + 16*w^2*ν^3 + 52*w*y^4*ν^2
    + 122*w*y^3*ν^2 + 28*w*y^2*ν + 2*w*ν^2 + 24*y^4*ν + 48*y^3*ν + 6*y^2

/-- Part 7 of the certificate of the key of the coefficient of `x z`. -/
def certQ11_7 (w y ν : ℝ) : ℝ :=
  24*w^4*y^2*ν^3 + 50*w^4*y*ν^3 + 28*w^4*ν^2 + 6*w^3*y^3*ν^3 + 54*w^3*y^2*ν^2 + 122*w^3*y*ν^2
    + 40*w^3*ν + 6*w^2*y^4 + 6*w^2*y^3 + 46*w^2*y*ν^3 + 26*w^2*ν^2 + 40*w*y^4*ν + 74*w*y^3*ν
    + 6*w*y^2 + 4*w*ν + 8*y^4 + 12*y^3 + 2*y*ν^3

/-- The key of the coefficient of `x z` of the gap on the face at `n = 1 + ν` is the sum of the
parts of its certificate.  Blind to the field. -/
theorem key_q11_eq (w y ν : ℝ) :
    2 * cM00 w y (1 + ν) * cM11 w y (1 + ν) + 2 * cM10 w y (1 + ν) * cM01 w y (1 + ν) + cA00 w y
      (1 + ν) * cO11 w y (1 + ν) + cA11 w y (1 + ν) * cO00 w y (1 + ν) + cA10 w y (1 + ν) * cO01
      w y (1 + ν) + cA01 w y (1 + ν) * cO10 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF11 w y (1 + ν)
      - 2 * cF10 w y (1 + ν) * cF01 w y (1 + ν)
      = certQ11_1 w y ν + certQ11_2 w y ν + certQ11_3 w y ν + certQ11_4 w y ν + certQ11_5 w y ν +
        certQ11_6 w y ν + certQ11_7 w y ν := by
  unfold certQ11_1 certQ11_2 certQ11_3 certQ11_4 certQ11_5 certQ11_6 certQ11_7 cM00 cM10 cM01
    cM11 cA00 cA10 cA01 cA11 cO00 cO10 cO01 cO11 cF00 cF10 cF01 cF11
  ring

/-- **A sign fact of Theorem F (VR6 E.3, E.5, E.7).**  For `w, y > 0` and `n = 1 + ν ≥ 1`
the coefficient of `x z` of the gap on the face is not negative.  The certificate is a sum of
monomials with coefficients that are not negative and of monomials times `(w - y)²`. -/
theorem key_q11 {w y ν : ℝ} (hw : 0 < w) (hy : 0 < y) (hν : 0 ≤ ν) :
    0 ≤ 2 * cM00 w y (1 + ν) * cM11 w y (1 + ν) + 2 * cM10 w y (1 + ν) * cM01 w y (1 + ν) + cA00
      w y (1 + ν) * cO11 w y (1 + ν) + cA11 w y (1 + ν) * cO00 w y (1 + ν) + cA10 w y (1 + ν) *
      cO01 w y (1 + ν) + cA01 w y (1 + ν) * cO10 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF11 w y (1
      + ν) - 2 * cF10 w y (1 + ν) * cF01 w y (1 + ν) := by
  have p1 : 0 ≤ certQ11_1 w y ν := by
    unfold certQ11_1
    positivity
  have p2 : 0 ≤ certQ11_2 w y ν := by
    unfold certQ11_2
    positivity
  have p3 : 0 ≤ certQ11_3 w y ν := by
    unfold certQ11_3
    positivity
  have p4 : 0 ≤ certQ11_4 w y ν := by
    unfold certQ11_4
    positivity
  have p5 : 0 ≤ certQ11_5 w y ν := by
    unfold certQ11_5
    positivity
  have p6 : 0 ≤ certQ11_6 w y ν := by
    unfold certQ11_6
    positivity
  have p7 : 0 ≤ certQ11_7 w y ν := by
    unfold certQ11_7
    positivity
  rw [key_q11_eq]
  linarith only [p1, p2, p3, p4, p5, p6, p7]

/-- The part with the factor `(w - y)²` of the certificate of the key of the coefficient of `z`
    plus `n` times the coefficient of `x z`. -/
def certT01_1 (w y ν : ℝ) : ℝ :=
  (w - y) ^ 2 * (
      14*w*y*ν^2 + 26*w*y*ν + 9*w*y)

/-- Part 2 of the certificate of the key of the coefficient of `z` plus `n` times the coefficient
    of `x z`. -/
def certT01_2 (w y ν : ℝ) : ℝ :=
  2*w^4*y^3*ν^4 + 60*w^4*y^2*ν^2 + 66*w^4*y*ν + 2*w^3*y^4*ν^3 + 4*w^3*y^3 + 114*w^3*y*ν^4
    + 106*w^3*ν^2 + 6*w^2*y^4 + 18*w^2*y^2*ν^5 + 24*w^2*y*ν + 8*w*y^4*ν^5 + 174*w*y^3*ν^4
    + 166*w*y^2*ν^3 + 8*w*y + 52*y^4*ν^3 + 164*y^3*ν^2 + 54*y^2*ν + 2*ν^4

/-- Part 3 of the certificate of the key of the coefficient of `z` plus `n` times the coefficient
    of `x z`. -/
def certT01_3 (w y ν : ℝ) : ℝ :=
  8*w^4*y^3*ν^3 + 30*w^4*y^2*ν + 14*w^4*y + 6*w^3*y^4*ν^2 + 10*w^3*y^2*ν^5 + 182*w^3*y*ν^3
    + 64*w^3*ν + 4*w^2*y^3*ν^6 + 48*w^2*y^2*ν^4 + 2*w^2*y + 44*w*y^4*ν^4 + 292*w*y^3*ν^3
    + 124*w*y^2*ν^2 + 6*w*ν^4 + 64*y^4*ν^2 + 84*y^3*ν + 10*y^2 + 8*ν^3

/-- Part 4 of the certificate of the key of the coefficient of `z` plus `n` times the coefficient
    of `x z`. -/
def certT01_4 (w y ν : ℝ) : ℝ :=
  12*w^4*y^3*ν^2 + 6*w^4*y^2 + 4*w^4*ν^5 + 6*w^3*y^4*ν + 44*w^3*y^2*ν^4 + 162*w^3*y*ν^2 + 16*w^3
    + 28*w^2*y^3*ν^5 + 38*w^2*y^2*ν^3 + 4*w^2*ν^5 + 100*w*y^4*ν^3 + 252*w*y^3*ν^2 + 38*w*y^2*ν
    + 26*w*ν^3 + 40*y^4*ν + 16*y^3 + 2*y*ν^5 + 12*ν^2

/-- Part 5 of the certificate of the key of the coefficient of `z` plus `n` times the coefficient
    of `x z`. -/
def certT01_5 (w y ν : ℝ) : ℝ :=
  8*w^4*y^3*ν + 4*w^4*y*ν^6 + 20*w^4*ν^4 + 2*w^3*y^4 + 70*w^3*y^2*ν^3 + 62*w^3*y*ν + 4*w^2*y^4*ν^5
    + 86*w^2*y^3*ν^4 + 4*w^2*y*ν^6 + 26*w^2*ν^4 + 114*w*y^4*ν^2 + 90*w*y^3*ν + 2*w*y^2 + 40*w*ν^2
    + 10*y^4 + 2*y^2*ν^6 + 12*y*ν^4 + 8*ν

/-- Part 6 of the certificate of the key of the coefficient of `z` plus `n` times the coefficient
    of `x z`. -/
def certT01_6 (w y ν : ℝ) : ℝ :=
  2*w^4*y^3 + 24*w^4*y*ν^5 + 44*w^4*ν^3 + 6*w^3*y^3*ν^4 + 46*w^3*y^2*ν^2 + 7*w^3*y
    + 22*w^2*y^4*ν^4 + 136*w^2*y^3*ν^3 + 18*w^2*y*ν^5 + 66*w^2*ν^3 + 64*w*y^4*ν + 7*w*y^3
    + 6*w*y*ν^4 + 26*w*ν + 4*y^3*ν^6 + 18*y^2*ν^5 + 30*y*ν^3 + 2

/-- Part 7 of the certificate of the key of the coefficient of `z` plus `n` times the coefficient
    of `x z`. -/
def certT01_7 (w y ν : ℝ) : ℝ :=
  6*w^4*y^2*ν^5 + 70*w^4*y*ν^4 + 54*w^4*ν^2 + 22*w^3*y^3*ν^3 + 10*w^3*y^2*ν + 8*w^3*ν^5
    + 50*w^2*y^4*ν^3 + 108*w^2*y^3*ν^2 + 36*w^2*y*ν^4 + 80*w^2*ν^2 + 14*w*y^4 + 4*w*y^2*ν^6
    + 28*w*y*ν^3 + 6*w + 28*y^3*ν^5 + 64*y^2*ν^4 + 38*y*ν^2

/-- Part 8 of the certificate of the key of the coefficient of `z` plus `n` times the coefficient
    of `x z`. -/
def certT01_8 (w y ν : ℝ) : ℝ :=
  30*w^4*y^2*ν^4 + 122*w^4*y*ν^3 + 36*w^4*ν + 30*w^3*y^3*ν^2 + 8*w^3*y*ν^6 + 42*w^3*ν^4
    + 56*w^2*y^4*ν^2 + 34*w^2*y^3*ν + 50*w^2*y*ν^3 + 46*w^2*ν + 8*w*y^3*ν^6 + 34*w*y^2*ν^5
    + 48*w*y*ν^2 + 4*y^4*ν^5 + 90*y^3*ν^4 + 116*y^2*ν^3 + 24*y*ν

/-- Part 9 of the certificate of the key of the coefficient of `z` plus `n` times the coefficient
    of `x z`. -/
def certT01_9 (w y ν : ℝ) : ℝ :=
  60*w^4*y^2*ν^3 + 124*w^4*y*ν^2 + 10*w^4 + 18*w^3*y^3*ν + 44*w^3*y*ν^5 + 92*w^3*ν^3
    + 30*w^2*y^4*ν + 2*w^2*y^2*ν^6 + 50*w^2*y*ν^2 + 10*w^2 + 56*w*y^3*ν^5 + 108*w*y^2*ν^4
    + 34*w*y*ν + 22*y^4*ν^4 + 162*y^3*ν^3 + 112*y^2*ν^2 + 6*y

/-- The key of the coefficient of `z` plus `n` times the coefficient of `x z` of the gap on the
    face at `n = 1 + ν` is the sum of the
parts of its certificate.  Blind to the field. -/
theorem key_t01_eq (w y ν : ℝ) :
    2 * cM00 w y (1 + ν) * cM01 w y (1 + ν) + cA00 w y (1 + ν) * cO01 w y (1 + ν) + cA01 w y (1 +
      ν) * cO00 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF01 w y (1 + ν) + (1 + ν) * (2 * cM00 w y
      (1 + ν) * cM11 w y (1 + ν) + 2 * cM10 w y (1 + ν) * cM01 w y (1 + ν) + cA00 w y (1 + ν) *
      cO11 w y (1 + ν) + cA11 w y (1 + ν) * cO00 w y (1 + ν) + cA10 w y (1 + ν) * cO01 w y (1 +
      ν) + cA01 w y (1 + ν) * cO10 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF11 w y (1 + ν) - 2 *
      cF10 w y (1 + ν) * cF01 w y (1 + ν))
      = certT01_1 w y ν + certT01_2 w y ν + certT01_3 w y ν + certT01_4 w y ν + certT01_5 w y ν +
        certT01_6 w y ν + certT01_7 w y ν + certT01_8 w y ν + certT01_9 w y ν := by
  unfold certT01_1 certT01_2 certT01_3 certT01_4 certT01_5 certT01_6 certT01_7 certT01_8
    certT01_9 cM00 cM10 cM01 cM11 cA00 cA10 cA01 cA11 cO00 cO10 cO01 cO11 cF00 cF10 cF01 cF11
  ring

/-- **A sign fact of Theorem F (VR6 E.3, E.5, E.7).**  For `w, y > 0` and `n = 1 + ν ≥ 1`
the coefficient of `z` plus `n` times the coefficient of `x z` of the gap on the face is not
    negative.  The certificate is a sum of
monomials with coefficients that are not negative and of monomials times `(w - y)²`. -/
theorem key_t01 {w y ν : ℝ} (hw : 0 < w) (hy : 0 < y) (hν : 0 ≤ ν) :
    0 ≤ 2 * cM00 w y (1 + ν) * cM01 w y (1 + ν) + cA00 w y (1 + ν) * cO01 w y (1 + ν) + cA01 w y
      (1 + ν) * cO00 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF01 w y (1 + ν) + (1 + ν) * (2 * cM00
      w y (1 + ν) * cM11 w y (1 + ν) + 2 * cM10 w y (1 + ν) * cM01 w y (1 + ν) + cA00 w y (1 + ν)
      * cO11 w y (1 + ν) + cA11 w y (1 + ν) * cO00 w y (1 + ν) + cA10 w y (1 + ν) * cO01 w y (1 +
      ν) + cA01 w y (1 + ν) * cO10 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF11 w y (1 + ν) - 2 *
      cF10 w y (1 + ν) * cF01 w y (1 + ν)) := by
  have p1 : 0 ≤ certT01_1 w y ν := by
    unfold certT01_1
    positivity
  have p2 : 0 ≤ certT01_2 w y ν := by
    unfold certT01_2
    positivity
  have p3 : 0 ≤ certT01_3 w y ν := by
    unfold certT01_3
    positivity
  have p4 : 0 ≤ certT01_4 w y ν := by
    unfold certT01_4
    positivity
  have p5 : 0 ≤ certT01_5 w y ν := by
    unfold certT01_5
    positivity
  have p6 : 0 ≤ certT01_6 w y ν := by
    unfold certT01_6
    positivity
  have p7 : 0 ≤ certT01_7 w y ν := by
    unfold certT01_7
    positivity
  have p8 : 0 ≤ certT01_8 w y ν := by
    unfold certT01_8
    positivity
  have p9 : 0 ≤ certT01_9 w y ν := by
    unfold certT01_9
    positivity
  rw [key_t01_eq]
  linarith only [p1, p2, p3, p4, p5, p6, p7, p8, p9]

/-- The part with the factor `(w - y)²` of the certificate of the key of the coefficient of `x`
    plus `n` times the coefficient of `x z`. -/
def certT10_1 (w y ν : ℝ) : ℝ :=
  (w - y) ^ 2 * (
      14*w*y*ν^2 + 26*w*y*ν + 9*w*y)

/-- Part 2 of the certificate of the key of the coefficient of `x` plus `n` times the coefficient
    of `x z`. -/
def certT10_2 (w y ν : ℝ) : ℝ :=
  2*w^4*y^4*ν^4 + 38*w^4*y^3*ν^2 + 54*w^4*y^2*ν + 16*w^4*y + 26*w^3*y^4*ν^3 + 8*w^3*y^3
    + 8*w^3*y*ν^6 + 44*w^3*ν^4 + 80*w^2*y^4*ν^2 + 24*w^2*y^3*ν + 86*w^2*y*ν^4 + 30*w^2*ν
    + 8*w*y^3*ν^6 + 44*w*y^2*ν^4 + 4*w*y + 54*y^4*ν^2 + 66*y^3*ν + 2*y*ν^4

/-- Part 3 of the certificate of the key of the coefficient of `x` plus `n` times the coefficient
    of `x z`. -/
def certT10_3 (w y ν : ℝ) : ℝ :=
  8*w^4*y^4*ν^3 + 24*w^4*y^3*ν + 10*w^4*y^2 + 4*w^4*ν^5 + 40*w^3*y^4*ν^2 + 4*w^3*y^2*ν^6
    + 56*w^3*y*ν^5 + 100*w^3*ν^3 + 46*w^2*y^4*ν + 2*w^2*y^3 + 136*w^2*y*ν^3 + 6*w^2 + 44*w*y^3*ν^5
    + 70*w*y^2*ν^3 + 2*w*ν^3 + 36*y^4*ν + 14*y^3 + 8*y*ν^3

/-- Part 4 of the certificate of the key of the coefficient of `x` plus `n` times the coefficient
    of `x z`. -/
def certT10_4 (w y ν : ℝ) : ℝ :=
  12*w^4*y^4*ν^2 + 6*w^4*y^3 + 4*w^4*y*ν^6 + 22*w^4*ν^4 + 26*w^3*y^4*ν + 34*w^3*y^2*ν^5
    + 174*w^3*y*ν^4 + 114*w^3*ν^2 + 10*w^2*y^4 + 2*w^2*y^2*ν^6 + 108*w^2*y*ν^2 + 8*w*y^4*ν^5
    + 114*w*y^3*ν^4 + 46*w*y^2*ν^2 + 6*w*ν^2 + 10*y^4 + 6*y^2*ν^5 + 12*y*ν^2

/-- Part 5 of the certificate of the key of the coefficient of `x` plus `n` times the coefficient
    of `x z`. -/
def certT10_5 (w y ν : ℝ) : ℝ :=
  8*w^4*y^4*ν + 2*w^4*y^2*ν^6 + 28*w^4*y*ν^5 + 52*w^4*ν^3 + 6*w^3*y^4 + 108*w^3*y^2*ν^4
    + 292*w^3*y*ν^3 + 64*w^3*ν + 4*w^2*y^3*ν^6 + 18*w^2*y^2*ν^5 + 34*w^2*y*ν + 42*w*y^4*ν^4
    + 182*w*y^3*ν^3 + 10*w*y^2*ν + 6*w*ν + 4*y^3*ν^6 + 30*y^2*ν^4 + 8*y*ν

/-- Part 6 of the certificate of the key of the coefficient of `x` plus `n` times the coefficient
    of `x z`. -/
def certT10_6 (w y ν : ℝ) : ℝ :=
  2*w^4*y^4 + 18*w^4*y^2*ν^5 + 90*w^4*y*ν^4 + 64*w^4*ν^2 + 6*w^3*y^3*ν^4 + 166*w^3*y^2*ν^3
    + 252*w^3*y*ν^2 + 14*w^3 + 18*w^2*y^3*ν^5 + 48*w^2*y^2*ν^4 + 4*w^2*ν^5 + 92*w*y^4*ν^3
    + 162*w*y^3*ν^2 + 6*w*y*ν^4 + 2*w + 24*y^3*ν^5 + 60*y^2*ν^3 + 2*y

/-- Part 7 of the certificate of the key of the coefficient of `x` plus `n` times the coefficient
    of `x z`. -/
def certT10_7 (w y ν : ℝ) : ℝ :=
  2*w^4*y^3*ν^5 + 64*w^4*y^2*ν^4 + 162*w^4*y*ν^3 + 40*w^4*ν + 28*w^3*y^3*ν^3 + 124*w^3*y^2*ν^2
    + 90*w^3*y*ν + 4*w^2*y^4*ν^5 + 36*w^2*y^3*ν^4 + 38*w^2*y^2*ν^3 + 22*w^2*ν^4 + 106*w*y^4*ν^2
    + 62*w*y^3*ν + 22*w*y*ν^3 + 4*y^4*ν^5 + 70*y^3*ν^4 + 60*y^2*ν^2

/-- Part 8 of the certificate of the key of the coefficient of `x` plus `n` times the coefficient
    of `x z`. -/
def certT10_8 (w y ν : ℝ) : ℝ :=
  12*w^4*y^3*ν^4 + 116*w^4*y^2*ν^3 + 164*w^4*y*ν^2 + 10*w^4 + 48*w^3*y^3*ν^2 + 38*w^3*y^2*ν
    + 7*w^3*y + 26*w^2*y^4*ν^4 + 50*w^2*y^3*ν^3 + 4*w^2*y*ν^6 + 50*w^2*ν^3 + 64*w*y^4*ν + 7*w*y^3
    + 30*w*y*ν^2 + 20*y^4*ν^4 + 122*y^3*ν^3 + 30*y^2*ν

/-- Part 9 of the certificate of the key of the coefficient of `x` plus `n` times the coefficient
    of `x z`. -/
def certT10_9 (w y ν : ℝ) : ℝ :=
  30*w^4*y^3*ν^3 + 112*w^4*y^2*ν^2 + 84*w^4*y*ν + 6*w^3*y^4*ν^4 + 34*w^3*y^3*ν + 2*w^3*y^2
    + 8*w^3*ν^5 + 66*w^2*y^4*ν^3 + 50*w^2*y^3*ν^2 + 28*w^2*y*ν^5 + 56*w^2*ν^2 + 16*w*y^4
    + 10*w*y^2*ν^5 + 18*w*y*ν + 44*y^4*ν^3 + 124*y^3*ν^2 + 6*y^2

/-- The key of the coefficient of `x` plus `n` times the coefficient of `x z` of the gap on the
    face at `n = 1 + ν` is the sum of the
parts of its certificate.  Blind to the field. -/
theorem key_t10_eq (w y ν : ℝ) :
    2 * cM00 w y (1 + ν) * cM10 w y (1 + ν) + cA00 w y (1 + ν) * cO10 w y (1 + ν) + cA10 w y (1 +
      ν) * cO00 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF10 w y (1 + ν) + (1 + ν) * (2 * cM00 w y
      (1 + ν) * cM11 w y (1 + ν) + 2 * cM10 w y (1 + ν) * cM01 w y (1 + ν) + cA00 w y (1 + ν) *
      cO11 w y (1 + ν) + cA11 w y (1 + ν) * cO00 w y (1 + ν) + cA10 w y (1 + ν) * cO01 w y (1 +
      ν) + cA01 w y (1 + ν) * cO10 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF11 w y (1 + ν) - 2 *
      cF10 w y (1 + ν) * cF01 w y (1 + ν))
      = certT10_1 w y ν + certT10_2 w y ν + certT10_3 w y ν + certT10_4 w y ν + certT10_5 w y ν +
        certT10_6 w y ν + certT10_7 w y ν + certT10_8 w y ν + certT10_9 w y ν := by
  unfold certT10_1 certT10_2 certT10_3 certT10_4 certT10_5 certT10_6 certT10_7 certT10_8
    certT10_9 cM00 cM10 cM01 cM11 cA00 cA10 cA01 cA11 cO00 cO10 cO01 cO11 cF00 cF10 cF01 cF11
  ring

/-- **A sign fact of Theorem F (VR6 E.3, E.5, E.7).**  For `w, y > 0` and `n = 1 + ν ≥ 1`
the coefficient of `x` plus `n` times the coefficient of `x z` of the gap on the face is not
    negative.  The certificate is a sum of
monomials with coefficients that are not negative and of monomials times `(w - y)²`. -/
theorem key_t10 {w y ν : ℝ} (hw : 0 < w) (hy : 0 < y) (hν : 0 ≤ ν) :
    0 ≤ 2 * cM00 w y (1 + ν) * cM10 w y (1 + ν) + cA00 w y (1 + ν) * cO10 w y (1 + ν) + cA10 w y
      (1 + ν) * cO00 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF10 w y (1 + ν) + (1 + ν) * (2 * cM00
      w y (1 + ν) * cM11 w y (1 + ν) + 2 * cM10 w y (1 + ν) * cM01 w y (1 + ν) + cA00 w y (1 + ν)
      * cO11 w y (1 + ν) + cA11 w y (1 + ν) * cO00 w y (1 + ν) + cA10 w y (1 + ν) * cO01 w y (1 +
      ν) + cA01 w y (1 + ν) * cO10 w y (1 + ν) - 2 * cF00 w y (1 + ν) * cF11 w y (1 + ν) - 2 *
      cF10 w y (1 + ν) * cF01 w y (1 + ν)) := by
  have p1 : 0 ≤ certT10_1 w y ν := by
    unfold certT10_1
    positivity
  have p2 : 0 ≤ certT10_2 w y ν := by
    unfold certT10_2
    positivity
  have p3 : 0 ≤ certT10_3 w y ν := by
    unfold certT10_3
    positivity
  have p4 : 0 ≤ certT10_4 w y ν := by
    unfold certT10_4
    positivity
  have p5 : 0 ≤ certT10_5 w y ν := by
    unfold certT10_5
    positivity
  have p6 : 0 ≤ certT10_6 w y ν := by
    unfold certT10_6
    positivity
  have p7 : 0 ≤ certT10_7 w y ν := by
    unfold certT10_7
    positivity
  have p8 : 0 ≤ certT10_8 w y ν := by
    unfold certT10_8
    positivity
  have p9 : 0 ≤ certT10_9 w y ν := by
    unfold certT10_9
    positivity
  rw [key_t10_eq]
  linarith only [p1, p2, p3, p4, p5, p6, p7, p8, p9]

/-! ## Theorem F: the path of the slack -/

/-- **THE PATH IDENTITY (VR6 E.3).**  Four bilinear forms with the coefficients `m`, `a`, `o`, `f`
in the path coordinates `U, V, R`.  The form `M² + A O - F²` at the slack `R` is its value at
`R = 0` plus ten terms.  Each term is a monomial in `n, U, V, R` times a sum of the eight keys
`k`.  Blind to the field. -/
theorem path_identity {m00 m10 m01 m11 a00 a10 a01 a11 o00 o10 o01 o11 f00 f10 f01 f11 n U V R
    k22 k12 k21 k02 k20 k11 k01 k10 : ℝ}
    (e22 : k22 = m11 ^ 2 + a11 * o11 - f11 ^ 2)
    (e12 : k12 = 2 * m01 * m11 + a01 * o11 + a11 * o01 - 2 * f01 * f11)
    (e21 : k21 = 2 * m10 * m11 + a10 * o11 + a11 * o10 - 2 * f10 * f11)
    (e02 : k02 = m01 ^ 2 + a01 * o01 - f01 ^ 2)
    (e20 : k20 = m10 ^ 2 + a10 * o10 - f10 ^ 2)
    (e11 : k11 = 2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 * o01 + a01 * o10
      - 2 * f00 * f11 - 2 * f10 * f01)
    (e01 : k01 = 2 * m00 * m01 + a00 * o01 + a01 * o00 - 2 * f00 * f01
      + n * (2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 * o01 + a01 * o10
        - 2 * f00 * f11 - 2 * f10 * f01))
    (e10 : k10 = 2 * m00 * m10 + a00 * o10 + a10 * o00 - 2 * f00 * f10
      + n * (2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 * o01 + a01 * o10
        - 2 * f00 * f11 - 2 * f10 * f01)) :
    (m00 * U * V + m10 * n * (V + R) * V + m01 * n * (U + R) * U + m11 * n ^ 2 * (V + R) * (U +
        R)) ^ 2
      + (a00 * U * V + a10 * n * (V + R) * V + a01 * n * (U + R) * U + a11 * n ^ 2 * (V + R) * (U
          + R))
        * (o00 * U * V + o10 * n * (V + R) * V + o01 * n * (U + R) * U + o11 * n ^ 2 * (V + R) *
            (U + R))
      - (f00 * U * V + f10 * n * (V + R) * V + f01 * n * (U + R) * U + f11 * n ^ 2 * (V + R) * (U
          + R)) ^ 2
      = ((m00 * U * V + m10 * n * V * V + m01 * n * U * U + m11 * n ^ 2 * V * U) ^ 2
          + (a00 * U * V + a10 * n * V * V + a01 * n * U * U + a11 * n ^ 2 * V * U)
            * (o00 * U * V + o10 * n * V * V + o01 * n * U * U + o11 * n ^ 2 * V * U)
          - (f00 * U * V + f10 * n * V * V + f01 * n * U * U + f11 * n ^ 2 * V * U) ^ 2)
        + (n ^ 4 * R ^ 4 * k22 + n ^ 3 * R ^ 3 * U * (k12 + 2 * n * k22)
          + n ^ 3 * R ^ 3 * V * (k21 + 2 * n * k22)
          + n ^ 2 * R ^ 2 * U ^ 2 * (k02 + 2 * n * k12 + n ^ 2 * k22)
          + n ^ 2 * R ^ 2 * V ^ 2 * (k20 + 2 * n * k21 + n ^ 2 * k22)
          + n ^ 2 * R * U ^ 3 * (2 * k02 + n * k12) + n ^ 2 * R * V ^ 3 * (2 * k20 + n * k21)
          + n ^ 2 * R ^ 2 * U * V * (k11 + n * k12 + n * k21 + 4 * n ^ 2 * k22)
          + n * R * U ^ 2 * V * (k01 + 2 * n ^ 2 * k12 + 2 * n ^ 3 * k22)
          + n * R * U * V ^ 2 * (k10 + 2 * n ^ 2 * k21 + 2 * n ^ 3 * k22)) := by
  subst e22 e12 e21 e02 e20 e11 e01 e10
  ring

/-- **THE GAP DOES NOT DECREASE ON THE PATH OF THE SLACK (CF20 (F2), (F4), in the form of VR6
E.3).**  If the eight keys are not negative, the form `M² + A O - F²` at a slack `R ≥ 0` is not
below its value at `R = 0`.  The numbers `n, U, V` are not negative. -/
theorem path_mono {m00 m10 m01 m11 a00 a10 a01 a11 o00 o10 o01 o11 f00 f10 f01 f11 n U V R : ℝ}
    (hn : 0 ≤ n) (hU : 0 ≤ U) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (h22 : 0 ≤ m11 ^ 2 + a11 * o11 - f11 ^ 2)
    (h12 : 0 ≤ 2 * m01 * m11 + a01 * o11 + a11 * o01 - 2 * f01 * f11)
    (h21 : 0 ≤ 2 * m10 * m11 + a10 * o11 + a11 * o10 - 2 * f10 * f11)
    (h02 : 0 ≤ m01 ^ 2 + a01 * o01 - f01 ^ 2)
    (h20 : 0 ≤ m10 ^ 2 + a10 * o10 - f10 ^ 2)
    (h11 : 0 ≤ 2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 * o01 + a01 * o10
      - 2 * f00 * f11 - 2 * f10 * f01)
    (h01 : 0 ≤ 2 * m00 * m01 + a00 * o01 + a01 * o00 - 2 * f00 * f01
      + n * (2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 * o01 + a01 * o10
        - 2 * f00 * f11 - 2 * f10 * f01))
    (h10 : 0 ≤ 2 * m00 * m10 + a00 * o10 + a10 * o00 - 2 * f00 * f10
      + n * (2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 * o01 + a01 * o10
        - 2 * f00 * f11 - 2 * f10 * f01)) :
    (m00 * U * V + m10 * n * V * V + m01 * n * U * U + m11 * n ^ 2 * V * U) ^ 2
      + (a00 * U * V + a10 * n * V * V + a01 * n * U * U + a11 * n ^ 2 * V * U)
        * (o00 * U * V + o10 * n * V * V + o01 * n * U * U + o11 * n ^ 2 * V * U)
      - (f00 * U * V + f10 * n * V * V + f01 * n * U * U + f11 * n ^ 2 * V * U) ^ 2
      ≤ (m00 * U * V + m10 * n * (V + R) * V + m01 * n * (U + R) * U + m11 * n ^ 2 * (V + R) * (U
          + R)) ^ 2
          + (a00 * U * V + a10 * n * (V + R) * V + a01 * n * (U + R) * U + a11 * n ^ 2 * (V + R) *
              (U + R))
            * (o00 * U * V + o10 * n * (V + R) * V + o01 * n * (U + R) * U + o11 * n ^ 2 * (V + R)
                * (U + R))
          - (f00 * U * V + f10 * n * (V + R) * V + f01 * n * (U + R) * U + f11 * n ^ 2 * (V + R) *
              (U + R)) ^ 2 := by
  obtain ⟨k22, e22⟩ : ∃ k : ℝ, k = m11 ^ 2 + a11 * o11 - f11 ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨k12, e12⟩ : ∃ k : ℝ, k = 2 * m01 * m11 + a01 * o11 + a11 * o01 - 2 * f01 * f11 :=
    ⟨_, rfl⟩
  obtain ⟨k21, e21⟩ : ∃ k : ℝ, k = 2 * m10 * m11 + a10 * o11 + a11 * o10 - 2 * f10 * f11 :=
    ⟨_, rfl⟩
  obtain ⟨k02, e02⟩ : ∃ k : ℝ, k = m01 ^ 2 + a01 * o01 - f01 ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨k20, e20⟩ : ∃ k : ℝ, k = m10 ^ 2 + a10 * o10 - f10 ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨k11, e11⟩ : ∃ k : ℝ, k = 2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 *
      o01 + a01 * o10
      - 2 * f00 * f11 - 2 * f10 * f01 :=
    ⟨_, rfl⟩
  obtain ⟨k01, e01⟩ : ∃ k : ℝ, k = 2 * m00 * m01 + a00 * o01 + a01 * o00 - 2 * f00 * f01
      + n * (2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 * o01 + a01 * o10
        - 2 * f00 * f11 - 2 * f10 * f01) :=
    ⟨_, rfl⟩
  obtain ⟨k10, e10⟩ : ∃ k : ℝ, k = 2 * m00 * m10 + a00 * o10 + a10 * o00 - 2 * f00 * f10
      + n * (2 * m00 * m11 + 2 * m10 * m01 + a00 * o11 + a11 * o00 + a10 * o01 + a01 * o10
        - 2 * f00 * f11 - 2 * f10 * f01) :=
    ⟨_, rfl⟩
  rw [← e22] at h22
  rw [← e12] at h12
  rw [← e21] at h21
  rw [← e02] at h02
  rw [← e20] at h20
  rw [← e11] at h11
  rw [← e01] at h01
  rw [← e10] at h10
  rw [path_identity e22 e12 e21 e02 e20 e11 e01 e10]
  have hS : 0 ≤ n ^ 4 * R ^ 4 * k22 + n ^ 3 * R ^ 3 * U * (k12 + 2 * n * k22)
      + n ^ 3 * R ^ 3 * V * (k21 + 2 * n * k22)
      + n ^ 2 * R ^ 2 * U ^ 2 * (k02 + 2 * n * k12 + n ^ 2 * k22)
      + n ^ 2 * R ^ 2 * V ^ 2 * (k20 + 2 * n * k21 + n ^ 2 * k22)
      + n ^ 2 * R * U ^ 3 * (2 * k02 + n * k12) + n ^ 2 * R * V ^ 3 * (2 * k20 + n * k21)
      + n ^ 2 * R ^ 2 * U * V * (k11 + n * k12 + n * k21 + 4 * n ^ 2 * k22)
      + n * R * U ^ 2 * V * (k01 + 2 * n ^ 2 * k12 + 2 * n ^ 3 * k22)
      + n * R * U * V ^ 2 * (k10 + 2 * n ^ 2 * k21 + 2 * n ^ 3 * k22) := by
    positivity
  linarith

/-! ## Theorem F: the part with no slack is the class 12.H -/

/-- **THE GAP ON THE STRATUM OF THE CLASS 12.H (CF20 (F3)).**  At `x = n² / r`, `z = r` (the
    matching
triple of the third index is tight) the four forms of the face are the numerator `F` and the
discriminant `DD` of the kernel theorem of the class 12.H: `8 n F = num` and `4 n² N = disc` at
the parameters `(n y, w, r, n²)`.  So the gap is positive by `Gtz.H12.SheetH.num_sq_lt`. -/
theorem stratum_pos {w y n r : ℝ} (hw : 0 < w) (hy : 0 < y) (hn : 1 ≤ n) (hr : 0 < r) :
    0 < (cM00 w y n * r + cM10 w y n * n ^ 2 + cM01 w y n * r ^ 2 + cM11 w y n * (n ^ 2 * r)) ^ 2
      + (cA00 w y n * r + cA10 w y n * n ^ 2 + cA01 w y n * r ^ 2 + cA11 w y n * (n ^ 2 * r))
        * (cO00 w y n * r + cO10 w y n * n ^ 2 + cO01 w y n * r ^ 2 + cO11 w y n * (n ^ 2 * r))
      - (cF00 w y n * r + cF10 w y n * n ^ 2 + cF01 w y n * r ^ 2 + cF11 w y n * (n ^ 2 * r)) ^ 2
        := by
  have hn0 : 0 < n := by linarith
  have hm : (1 : ℝ) ≤ n ^ 2 := by nlinarith
  have hcert := H12.SheetH.num_sq_lt (r1 := n * y) (r2 := w) (r3 := r) (m := n ^ 2)
    (mul_pos hn0 hy) hw hr hm
  have eF : 8 * n * (cF00 w y n * r + cF10 w y n * n ^ 2 + cF01 w y n * r ^ 2 + cF11 w y n * (n ^
    2 * r))
      = H12.SheetH.num (n * y) w r (n ^ 2) := by
    unfold cF00 cF10 cF01 cF11 H12.SheetH.num
    ring
  have eN : 4 * n ^ 2 * ((cM00 w y n * r + cM10 w y n * n ^ 2 + cM01 w y n * r ^ 2 + cM11 w y n *
    (n ^ 2 * r)) ^ 2
        + (cA00 w y n * r + cA10 w y n * n ^ 2 + cA01 w y n * r ^ 2 + cA11 w y n * (n ^ 2 * r))
          * (cO00 w y n * r + cO10 w y n * n ^ 2 + cO01 w y n * r ^ 2 + cO11 w y n * (n ^ 2 *
            r)))
      = H12.SheetH.disc (n * y) w r (n ^ 2) := by
    unfold cM00 cM10 cM01 cM11 cA00 cA10 cA01 cA11 cO00 cO10 cO01 cO11 H12.SheetH.disc
      H12.SheetH.ax2 H12.SheetH.bx2 H12.SheetH.cx2
    ring
  rw [← eF, ← eN] at hcert
  have h64 : 0 < 64 * n ^ 2
      * ((cM00 w y n * r + cM10 w y n * n ^ 2 + cM01 w y n * r ^ 2 + cM11 w y n * (n ^ 2 * r)) ^
        2
        + (cA00 w y n * r + cA10 w y n * n ^ 2 + cA01 w y n * r ^ 2 + cA11 w y n * (n ^ 2 * r))
          * (cO00 w y n * r + cO10 w y n * n ^ 2 + cO01 w y n * r ^ 2 + cO11 w y n * (n ^ 2 * r))
        - (cF00 w y n * r + cF10 w y n * n ^ 2 + cF01 w y n * r ^ 2 + cF11 w y n * (n ^ 2 * r)) ^
          2) := by
    linarith
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h64

/-- **The stratum in the path coordinates.**  With `r V = n U` the four forms of the stratum times
`V²` are `n` times the forms of the path at `R = 0`. -/
theorem stratum_link {m00 m10 m01 m11 a00 a10 a01 a11 o00 o10 o01 o11 f00 f10 f01 f11 n U V r : ℝ}
    (hr : r * V = n * U) :
    V ^ 4 * ((m00 * r + m10 * n ^ 2 + m01 * r ^ 2 + m11 * (n ^ 2 * r)) ^ 2
          + (a00 * r + a10 * n ^ 2 + a01 * r ^ 2 + a11 * (n ^ 2 * r))
            * (o00 * r + o10 * n ^ 2 + o01 * r ^ 2 + o11 * (n ^ 2 * r))
          - (f00 * r + f10 * n ^ 2 + f01 * r ^ 2 + f11 * (n ^ 2 * r)) ^ 2)
      = n ^ 2 * ((m00 * U * V + m10 * n * V * V + m01 * n * U * U + m11 * n ^ 2 * V * U) ^ 2
          + (a00 * U * V + a10 * n * V * V + a01 * n * U * U + a11 * n ^ 2 * V * U)
            * (o00 * U * V + o10 * n * V * V + o01 * n * U * U + o11 * n ^ 2 * V * U)
          - (f00 * U * V + f10 * n * V * V + f01 * n * U * U + f11 * n ^ 2 * V * U) ^ 2) := by
  have em : V ^ 2 * (m00 * r + m10 * n ^ 2 + m01 * r ^ 2 + m11 * (n ^ 2 * r))
      = n * (m00 * U * V + m10 * n * V * V + m01 * n * U * U + m11 * n ^ 2 * V * U) := by
    linear_combination (m00 * V + m01 * (r * V + n * U) + m11 * n ^ 2 * V) * hr
  have ea : V ^ 2 * (a00 * r + a10 * n ^ 2 + a01 * r ^ 2 + a11 * (n ^ 2 * r))
      = n * (a00 * U * V + a10 * n * V * V + a01 * n * U * U + a11 * n ^ 2 * V * U) := by
    linear_combination (a00 * V + a01 * (r * V + n * U) + a11 * n ^ 2 * V) * hr
  have eo : V ^ 2 * (o00 * r + o10 * n ^ 2 + o01 * r ^ 2 + o11 * (n ^ 2 * r))
      = n * (o00 * U * V + o10 * n * V * V + o01 * n * U * U + o11 * n ^ 2 * V * U) := by
    linear_combination (o00 * V + o01 * (r * V + n * U) + o11 * n ^ 2 * V) * hr
  have ef : V ^ 2 * (f00 * r + f10 * n ^ 2 + f01 * r ^ 2 + f11 * (n ^ 2 * r))
      = n * (f00 * U * V + f10 * n * V * V + f01 * n * U * U + f11 * n ^ 2 * V * U) := by
    linear_combination (f00 * V + f01 * (r * V + n * U) + f11 * n ^ 2 * V) * hr
  linear_combination (V ^ 2 * (m00 * r + m10 * n ^ 2 + m01 * r ^ 2 + m11 * (n ^ 2 * r))
      + n * (m00 * U * V + m10 * n * V * V + m01 * n * U * U + m11 * n ^ 2 * V * U)) * em
    + (V ^ 2 * (o00 * r + o10 * n ^ 2 + o01 * r ^ 2 + o11 * (n ^ 2 * r))) * ea
    + (n * (a00 * U * V + a10 * n * V * V + a01 * n * U * U + a11 * n ^ 2 * V * U)) * eo
    - (V ^ 2 * (f00 * r + f10 * n ^ 2 + f01 * r ^ 2 + f11 * (n ^ 2 * r))
      + n * (f00 * U * V + f10 * n * V * V + f01 * n * U * U + f11 * n ^ 2 * V * U)) * ef

/-- **THE ANCHOR.**  The form of the face in the path coordinates at `R = 0` is positive: it is
the gap on the stratum of the class 12.H at `r = n U / V`. -/
theorem anchor_pos {w y n U V : ℝ} (hw : 0 < w) (hy : 0 < y) (hn : 1 ≤ n) (hU : 0 < U)
    (hV : 0 < V) :
    0 < (cM00 w y n * U * V + cM10 w y n * n * V * V + cM01 w y n * n * U * U + cM11 w y n * n ^
      2 * V * U) ^ 2
      + (cA00 w y n * U * V + cA10 w y n * n * V * V + cA01 w y n * n * U * U + cA11 w y n * n ^
        2 * V * U)
        * (cO00 w y n * U * V + cO10 w y n * n * V * V + cO01 w y n * n * U * U + cO11 w y n * n
          ^ 2 * V * U)
      - (cF00 w y n * U * V + cF10 w y n * n * V * V + cF01 w y n * n * U * U + cF11 w y n * n ^
        2 * V * U) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hr : n * U / V * V = n * U := ((div_eq_iff hV.ne').mp rfl).symm
  have h := stratum_pos hw hy hn (r := n * U / V) (by positivity)
  have h1 := mul_pos (pow_pos hV 4) h
  rw [stratum_link hr] at h1
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h1

/-! ## Theorem F on the face -/

/-- **The path coordinates of a point of the face.**  With `U = n (z + n)`, `V = n (x + n)` and
`R = x z - n²` the forms of the path are `n² (z + n) (x + n)` times the bilinear forms at
`(x, z)`. -/
theorem path_link (m00 m10 m01 m11 a00 a10 a01 a11 o00 o10 o01 o11 f00 f10 f01 f11 n x z : ℝ) :
    (m00 * (n * (z + n)) * (n * (x + n)) + m10 * n * ((n * (x + n)) + (x * z - n ^ 2)) * (n * (x
      + n)) + m01 * n * ((n * (z + n)) + (x * z - n ^ 2)) * (n * (z + n)) + m11 * n ^ 2 * ((n *
      (x + n)) + (x * z - n ^ 2)) * ((n * (z + n)) + (x * z - n ^ 2))) ^ 2
      + (a00 * (n * (z + n)) * (n * (x + n)) + a10 * n * ((n * (x + n)) + (x * z - n ^ 2)) * (n *
        (x + n)) + a01 * n * ((n * (z + n)) + (x * z - n ^ 2)) * (n * (z + n)) + a11 * n ^ 2 *
        ((n * (x + n)) + (x * z - n ^ 2)) * ((n * (z + n)) + (x * z - n ^ 2)))
        * (o00 * (n * (z + n)) * (n * (x + n)) + o10 * n * ((n * (x + n)) + (x * z - n ^ 2)) * (n
          * (x + n)) + o01 * n * ((n * (z + n)) + (x * z - n ^ 2)) * (n * (z + n)) + o11 * n ^ 2
          * ((n * (x + n)) + (x * z - n ^ 2)) * ((n * (z + n)) + (x * z - n ^ 2)))
      - (f00 * (n * (z + n)) * (n * (x + n)) + f10 * n * ((n * (x + n)) + (x * z - n ^ 2)) * (n *
        (x + n)) + f01 * n * ((n * (z + n)) + (x * z - n ^ 2)) * (n * (z + n)) + f11 * n ^ 2 *
        ((n * (x + n)) + (x * z - n ^ 2)) * ((n * (z + n)) + (x * z - n ^ 2))) ^ 2
      = (n ^ 2 * (z + n) * (x + n)) ^ 2
        * ((m00 + m10 * x + m01 * z + m11 * (x * z)) ^ 2
            + (a00 + a10 * x + a01 * z + a11 * (x * z))
              * (o00 + o10 * x + o01 * z + o11 * (x * z))
            - (f00 + f10 * x + f01 * z + f11 * (x * z)) ^ 2) := by
  ring

/-- **THEOREM F IN THE COORDINATES OF THE FACE (CF20 section 1, VR6 section E).**  For `w, y > 0`,
`n ≥ 1`, `x, z > 0` and `x z ≥ n²` the gap form `M² + A O - F²` of the four bilinear forms of the
face is positive.  The numbers: `B₁ = w`, `A₁ = 1 / w`, `B₂ = n y`, `A₂ = n / y`, `A₃ = x`,
`B₃ = z`, `m = n²`.  The slack of the third matching triple is `R = x z - n²`.

The proof.  The eight keys are not negative (`key_q22` to `key_t10`), so the form does not
decrease on the path of the slack (`path_mono`), and at `R = 0` it is the gap of the class 12.H
(`anchor_pos`). -/
theorem face_pos {w y n x z : ℝ} (hw : 0 < w) (hy : 0 < y) (hn : 1 ≤ n) (hx : 0 < x)
    (hz : 0 < z) (hxz : n ^ 2 ≤ x * z) :
    0 < (cM00 w y n + cM10 w y n * x + cM01 w y n * z + cM11 w y n * (x * z)) ^ 2
      + (cA00 w y n + cA10 w y n * x + cA01 w y n * z + cA11 w y n * (x * z))
        * (cO00 w y n + cO10 w y n * x + cO01 w y n * z + cO11 w y n * (x * z))
      - (cF00 w y n + cF10 w y n * x + cF01 w y n * z + cF11 w y n * (x * z)) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hU : 0 < n * (z + n) := by positivity
  have hV : 0 < n * (x + n) := by positivity
  have hR : 0 ≤ x * z - n ^ 2 := by linarith
  have hanchor := anchor_pos hw hy hn hU hV
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = n - 1 := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    linarith
  have en : n = 1 + ν := by
    rw [hν]
    ring
  have h22 := key_q22 hw hy hν0
  have h12 := key_q12 hw hy hν0
  have h21 := key_q21 hw hy hν0
  have h02 := key_q02 hw hy hν0
  have h20 := key_q20 hw hy hν0
  have h11 := key_q11 hw hy hν0
  have h01 := key_t01 hw hy hν0
  have h10 := key_t10 hw hy hν0
  rw [← en] at h22 h12 h21 h02 h20 h11 h01 h10
  have hp := path_mono hn0.le hU.le hV.le hR h22 h12 h21 h02 h20 h11 h01 h10
  rw [path_link] at hp
  have hpos := lt_of_lt_of_le hanchor hp
  exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos

/-! ## The generator of the type H and the gap -/

/-- **The polynomial `a₂` of the generator of the type H (CF12 step 3, CF21 2.2).**  With the
entries `P₂, Q₁, Q₂, Q₃` and the free number `m`: `a₂ = gA P₂ Q₁ Q₂ Q₃ m`,
`a₃ = gA P₃ Q₁ Q₃ Q₂ m`, `b₂ = -gA Q₂ P₁ P₂ P₃ m` and `b₃ = -gA Q₃ P₁ P₃ P₂ m`. -/
def gA (p q1 q2 q3 m : ℝ) : ℝ :=
  (q2 - q1) * (p * q3 - 1) + m * (p * q1 * (q2 + q3) - 2 * q1 + q2 - q3)

/-- **The pair sum `S₁₂ = σ₁ + σ₂` of the generator (CF21 2.3).**  The other pair sums of one
side are images: `S₁₃ = pairSum P₁ P₃ Q₁ Q₃ Q₂ m`, `S₄₅ = -pairSum Q₁ Q₂ P₁ P₂ P₃ m` and
`S₄₆ = -pairSum Q₁ Q₃ P₁ P₃ P₂ m`. -/
def pairSum (p1 p2 q1 q2 q3 m : ℝ) : ℝ :=
  (p1 * q1 - 1) * (-(p2 * q2) + p2 * q3 + q2 + q3 + 4 * m - 2) + (1 + p1) * gA p2 q1 q2 q3 m

/-- **The pair sum `S₁₄` of the partner pair `h₁, x₁` of the generator (CF21 2.3).** -/
def partnerSum (P1 P2 P3 Q1 Q2 Q3 : ℝ) : ℝ :=
  -(Q2 + Q3) * (-(P1 * Q1) + P1 + P2 * P3 * Q1 - P2 - P3 + 1)
    + (P2 + P3) * (-(P1 * Q1) + P1 * Q2 * Q3 + Q1 - Q2 - Q3 + 1)

/-- **The pair sum `S₂₄` of the pair `h₂, x₁` of the generator (CF21 2.3).** -/
def crossSum (P1 P2 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  (P1 + 1) * gA P2 Q1 Q2 Q3 m - (P2 + P3) * (P1 * Q1 - 1) * (m * (Q2 + Q3) - Q3 + 1)

/-- **The form `μ = σ₀(h₃) - a₃` of the generator (VR6 E.1).** -/
noncomputable def lineMu (P1 P2 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  pairSum P1 P3 Q1 Q3 Q2 m
    - (pairSum P1 P2 Q1 Q2 Q3 m + partnerSum P1 P2 P3 Q1 Q2 Q3 - crossSum P1 P2 P3 Q1 Q2 Q3 m) / 2
    - gA P3 Q1 Q3 Q2 m

/-- **The form `Ω = P₂² a₁ + P₁² a₂ + b₁ + b₂ + b₃` of the generator (VR6 E.1).** -/
def lineOm (P1 P2 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  P2 ^ 2 * ((Q2 + Q3) * (P1 * Q1 - 1)) + P1 ^ 2 * gA P2 Q1 Q2 Q3 m - (P2 + P3) * (P1 * Q1 - 1)
    - gA Q2 P1 P2 P3 m - gA Q3 P1 P3 P2 m

/-- **The form `F₀ = Σ σ₀(h) - Σ σ₀(x)` of the generator (CF21 2.4).** -/
def lineF (P1 P2 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  pairSum P1 P3 Q1 Q3 Q2 m + crossSum P1 P2 P3 Q1 Q2 Q3 m + pairSum Q1 Q2 P1 P2 P3 m
    + pairSum Q1 Q3 P1 P3 P2 m

/-- The form `μ` on the face is four times its bilinear form, after the factor `w y`. -/
theorem face_mu {w y : ℝ} (hw : w ≠ 0) (hy : y ≠ 0) (n x z : ℝ) :
    w * y * lineMu (1 + 2 / w) (1 + 2 * n / y) (1 + 2 * x) (1 + 2 * w) (1 + 2 * n * y)
        (1 + 2 * z) (n ^ 2)
      = 4 * (cM00 w y n + cM10 w y n * x + cM01 w y n * z + cM11 w y n * (x * z)) := by
  simp only [lineMu, pairSum, partnerSum, crossSum, gA, cM00, cM10, cM01, cM11]
  field_simp
  ring

/-- The form `a₃` on the face is four times its bilinear form. -/
theorem face_a (w y n x z : ℝ) :
    gA (1 + 2 * x) (1 + 2 * w) (1 + 2 * z) (1 + 2 * n * y) (n ^ 2)
      = 4 * (cA00 w y n + cA10 w y n * x + cA01 w y n * z + cA11 w y n * (x * z)) := by
  simp only [gA, cA00, cA10, cA01, cA11]
  ring

/-- The form `Ω` on the face is four times its bilinear form, after the factor `(w y)²`. -/
theorem face_om {w y : ℝ} (hw : w ≠ 0) (hy : y ≠ 0) (n x z : ℝ) :
    (w * y) ^ 2 * lineOm (1 + 2 / w) (1 + 2 * n / y) (1 + 2 * x) (1 + 2 * w) (1 + 2 * n * y)
        (1 + 2 * z) (n ^ 2)
      = 4 * (cO00 w y n + cO10 w y n * x + cO01 w y n * z + cO11 w y n * (x * z)) := by
  simp only [lineOm, gA, cO00, cO10, cO01, cO11]
  field_simp
  ring

/-- The form `F₀` on the face is sixteen times its bilinear form, after the factor `w y`. -/
theorem face_f {w y : ℝ} (hw : w ≠ 0) (hy : y ≠ 0) (n x z : ℝ) :
    w * y * lineF (1 + 2 / w) (1 + 2 * n / y) (1 + 2 * x) (1 + 2 * w) (1 + 2 * n * y)
        (1 + 2 * z) (n ^ 2)
      = 16 * (cF00 w y n + cF10 w y n * x + cF01 w y n * z + cF11 w y n * (x * z)) := by
  simp only [lineF, pairSum, crossSum, gA, cF00, cF10, cF01, cF11]
  field_simp
  ring

/-- The gap `16 (μ² + a₃ Ω) - F₀²` times `c²` is `256` times the gap form of the scaled forms. -/
theorem scale_gap {c MU A OM F BM BA BO BF : ℝ} (eM : c * MU = 4 * BM) (eA : A = 4 * BA)
    (eO : c ^ 2 * OM = 4 * BO) (eF : c * F = 16 * BF) :
    c ^ 2 * (16 * (MU ^ 2 + A * OM) - F ^ 2) = 256 * (BM ^ 2 + BA * BO - BF ^ 2) := by
  subst eA
  linear_combination (16 * c * MU + 64 * BM) * eM + (64 * BA) * eO - (c * F + 16 * BF) * eF

/-- **THEOREM F (CF20 section 1, with the route of VR6 section E).**  The entries `Pₖ = 1 + 2 Aₖ`
and `Qₖ = 1 + 2 Bₖ` of the matrix of the type H have `A₁ B₁ = 1`, `A₂ B₂ = m` and `A₃ B₃ ≥ m`,
with `B₁, B₂, A₃, B₃ > 0` and `m ≥ 1`.  Then the gap `16 N₀ - F₀²` of the generator is positive,
with `N₀ = μ² + a₃ Ω` at the place `h₃`.  This is the face `T₁ = T₂ = 1` of the box of the
type H: the matching triples of the first two indices are tight, and the third one has a slack
that is not negative.  Blind to the field. -/
theorem gap_pos {P1 P2 P3 Q1 Q2 Q3 m : ℝ} (hQ1 : 1 < Q1) (hQ2 : 1 < Q2) (hP3 : 1 < P3)
    (hQ3 : 1 < Q3) (hm : 1 ≤ m) (h1 : (P1 - 1) * (Q1 - 1) = 4)
    (h2 : (P2 - 1) * (Q2 - 1) = 4 * m) (h3 : 4 * m ≤ (P3 - 1) * (Q3 - 1)) :
    0 < 16 * (lineMu P1 P2 P3 Q1 Q2 Q3 m ^ 2 + gA P3 Q1 Q3 Q2 m * lineOm P1 P2 P3 Q1 Q2 Q3 m)
      - lineF P1 P2 P3 Q1 Q2 Q3 m ^ 2 := by
  obtain ⟨n, hn0, hn2⟩ : ∃ n : ℝ, 0 < n ∧ n ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have hn1 : 1 ≤ n := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (Q1 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (Q2 - 1) / (2 * n) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (P3 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (Q3 - 1) / 2 := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    linarith
  have hy0 : 0 < y := by
    rw [hy]
    exact div_pos (by linarith) (by positivity)
  have hx0 : 0 < x := by
    rw [hx]
    linarith
  have hz0 : 0 < z := by
    rw [hz]
    linarith
  have eQ1 : Q1 = 1 + 2 * w := by
    rw [hw]
    ring
  have h2n : (2 * n) ≠ 0 := by positivity
  have h2y : y * (2 * n) = Q2 - 1 := (eq_div_iff h2n).mp hy
  have eQ2 : Q2 = 1 + 2 * n * y := by linear_combination -h2y
  have eP3 : P3 = 1 + 2 * x := by
    rw [hx]
    ring
  have eQ3 : Q3 = 1 + 2 * z := by
    rw [hz]
    ring
  have eP1 : P1 = 1 + 2 / w := by
    have h : (P1 - 1) * w = 2 := by
      rw [hw]
      linear_combination h1 / 2
    have h' : P1 - 1 = 2 / w := (eq_div_iff hw0.ne').mpr h
    linarith
  have eP2 : P2 = 1 + 2 * n / y := by
    have h' : n * ((P2 - 1) * y) = n * (2 * n) := by
      rw [eQ2, ← hn2] at h2
      linear_combination h2 / 2
    have h : (P2 - 1) * y = 2 * n := mul_left_cancel₀ hn0.ne' h'
    have h'' : P2 - 1 = 2 * n / y := (eq_div_iff hy0.ne').mpr h
    linarith
  have hxz : n ^ 2 ≤ x * z := by
    have e : x * z = (P3 - 1) * (Q3 - 1) / 4 := by
      rw [hx, hz]
      ring
    rw [e, hn2]
    linarith
  have hf := face_pos hw0 hy0 hn1 hx0 hz0 hxz
  rw [eP1, eP2, eP3, eQ1, eQ2, eQ3, ← hn2]
  refine (mul_pos_iff_of_pos_left (show (0 : ℝ) < (w * y) ^ 2 by positivity)).mp ?_
  rw [scale_gap (face_mu hw0.ne' hy0.ne' n x z) (face_a w y n x z)
    (face_om hw0.ne' hy0.ne' n x z) (face_f hw0.ne' hy0.ne' n x z)]
  linarith

/-! ## The weights line -/

/-- **The first pair identity of a pair of one side (CF21 2.2, the partition with the minor
`-(q₂ + q₃)`).**  The number `S` is the pair sum `σ + σ'`, and `t₁, t₂` are the two numbers
`θ` of the pair. -/
def RelA (p1 p2 q2 q3 m S t1 t2 : ℝ) : Prop :=
  -(q2 + q3) * S + t1 * (-(p2 * q2) + p2 * q3 + q2 + q3 + 4 * m - 2)
    + t2 * ((p1 + 1) * (q2 + q3)) = 0

/-- **The second pair identity of a pair of one side (CF21 2.2, the partition with the minor
`-(q₁ + q₃)`).** -/
def RelB (p1 p2 q1 q3 m S t1 t2 : ℝ) : Prop :=
  -(q1 + q3) * S + t1 * (2 * p2 * q1 * m - p2 * q1 + p2 * q3 + q1 + q3 + 2 * m - 2)
    + t2 * (-(p1 * q1) + p1 * q3 + q1 + q3 + 2) = 0

/-- **THE LINE OF THE WEIGHTS OF THE TYPE H.**  The numbers `θ₁ … θ₆` and `σ₁ … σ₆` of the places
`h₁, h₂, h₃, x₁, x₂, x₃` have the eleven pair identities of CF21 2.2 and 2.3 for the matrix of
the type H with the entries `Pₖ, Qₖ` and the free entry `1 - 2 m`, and the diagonal equation
of the place `h₃` (CF10 (1.2)).  For a configuration: `θ = 2 (1 - s) β` and `σ = 1 - 2 s` at a
pivot atom, `θ = -2 s τ` and `σ = 2 s - 1` at a light atom. -/
structure IsLine (P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ) : Prop where
  i1 : (P2 + P3) * θ1 + (Q2 + Q3) * θ4 = 0
  i2 : RelA P1 P2 Q2 Q3 m (σ1 + σ2) θ1 θ2
  i3 : RelB P1 P2 Q1 Q3 m (σ1 + σ2) θ1 θ2
  i4 : RelA P1 P3 Q3 Q2 m (σ1 + σ3) θ1 θ3
  i5 : RelB P1 P3 Q1 Q2 m (σ1 + σ3) θ1 θ3
  i6 : RelA Q1 Q2 P2 P3 m (σ4 + σ5) θ4 θ5
  i7 : RelB Q1 Q2 P1 P3 m (σ4 + σ5) θ4 θ5
  i8 : RelA Q1 Q3 P3 P2 m (σ4 + σ6) θ4 θ6
  i9 : RelB Q1 Q3 P1 P2 m (σ4 + σ6) θ4 θ6
  i10 : (P1 * Q1 - 1) * (σ1 + σ4) + θ1 * (-(P1 * Q1) + P1 + P2 * P3 * Q1 - P2 - P3 + 1)
    + θ4 * (-(P1 * Q1) + P1 * Q2 * Q3 + Q1 - Q2 - Q3 + 1) = 0
  i11 : -(σ2 + σ4) + θ2 * (P1 + 1) + θ4 * (m * (Q2 + Q3) - Q3 + 1) = 0
  diag : 1 = (σ3 - θ3) ^ 2 + θ3 * (P2 ^ 2 * θ1 + P1 ^ 2 * θ2 + θ4 + θ5 + θ6)

/-- **THE ELIMINATION OF THE PAIR SUM (CF21 2.2, the relation (H-12)).**  The two pair identities
of a pair give `a₁ t₂ = a₂ t₁` with `a₁ = (q₂ + q₃) (p₁ q₁ - 1)` and `a₂ = gA p₂ q₁ q₂ q₃ m`. -/
theorem elim_pair {p1 p2 q1 q2 q3 m S t1 t2 : ℝ} (hA : RelA p1 p2 q2 q3 m S t1 t2)
    (hB : RelB p1 p2 q1 q3 m S t1 t2) :
    (q2 + q3) * (p1 * q1 - 1) * t2 = gA p2 q1 q2 q3 m * t1 := by
  unfold RelA at hA
  unfold RelB at hB
  unfold gA
  linear_combination ((q1 + q3) * hA - (q2 + q3) * hB) / 2

/-- **The pair sum on the line (CF21 2.3).**  If the two numbers `t₁, t₂` are `lam` times the
generator, the pair sum is `lam` times the pair sum of the generator. -/
theorem relA_sum {p1 p2 q1 q2 q3 m S t1 t2 lam : ℝ} (hA : RelA p1 p2 q2 q3 m S t1 t2)
    (hq : q2 + q3 ≠ 0) (h1 : t1 = lam * ((q2 + q3) * (p1 * q1 - 1)))
    (h2 : t2 = lam * gA p2 q1 q2 q3 m) : S = lam * pairSum p1 p2 q1 q2 q3 m := by
  unfold RelA at hA
  refine mul_left_cancel₀ hq ?_
  unfold pairSum
  linear_combination (-1 : ℝ) * hA + (-(p2 * q2) + p2 * q3 + q2 + q3 + 4 * m - 2) * h1
    + ((p1 + 1) * (q2 + q3)) * h2

/-- **THE WEIGHT SUM ON THE LINE (CF20 steps 5 and 7).**  The numbers `θ, σ` are on the line of
the weights of the type H, the numbers `P₁ Q₁ - 1`, `Q₂ + Q₃`, `P₂ + P₃` and `θ₁` are positive,
and the gap `16 N₀ - F₀²` of the generator is positive.  Then `Σ σ(h) - Σ σ(x) < 4`.  For a
configuration this is `W > 1`.

The proof.  With `lam = θ₁ / a₁ > 0` each `θ` is `lam` times the generator (the relations
(H-I), (H-12), (H-13) and their images), each pair sum is `lam` times the pair sum of the
generator, and the diagonal equation is `lam² N₀ = 1`.  So `(lam F₀)² < 16`. -/
theorem IsLine.lt_four {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (h : IsLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6)
    (hg : 0 < P1 * Q1 - 1) (hQ : 0 < Q2 + Q3) (hP : 0 < P2 + P3) (hθ1 : 0 < θ1)
    (hgap : 0 < 16 * (lineMu P1 P2 P3 Q1 Q2 Q3 m ^ 2
      + gA P3 Q1 Q3 Q2 m * lineOm P1 P2 P3 Q1 Q2 Q3 m) - lineF P1 P2 P3 Q1 Q2 Q3 m ^ 2) :
    σ1 + σ2 + σ3 - σ4 - σ5 - σ6 < 4 := by
  have ha1 : 0 < (Q2 + Q3) * (P1 * Q1 - 1) := mul_pos hQ hg
  have hc : (P2 + P3) * (Q1 * P1 - 1) ≠ 0 := by
    have e : Q1 * P1 - 1 = P1 * Q1 - 1 := by ring
    rw [e]
    exact (mul_pos hP hg).ne'
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = θ1 / ((Q2 + Q3) * (P1 * Q1 - 1)) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos hθ1 ha1
  have hθ1' : θ1 = lam * ((Q2 + Q3) * (P1 * Q1 - 1)) := by
    rw [hlam]
    exact ((div_eq_iff ha1.ne').mp rfl)
  -- the six numbers theta
  have hθ2 : θ2 = lam * gA P2 Q1 Q2 Q3 m := by
    refine mul_left_cancel₀ ha1.ne' ?_
    linear_combination elim_pair h.i2 h.i3 + gA P2 Q1 Q2 Q3 m * hθ1'
  have hθ3 : θ3 = lam * gA P3 Q1 Q3 Q2 m := by
    have e := elim_pair h.i4 h.i5
    refine mul_left_cancel₀ ha1.ne' ?_
    linear_combination e + gA P3 Q1 Q3 Q2 m * hθ1'
  have hθ4 : θ4 = -lam * ((P2 + P3) * (Q1 * P1 - 1)) := by
    refine mul_left_cancel₀ hQ.ne' ?_
    linear_combination h.i1 - (P2 + P3) * hθ1'
  have hθ5 : θ5 = -lam * gA Q2 P1 P2 P3 m := by
    refine mul_left_cancel₀ hc ?_
    linear_combination elim_pair h.i6 h.i7 + gA Q2 P1 P2 P3 m * hθ4
  have hθ6 : θ6 = -lam * gA Q3 P1 P3 P2 m := by
    have e := elim_pair h.i8 h.i9
    refine mul_left_cancel₀ hc ?_
    linear_combination e + gA Q3 P1 P3 P2 m * hθ4
  -- the six pair sums
  have hS12 : σ1 + σ2 = lam * pairSum P1 P2 Q1 Q2 Q3 m := relA_sum h.i2 hQ.ne' hθ1' hθ2
  have hS13 : σ1 + σ3 = lam * pairSum P1 P3 Q1 Q3 Q2 m :=
    relA_sum h.i4 (by linarith : (0 : ℝ) < Q3 + Q2).ne' (by rw [hθ1']; ring) hθ3
  have hS45 : σ4 + σ5 = -lam * pairSum Q1 Q2 P1 P2 P3 m := relA_sum h.i6 hP.ne' hθ4 hθ5
  have hS46 : σ4 + σ6 = -lam * pairSum Q1 Q3 P1 P3 P2 m :=
    relA_sum h.i8 (by linarith : (0 : ℝ) < P3 + P2).ne' (by rw [hθ4]; ring) hθ6
  have hS14 : σ1 + σ4 = lam * partnerSum P1 P2 P3 Q1 Q2 Q3 := by
    refine mul_left_cancel₀ hg.ne' ?_
    unfold partnerSum
    linear_combination h.i10 - (-(P1 * Q1) + P1 + P2 * P3 * Q1 - P2 - P3 + 1) * hθ1'
      - (-(P1 * Q1) + P1 * Q2 * Q3 + Q1 - Q2 - Q3 + 1) * hθ4
  have hS24 : σ2 + σ4 = lam * crossSum P1 P2 P3 Q1 Q2 Q3 m := by
    unfold crossSum
    linear_combination (-1 : ℝ) * h.i11 + (P1 + 1) * hθ2 + (m * (Q2 + Q3) - Q3 + 1) * hθ4
  -- the three forms of the gap
  have hμ : σ3 - θ3 = lam * lineMu P1 P2 P3 Q1 Q2 Q3 m := by
    unfold lineMu
    linear_combination hS13 - (hS12 + hS14 - hS24) / 2 - hθ3
  have hΩ : P2 ^ 2 * θ1 + P1 ^ 2 * θ2 + θ4 + θ5 + θ6 = lam * lineOm P1 P2 P3 Q1 Q2 Q3 m := by
    unfold lineOm
    linear_combination P2 ^ 2 * hθ1' + P1 ^ 2 * hθ2 + hθ4 + hθ5 + hθ6
  have hF : σ1 + σ2 + σ3 - σ4 - σ5 - σ6 = lam * lineF P1 P2 P3 Q1 Q2 Q3 m := by
    unfold lineF
    linear_combination hS13 + hS24 - hS45 - hS46
  -- the scale
  have hN : lam ^ 2 * (lineMu P1 P2 P3 Q1 Q2 Q3 m ^ 2
      + gA P3 Q1 Q3 Q2 m * lineOm P1 P2 P3 Q1 Q2 Q3 m) = 1 := by
    have d := h.diag
    rw [hμ, hΩ, hθ3] at d
    linear_combination -d
  rw [hF]
  by_contra hcon
  rw [not_lt] at hcon
  have h16 : 0 ≤ (lam * lineF P1 P2 P3 Q1 Q2 Q3 m - 4) * (lam * lineF P1 P2 P3 Q1 Q2 Q3 m + 4) :=
    mul_nonneg (sub_nonneg.mpr hcon) (by linarith)
  have hpos := mul_pos (pow_pos hlam0 2) hgap
  nlinarith

/-! ## The sheet -/

/-- A number with a square above one is below `-1` or above `1`. -/
theorem sq_cases {a : ℝ} (h : 1 < a ^ 2) : a < -1 ∨ 1 < a := by
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (by linarith [hc.1] : (0 : ℝ) ≤ a + 1)]

/-- Two numbers with squares above one and a positive product are on one side. -/
theorem same_side {a b : ℝ} (ha : 1 < a ^ 2) (hb : 1 < b ^ 2) (hab : 0 < a * b) :
    (1 < a ∧ 1 < b) ∨ (a < -1 ∧ b < -1) := by
  rcases sq_cases ha with h1 | h1 <;> rcases sq_cases hb with h2 | h2
  · exact Or.inr ⟨h1, h2⟩
  · exfalso
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -a) (by linarith : (0 : ℝ) < b)]
  · exfalso
    nlinarith [mul_pos (by linarith : (0 : ℝ) < a) (by linarith : (0 : ℝ) < -b)]
  · exact Or.inl ⟨h1, h2⟩

/-- **The polynomial `a₂` on the sheet with negative entries (CF12 step 4b, CF20 step (4b)).**
For `P₂, Q₂, Q₃ < -1`, `Q₁ > 1` and `(P₂ - 1) (Q₂ - 1) = 4 m` the polynomial `4 a₂` is a
polynomial in `p = -P₂ - 1`, `q = -Q₂ - 1`, `r = -Q₃ - 1`, `c = Q₁ - 1` with positive
coefficients. -/
theorem gA_pos_of_neg {P2 Q1 Q2 Q3 m : ℝ} (hP2 : P2 < -1) (hQ1 : 1 < Q1) (hQ2 : Q2 < -1)
    (hQ3 : Q3 < -1) (R2 : (P2 - 1) * (Q2 - 1) = 4 * m) : 0 < gA P2 Q1 Q2 Q3 m := by
  obtain ⟨p, rfl⟩ : ∃ p : ℝ, P2 = -(1 + p) := ⟨-P2 - 1, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℝ, Q2 = -(1 + q) := ⟨-Q2 - 1, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, Q3 = -(1 + r) := ⟨-Q3 - 1, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, Q1 = 1 + c := ⟨Q1 - 1, by ring⟩
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  have hc : 0 < c := by linarith
  have key : 4 * gA (-(1 + p)) (1 + c) (-(1 + q)) (-(1 + r)) m
      = c*p^2*q^2 + c*p^2*q*r + 4*c*p^2*q + 2*c*p^2*r + 4*c*p^2 + 3*c*p*q^2 + 3*c*p*q*r
        + 10*c*p*q + 2*c*p*r + 4*c*p + 2*c*q^2 + 2*c*q*r + 4*c*q + p^2*q^2 + p^2*q*r + 4*p^2*q
        + 2*p^2*r + 4*p^2 + 2*p*q^2 + 4*p*q := by
    unfold gA
    linear_combination (-(-(1 + p) * (1 + c) * (-(1 + q) + -(1 + r)) - 2 * (1 + c)
      + -(1 + q) - -(1 + r))) * R2
  have h4 : 0 < 4 * gA (-(1 + p)) (1 + c) (-(1 + q)) (-(1 + r)) m := by
    rw [key]
    positivity
  linarith

/-- **THE SHEET (CF20 steps 3 and 4).**  The entries `Pₖ, Qₖ` have squares above one (the root
steps), the two tight matching triples give `(P₁ - 1) (Q₁ - 1) = 4` and
`(P₂ - 1) (Q₂ - 1) = 4 m`, the third matching triple gives the weak relation, the free entry
`1 - 2 m` has a square above one, and the two triangle rules give `P₁ P₂ P₃ > 0` and
`Q₁ Q₂ Q₃ > 0`.  The relations (H-I) and (H-12) hold with `θ(h₁), θ(h₂) > 0 > θ(x₁)`.  Then each
entry is above one, `m > 1`, and the third matching triple has a slack that is not negative. -/
theorem sheet {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ4 : ℝ} (hP1 : 1 < P1 ^ 2) (hP2 : 1 < P2 ^ 2)
    (hP3 : 1 < P3 ^ 2) (hQ1 : 1 < Q1 ^ 2) (hQ2 : 1 < Q2 ^ 2) (hQ3 : 1 < Q3 ^ 2)
    (R1 : (P1 - 1) * (Q1 - 1) = 4) (R2 : (P2 - 1) * (Q2 - 1) = 4 * m)
    (R3 : 0 ≤ (P3 + 1) * (Q3 + 1) * ((P3 - 1) * (Q3 - 1) - 4 * m))
    (hf : 1 < (1 - 2 * m) ^ 2) (hP : 0 < P1 * P2 * P3) (hQ : 0 < Q1 * Q2 * Q3)
    (i1 : (P2 + P3) * θ1 + (Q2 + Q3) * θ4 = 0)
    (i2 : (Q2 + Q3) * (P1 * Q1 - 1) * θ2 = gA P2 Q1 Q2 Q3 m * θ1)
    (hθ1 : 0 < θ1) (hθ2 : 0 < θ2) (hθ4 : θ4 < 0) :
    1 < P1 ∧ 1 < Q1 ∧ 1 < P2 ∧ 1 < Q2 ∧ 1 < P3 ∧ 1 < Q3 ∧ 1 < m
      ∧ 4 * m ≤ (P3 - 1) * (Q3 - 1) := by
  -- the first index
  have h1 : 1 < P1 ∧ 1 < Q1 := by
    rcases sq_cases hP1 with a | a <;> rcases sq_cases hQ1 with b | b
    · exfalso
      nlinarith [mul_pos (by linarith : (0 : ℝ) < -1 - P1) (by linarith : (0 : ℝ) < -1 - Q1)]
    · exfalso
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - P1) (by linarith : (0 : ℝ) < Q1 - 1)]
    · exfalso
      nlinarith [mul_pos (by linarith : (0 : ℝ) < P1 - 1) (by linarith : (0 : ℝ) < 1 - Q1)]
    · exact ⟨a, b⟩
  obtain ⟨hP1', hQ1'⟩ := h1
  have hg : 0 < P1 * Q1 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr hP1') (sub_pos.mpr hQ1')]
  have hP23 : 0 < P2 * P3 := by
    have e : P1 * P2 * P3 = P1 * (P2 * P3) := by ring
    rw [e] at hP
    exact (mul_pos_iff_of_pos_left (by linarith)).mp hP
  have hQ23 : 0 < Q2 * Q3 := by
    have e : Q1 * Q2 * Q3 = Q1 * (Q2 * Q3) := by ring
    rw [e] at hQ
    exact (mul_pos_iff_of_pos_left (by linarith)).mp hQ
  have hi1 : (Q2 + Q3) * (-θ4) = (P2 + P3) * θ1 := by linear_combination (-1 : ℝ) * i1
  have hnθ4 : 0 < -θ4 := by linarith
  rcases same_side hP2 hP3 hP23 with ⟨a2, a3⟩ | ⟨a2, a3⟩
  · -- the sheet with positive entries
    have hQs : 0 < Q2 + Q3 := by
      have hpos : 0 < (Q2 + Q3) * (-θ4) := by
        rw [hi1]
        exact mul_pos (by linarith) hθ1
      by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonneg (neg_nonneg.mpr hc) hnθ4.le]
    rcases same_side hQ2 hQ3 hQ23 with ⟨b2, b3⟩ | ⟨b2, b3⟩
    · have hm0 : 0 < m := by
        nlinarith [mul_pos (sub_pos.mpr a2) (sub_pos.mpr b2)]
      have hm1 : 1 < m := by
        by_contra hc
        rw [not_lt] at hc
        nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr hc)]
      have hpp : 0 < (P3 + 1) * (Q3 + 1) := mul_pos (by linarith) (by linarith)
      have h3 : 0 ≤ (P3 - 1) * (Q3 - 1) - 4 * m := (mul_nonneg_iff_of_pos_left hpp).mp R3
      exact ⟨hP1', hQ1', a2, b2, a3, b3, hm1, by linarith⟩
    · exfalso
      linarith
  · -- the sheet with negative entries
    exfalso
    have hQs : Q2 + Q3 < 0 := by
      have hneg : (Q2 + Q3) * (-θ4) < 0 := by
        rw [hi1]
        exact mul_neg_of_neg_of_pos (by linarith) hθ1
      by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonneg hc hnθ4.le]
    rcases same_side hQ2 hQ3 hQ23 with ⟨b2, b3⟩ | ⟨b2, b3⟩
    · linarith
    · have ha2 := gA_pos_of_neg a2 hQ1' b2 b3 R2
      have hl : (Q2 + Q3) * (P1 * Q1 - 1) * θ2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hQs hg) hθ2
      have hr := mul_pos ha2 hθ1
      linarith

/-! ## The line of the weights from a frame of six vectors -/

/-- **THE LINE OF THE WEIGHTS OF A FRAME OF THE TYPE H (CF21 2.2 to 2.4, CF10 (1.2)).**  Six vectors
`y₁ … y₆` (the scaled atoms `h₁, h₂, h₃, x₁, x₂, x₃`) and a form `F = Σ tₑ yₑ yₑᵀ` with the
symmetric right inverse `N`.  The readings `yᵢᵀ N yⱼ` are the entries of the matrix of the type
H: `-P₃, -P₂, -P₁` and `-Q₃, -Q₂, -Q₁` on the two sides, the cross block
`[[1 - 2 m, 1, 1], [1, -1, 1], [1, 1, -1]]`, and the diagonal `d`.  With `θ = 2 t` and
`σ = θ (d + 1) - 1` the eleven pair identities and the diagonal equation of the place `h₃`
hold.  Each pair identity is an instance of `Gtz.Pivot.pair_identity_reading`.  Blind to the
field. -/
theorem isLine_of_frame {F N : Matrix (Fin 3) (Fin 3) ℝ} {y1 y2 y3 y4 y5 y6 : Fin 3 → ℝ}
    {t1 t2 t3 t4 t5 t6 d1 d2 d3 d4 d5 d6 P1 P2 P3 Q1 Q2 Q3 m : ℝ}
    {θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hF : F = t1 • atomMatrix y1 + t2 • atomMatrix y2 + t3 • atomMatrix y3 + t4 • atomMatrix y4
      + t5 • atomMatrix y5 + t6 • atomMatrix y6)
    (r11 : y1 ⬝ᵥ (N *ᵥ y1) = d1) (r22 : y2 ⬝ᵥ (N *ᵥ y2) = d2) (r33 : y3 ⬝ᵥ (N *ᵥ y3) = d3)
    (r44 : y4 ⬝ᵥ (N *ᵥ y4) = d4) (r55 : y5 ⬝ᵥ (N *ᵥ y5) = d5) (r66 : y6 ⬝ᵥ (N *ᵥ y6) = d6)
    (r12 : y1 ⬝ᵥ (N *ᵥ y2) = -P3) (r13 : y1 ⬝ᵥ (N *ᵥ y3) = -P2)
    (r23 : y2 ⬝ᵥ (N *ᵥ y3) = -P1) (r45 : y4 ⬝ᵥ (N *ᵥ y5) = -Q3)
    (r46 : y4 ⬝ᵥ (N *ᵥ y6) = -Q2) (r56 : y5 ⬝ᵥ (N *ᵥ y6) = -Q1)
    (r14 : y1 ⬝ᵥ (N *ᵥ y4) = 1 - 2 * m) (r15 : y1 ⬝ᵥ (N *ᵥ y5) = 1)
    (r16 : y1 ⬝ᵥ (N *ᵥ y6) = 1) (r24 : y2 ⬝ᵥ (N *ᵥ y4) = 1) (r25 : y2 ⬝ᵥ (N *ᵥ y5) = -1)
    (r26 : y2 ⬝ᵥ (N *ᵥ y6) = 1) (r34 : y3 ⬝ᵥ (N *ᵥ y4) = 1) (r35 : y3 ⬝ᵥ (N *ᵥ y5) = 1)
    (r36 : y3 ⬝ᵥ (N *ᵥ y6) = -1)
    (hθ1 : θ1 = 2 * t1) (hθ2 : θ2 = 2 * t2) (hθ3 : θ3 = 2 * t3) (hθ4 : θ4 = 2 * t4)
    (hθ5 : θ5 = 2 * t5) (hθ6 : θ6 = 2 * t6)
    (hσ1 : σ1 = 2 * t1 * (d1 + 1) - 1) (hσ2 : σ2 = 2 * t2 * (d2 + 1) - 1)
    (hσ3 : σ3 = 2 * t3 * (d3 + 1) - 1) (hσ4 : σ4 = 2 * t4 * (d4 + 1) - 1)
    (hσ5 : σ5 = 2 * t5 * (d5 + 1) - 1) (hσ6 : σ6 = 2 * t6 * (d6 + 1) - 1) :
    IsLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 := by
  subst hθ1 hθ2 hθ3 hθ4 hθ5 hθ6 hσ1 hσ2 hσ3 hσ4 hσ5 hσ6
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm hsym p q
  have r21 := (sw y2 y1).trans r12
  have r31 := (sw y3 y1).trans r13
  have r32 := (sw y3 y2).trans r23
  have r54 := (sw y5 y4).trans r45
  have r64 := (sw y6 y4).trans r46
  have r65 := (sw y6 y5).trans r56
  have r41 := (sw y4 y1).trans r14
  have r51 := (sw y5 y1).trans r15
  have r61 := (sw y6 y1).trans r16
  have r42 := (sw y4 y2).trans r24
  have r52 := (sw y5 y2).trans r25
  have r62 := (sw y6 y2).trans r26
  have r43 := (sw y4 y3).trans r34
  have r53 := (sw y5 y3).trans r35
  have r63 := (sw y6 y3).trans r36
  have p1 := pair_identity_reading hFN hsym (ak := y2) (al := y3) (am := y5) (an := y6)
    (ac := y1) (ad := y4) (wk := t2) (wl := t3) (wm := t5) (wn := t6) (wc := t1) (wd := t4)
    (hF.trans (by abel))
  simp only [r25, r26, r21, r35, r36, r31, r15, r16, r11, r24, r34, r45, r46, r44, det3] at p1
  have p2 := pair_identity_reading hFN hsym (ak := y3) (al := y4) (am := y5) (an := y6)
    (ac := y1) (ad := y2) (wk := t3) (wl := t4) (wm := t5) (wn := t6) (wc := t1) (wd := t2)
    (hF.trans (by abel))
  simp only [r35, r36, r31, r45, r46, r41, r15, r16, r11, r32, r42, r25, r26, r22, det3] at p2
  have p3 := pair_identity_reading hFN hsym (ak := y3) (al := y5) (am := y4) (an := y6)
    (ac := y1) (ad := y2) (wk := t3) (wl := t5) (wm := t4) (wn := t6) (wc := t1) (wd := t2)
    (hF.trans (by abel))
  simp only [r34, r36, r31, r54, r56, r51, r14, r16, r11, r32, r52, r24, r26, r22, det3] at p3
  have p4 := pair_identity_reading hFN hsym (ak := y2) (al := y4) (am := y6) (an := y5)
    (ac := y1) (ad := y3) (wk := t2) (wl := t4) (wm := t6) (wn := t5) (wc := t1) (wd := t3)
    (hF.trans (by abel))
  simp only [r26, r25, r21, r46, r45, r41, r16, r15, r11, r23, r43, r36, r35, r33, det3] at p4
  have p5 := pair_identity_reading hFN hsym (ak := y2) (al := y6) (am := y4) (an := y5)
    (ac := y1) (ad := y3) (wk := t2) (wl := t6) (wm := t4) (wn := t5) (wc := t1) (wd := t3)
    (hF.trans (by abel))
  simp only [r24, r25, r21, r64, r65, r61, r14, r15, r11, r23, r63, r34, r35, r33, det3] at p5
  have p6 := pair_identity_reading hFN hsym (ak := y6) (al := y1) (am := y2) (an := y3)
    (ac := y4) (ad := y5) (wk := t6) (wl := t1) (wm := t2) (wn := t3) (wc := t4) (wd := t5)
    (hF.trans (by abel))
  simp only [r62, r63, r64, r12, r13, r14, r42, r43, r44, r65, r15, r52, r53, r55, det3] at p6
  have p7 := pair_identity_reading hFN hsym (ak := y6) (al := y2) (am := y1) (an := y3)
    (ac := y4) (ad := y5) (wk := t6) (wl := t2) (wm := t1) (wn := t3) (wc := t4) (wd := t5)
    (hF.trans (by abel))
  simp only [r61, r63, r64, r21, r23, r24, r41, r43, r44, r65, r25, r51, r53, r55, det3] at p7
  have p8 := pair_identity_reading hFN hsym (ak := y5) (al := y1) (am := y3) (an := y2)
    (ac := y4) (ad := y6) (wk := t5) (wl := t1) (wm := t3) (wn := t2) (wc := t4) (wd := t6)
    (hF.trans (by abel))
  simp only [r53, r52, r54, r13, r12, r14, r43, r42, r44, r56, r16, r63, r62, r66, det3] at p8
  have p9 := pair_identity_reading hFN hsym (ak := y5) (al := y3) (am := y1) (an := y2)
    (ac := y4) (ad := y6) (wk := t5) (wl := t3) (wm := t1) (wn := t2) (wc := t4) (wd := t6)
    (hF.trans (by abel))
  simp only [r51, r52, r54, r31, r32, r34, r41, r42, r44, r56, r36, r61, r62, r66, det3] at p9
  have p10 := pair_identity_reading hFN hsym (ak := y2) (al := y5) (am := y3) (an := y6)
    (ac := y1) (ad := y4) (wk := t2) (wl := t5) (wm := t3) (wn := t6) (wc := t1) (wd := t4)
    (hF.trans (by abel))
  simp only [r23, r26, r21, r53, r56, r51, r13, r16, r11, r24, r54, r43, r46, r44, det3] at p10
  have p11 := pair_identity_reading hFN hsym (ak := y1) (al := y3) (am := y5) (an := y6)
    (ac := y2) (ad := y4) (wk := t1) (wl := t3) (wm := t5) (wn := t6) (wc := t2) (wd := t4)
    (hF.trans (by abel))
  simp only [r15, r16, r12, r35, r36, r32, r25, r26, r22, r14, r34, r45, r46, r44, det3] at p11
  -- the diagonal equation of the place `h₃`
  have hd : (N *ᵥ y3) ⬝ᵥ (F *ᵥ (N *ᵥ y3)) = (N *ᵥ y3) ⬝ᵥ y3 := by
    rw [mulVec_mulVec, hFN, one_mulVec]
  rw [hF] at hd
  simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dot_atomMatrix_mulVec] at hd
  rw [dotProduct_comm (N *ᵥ y3) y3] at hd
  simp only [r13, r23, r33, r43, r53, r63] at hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1 : ℝ) * p1
  · unfold RelA
    linear_combination 2 * p2
  · unfold RelB
    linear_combination 2 * p3
  · unfold RelA
    linear_combination 2 * p4
  · unfold RelB
    linear_combination 2 * p5
  · unfold RelA
    linear_combination 2 * p6
  · unfold RelB
    linear_combination 2 * p7
  · unfold RelA
    linear_combination 2 * p8
  · unfold RelB
    linear_combination 2 * p9
  · linear_combination 2 * p10
  · linear_combination p11
  · linear_combination (-4 * t3) * hd

/-- **THE TRIANGLE RULE OF THE HEAVY ATOMS WITH NO WEIGHT (CF20, Lemma TR).**  The form `F` is the
gap of three atoms `g₁, g₂, g₃`, with the symmetric right inverse `N` and a negative determinant.
The three numbers `βᵢ = 1 - gᵢᵀ N gᵢ` are positive, and the three pairs have the root step
`βᵢ βⱼ < (gᵢᵀ N gⱼ)²`.  Then the product of the three readings of the pairs is negative.

The proof.  The matrix `F - Σ gᵢ gᵢᵀ` is `-1`.  So `Gtz.Light9.det_three_readings` gives
`-1 = det F · p` with the polynomial
`p = β₁ β₂ β₃ - Σ βᵢ (gⱼᵀ N gₖ)² - 2 (g₁ᵀ N g₂) (g₁ᵀ N g₃) (g₂ᵀ N g₃)`.  Then `p > 0`, and the
three root steps give the sign.  No weight is used.  Real-only. -/
theorem heavy_triangle {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {g1 g2 g3 : Fin 3 → ℝ}
    (hF : F = atomMatrix g1 + atomMatrix g2 + atomMatrix g3 - 1)
    (hβ1 : 0 < 1 - g1 ⬝ᵥ (N *ᵥ g1)) (hβ2 : 0 < 1 - g2 ⬝ᵥ (N *ᵥ g2))
    (hβ3 : 0 < 1 - g3 ⬝ᵥ (N *ᵥ g3))
    (root12 : (1 - g1 ⬝ᵥ (N *ᵥ g1)) * (1 - g2 ⬝ᵥ (N *ᵥ g2)) < (g1 ⬝ᵥ (N *ᵥ g2)) ^ 2)
    (root13 : (1 - g1 ⬝ᵥ (N *ᵥ g1)) * (1 - g3 ⬝ᵥ (N *ᵥ g3)) < (g1 ⬝ᵥ (N *ᵥ g3)) ^ 2)
    (root23 : (1 - g2 ⬝ᵥ (N *ᵥ g2)) * (1 - g3 ⬝ᵥ (N *ᵥ g3)) < (g2 ⬝ᵥ (N *ᵥ g3)) ^ 2) :
    g1 ⬝ᵥ (N *ᵥ g2) * (g1 ⬝ᵥ (N *ᵥ g3)) * (g2 ⬝ᵥ (N *ᵥ g3)) < 0 := by
  have d := det_three_readings hFN hsym g1 g2 g3 (-1) (-1) (-1)
  have e : F + (-1 : ℝ) • atomMatrix g1 + (-1 : ℝ) • atomMatrix g2 + (-1 : ℝ) • atomMatrix g3
      = -(1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hF]
    module
  have hcard : (-1 : ℝ) ^ Fintype.card (Fin 3) = -1 := by
    rw [Fintype.card_fin]
    norm_num
  rw [e, Matrix.det_neg, hcard, det_one] at d
  generalize g1 ⬝ᵥ (N *ᵥ g1) = X1 at *
  generalize g2 ⬝ᵥ (N *ᵥ g2) = X2 at *
  generalize g3 ⬝ᵥ (N *ᵥ g3) = X3 at *
  generalize g1 ⬝ᵥ (N *ᵥ g2) = b at *
  generalize g1 ⬝ᵥ (N *ᵥ g3) = c at *
  generalize g2 ⬝ᵥ (N *ᵥ g3) = e' at *
  have hp : 0 < (1 + -1 * X1) * (1 + -1 * X2) * (1 + -1 * X3)
      - (1 + -1 * X1) * -1 * -1 * e' ^ 2 - (1 + -1 * X2) * -1 * -1 * c ^ 2
      - (1 + -1 * X3) * -1 * -1 * b ^ 2 + 2 * -1 * -1 * -1 * b * c * e' :=
    pos_of_neg_mul_neg hdet (by rw [← d]; norm_num)
  have h1 := mul_pos hβ1 (sub_pos.mpr root23)
  have h2 := mul_pos hβ2 (sub_pos.mpr root13)
  have h3 := mul_pos hβ3 (sub_pos.mpr root12)
  have h4 := mul_pos (mul_pos hβ1 hβ2) hβ3
  nlinarith

/-- **THE SLACK OF A MATCHING TRIPLE IN A GAUGE (the weak form of CF15 (0h) (iii) and CF20 (R3)).**
The form `F` has a negative determinant and the symmetric inverse `N`.  Two pivot atoms and two
light atoms have scale factors with `κ² β = 1` and `μ² τ = 1`, and the scaled cross readings are
`-1, 1, 1, ε`.  The gap `G` of the third pivot atom and the two light atoms is not positive
definite, and `G + a aᵀ` is positive semidefinite for one vector `a`.  Then `det G ≤ 0`
(`Gtz.TightFour.posDef_of_det_pos_of_add_atom`), and the rank-four determinant of the kernel
gives `(K - 1) (Λ - 1) ((K + 1) (Λ + 1) - 2 (1 - ε)) ≥ 0`. -/
theorem matching_slack {F N G : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {hi hj xi xj a : Fin 3 → ℝ} {κi κj μi μj ε : ℝ}
    (hκi : κi * κi * (1 - hi ⬝ᵥ (N *ᵥ hi)) = 1) (hκj : κj * κj * (1 - hj ⬝ᵥ (N *ᵥ hj)) = 1)
    (hμi : μi * μi * (-1 - xi ⬝ᵥ (N *ᵥ xi)) = 1) (hμj : μj * μj * (-1 - xj ⬝ᵥ (N *ᵥ xj)) = 1)
    (e11 : κi * μi * (hi ⬝ᵥ (N *ᵥ xi)) = -1) (e12 : κi * μj * (hi ⬝ᵥ (N *ᵥ xj)) = 1)
    (e21 : κj * μi * (hj ⬝ᵥ (N *ᵥ xi)) = 1) (e22 : κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) = ε)
    (hG : F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj = G)
    (hGsym : Gᵀ = G) (hpsd : (G + atomMatrix a).PosSemidef) (hnot : ¬ G.PosDef) :
    0 ≤ (μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) - 1) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) - 1)
      * ((μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) + 1) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) + 1)
        - 2 * (1 - ε)) := by
  have hβi := Frame.pos_of_scale hκi
  have hβj := Frame.pos_of_scale hκj
  have hτi := Frame.pos_of_scale hμi
  have hτj := Frame.pos_of_scale hμj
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
  have c1 : -(1 - hi ⬝ᵥ (N *ᵥ hi)) * (κi * κi) = -1 := by linear_combination -hκi
  have c2 : -(1 - hj ⬝ᵥ (N *ᵥ hj)) * (κj * κj) = -1 := by linear_combination -hκj
  have c3 : (-1 - xi ⬝ᵥ (N *ᵥ xi)) * (μi * μi) = 1 := by linear_combination hμi
  have c4 : (-1 - xj ⬝ᵥ (N *ᵥ xj)) * (μj * μj) = 1 := by linear_combination hμj
  have em : F + (-(1 - hi ⬝ᵥ (N *ᵥ hi))) • atomMatrix (κi • hi)
        + (-(1 - hj ⬝ᵥ (N *ᵥ hj))) • atomMatrix (κj • hj)
        + (-1 - xi ⬝ᵥ (N *ᵥ xi)) • atomMatrix (μi • xi)
        + (-1 - xj ⬝ᵥ (N *ᵥ xj)) • atomMatrix (μj • xj)
      = F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj := by
    rw [Light9.atomMatrix_smul, Light9.atomMatrix_smul, Light9.atomMatrix_smul,
      Light9.atomMatrix_smul, smul_smul, smul_smul, smul_smul, smul_smul, c1, c2, c3, c4]
    simp only [neg_smul, one_smul]
    abel
  rw [em, hG] at d
  have hdetG : G.det ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    exact hnot (posDef_of_det_pos_of_add_atom hGsym hpsd hc)
  have h := nonneg_of_neg_mul_nonpos hdet (by rw [← d]; exact hdetG)
  exact nonneg_of_mul_nonneg_right h (mul_pos (mul_pos (mul_pos hβi hβj) hτi) hτj)

/-- **THE LINE OF THE WEIGHTS OF A CONFIGURATION IN A GAUGE.**  The six atoms have a Parseval
identity, the gap of the pivot atoms has the symmetric right inverse `N`, and the scale factors
give the cross block `[[1 - 2 m, 1, 1], [1, -1, 1], [1, 1, -1]]` and the entries `Pₖ, Qₖ` of the
two sides.  Then the numbers `θ = 2 (1 - s) β`, `σ = 1 - 2 s` of the pivot atoms and
`θ = -2 r τ`, `σ = 2 r - 1` of the light atoms are on the line of the weights of the type H. -/
theorem frame_line {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 P1 P2 P3 Q1 Q2 Q3 m : ℝ}
    (hFN : lightTripleGap h1 h2 h3 * N = 1) (hsym : Nᵀ = N)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = 1 - 2 * m) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 1) (c21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1)
    (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1) (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1) (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (hP1 : κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) = -P1) (hP2 : κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) = -P2)
    (hP3 : κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) = -P3) (hQ1 : μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) = -Q1)
    (hQ2 : μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) = -Q2) (hQ3 : μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) = -Q3) :
    IsLine P1 P2 P3 Q1 Q2 Q3 m (2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))))
      (2 * ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2)))) (2 * ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3))))
      (2 * (-r1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)))) (2 * (-r2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2))))
      (2 * (-r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)))) (1 - 2 * s1) (1 - 2 * s2) (1 - 2 * s3) (2 * r1 - 1)
      (2 * r2 - 1) (2 * r3 - 1) := by
  have hF : lightTripleGap h1 h2 h3
      = ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) • atomMatrix (κ1 • h1)
        + ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2))) • atomMatrix (κ2 • h2)
        + ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3))) • atomMatrix (κ3 • h3)
        + (-r1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1))) • atomMatrix (μ1 • x1)
        + (-r2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2))) • atomMatrix (μ2 • x2)
        + (-r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3))) • atomMatrix (μ3 • x3) := by
    rw [gap_eq_of_parseval hpars, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul,
      Frame.smul_atom_scale hκ1, Frame.smul_atom_scale hκ2, Frame.smul_atom_scale hκ3,
      Frame.smul_atom_scale hμ1, Frame.smul_atom_scale hμ2, Frame.smul_atom_scale hμ3]
  exact isLine_of_frame hFN hsym hF (smul_reading N κ1 κ1 h1 h1) (smul_reading N κ2 κ2 h2 h2)
    (smul_reading N κ3 κ3 h3 h3) (smul_reading N μ1 μ1 x1 x1) (smul_reading N μ2 μ2 x2 x2)
    (smul_reading N μ3 μ3 x3 x3) ((smul_reading N κ1 κ2 h1 h2).trans hP3)
    ((smul_reading N κ1 κ3 h1 h3).trans hP2) ((smul_reading N κ2 κ3 h2 h3).trans hP1)
    ((smul_reading N μ1 μ2 x1 x2).trans hQ3) ((smul_reading N μ1 μ3 x1 x3).trans hQ2)
    ((smul_reading N μ2 μ3 x2 x3).trans hQ1) ((smul_reading N κ1 μ1 h1 x1).trans c11)
    ((smul_reading N κ1 μ2 h1 x2).trans c12) ((smul_reading N κ1 μ3 h1 x3).trans c13)
    ((smul_reading N κ2 μ1 h2 x1).trans c21) ((smul_reading N κ2 μ2 h2 x2).trans c22)
    ((smul_reading N κ2 μ3 h2 x3).trans c23) ((smul_reading N κ3 μ1 h3 x1).trans c31)
    ((smul_reading N κ3 μ2 h3 x2).trans c32) ((smul_reading N κ3 μ3 h3 x3).trans c33)
    rfl rfl rfl rfl rfl rfl
    (by linear_combination (-(2 * (1 - s1) * (h1 ⬝ᵥ (N *ᵥ h1)))) * hκ1)
    (by linear_combination (-(2 * (1 - s2) * (h2 ⬝ᵥ (N *ᵥ h2)))) * hκ2)
    (by linear_combination (-(2 * (1 - s3) * (h3 ⬝ᵥ (N *ᵥ h3)))) * hκ3)
    (by linear_combination (2 * r1 * (x1 ⬝ᵥ (N *ᵥ x1))) * hμ1)
    (by linear_combination (2 * r2 * (x2 ⬝ᵥ (N *ᵥ x2))) * hμ2)
    (by linear_combination (2 * r3 * (x3 ⬝ᵥ (N *ᵥ x3))) * hμ3)

/-! ## Theorem K10 in the pivot form -/

/-- **THE THREE MATCHING TRIPLES IN THE GAUGE (CF20 steps 2 and 3).**  The scale factors give the
cross block `[[1 - 2 m, 1, 1], [1, -1, 1], [1, 1, -1]]`, and `Pₖ, Qₖ` are the entries of the two
sides.  The reading at the free place has a square above `β₁ τ₁`, the matching triples
`h₁ x₂ x₃` and `h₂ x₁ x₃` are tight, the gap of `h₃ x₁ x₂` is not positive definite, and the gap
of `h₁ h₃ x₁` is positive semidefinite.  Then each entry has a square above one,
`(P₁ - 1) (Q₁ - 1) = 4`, `(P₂ - 1) (Q₂ - 1) = 4 m`, the third index has the weak relation, and
`(1 - 2 m)² > 1`. -/
theorem gauge_matching {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {κ1 κ2 κ3 μ1 μ2 μ3 P1 P2 P3 Q1 Q2 Q3 m : ℝ} (b : TwinBase h1 h2 h3 x1 x2 x3 N)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = 1 - 2 * m)
    (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1) (c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1) (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1)
    (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1) (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1)
    (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1) (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (hP1 : P1 = -(κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)))) (hP2 : P2 = -(κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3))))
    (hP3 : P3 = -(κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)))) (hQ1 : Q1 = -(μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3))))
    (hQ2 : Q2 = -(μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)))) (hQ3 : Q3 = -(μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2))))
    (hfree : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) < (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2)
    (m1 : IsTightGap (lightTripleGap h1 x2 x3)) (m2 : IsTightGap (lightTripleGap h2 x1 x3))
    (t131 : (lightTripleGap h1 h3 x1).PosSemidef)
    (hm3 : ¬ (lightTripleGap h3 x1 x2).PosDef) :
    1 < P1 ^ 2 ∧ 1 < P2 ^ 2 ∧ 1 < P3 ^ 2 ∧ 1 < Q1 ^ 2 ∧ 1 < Q2 ^ 2 ∧ 1 < Q3 ^ 2
      ∧ (P1 - 1) * (Q1 - 1) = 4 ∧ (P2 - 1) * (Q2 - 1) = 4 * m
      ∧ 0 ≤ (P3 + 1) * (Q3 + 1) * ((P3 - 1) * (Q3 - 1) - 4 * m) ∧ 1 < (1 - 2 * m) ^ 2 := by
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm b.hsym p q
  have hκ1ne := Frame.ne_zero_of_scale hκ1
  have hκ2ne := Frame.ne_zero_of_scale hκ2
  have hμ1ne := Frame.ne_zero_of_scale hμ1
  have hμ2ne := Frame.ne_zero_of_scale hμ2
  have hτ1 := Frame.pos_of_scale hμ1
  have hτ2 := Frame.pos_of_scale hμ2
  have hf : 1 < (1 - 2 * m) ^ 2 := by
    rw [← c11]
    exact one_lt_sq_scaled hκ1 hμ1 hκ1ne hμ1ne hfree
  -- the two tight matching triples
  have d1 : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
    exact m1.2
  have d2 : (lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x3
      + atomMatrix x1).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x3
      + atomMatrix x1 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
    exact m2.2
  obtain ⟨hl1, hk1, g1⟩ := matching_relation b.hFN b.hsym b.hdet.ne hκ2 hκ3 hμ2 hμ3 c22 c23 c32
    c33 b.root23 b.rev23 d1
  obtain ⟨hl2, hk2, g2⟩ := matching_relation b.hFN b.hsym b.hdet.ne hκ3 hκ1 hμ3 hμ1 c33 c31 c13
    c11 b.root31 b.rev31 d2
  rw [sw x3 x1, sw h3 h1] at g2
  rw [sw h3 h1] at hl2
  rw [sw x3 x1] at hk2
  -- the third matching triple
  have g3 := matching_slack b.hFN b.hsym b.hdet (a := h1) hκ2 hκ1 hμ2 hμ1 c22 c21 c12 c11
    (show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x1 = lightTripleGap h3 x1 x2 by simp only [lightTripleGap]; abel)
    (gap_transpose h3 x1 x2)
    (by
      have e : lightTripleGap h3 x1 x2 + atomMatrix h1
          = lightTripleGap h1 h3 x1 + atomMatrix x2 := by
        simp only [lightTripleGap]
        abel
      rw [e]
      exact t131.add (posSemidef_atomMatrix x2))
    hm3
  have hl3 : 1 < (κ2 * κ1 * (h2 ⬝ᵥ (N *ᵥ h1))) ^ 2 :=
    one_lt_sq_scaled hκ2 hκ1 hκ2ne hκ1ne b.root21
  have hk3 : 1 < (μ2 * μ1 * (x2 ⬝ᵥ (N *ᵥ x1))) ^ 2 :=
    one_lt_sq_scaled hμ2 hμ1 hμ2ne hμ1ne (prod_lt_of_rev rfl rfl hτ2 hτ1 b.rev21)
  rw [sw x2 x1, sw h2 h1] at g3
  rw [sw h2 h1] at hl3
  rw [sw x2 x1] at hk3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hf⟩
  · have e : P1 ^ 2 = (κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3))) ^ 2 := by
      rw [hP1]
      ring
    rw [e]
    exact hl1
  · have e : P2 ^ 2 = (κ3 * κ1 * (h1 ⬝ᵥ (N *ᵥ h3))) ^ 2 := by
      rw [hP2]
      ring
    rw [e]
    exact hl2
  · have e : P3 ^ 2 = (κ2 * κ1 * (h1 ⬝ᵥ (N *ᵥ h2))) ^ 2 := by
      rw [hP3]
      ring
    rw [e]
    exact hl3
  · have e : Q1 ^ 2 = (μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3))) ^ 2 := by
      rw [hQ1]
      ring
    rw [e]
    exact hk1
  · have e : Q2 ^ 2 = (μ3 * μ1 * (x1 ⬝ᵥ (N *ᵥ x3))) ^ 2 := by
      rw [hQ2]
      ring
    rw [e]
    exact hk2
  · have e : Q3 ^ 2 = (μ2 * μ1 * (x1 ⬝ᵥ (N *ᵥ x2))) ^ 2 := by
      rw [hQ3]
      ring
    rw [e]
    exact hk3
  · rw [hP1, hQ1]
    linear_combination g1
  · rw [hP2, hQ2]
    linear_combination g2
  · rw [hP3, hQ3]
    convert g3 using 1
    ring

/-- **THE TWO TRIANGLE RULES IN THE GAUGE (CF20 step 3: Lemma TR and the cone step).**  The entries
of the two sides have `P₁ P₂ P₃ > 0` and `Q₁ Q₂ Q₃ > 0`.  No weight is used. -/
theorem gauge_triangles {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {κ1 κ2 κ3 μ1 μ2 μ3 P1 P2 P3 Q1 Q2 Q3 : ℝ} (b : TwinBase h1 h2 h3 x1 x2 x3 N)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (hP1 : P1 = -(κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)))) (hP2 : P2 = -(κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3))))
    (hP3 : P3 = -(κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)))) (hQ1 : Q1 = -(μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3))))
    (hQ2 : Q2 = -(μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)))) (hQ3 : Q3 = -(μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)))) :
    0 < P1 * P2 * P3 ∧ 0 < Q1 * Q2 * Q3 := by
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm b.hsym p q
  have hβ1 := Frame.pos_of_scale hκ1
  have hτ1 := Frame.pos_of_scale hμ1
  have hτ2 := Frame.pos_of_scale hμ2
  have hτ3 := Frame.pos_of_scale hμ3
  have hTR := heavy_triangle b.hFN b.hsym b.hdet (g1 := h2) (g2 := h3) (g3 := h1)
    (by simp only [lightTripleGap]; abel) b.hβ2 b.hβ3 hβ1 b.root23 b.root21 b.root31
  rw [sw h2 h1, sw h3 h1] at hTR
  have hκ : κ1 * κ2 * κ3 ≠ 0 := mul_ne_zero (mul_ne_zero (Frame.ne_zero_of_scale hκ1)
    (Frame.ne_zero_of_scale hκ2)) (Frame.ne_zero_of_scale hκ3)
  have hdetN : N.det < 0 := by
    have h := congrArg Matrix.det b.hFN
    rw [det_mul, det_one] at h
    by_contra hc
    rw [not_lt] at hc
    linarith only [h, mul_nonneg (neg_nonneg.mpr b.hdet.le) hc]
  have hcone := light_cone b.hsym hdetN (y1 := x2) (y2 := x3) (y3 := x1)
    (by linarith only [hτ2]) (by linarith only [hτ3]) (by linarith only [hτ1]) b.rev23 b.rev21
    b.rev31
  rw [sw x2 x1, sw x3 x1] at hcone
  have hμ : μ1 * μ2 * μ3 ≠ 0 := mul_ne_zero (mul_ne_zero (Frame.ne_zero_of_scale hμ1)
    (Frame.ne_zero_of_scale hμ2)) (Frame.ne_zero_of_scale hμ3)
  constructor
  · have e : P1 * P2 * P3 = (κ1 * κ2 * κ3) * (κ1 * κ2 * κ3)
        * (-(h2 ⬝ᵥ (N *ᵥ h3) * (h1 ⬝ᵥ (N *ᵥ h2)) * (h1 ⬝ᵥ (N *ᵥ h3)))) := by
      rw [hP1, hP2, hP3]
      ring
    rw [e]
    exact mul_pos (mul_self_pos.mpr hκ) (by linarith only [hTR])
  · have e : Q1 * Q2 * Q3 = (μ1 * μ2 * μ3) * (μ1 * μ2 * μ3)
        * (-(x2 ⬝ᵥ (N *ᵥ x3) * (x1 ⬝ᵥ (N *ᵥ x2)) * (x1 ⬝ᵥ (N *ᵥ x3)))) := by
      rw [hQ1, hQ2, hQ3]
      ring
    rw [e]
    exact mul_pos (mul_self_pos.mpr hμ) (by linarith only [hcone])

/-- **THEOREM K10 AFTER THE GAUGE (CF20 steps 3 to 7).**  The readings of the six atoms are known,
and the scale factors `κᵢ, μⱼ` give the cross block `[[f, 1, 1], [1, -1, 1], [1, 1, -1]]`.  The
reading at the free place `(1, 1)` has a square above `β₁ τ₁`.  The matching triples `h₁ x₂ x₃`
and `h₂ x₁ x₃` are tight, the gap of the matching triple `h₃ x₁ x₂` is not positive definite,
and the gap of `h₁ h₃ x₁` is positive semidefinite.  The weights have `s₁ < 1`, `s₂ < 1` and
`r₁ > 0`.  Then the weight sum is above one.

The proof.  The three matching triples give `A₁ B₁ = 1`, `A₂ B₂ = m` and the weak relation of
the third index (`gauge_matching`).  The two triangle rules (`gauge_triangles`) and the
relations (H-I), (H-12) give the sheet with positive entries (`sheet`).  Then Theorem F
(`gap_pos`) and the line of the weights (`IsLine.lt_four`) give `W > 1`. -/
theorem one_lt_sum_of_gauge {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hs2 : s2 < 1) (hr1 : 0 < r1) (b : TwinBase h1 h2 h3 x1 x2 x3 N)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1) (c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1) (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1)
    (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1) (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1)
    (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1) (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (hfree : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) < (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2)
    (m1 : IsTightGap (lightTripleGap h1 x2 x3)) (m2 : IsTightGap (lightTripleGap h2 x1 x3))
    (t131 : (lightTripleGap h1 h3 x1).PosSemidef)
    (hm3 : ¬ (lightTripleGap h3 x1 x2).PosDef) :
    1 < s1 + s2 + s3 + r1 + r2 + r3 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (1 - κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1))) / 2 := ⟨_, rfl⟩
  have c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = 1 - 2 * m := by
    rw [hm]
    ring
  obtain ⟨P1, hP1⟩ : ∃ P : ℝ, P = -(κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3))) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : ℝ, P = -(κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3))) := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ P : ℝ, P = -(κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2))) := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q : ℝ, Q = -(μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3))) := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q : ℝ, Q = -(μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3))) := ⟨_, rfl⟩
  obtain ⟨Q3, hQ3⟩ : ∃ Q : ℝ, Q = -(μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2))) := ⟨_, rfl⟩
  obtain ⟨hP1s, hP2s, hP3s, hQ1s, hQ2s, hQ3s, R1, R2, R3, hf⟩ := gauge_matching b hκ1 hκ2 hκ3 hμ1
    hμ2 hμ3 c11 c12 c13 c21 c22 c23 c31 c32 c33 hP1 hP2 hP3 hQ1 hQ2 hQ3 hfree m1 m2 t131 hm3
  obtain ⟨hPp, hQp⟩ := gauge_triangles b hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 hP1 hP2 hP3 hQ1 hQ2 hQ3
  -- the line of the weights
  have hL := frame_line (P1 := P1) (P2 := P2) (P3 := P3) (Q1 := Q1) (Q2 := Q2) (Q3 := Q3)
    b.hFN b.hsym hpars hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 c11 c12 c13 c21 c22 c23 c31 c32 c33
    (by rw [hP1]; ring) (by rw [hP2]; ring) (by rw [hP3]; ring) (by rw [hQ1]; ring)
    (by rw [hQ2]; ring) (by rw [hQ3]; ring)
  have hθ1 : 0 < 2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs1) (Frame.pos_of_scale hκ1))
  have hθ2 : 0 < 2 * ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs2) b.hβ2)
  have hθ4 : 2 * (-r1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1))) < 0 := by
    have h := mul_pos hr1 (Frame.pos_of_scale hμ1)
    linarith only [h]
  -- the sheet
  obtain ⟨a1, b1, a2, b2, a3, b3, hm1, hslack⟩ := sheet hP1s hP2s hP3s hQ1s hQ2s hQ3s R1 R2 R3 hf
    hPp hQp hL.i1 (elim_pair hL.i2 hL.i3) hθ1 hθ2 hθ4
  -- Theorem F and the weight sum
  have hgap := gap_pos b1 b2 a3 b3 hm1.le R1 R2 hslack
  have hg : 0 < P1 * Q1 - 1 := by
    linarith only [mul_pos (sub_pos.mpr a1) (sub_pos.mpr b1), a1, b1]
  have hlt := hL.lt_four hg (by linarith only [b2, b3]) (by linarith only [a2, a3]) hθ1 hgap
  linarith only [hlt]

/-- **THEOREM K10 IN THE PIVOT FORM (PS1 section 2, CF20 section 2).**  Three pivot atoms
`h₁, h₂, h₃` and three light atoms `x₁, x₂, x₃` have a Parseval identity with the weights
`s₁ < 1` of `h₁`, `s₂ < 1` of `h₂` and `r₁ > 0` of `x₁`, and no nonzero quadric is zero at the
six atoms.  The eight triples of two pivot atoms and one light atom other than `h₂ h₃ x₁` are
tight, and the two matching triples `h₁ x₂ x₃` and `h₂ x₁ x₃` are tight.  The gaps of
`h₁ h₂ h₃` and `h₂ h₃ x₁` are not positive semidefinite, and the gap of the matching triple
`h₃ x₁ x₂` is not positive definite.  Then the weight sum is above one.  There is no hypothesis
on the light triple `x₁ x₂ x₃`.

The proof.  The steps before the gauge are the steps of `Gtz.Pivot.false_of_twinEleven_pivot`:
the readings (`Gtz.Pivot.exists_twinBase`), the type of two columns (`Gtz.Pivot.same_type`), the
basis (`Gtz.Pivot.false_of_coplanar`), the twin case (`Gtz.Pivot.false_of_twin`).  They use no
hypothesis on the triples `x₁ x₂ x₃` and `h₃ x₁ x₂`.  Then `one_lt_sum_of_gauge`.  Real-only. -/
theorem one_lt_sum_of_tenK_pivot {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hs2 : s2 < 1) (hr1 : 0 < r1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx2 : 1 < x2 ⬝ᵥ x2) (hx3 : 1 < x3 ⬝ᵥ x3)
    (hc23 : h2 ⨯₃ h3 ≠ 0) (hcx : x2 ⨯₃ x3 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t131 : IsTightGap (lightTripleGap h1 h3 x1))
    (t132 : IsTightGap (lightTripleGap h1 h3 x2)) (t133 : IsTightGap (lightTripleGap h1 h3 x3))
    (t232 : IsTightGap (lightTripleGap h2 h3 x2)) (t233 : IsTightGap (lightTripleGap h2 h3 x3))
    (m1 : IsTightGap (lightTripleGap h1 x2 x3)) (m2 : IsTightGap (lightTripleGap h2 x1 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hfree : ¬ (lightTripleGap h2 h3 x1).PosSemidef)
    (hm3 : ¬ (lightTripleGap h3 x1 x2).PosDef) :
    1 < s1 + s2 + s3 + r1 + r2 + r3 := by
  obtain ⟨N, b⟩ := exists_twinBase (x1 := x1) hh1 hh2 hh3 t121 t122 t123 t131 t132 t133 t232
    t233 m1 hH
  obtain ⟨hτ2, hτ3⟩ := b.tau_pos hc23 hx2 hx3
  have d1 : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
    exact m1.2
  -- the columns of `x₂` and `x₃` have one type
  have hsame := same_type b.hFN b.hsym b.hdet.ne b.hβ2 b.hβ3 hτ2 hτ3 b.q22 b.q23 b.q32 b.q33
    b.root23 b.rev23 d1
  have n22 : h2 ⬝ᵥ (N *ᵥ x2) ≠ 0 := by
    intro h
    have hp := mul_pos b.hβ2 hτ2
    rw [← b.q22, h] at hp
    norm_num at hp
  -- the pivot atoms are a basis
  have hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0 := fun hdep =>
    false_of_coplanar b.hFN b.hNF hdep hc23 hcx hpars hr1.ne' hquad n22 hsame
  -- the twin case is not possible
  have hB : h3 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x1)) ≠ h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x1)) := by
    intro hA
    exact false_of_twin b.hFN b.hsym hc23 hpars hs1.ne hquad (c2 := h3 ⬝ᵥ (N *ᵥ x2))
      (c3 := -(h2 ⬝ᵥ (N *ᵥ x2))) (Or.inr (neg_ne_zero.mpr n22)) (by linear_combination hA)
      (by ring) (by linear_combination -hsame)
  -- the number `τ₁` is positive, and the column of `x₁` has the other type
  have hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1) := by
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
      exact hB (by rw [z2, z3]; ring)
    · exact h
  have R2 : h3 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x1))
      = -(h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x1))) :=
    eq_neg_of_sq_eq_of_ne (cross_sq_eq b.q32 b.q21 b.q22 b.q31) hB
  -- the row of `h₁` has the other type in the columns of `x₂` and `x₃`
  have hne3 := row_not_proportional b.hFN hbasis hcx n22 hsame
  have hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) := by
    rcases lt_trichotomy (1 - h1 ⬝ᵥ (N *ᵥ h1)) 0 with h | h | h
    · exfalso
      have hp := mul_neg_of_neg_of_pos h hτ2
      rw [← b.q12] at hp
      exact absurd hp (not_lt.mpr (sq_nonneg _))
    · exfalso
      have e2 := b.q12
      have e3 := b.q13
      rw [h, zero_mul] at e2 e3
      have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
      exact hne3 (by rw [z2, z3]; ring)
    · exact h
  have R3 : h1 ⬝ᵥ (N *ᵥ x3) * (h2 ⬝ᵥ (N *ᵥ x2))
      = -(h1 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x3))) := by
    have h := eq_neg_of_sq_eq_of_ne (cross_sq_eq b.q13 b.q22 b.q23 b.q12)
      (fun h => hne3 (h.trans (mul_comm _ _)))
    linear_combination h
  -- the free place: the reading has a square above `β₁ τ₁`
  have hfree' : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) < (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 := by
    have hd := N1037.det_sub_add_atom b.hFN b.hsym h1 x1
    rw [gap_replace_first] at hd
    have hneg := (not_posSemidef_iff_det_neg_of_covered t232
      (isTightGap_of_eq t121 (show lightTripleGap h1 h2 x1 = lightTripleGap h2 x1 h1 by
        simp only [lightTripleGap]; abel))
      (isTightGap_of_eq t131 (show lightTripleGap h1 h3 x1 = lightTripleGap h3 x1 h1 by
        simp only [lightTripleGap]; abel))).mp hfree
    rw [hd] at hneg
    have hp := pos_of_neg_mul_neg b.hdet hneg
    nlinarith
  -- the gauge: the cross block `[[f, 1, 1], [1, -1, 1], [1, 1, -1]]`
  obtain ⟨κ2, κ1, κ3, μ2, μ1, μ3, hκ2, hκ1, hκ3, hμ2, hμ1, hμ3, c22, c21, c23, c12, c32⟩ :=
    exists_gauge b.hβ2 hβ1 b.hβ3 hτ2 hτ1 hτ3 b.q22 b.q21 b.q23 b.q12 b.q32
  have c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1 := by
    linear_combination (-(κ2 * κ3 * μ2 * μ3)) * hsame + (κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3))) * c22
      - (κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2))) * c23 - c32
  have c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1 := by
    linear_combination (-(κ2 * κ3 * μ1 * μ2)) * R2 + (κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1))) * c32 + c21
      + (κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1))) * c22
  have c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 1 := by
    linear_combination (-(κ1 * κ2 * μ2 * μ3)) * R3 + (κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3))) * c22
      + (κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3))) * c12 + c23
  exact one_lt_sum_of_gauge hpars hs1 hs2 hr1 b hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 c12 c13 c21 c22 c23 c31
    c32 c33 hfree' m1 m2 t131.1 hm3

end TenK

open TenK Pivot Light9 LightAtom TightFour in
/-- **THEOREM K10 (PS1 section 2, CF20 section 2), the form with six labels.**  Six vectors
`a 0, …, a 5` of `ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1` with `s 0 < 1`,
`s 2 < 1` and `s 5 > 0`, each vector has a square norm above one, and the six atom matrices are
linearly independent.  The ten triples `123 124 125 134 136 145 156 235 236 345` of the labels
`1 … 6` are tight (the vector `a i` has the label `i + 1`).  The gaps of the triples `135` and
`356` are not positive semidefinite, and the gap of the triple `456` is not positive definite.
Then the weight sum is above one.  There is no hypothesis on the triple `246`, and no
hypothesis on the three other weights.  Real-only. -/
theorem one_lt_sum_of_tenK {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs1 : s 0 < 1) (hs3 : s 2 < 1) (hs6 : 0 < s 5) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (h123 : IsTightGap (lightTripleGap (a 0) (a 1) (a 2)))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h125 : IsTightGap (lightTripleGap (a 0) (a 1) (a 4)))
    (h134 : IsTightGap (lightTripleGap (a 0) (a 2) (a 3)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h145 : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (h156 : IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (h235 : IsTightGap (lightTripleGap (a 1) (a 2) (a 4)))
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h135 : ¬ (lightTripleGap (a 0) (a 2) (a 4)).PosSemidef)
    (h356 : ¬ (lightTripleGap (a 2) (a 4) (a 5)).PosSemidef)
    (h456 : ¬ (lightTripleGap (a 3) (a 4) (a 5)).PosDef) : 1 < ∑ c, s c := by
  have hne : ∀ c, a c ≠ 0 := fun c h0 => by
    have h := hheavy c
    rw [h0, dotProduct_zero] at h
    linarith
  have hpars' : s 0 • atomMatrix (a 0) + s 2 • atomMatrix (a 2) + s 4 • atomMatrix (a 4)
      + s 5 • atomMatrix (a 5) + s 3 • atomMatrix (a 3) + s 1 • atomMatrix (a 1) = 1 := by
    rw [← hpars, Fin.sum_univ_six]
    abel
  have hm3 : ¬ (lightTripleGap (a 4) (a 5) (a 3)).PosDef := by
    rw [show lightTripleGap (a 4) (a 5) (a 3) = lightTripleGap (a 3) (a 4) (a 5) by
      simp only [lightTripleGap]; abel]
    exact h456
  have h := one_lt_sum_of_tenK_pivot hpars' hs1 hs3 hs6 (hheavy 0) (hheavy 2) (hheavy 4)
    (hheavy 3) (hheavy 1)
    (cross_ne_zero_of_not_parallel (hne 2)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 2) (d := 4) (by decide) ρ))
    (cross_ne_zero_of_not_parallel (hne 3)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 3) (d := 1) (by decide) ρ))
    (fun S hS q0 q2 q4 q5 q3 q1 => no_common_quadric_of_linearIndependent hindep hS (fun c => by
      fin_cases c
      exacts [q0, q1, q2, q3, q4, q5]))
    h136 h134
    (isTightGap_of_eq h123 (show lightTripleGap (a 0) (a 1) (a 2)
      = lightTripleGap (a 0) (a 2) (a 1) by simp only [lightTripleGap]; abel))
    h156
    (isTightGap_of_eq h145 (show lightTripleGap (a 0) (a 3) (a 4)
      = lightTripleGap (a 0) (a 4) (a 3) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h125 (show lightTripleGap (a 0) (a 1) (a 4)
      = lightTripleGap (a 0) (a 4) (a 1) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h345 (show lightTripleGap (a 2) (a 3) (a 4)
      = lightTripleGap (a 2) (a 4) (a 3) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h235 (show lightTripleGap (a 1) (a 2) (a 4)
      = lightTripleGap (a 2) (a 4) (a 1) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h124 (show lightTripleGap (a 0) (a 1) (a 3)
      = lightTripleGap (a 0) (a 3) (a 1) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h236 (show lightTripleGap (a 1) (a 2) (a 5)
      = lightTripleGap (a 2) (a 5) (a 1) by simp only [lightTripleGap]; abel))
    h135 h356 hm3
  rw [Fin.sum_univ_six]
  linarith

/-! ## The crux form -/

/-- A configuration of Theorem K10 in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the ten triples `123 124 125 134 136 145 156 235 236 345` of the labels in the
family.  The pivot labels are `b₁, b₃, b₅`, and the label `b₆` is the partner of `b₁`.  The
triples `b₁ b₃ b₅`, `b₃ b₅ b₆` and `b₄ b₅ b₆` are free, and the triple `b₂ b₄ b₆` also. -/
def IsTenKConfiguration (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₃} ∈ family ∧ {b₁, b₂, b₄} ∈ family ∧ {b₁, b₂, b₅} ∈ family ∧
    {b₁, b₃, b₄} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧
    {b₁, b₅, b₆} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₃, b₄, b₅} ∈ family

open Pivot in
/-- The ten triples of Theorem K10 and the triple `b₃ b₅ b₆` are a LIGHT9 configuration with the
heavy labels `b₁, b₃, b₅`. -/
theorem IsTenKConfiguration.isLight9 {family : Finset (Finset (Fin 6))}
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (h : IsTenKConfiguration family b₁ b₂ b₃ b₄ b₅ b₆)
    (h356 : {b₃, b₅, b₆} ∈ family) : IsLight9Configuration family b₁ b₂ b₃ b₅ b₄ b₆ := by
  obtain ⟨hinj, m123, -, m125, m134, m136, m145, m156, m235, -, m345⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d12 d13 d15 d14 d16 d23 d25 d24 d26 d35 d34 d36
    d45.symm d56 d46, m123, m125, m235, m134, ?_, ?_, m136, m156, h356⟩
  · rw [triple_swap]
    exact m145
  · rw [triple_swap]
    exact m345

open Pivot in
/-- The ten triples of Theorem K10 and the triple `b₄ b₅ b₆` are a configuration of the class
88702 with the pivot labels `b₁, b₃, b₅` and the light labels `b₆, b₄, b₂`. -/
theorem IsTenKConfiguration.isTwinEleven {family : Finset (Finset (Fin 6))}
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (h : IsTenKConfiguration family b₁ b₂ b₃ b₄ b₅ b₆)
    (h456 : {b₄, b₅, b₆} ∈ family) : IsTwinElevenConfiguration family b₁ b₃ b₅ b₆ b₄ b₂ := by
  obtain ⟨hinj, m123, m124, m125, m134, m136, m145, m156, m235, m236, m345⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d13 d15 d16 d14 d12 d35 d36 d34 d23.symm d56
    d45.symm d25.symm d46.symm d26.symm d24.symm, m136, m134, ?_, m156, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [triple_swap]
    exact m123
  · rw [triple_swap]
    exact m145
  · rw [triple_swap]
    exact m125
  · rw [triple_swap]
    exact m124
  · rw [triple_swap]
    exact m345
  · rw [triple_rot']
    exact m235
  · rw [triple_rot']
    exact m236
  · rw [triple_rot']
    exact h456

open Pivot Light9 LightAtom TightFour in
/-- **NO CRUX HAS A CONFIGURATION OF THEOREM K10 IN ITS ARGMAX FAMILY (THEOREM K10 of PS1, the crux
form).**  Six distinct labels `b₁, …, b₆` do not have the ten triples
`123 124 125 134 136 145 156 235 236 345` in the argmax family of a crux.  The family can hold
more triples.

The proof.  If the triple `b₃ b₅ b₆` is in the family, the labels are a LIGHT9 configuration,
against `Gtz.SixThreeCrux.false_of_light9_mem_chartArgmaxFamily`.  If the triple `b₄ b₅ b₆` is
in the family, the labels are a configuration of the class 88702, against
`Gtz.SixThreeCrux.false_of_twinEleven_mem_chartArgmaxFamily`.  If the triple `b₁ b₃ b₅` is in
the family, the labels `b₁, b₂, b₃, b₅` are a tight four-set, against
`Gtz.SixThreeCrux.false_of_isTightFourSet`.  If not, the gaps of the scaled atoms of the three
triples are not positive semidefinite, each weight `t_c + v` is in `(0, 1)`, and
`Gtz.one_lt_sum_of_tenK` gives a weight sum above one.  But the weight sum of a crux is
`1 + 6 v < 1`.  Real-only. -/
theorem SixThreeCrux.false_of_tenK_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsTenKConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  by_cases h356 : ({b₃, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_light9_mem_chartArgmaxFamily (hconfig.isLight9 h356)
  by_cases h456 : ({b₄, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_twinEleven_mem_chartArgmaxFamily (hconfig.isTwinEleven h456)
  obtain ⟨hinj, m123, m124, m125, m134, m136, m145, m156, m235, m236, m345⟩ := hconfig
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  by_cases h135 : ({b₁, b₃, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d12, d13, d15, d23, d25, d35, m123, m125, h135, m235⟩
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hvneg := crux.hasNegativeChartValue
  have hlt : ∀ c, crux.design.weight c
      + chartObjective (chartPointOfDesign crux.design) < 1 := by
    intro c
    have h1 : crux.design.weight c ≤ ∑ c', crux.design.weight c' :=
      Finset.single_le_sum (fun i _ => (crux.design.weight_pos i).le) (Finset.mem_univ c)
    rw [crux.design.weight_sum_one] at h1
    linarith
  have hP := crux.sum_smul_atomMatrix_cruxScaledAtom
  rw [sum_six_labels hinj] at hP
  have hW := crux.sum_weight_add_value
  rw [sum_six_labels hinj] at hW
  have hpars : ∑ i : Fin 6,
      (fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
        + chartObjective (chartPointOfDesign crux.design)) i
      • atomMatrix ((fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i)) i)
      = 1 := by
    rw [Fin.sum_univ_six]
    exact hP
  have h := one_lt_sum_of_tenK
    (a := fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i))
    (s := fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
      + chartObjective (chartPointOfDesign crux.design))
    (hlt b₁) (hlt b₃) (crux.weight_add_value_pos hdata b₆) hpars
    (fun i => crux.one_lt_cruxScaledAtom_dot _)
    (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj)
    (crux.isTightGap_cruxScaledAtom d12 d13 d23 m123)
    (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
    (crux.isTightGap_cruxScaledAtom d12 d15 d25 m125)
    (crux.isTightGap_cruxScaledAtom d13 d14 d34 m134)
    (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136)
    (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145)
    (crux.isTightGap_cruxScaledAtom d15 d16 d56 m156)
    (crux.isTightGap_cruxScaledAtom d23 d25 d35 m235)
    (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
    (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d13 d15 d35 h135)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d35 d36 d56 h356)
    (fun hpd => crux.not_posSemidef_cruxScaledGap_of_notMem d45 d46 d56 h456 hpd.posSemidef)
  rw [Fin.sum_univ_six] at h
  have h' : 1 < 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
    rw [← hW]
    exact h
  linarith

/-- A configuration of the class with the mask 88791 in a family of triples of `Fin 6`: the ten
triples of Theorem K10 and the light triple `b₂ b₄ b₆`.  In the labels `1 … 6` the family is
`123 124 125 134 136 145 156 235 236 246 345`. -/
def IsClass88791Configuration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  IsTenKConfiguration family b₁ b₂ b₃ b₄ b₅ b₆ ∧ {b₂, b₄, b₆} ∈ family

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 88791 IN ITS ARGMAX FAMILY (Theorem K11 of CF20, the
crux form).**  The proof does not use the light triple `b₂ b₄ b₆`. -/
theorem SixThreeCrux.false_of_class88791_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsClass88791Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_tenK_mem_chartArgmaxFamily hconfig.1

/-- A configuration of the class with the mask 13694 in a family of triples of `Fin 6`, in the
labels of the list of the classes: six distinct labels `c₁, …, c₆` and the ten triples
`124 125 126 134 135 136 146 234 236 245` of the labels in the family. -/
def IsClass13694Configuration (family : Finset (Finset (Fin 6)))
    (c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6) : Prop :=
  Function.Injective ![c₁, c₂, c₃, c₄, c₅, c₆] ∧
    {c₁, c₂, c₄} ∈ family ∧ {c₁, c₂, c₅} ∈ family ∧ {c₁, c₂, c₆} ∈ family ∧
    {c₁, c₃, c₄} ∈ family ∧ {c₁, c₃, c₅} ∈ family ∧ {c₁, c₃, c₆} ∈ family ∧
    {c₁, c₄, c₆} ∈ family ∧ {c₂, c₃, c₄} ∈ family ∧ {c₂, c₃, c₆} ∈ family ∧
    {c₂, c₄, c₅} ∈ family

open Pivot in
/-- The ten triples of the class 13694 are a configuration of Theorem K10 with the labels
`c₁, c₄, c₂, c₆, c₃, c₅` (the map `1 → 1, 2 → 4, 3 → 2, 4 → 6, 5 → 3, 6 → 5` of PS1 2.7). -/
theorem IsClass13694Configuration.isTenK {family : Finset (Finset (Fin 6))}
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6} (h : IsClass13694Configuration family c₁ c₂ c₃ c₄ c₅ c₆) :
    IsTenKConfiguration family c₁ c₄ c₂ c₆ c₃ c₅ := by
  obtain ⟨hinj, m124, m125, m126, m134, m135, m136, m146, m234, m236, m245⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d14 d12 d16 d13 d15 d24.symm d46 d34.symm d45
    d26 d23 d25 d36.symm d56.symm d35, ?_, m146, ?_, m126, m125, ?_, m135, ?_, ?_, ?_⟩
  · rw [triple_swap]
    exact m124
  · rw [triple_swap]
    exact m134
  · rw [triple_swap]
    exact m136
  · rw [triple_rot]
    exact m234
  · rw [Finset.insert_comm]
    exact m245
  · rw [triple_swap]
    exact m236

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 13694 IN ITS ARGMAX FAMILY (Theorem K10 of PS1, the
crux form in the labels of the class).** -/
theorem SixThreeCrux.false_of_class13694_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6}
    (hconfig : IsClass13694Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      c₁ c₂ c₃ c₄ c₅ c₆) : False :=
  crux.false_of_tenK_mem_chartArgmaxFamily hconfig.isTenK

end Gtz
