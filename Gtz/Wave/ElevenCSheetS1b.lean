/-
# The sheets `S1` and `Sn` of the class 97126: the polynomial `Γ` is not negative (agent LA23)

## What this module does

This module completes Theorem A (b) of agent SH1 (report `sh1_report.txt`, section 1.2) for the
sheet `S1` of the class 97126: the boxes `I3`, `I4` and the theorem `gamS1_nonneg`

    for x, y > 0 and μ, ν ≥ 0 with x ν ≤ y + 1:  Γ_S1 ≥ 0.

The module `Gtz.Wave.ElevenCSheetS1` has the polynomial and the boxes `O`, `I1`, `I2`.

The module also has Theorem A (d) of SH1 for the sheet `Sn` (`r₃ = n r₁`, coordinates `x = r₁`,
`y = r₂`): the polynomial `Γ` of the sheet has 231 terms (`gamSn`), and

    for x, y > 0 and μ, ν ≥ 0 with y μ ≤ x (y + 1 + μ):  Γ_Sn ≥ 0.

The proof is the exact symmetry of SH1:
`(1 + μ)² Γ_Sn(x, y, μ, ν) = x⁶ y⁴ Γ_S1(1 / x, (1 + μ) / y, ν, μ)`.  The Lean text divides it into
two steps.  The polynomials `gS1r_kl(x, y, w) = x⁶ y⁴ g_kl(1 / x, w / y)` are the coefficients of
`Γ_S1` with reversed exponents (`gS1_rev`).  Then `(1 + μ)² Γ_Sn` is the polynomial with these
coefficients at `w = 1 + μ` (`gamSn_eq`, one polynomial identity).

## Field status

Each identity is a polynomial identity or an identity of rational functions.  The inequalities
use the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.ElevenCSheetS1

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

namespace ElevenC

/-! ## The box `I3` -/

/-- The coefficient `(0, 0)` of the box `S1I3`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i3_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern0 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 4 * (4 * u ^ 5 + 12 * u ^ 4 * t
      + 18 * u ^ 3 * t ^ 2 + 14 * u ^ 2 * t ^ 3 + 4 * u * t ^ 4 + 8 * u ^ 4 + 16 * u ^ 3 * t
      + 24 * u ^ 2 * t ^ 2 + 16 * u * t ^ 3 + 3 * t ^ 4 + 4 * u ^ 3 + 4 * u ^ 2 * t + 6 * u * t ^ 2
      + 2 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 1)` of the box `S1I3`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s1i3_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern1 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 3 * (22 * u ^ 6 + 94 * u ^ 5 * t
      + 172 * u ^ 4 * t ^ 2 + 166 * u ^ 3 * t ^ 3 + 82 * u ^ 2 * t ^ 4 + 16 * u * t ^ 5 + 54 * u ^ 5
      + 192 * u ^ 4 * t + 308 * u ^ 3 * t ^ 2 + 256 * u ^ 2 * t ^ 3 + 98 * u * t ^ 4 + 12 * t ^ 5
      + 42 * u ^ 4 + 122 * u ^ 3 * t + 160 * u ^ 2 * t ^ 2 + 98 * u * t ^ 3 + 20 * t ^ 4
      + 10 * u ^ 3 + 24 * u ^ 2 * t + 24 * u * t ^ 2 + 8 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 2)` of the box `S1I3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i3_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern2 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 3 * (46 * u ^ 6 + 200 * u ^ 5 * t
      + 352 * u ^ 4 * t ^ 2 + 312 * u ^ 3 * t ^ 3 + 138 * u ^ 2 * t ^ 4 + 24 * u * t ^ 5
      + 139 * u ^ 5 + 521 * u ^ 4 * t + 781 * u ^ 3 * t ^ 2 + 561 * u ^ 2 * t ^ 3 + 180 * u * t ^ 4
      + 18 * t ^ 5 + 152 * u ^ 4 + 480 * u ^ 3 * t + 574 * u ^ 2 * t ^ 2 + 290 * u * t ^ 3
      + 48 * t ^ 4 + 71 * u ^ 3 + 183 * u ^ 2 * t + 158 * u * t ^ 2 + 42 * t ^ 3 + 12 * u ^ 2
      + 24 * u * t + 12 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 3)` of the box `S1I3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i3_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern3 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (44 * u ^ 5 + 142 * u ^ 4 * t
      + 168 * u ^ 3 * t ^ 2 + 86 * u ^ 2 * t ^ 3 + 16 * u * t ^ 4 + 122 * u ^ 4 + 334 * u ^ 3 * t
      + 314 * u ^ 2 * t ^ 2 + 114 * u * t ^ 3 + 12 * t ^ 4 + 122 * u ^ 3 + 264 * u ^ 2 * t
      + 172 * u * t ^ 2 + 32 * t ^ 3 + 52 * u ^ 2 + 82 * u * t + 28 * t ^ 2 + 8 * u + 8 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 4)` of the box `S1I3`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i3_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern4 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 4 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (16 * u ^ 4 + 32 * u ^ 3 * t
      + 20 * u ^ 2 * t ^ 2 + 4 * u * t ^ 3 + 44 * u ^ 3 + 64 * u ^ 2 * t + 27 * u * t ^ 2
      + 3 * t ^ 3 + 40 * u ^ 2 + 38 * u * t + 8 * t ^ 2 + 15 * u + 7 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 0)` of the box `S1I3`: a product of simple factors and a polynomial
with 16 terms and no negative coefficient. -/
theorem s1i3_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern0 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (16 * u ^ 6 + 50 * u ^ 5 * t
      + 74 * u ^ 4 * t ^ 2 + 58 * u ^ 3 * t ^ 3 + 20 * u ^ 2 * t ^ 4 + 2 * u * t ^ 5 + 32 * u ^ 5
      + 72 * u ^ 4 * t + 96 * u ^ 3 * t ^ 2 + 68 * u ^ 2 * t ^ 3 + 18 * u * t ^ 4 + t ^ 5
      + 16 * u ^ 4 + 22 * u ^ 3 * t + 22 * u ^ 2 * t ^ 2 + 10 * u * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 1)` of the box `S1I3`: a product of simple factors and a polynomial
with 25 terms and no negative coefficient. -/
theorem s1i3_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern1 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (88 * u ^ 7 + 382 * u ^ 6 * t
      + 708 * u ^ 5 * t ^ 2 + 702 * u ^ 4 * t ^ 3 + 376 * u ^ 3 * t ^ 4 + 96 * u ^ 2 * t ^ 5
      + 8 * u * t ^ 6 + 216 * u ^ 6 + 798 * u ^ 5 * t + 1292 * u ^ 4 * t ^ 2 + 1112 * u ^ 3 * t ^ 3
      + 488 * u ^ 2 * t ^ 4 + 90 * u * t ^ 5 + 4 * t ^ 6 + 168 * u ^ 5 + 520 * u ^ 4 * t
      + 688 * u ^ 3 * t ^ 2 + 448 * u ^ 2 * t ^ 3 + 120 * u * t ^ 4 + 6 * t ^ 5 + 40 * u ^ 4
      + 104 * u ^ 3 * t + 106 * u ^ 2 * t ^ 2 + 42 * u * t ^ 3 + 2 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 2)` of the box `S1I3`: a product of simple factors and a polynomial
with 29 terms and no negative coefficient. -/
theorem s1i3_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern2 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (184 * u ^ 7 + 812 * u ^ 6 * t
      + 1464 * u ^ 5 * t ^ 2 + 1360 * u ^ 4 * t ^ 3 + 668 * u ^ 3 * t ^ 4 + 156 * u ^ 2 * t ^ 5
      + 12 * u * t ^ 6 + 556 * u ^ 6 + 2149 * u ^ 5 * t + 3341 * u ^ 4 * t ^ 2
      + 2579 * u ^ 3 * t ^ 3 + 981 * u ^ 2 * t ^ 4 + 156 * u * t ^ 5 + 6 * t ^ 6 + 608 * u ^ 5
      + 2016 * u ^ 4 * t + 2548 * u ^ 3 * t ^ 2 + 1454 * u ^ 2 * t ^ 3 + 336 * u * t ^ 4
      + 18 * t ^ 5 + 284 * u ^ 4 + 785 * u ^ 3 * t + 743 * u ^ 2 * t ^ 2 + 256 * u * t ^ 3
      + 18 * t ^ 4 + 48 * u ^ 3 + 106 * u ^ 2 * t + 64 * u * t ^ 2 + 6 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 3)` of the box `S1I3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i3_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern3 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (176 * u ^ 6 + 584 * u ^ 5 * t
      + 728 * u ^ 4 * t ^ 2 + 416 * u ^ 3 * t ^ 3 + 104 * u ^ 2 * t ^ 4 + 8 * u * t ^ 5
      + 488 * u ^ 5 + 1412 * u ^ 4 * t + 1450 * u ^ 3 * t ^ 2 + 632 * u ^ 2 * t ^ 3
      + 106 * u * t ^ 4 + 4 * t ^ 5 + 488 * u ^ 4 + 1154 * u ^ 3 * t + 872 * u ^ 2 * t ^ 2
      + 232 * u * t ^ 3 + 14 * t ^ 4 + 208 * u ^ 3 + 376 * u ^ 2 * t + 174 * u * t ^ 2 + 16 * t ^ 3
      + 32 * u ^ 2 + 40 * u * t + 6 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 4)` of the box `S1I3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i3_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern4 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (64 * u ^ 5
      + 136 * u ^ 4 * t + 96 * u ^ 3 * t ^ 2 + 26 * u ^ 2 * t ^ 3 + 2 * u * t ^ 4 + 176 * u ^ 4
      + 292 * u ^ 3 * t + 152 * u ^ 2 * t ^ 2 + 27 * u * t ^ 3 + t ^ 4 + 160 * u ^ 3
      + 190 * u ^ 2 * t + 60 * u * t ^ 2 + 4 * t ^ 3 + 60 * u ^ 2 + 43 * u * t + 5 * t ^ 2 + 8 * u
      + 2 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 0)` of the box `S1I3`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s1i3_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern0 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (24 * u ^ 6 + 78 * u ^ 5 * t
      + 116 * u ^ 4 * t ^ 2 + 94 * u ^ 3 * t ^ 3 + 38 * u ^ 2 * t ^ 4 + 6 * u * t ^ 5 + 48 * u ^ 5
      + 120 * u ^ 4 * t + 153 * u ^ 3 * t ^ 2 + 114 * u ^ 2 * t ^ 3 + 40 * u * t ^ 4 + 5 * t ^ 5
      + 24 * u ^ 4 + 42 * u ^ 3 * t + 36 * u ^ 2 * t ^ 2 + 18 * u * t ^ 3 + 2 * t ^ 4)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 1)` of the box `S1I3`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s1i3_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern1 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (132 * u ^ 6 + 450 * u ^ 5 * t
      + 650 * u ^ 4 * t ^ 2 + 482 * u ^ 3 * t ^ 3 + 174 * u ^ 2 * t ^ 4 + 24 * u * t ^ 5
      + 324 * u ^ 5 + 918 * u ^ 4 * t + 1148 * u ^ 3 * t ^ 2 + 726 * u ^ 2 * t ^ 3 + 208 * u * t ^ 4
      + 20 * t ^ 5 + 252 * u ^ 4 + 576 * u ^ 3 * t + 564 * u ^ 2 * t ^ 2 + 242 * u * t ^ 3
      + 32 * t ^ 4 + 60 * u ^ 3 + 108 * u ^ 2 * t + 74 * u * t ^ 2 + 12 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 2)` of the box `S1I3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i3_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern2 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (276 * u ^ 6 + 960 * u ^ 5 * t
      + 1330 * u ^ 4 * t ^ 2 + 904 * u ^ 3 * t ^ 3 + 294 * u ^ 2 * t ^ 4 + 36 * u * t ^ 5
      + 834 * u ^ 5 + 2487 * u ^ 4 * t + 2909 * u ^ 3 * t ^ 2 + 1591 * u ^ 2 * t ^ 3
      + 384 * u * t ^ 4 + 30 * t ^ 5 + 912 * u ^ 4 + 2256 * u ^ 3 * t + 2024 * u ^ 2 * t ^ 2
      + 734 * u * t ^ 3 + 84 * t ^ 4 + 426 * u ^ 3 + 831 * u ^ 2 * t + 488 * u * t ^ 2 + 78 * t ^ 3
      + 72 * u ^ 2 + 102 * u * t + 24 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 3)` of the box `S1I3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i3_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern3 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (264 * u ^ 6 + 900 * u ^ 5 * t
      + 1180 * u ^ 4 * t ^ 2 + 738 * u ^ 3 * t ^ 3 + 218 * u ^ 2 * t ^ 4 + 24 * u * t ^ 5
      + 732 * u ^ 5 + 2232 * u ^ 4 * t + 2500 * u ^ 3 * t ^ 2 + 1266 * u ^ 2 * t ^ 3
      + 280 * u * t ^ 4 + 20 * t ^ 5 + 732 * u ^ 4 + 1878 * u ^ 3 * t + 1624 * u ^ 2 * t ^ 2
      + 554 * u * t ^ 3 + 60 * t ^ 4 + 312 * u ^ 3 + 636 * u ^ 2 * t + 370 * u * t ^ 2 + 60 * t ^ 3
      + 48 * u ^ 2 + 72 * u * t + 20 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 4)` of the box `S1I3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i3_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern4 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (96 * u ^ 5
      + 216 * u ^ 4 * t + 168 * u ^ 3 * t ^ 2 + 54 * u ^ 2 * t ^ 3 + 6 * u * t ^ 4 + 264 * u ^ 4
      + 492 * u ^ 3 * t + 302 * u ^ 2 * t ^ 2 + 71 * u * t ^ 3 + 5 * t ^ 4 + 240 * u ^ 3
      + 342 * u ^ 2 * t + 140 * u * t ^ 2 + 16 * t ^ 3 + 90 * u ^ 2 + 87 * u * t + 17 * t ^ 2
      + 12 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 0)` of the box `S1I3`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i3_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern0 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (16 * u ^ 5 + 38 * u ^ 4 * t
      + 44 * u ^ 3 * t ^ 2 + 26 * u ^ 2 * t ^ 3 + 6 * u * t ^ 4 + 32 * u ^ 4 + 56 * u ^ 3 * t
      + 58 * u ^ 2 * t ^ 2 + 33 * u * t ^ 3 + 7 * t ^ 4 + 16 * u ^ 3 + 18 * u ^ 2 * t
      + 12 * u * t ^ 2 + 4 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 1)` of the box `S1I3`: a product of simple factors and a polynomial
with 21 terms and no negative coefficient. -/
theorem s1i3_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern1 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (88 * u ^ 6 + 306 * u ^ 5 * t
      + 458 * u ^ 4 * t ^ 2 + 364 * u ^ 3 * t ^ 3 + 148 * u ^ 2 * t ^ 4 + 24 * u * t ^ 5
      + 216 * u ^ 5 + 642 * u ^ 4 * t + 846 * u ^ 3 * t ^ 2 + 600 * u ^ 2 * t ^ 3 + 212 * u * t ^ 4
      + 28 * t ^ 5 + 168 * u ^ 4 + 416 * u ^ 3 * t + 440 * u ^ 2 * t ^ 2 + 230 * u * t ^ 3
      + 46 * t ^ 4 + 40 * u ^ 3 + 80 * u ^ 2 * t + 62 * u * t ^ 2 + 18 * t ^ 3)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 2)` of the box `S1I3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i3_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern2 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (184 * u ^ 6 + 652 * u ^ 5 * t
      + 944 * u ^ 4 * t ^ 2 + 692 * u ^ 3 * t ^ 3 + 252 * u ^ 2 * t ^ 4 + 36 * u * t ^ 5
      + 556 * u ^ 5 + 1723 * u ^ 4 * t + 2170 * u ^ 3 * t ^ 2 + 1348 * u ^ 2 * t ^ 3
      + 396 * u * t ^ 4 + 42 * t ^ 5 + 608 * u ^ 4 + 1600 * u ^ 3 * t + 1612 * u ^ 2 * t ^ 2
      + 716 * u * t ^ 3 + 114 * t ^ 4 + 284 * u ^ 3 + 607 * u ^ 2 * t + 434 * u * t ^ 2
      + 102 * t ^ 3 + 48 * u ^ 2 + 78 * u * t + 30 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 3)` of the box `S1I3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i3_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern3 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (176 * u ^ 6 + 616 * u ^ 5 * t
      + 848 * u ^ 4 * t ^ 2 + 572 * u ^ 3 * t ^ 3 + 188 * u ^ 2 * t ^ 4 + 24 * u * t ^ 5
      + 488 * u ^ 5 + 1564 * u ^ 4 * t + 1906 * u ^ 3 * t ^ 2 + 1096 * u ^ 2 * t ^ 3
      + 292 * u * t ^ 4 + 28 * t ^ 5 + 488 * u ^ 4 + 1350 * u ^ 3 * t + 1320 * u ^ 2 * t ^ 2
      + 542 * u * t ^ 3 + 78 * t ^ 4 + 208 * u ^ 3 + 472 * u ^ 2 * t + 330 * u * t ^ 2 + 72 * t ^ 3
      + 32 * u ^ 2 + 56 * u * t + 22 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 4)` of the box `S1I3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i3_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern4 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (64 * u ^ 5
      + 152 * u ^ 4 * t + 128 * u ^ 3 * t ^ 2 + 46 * u ^ 2 * t ^ 3 + 6 * u * t ^ 4 + 176 * u ^ 4
      + 364 * u ^ 3 * t + 256 * u ^ 2 * t ^ 2 + 73 * u * t ^ 3 + 7 * t ^ 4 + 160 * u ^ 3
      + 266 * u ^ 2 * t + 132 * u * t ^ 2 + 20 * t ^ 3 + 60 * u ^ 2 + 73 * u * t + 19 * t ^ 2
      + 8 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 0)` of the box `S1I3`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s1i3_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern0 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 6 * (4 * u ^ 4 + 6 * u ^ 3 * t + 6 * u ^ 2 * t ^ 2
      + 2 * u * t ^ 3 + 8 * u ^ 3 + 8 * u ^ 2 * t + 9 * u * t ^ 2 + 3 * t ^ 3 + 4 * u ^ 2
      + 2 * u * t + 2 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 1)` of the box `S1I3`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s1i3_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern1 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (22 * u ^ 5 + 56 * u ^ 4 * t
      + 66 * u ^ 3 * t ^ 2 + 38 * u ^ 2 * t ^ 3 + 8 * u * t ^ 4 + 54 * u ^ 4 + 114 * u ^ 3 * t
      + 124 * u ^ 2 * t ^ 2 + 66 * u * t ^ 3 + 12 * t ^ 4 + 42 * u ^ 3 + 70 * u ^ 2 * t
      + 62 * u * t ^ 2 + 20 * t ^ 3 + 10 * u ^ 2 + 12 * u * t + 8 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 2)` of the box `S1I3`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i3_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern2 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (46 * u ^ 6 + 166 * u ^ 5 * t
      + 252 * u ^ 4 * t ^ 2 + 198 * u ^ 3 * t ^ 3 + 78 * u ^ 2 * t ^ 4 + 12 * u * t ^ 5
      + 139 * u ^ 5 + 447 * u ^ 4 * t + 610 * u ^ 3 * t ^ 2 + 426 * u ^ 2 * t ^ 3 + 144 * u * t ^ 4
      + 18 * t ^ 5 + 152 * u ^ 4 + 424 * u ^ 3 * t + 482 * u ^ 2 * t ^ 2 + 252 * u * t ^ 3
      + 48 * t ^ 4 + 71 * u ^ 3 + 165 * u ^ 2 * t + 142 * u * t ^ 2 + 42 * t ^ 3 + 12 * u ^ 2
      + 22 * u * t + 12 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 3)` of the box `S1I3`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i3_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern3 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) * (44 * u ^ 5 + 114 * u ^ 4 * t
      + 114 * u ^ 3 * t ^ 2 + 50 * u ^ 2 * t ^ 3 + 8 * u * t ^ 4 + 122 * u ^ 4 + 288 * u ^ 3 * t
      + 254 * u ^ 2 * t ^ 2 + 94 * u * t ^ 3 + 12 * t ^ 4 + 122 * u ^ 3 + 240 * u ^ 2 * t
      + 156 * u * t ^ 2 + 32 * t ^ 3 + 52 * u ^ 2 + 78 * u * t + 28 * t ^ 2 + 8 * u + 8 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 4)` of the box `S1I3`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i3_c44 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern4 (gS1 u (u + t)) u 0 t (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (16 * u ^ 4 + 24 * u ^ 3 * t
      + 12 * u ^ 2 * t ^ 2 + 2 * u * t ^ 3 + 44 * u ^ 3 + 56 * u ^ 2 * t + 23 * u * t ^ 2
      + 3 * t ^ 3 + 40 * u ^ 2 + 36 * u * t + 8 * t ^ 2 + 15 * u + 7 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- **The box `I3` of the sheet `S1`:** `x = u`, `y = u + t`, `0 ≤ x ν ≤ t` and
`0 ≤ y μ ≤ x + 1`. -/
theorem gamS1_boxI3 {u t mu nu : ℝ} (hu : 0 < u) (ht0 : 0 < t) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (h2 : nu * u ≤ t) (h1 : mu * (u + t) ≤ u + 1) : 0 ≤ gamS1 u (u + t) mu nu := by
  have ht : 0 ≤ t := ht0.le
  have hy : 0 < u + t := add_pos hu ht0
  exact nonneg_bb hu ht0 (mul_nonneg hnu hu.le) h2 hy (by linarith only [hu])
    (mul_nonneg hmu hy.le) h1
    (s1i3_c00 hu.le ht) (s1i3_c01 hu.le ht) (s1i3_c02 hu.le ht) (s1i3_c03 hu.le ht)
    (s1i3_c04 hu.le ht) (s1i3_c10 hu.le ht) (s1i3_c11 hu.le ht) (s1i3_c12 hu.le ht)
    (s1i3_c13 hu.le ht) (s1i3_c14 hu.le ht) (s1i3_c20 hu.le ht) (s1i3_c21 hu.le ht)
    (s1i3_c22 hu.le ht) (s1i3_c23 hu.le ht) (s1i3_c24 hu.le ht) (s1i3_c30 hu.le ht)
    (s1i3_c31 hu.le ht) (s1i3_c32 hu.le ht) (s1i3_c33 hu.le ht) (s1i3_c34 hu.le ht)
    (s1i3_c40 hu.le ht) (s1i3_c41 hu.le ht) (s1i3_c42 hu.le ht) (s1i3_c43 hu.le ht)
    (s1i3_c44 hu.le ht)

/-! ## The box `I4` -/

/-- The coefficient `(0, 0)` of the box `S1I4`: a product of simple factors and a polynomial
with 11 terms and no negative coefficient. -/
theorem s1i4_c00 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern0 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 6 * (4 * u ^ 4 + 6 * u ^ 3 * t + 6 * u ^ 2 * t ^ 2
      + 2 * u * t ^ 3 + 8 * u ^ 3 + 8 * u ^ 2 * t + 9 * u * t ^ 2 + 3 * t ^ 3 + 4 * u ^ 2
      + 2 * u * t + 2 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 1)` of the box `S1I4`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s1i4_c01 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern1 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (22 * u ^ 5 + 56 * u ^ 4 * t
      + 66 * u ^ 3 * t ^ 2 + 38 * u ^ 2 * t ^ 3 + 8 * u * t ^ 4 + 54 * u ^ 4 + 114 * u ^ 3 * t
      + 124 * u ^ 2 * t ^ 2 + 66 * u * t ^ 3 + 12 * t ^ 4 + 42 * u ^ 3 + 70 * u ^ 2 * t
      + 62 * u * t ^ 2 + 20 * t ^ 3 + 10 * u ^ 2 + 12 * u * t + 8 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 2)` of the box `S1I4`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i4_c02 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern2 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (46 * u ^ 6 + 166 * u ^ 5 * t
      + 252 * u ^ 4 * t ^ 2 + 198 * u ^ 3 * t ^ 3 + 78 * u ^ 2 * t ^ 4 + 12 * u * t ^ 5
      + 139 * u ^ 5 + 447 * u ^ 4 * t + 610 * u ^ 3 * t ^ 2 + 426 * u ^ 2 * t ^ 3 + 144 * u * t ^ 4
      + 18 * t ^ 5 + 152 * u ^ 4 + 424 * u ^ 3 * t + 482 * u ^ 2 * t ^ 2 + 252 * u * t ^ 3
      + 48 * t ^ 4 + 71 * u ^ 3 + 165 * u ^ 2 * t + 142 * u * t ^ 2 + 42 * t ^ 3 + 12 * u ^ 2
      + 22 * u * t + 12 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 3)` of the box `S1I4`: a product of simple factors and a polynomial
with 19 terms and no negative coefficient. -/
theorem s1i4_c03 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern3 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) * (44 * u ^ 5 + 114 * u ^ 4 * t
      + 114 * u ^ 3 * t ^ 2 + 50 * u ^ 2 * t ^ 3 + 8 * u * t ^ 4 + 122 * u ^ 4 + 288 * u ^ 3 * t
      + 254 * u ^ 2 * t ^ 2 + 94 * u * t ^ 3 + 12 * t ^ 4 + 122 * u ^ 3 + 240 * u ^ 2 * t
      + 156 * u * t ^ 2 + 32 * t ^ 3 + 52 * u ^ 2 + 78 * u * t + 28 * t ^ 2 + 8 * u + 8 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(0, 4)` of the box `S1I4`: a product of simple factors and a polynomial
with 14 terms and no negative coefficient. -/
theorem s1i4_c04 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern0 bern4 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (u + t + 1) ^ 2 * (16 * u ^ 4 + 24 * u ^ 3 * t
      + 12 * u ^ 2 * t ^ 2 + 2 * u * t ^ 3 + 44 * u ^ 3 + 56 * u ^ 2 * t + 23 * u * t ^ 2
      + 3 * t ^ 3 + 40 * u ^ 2 + 36 * u * t + 8 * t ^ 2 + 15 * u + 7 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern0, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 0)` of the box `S1I4`: a product of simple factors and a polynomial
with 17 terms and no negative coefficient. -/
theorem s1i4_c10 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern0 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 5 * (18 * u ^ 5 + 44 * u ^ 4 * t
      + 54 * u ^ 3 * t ^ 2 + 34 * u ^ 2 * t ^ 3 + 8 * u * t ^ 4 + 42 * u ^ 4 + 78 * u ^ 3 * t
      + 89 * u ^ 2 * t ^ 2 + 55 * u * t ^ 3 + 12 * t ^ 4 + 30 * u ^ 3 + 38 * u ^ 2 * t
      + 35 * u * t ^ 2 + 13 * t ^ 3 + 6 * u ^ 2 + 4 * u * t + 4 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 1)` of the box `S1I4`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i4_c11 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern1 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (94 * u ^ 6 + 342 * u ^ 5 * t
      + 540 * u ^ 4 * t ^ 2 + 452 * u ^ 3 * t ^ 3 + 192 * u ^ 2 * t ^ 4 + 32 * u * t ^ 5
      + 252 * u ^ 5 + 808 * u ^ 4 * t + 1164 * u ^ 3 * t ^ 2 + 896 * u ^ 2 * t ^ 3 + 340 * u * t ^ 4
      + 48 * t ^ 5 + 230 * u ^ 4 + 642 * u ^ 3 * t + 786 * u ^ 2 * t ^ 2 + 462 * u * t ^ 3
      + 100 * t ^ 4 + 80 * u ^ 3 + 194 * u ^ 2 * t + 192 * u * t ^ 2 + 66 * t ^ 3 + 8 * u ^ 2
      + 18 * u * t + 14 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 2)` of the box `S1I4`: a product of simple factors and a polynomial
with 26 terms and no negative coefficient. -/
theorem s1i4_c12 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern2 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (196 * u ^ 6 + 728 * u ^ 5 * t
      + 1108 * u ^ 4 * t ^ 2 + 852 * u ^ 3 * t ^ 3 + 324 * u ^ 2 * t ^ 4 + 48 * u * t ^ 5
      + 633 * u ^ 5 + 2122 * u ^ 4 * t + 2896 * u ^ 3 * t ^ 2 + 1944 * u ^ 2 * t ^ 3
      + 618 * u * t ^ 4 + 72 * t ^ 5 + 769 * u ^ 4 + 2282 * u ^ 3 * t + 2576 * u ^ 2 * t ^ 2
      + 1266 * u * t ^ 3 + 222 * t ^ 4 + 433 * u ^ 3 + 1110 * u ^ 2 * t + 926 * u * t ^ 2
      + 246 * t ^ 3 + 111 * u ^ 2 + 240 * u * t + 114 * t ^ 2 + 10 * u + 18 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 3)` of the box `S1I4`: a product of simple factors and a polynomial
with 26 terms and no negative coefficient. -/
theorem s1i4_c13 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern3 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (192 * u ^ 6 + 696 * u ^ 5 * t
      + 996 * u ^ 4 * t ^ 2 + 700 * u ^ 3 * t ^ 3 + 240 * u ^ 2 * t ^ 4 + 32 * u * t ^ 5
      + 580 * u ^ 5 + 1966 * u ^ 4 * t + 2548 * u ^ 3 * t ^ 2 + 1568 * u ^ 2 * t ^ 3
      + 452 * u * t ^ 4 + 48 * t ^ 5 + 662 * u ^ 4 + 1974 * u ^ 3 * t + 2090 * u ^ 2 * t ^ 2
      + 934 * u * t ^ 3 + 148 * t ^ 4 + 354 * u ^ 3 + 878 * u ^ 2 * t + 674 * u * t ^ 2
      + 162 * t ^ 3 + 88 * u ^ 2 + 168 * u * t + 72 * t ^ 2 + 8 * u + 10 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(1, 4)` of the box `S1I4`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i4_c14 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern1 bern4 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (72 * u ^ 5
      + 176 * u ^ 4 * t + 154 * u ^ 3 * t ^ 2 + 58 * u ^ 2 * t ^ 3 + 8 * u * t ^ 4 + 220 * u ^ 4
      + 476 * u ^ 3 * t + 357 * u ^ 2 * t ^ 2 + 111 * u * t ^ 3 + 12 * t ^ 4 + 234 * u ^ 3
      + 408 * u ^ 2 * t + 219 * u * t ^ 2 + 37 * t ^ 3 + 113 * u ^ 2 + 141 * u * t + 40 * t ^ 2
      + 25 * u + 17 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern1, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 0)` of the box `S1I4`: a product of simple factors and a polynomial
with 24 terms and no negative coefficient. -/
theorem s1i4_c20 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern0 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (32 * u ^ 6 + 106 * u ^ 5 * t
      + 164 * u ^ 4 * t ^ 2 + 144 * u ^ 3 * t ^ 3 + 66 * u ^ 2 * t ^ 4 + 12 * u * t ^ 5 + 91 * u ^ 5
      + 239 * u ^ 4 * t + 317 * u ^ 3 * t ^ 2 + 260 * u ^ 2 * t ^ 3 + 111 * u * t ^ 4 + 18 * t ^ 5
      + 92 * u ^ 4 + 184 * u ^ 3 * t + 183 * u ^ 2 * t ^ 2 + 112 * u * t ^ 3 + 27 * t ^ 4
      + 39 * u ^ 3 + 57 * u ^ 2 * t + 38 * u * t ^ 2 + 14 * t ^ 3 + 6 * u ^ 2 + 6 * u * t
      + 2 * t ^ 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 1)` of the box `S1I4`: a product of simple factors and a polynomial
with 26 terms and no negative coefficient. -/
theorem s1i4_c21 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern1 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (158 * u ^ 6 + 572 * u ^ 5 * t
      + 894 * u ^ 4 * t ^ 2 + 732 * u ^ 3 * t ^ 3 + 300 * u ^ 2 * t ^ 4 + 48 * u * t ^ 5
      + 486 * u ^ 5 + 1510 * u ^ 4 * t + 2116 * u ^ 3 * t ^ 2 + 1556 * u ^ 2 * t ^ 3
      + 552 * u * t ^ 4 + 72 * t ^ 5 + 558 * u ^ 4 + 1444 * u ^ 3 * t + 1666 * u ^ 2 * t ^ 2
      + 910 * u * t ^ 3 + 180 * t ^ 4 + 298 * u ^ 3 + 610 * u ^ 2 * t + 524 * u * t ^ 2
      + 158 * t ^ 3 + 76 * u ^ 2 + 110 * u * t + 56 * t ^ 2 + 8 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 2)` of the box `S1I4`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1i4_c22 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern2 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (322 * u ^ 6 + 1204 * u ^ 5 * t
      + 1818 * u ^ 4 * t ^ 2 + 1368 * u ^ 3 * t ^ 3 + 504 * u ^ 2 * t ^ 4 + 72 * u * t ^ 5
      + 1144 * u ^ 5 + 3819 * u ^ 4 * t + 5100 * u ^ 3 * t ^ 2 + 3288 * u ^ 2 * t ^ 3
      + 990 * u * t ^ 4 + 108 * t ^ 5 + 1603 * u ^ 4 + 4622 * u ^ 3 * t + 4992 * u ^ 2 * t ^ 2
      + 2310 * u * t ^ 3 + 378 * t ^ 4 + 1130 * u ^ 3 + 2663 * u ^ 2 * t + 2046 * u * t ^ 2
      + 498 * t ^ 3 + 423 * u ^ 2 + 734 * u * t + 300 * t ^ 2 + 80 * u + 78 * t + 6)
    from by positivity).trans_eq (by
    simp only [cf, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 3)` of the box `S1I4`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1i4_c23 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern3 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (316 * u ^ 6 + 1146 * u ^ 5 * t
      + 1622 * u ^ 4 * t ^ 2 + 1116 * u ^ 3 * t ^ 3 + 372 * u ^ 2 * t ^ 4 + 48 * u * t ^ 5
      + 1050 * u ^ 5 + 3516 * u ^ 4 * t + 4436 * u ^ 3 * t ^ 2 + 2624 * u ^ 2 * t ^ 3
      + 720 * u * t ^ 4 + 72 * t ^ 5 + 1366 * u ^ 4 + 3944 * u ^ 3 * t + 3994 * u ^ 2 * t ^ 2
      + 1690 * u * t ^ 3 + 252 * t ^ 4 + 880 * u ^ 3 + 2044 * u ^ 2 * t + 1462 * u * t ^ 2
      + 326 * t ^ 3 + 290 * u ^ 2 + 488 * u * t + 186 * t ^ 2 + 44 * u + 42 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(2, 4)` of the box `S1I4`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i4_c24 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern2 bern4 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (120 * u ^ 5
      + 288 * u ^ 4 * t + 246 * u ^ 3 * t ^ 2 + 90 * u ^ 2 * t ^ 3 + 12 * u * t ^ 4 + 404 * u ^ 4
      + 836 * u ^ 3 * t + 599 * u ^ 2 * t ^ 2 + 177 * u * t ^ 3 + 18 * t ^ 4 + 486 * u ^ 3
      + 788 * u ^ 2 * t + 397 * u * t ^ 2 + 63 * t ^ 3 + 275 * u ^ 2 + 307 * u * t + 80 * t ^ 2
      + 75 * u + 43 * t + 8)
    from by positivity).trans_eq (by
    simp only [cf, bern2, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 0)` of the box `S1I4`: a product of simple factors and a polynomial
with 25 terms and no negative coefficient. -/
theorem s1i4_c30 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern0 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (26 * u ^ 6 + 82 * u ^ 5 * t
      + 122 * u ^ 4 * t ^ 2 + 104 * u ^ 3 * t ^ 3 + 46 * u ^ 2 * t ^ 4 + 8 * u * t ^ 5 + 91 * u ^ 5
      + 216 * u ^ 4 * t + 265 * u ^ 3 * t ^ 2 + 204 * u ^ 2 * t ^ 3 + 81 * u * t ^ 4 + 12 * t ^ 5
      + 121 * u ^ 4 + 210 * u ^ 3 * t + 187 * u ^ 2 * t ^ 2 + 104 * u * t ^ 3 + 23 * t ^ 4
      + 75 * u ^ 3 + 90 * u ^ 2 * t + 52 * u * t ^ 2 + 16 * t ^ 3 + 21 * u ^ 2 + 14 * u * t
      + 4 * t ^ 2 + 2 * u)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 1)` of the box `S1I4`: a product of simple factors and a polynomial
with 33 terms and no negative coefficient. -/
theorem s1i4_c31 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern1 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (122 * u ^ 7 + 552 * u ^ 6 * t
      + 1086 * u ^ 5 * t ^ 2 + 1180 * u ^ 4 * t ^ 3 + 732 * u ^ 3 * t ^ 4 + 240 * u ^ 2 * t ^ 5
      + 32 * u * t ^ 6 + 442 * u ^ 6 + 1716 * u ^ 5 * t + 2966 * u ^ 4 * t ^ 2
      + 2876 * u ^ 3 * t ^ 3 + 1580 * u ^ 2 * t ^ 4 + 444 * u * t ^ 5 + 48 * t ^ 6 + 634 * u ^ 5
      + 2060 * u ^ 4 * t + 2930 * u ^ 3 * t ^ 2 + 2264 * u ^ 2 * t ^ 3 + 902 * u * t ^ 4
      + 140 * t ^ 5 + 458 * u ^ 4 + 1194 * u ^ 3 * t + 1296 * u ^ 2 * t ^ 2 + 702 * u * t ^ 3
      + 150 * t ^ 4 + 174 * u ^ 3 + 334 * u ^ 2 * t + 242 * u * t ^ 2 + 70 * t ^ 3 + 32 * u ^ 2
      + 36 * u * t + 12 * t ^ 2 + 2 * u)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 2)` of the box `S1I4`: a product of simple factors and a polynomial
with 34 terms and no negative coefficient. -/
theorem s1i4_c32 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern2 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (240 * u ^ 7 + 1128 * u ^ 6 * t
      + 2208 * u ^ 5 * t ^ 2 + 2292 * u ^ 4 * t ^ 3 + 1320 * u ^ 3 * t ^ 4 + 396 * u ^ 2 * t ^ 5
      + 48 * u * t ^ 6 + 956 * u ^ 6 + 4022 * u ^ 5 * t + 7018 * u ^ 4 * t ^ 2
      + 6400 * u ^ 3 * t ^ 3 + 3150 * u ^ 2 * t ^ 4 + 774 * u * t ^ 5 + 72 * t ^ 6 + 1554 * u ^ 5
      + 5662 * u ^ 4 * t + 8296 * u ^ 3 * t ^ 2 + 6014 * u ^ 2 * t ^ 3 + 2112 * u * t ^ 4
      + 282 * t ^ 5 + 1324 * u ^ 4 + 3982 * u ^ 3 * t + 4556 * u ^ 2 * t ^ 2 + 2308 * u * t ^ 3
      + 426 * t ^ 4 + 626 * u ^ 3 + 1444 * u ^ 2 * t + 1148 * u * t ^ 2 + 306 * t ^ 3 + 156 * u ^ 2
      + 242 * u * t + 102 * t ^ 2 + 16 * u + 12 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 3)` of the box `S1I4`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1i4_c33 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern3 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (232 * u ^ 6 + 836 * u ^ 5 * t
      + 1168 * u ^ 4 * t ^ 2 + 788 * u ^ 3 * t ^ 3 + 256 * u ^ 2 * t ^ 4 + 32 * u * t ^ 5
      + 852 * u ^ 5 + 2776 * u ^ 4 * t + 3396 * u ^ 3 * t ^ 2 + 1936 * u ^ 2 * t ^ 3
      + 508 * u * t ^ 4 + 48 * t ^ 5 + 1248 * u ^ 4 + 3420 * u ^ 3 * t + 3302 * u ^ 2 * t ^ 2
      + 1330 * u * t ^ 3 + 188 * t ^ 4 + 924 * u ^ 3 + 1980 * u ^ 2 * t + 1326 * u * t ^ 2
      + 278 * t ^ 3 + 358 * u ^ 2 + 538 * u * t + 188 * t ^ 2 + 66 * u + 54 * t + 4)
    from by positivity).trans_eq (by
    simp only [cf, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(3, 4)` of the box `S1I4`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i4_c34 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern3 bern4 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (88 * u ^ 5
      + 208 * u ^ 4 * t + 174 * u ^ 3 * t ^ 2 + 62 * u ^ 2 * t ^ 3 + 8 * u * t ^ 4 + 324 * u ^ 4
      + 644 * u ^ 3 * t + 443 * u ^ 2 * t ^ 2 + 125 * u * t ^ 3 + 12 * t ^ 4 + 430 * u ^ 3
      + 656 * u ^ 2 * t + 313 * u * t ^ 2 + 47 * t ^ 3 + 271 * u ^ 2 + 279 * u * t + 68 * t ^ 2
      + 83 * u + 43 * t + 10)
    from by positivity).trans_eq (by
    simp only [cf, bern3, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 0)` of the box `S1I4`: a product of simple factors and a polynomial
with 25 terms and no negative coefficient. -/
theorem s1i4_c40 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern0 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 4 * (8 * u ^ 6 + 24 * u ^ 5 * t
      + 34 * u ^ 4 * t ^ 2 + 28 * u ^ 3 * t ^ 3 + 12 * u ^ 2 * t ^ 4 + 2 * u * t ^ 5 + 34 * u ^ 5
      + 73 * u ^ 4 * t + 82 * u ^ 3 * t ^ 2 + 59 * u ^ 2 * t ^ 3 + 22 * u * t ^ 4 + 3 * t ^ 5
      + 55 * u ^ 4 + 84 * u ^ 3 * t + 67 * u ^ 2 * t ^ 2 + 34 * u * t ^ 3 + 7 * t ^ 4 + 42 * u ^ 3
      + 43 * u ^ 2 * t + 22 * u * t ^ 2 + 6 * t ^ 3 + 15 * u ^ 2 + 8 * u * t + 2 * t ^ 2 + 2 * u)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern0, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 1)` of the box `S1I4`: a product of simple factors and a polynomial
with 33 terms and no negative coefficient. -/
theorem s1i4_c41 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern1 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (36 * u ^ 7 + 158 * u ^ 6 * t
      + 302 * u ^ 5 * t ^ 2 + 320 * u ^ 4 * t ^ 3 + 194 * u ^ 3 * t ^ 4 + 62 * u ^ 2 * t ^ 5
      + 8 * u * t ^ 6 + 154 * u ^ 6 + 558 * u ^ 5 * t + 906 * u ^ 4 * t ^ 2 + 836 * u ^ 3 * t ^ 3
      + 440 * u ^ 2 * t ^ 4 + 118 * u * t ^ 5 + 12 * t ^ 6 + 264 * u ^ 5 + 776 * u ^ 4 * t
      + 1004 * u ^ 3 * t ^ 2 + 722 * u ^ 2 * t ^ 3 + 272 * u * t ^ 4 + 40 * t ^ 5 + 230 * u ^ 4
      + 528 * u ^ 3 * t + 506 * u ^ 2 * t ^ 2 + 250 * u * t ^ 3 + 50 * t ^ 4 + 106 * u ^ 3
      + 174 * u ^ 2 * t + 108 * u * t ^ 2 + 28 * t ^ 3 + 24 * u ^ 2 + 22 * u * t + 6 * t ^ 2
      + 2 * u)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern1, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 2)` of the box `S1I4`: a product of simple factors and a polynomial
with 34 terms and no negative coefficient. -/
theorem s1i4_c42 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern2 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (68 * u ^ 7 + 314 * u ^ 6 * t
      + 604 * u ^ 5 * t ^ 2 + 616 * u ^ 4 * t ^ 3 + 348 * u ^ 3 * t ^ 4 + 102 * u ^ 2 * t ^ 5
      + 12 * u * t ^ 6 + 306 * u ^ 6 + 1228 * u ^ 5 * t + 2060 * u ^ 4 * t ^ 2
      + 1816 * u ^ 3 * t ^ 3 + 864 * u ^ 2 * t ^ 4 + 204 * u * t ^ 5 + 18 * t ^ 6 + 568 * u ^ 5
      + 1912 * u ^ 4 * t + 2634 * u ^ 3 * t ^ 2 + 1820 * u ^ 2 * t ^ 3 + 612 * u * t ^ 4
      + 78 * t ^ 5 + 556 * u ^ 4 + 1496 * u ^ 3 * t + 1576 * u ^ 2 * t ^ 2 + 752 * u * t ^ 3
      + 132 * t ^ 4 + 302 * u ^ 3 + 604 * u ^ 2 * t + 434 * u * t ^ 2 + 108 * t ^ 3 + 86 * u ^ 2
      + 112 * u * t + 42 * t ^ 2 + 10 * u + 6 * t)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern2, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 3)` of the box `S1I4`: a product of simple factors and a polynomial
with 27 terms and no negative coefficient. -/
theorem s1i4_c43 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern3 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) * (64 * u ^ 6 + 228 * u ^ 5 * t
      + 314 * u ^ 4 * t ^ 2 + 208 * u ^ 3 * t ^ 3 + 66 * u ^ 2 * t ^ 4 + 8 * u * t ^ 5 + 260 * u ^ 5
      + 816 * u ^ 4 * t + 966 * u ^ 3 * t ^ 2 + 532 * u ^ 2 * t ^ 3 + 134 * u * t ^ 4 + 12 * t ^ 5
      + 422 * u ^ 4 + 1088 * u ^ 3 * t + 1002 * u ^ 2 * t ^ 2 + 386 * u * t ^ 3 + 52 * t ^ 4
      + 346 * u ^ 3 + 684 * u ^ 2 * t + 432 * u * t ^ 2 + 86 * t ^ 3 + 148 * u ^ 2 + 202 * u * t
      + 66 * t ^ 2 + 30 * u + 22 * t + 2)
    from by positivity).trans_eq (by
    simp only [cf, bern4, bern3, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12,
      gS1_13, gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- The coefficient `(4, 4)` of the box `S1I4`: a product of simple factors and a polynomial
with 20 terms and no negative coefficient. -/
theorem s1i4_c44 {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ cf bern4 bern4 (gS1 u (u + t)) u t (u + t + 1) (u + t) 0 (u + 1) :=
  (show (0 : ℝ) ≤ u ^ 3 * (u + 1) ^ 2 * (u + t) ^ 3 * (u + t + 1) ^ 2 * (24 * u ^ 5 + 56 * u ^ 4 * t
      + 46 * u ^ 3 * t ^ 2 + 16 * u ^ 2 * t ^ 3 + 2 * u * t ^ 4 + 96 * u ^ 4 + 184 * u ^ 3 * t
      + 122 * u ^ 2 * t ^ 2 + 33 * u * t ^ 3 + 3 * t ^ 4 + 138 * u ^ 3 + 200 * u ^ 2 * t
      + 91 * u * t ^ 2 + 13 * t ^ 3 + 94 * u ^ 2 + 91 * u * t + 21 * t ^ 2 + 31 * u + 15 * t + 4)
    from by positivity).trans_eq (by
    simp only [cf, bern4, gS1, gS1_00, gS1_01, gS1_02, gS1_03, gS1_10, gS1_11, gS1_12, gS1_13,
      gS1_20, gS1_21, gS1_22, gS1_23, gS1_30, gS1_31, gS1_32, gS1_40, gS1_41]
    ring)

/-- **The box `I4` of the sheet `S1`:** `x = u`, `y = u + t`, `t ≤ x ν ≤ y + 1` and
`0 ≤ y μ ≤ x + 1`. -/
theorem gamS1_boxI4 {u t mu nu : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hmu : 0 ≤ mu)
    (h2 : t ≤ nu * u) (h2' : nu * u ≤ u + t + 1) (h1 : mu * (u + t) ≤ u + 1) :
    0 ≤ gamS1 u (u + t) mu nu := by
  have hy : 0 < u + t := by linarith only [hu, ht]
  exact nonneg_bb hu (by linarith only [hu]) h2 h2' hy (by linarith only [hu])
    (mul_nonneg hmu hy.le) h1
    (s1i4_c00 hu.le ht) (s1i4_c01 hu.le ht) (s1i4_c02 hu.le ht) (s1i4_c03 hu.le ht)
    (s1i4_c04 hu.le ht) (s1i4_c10 hu.le ht) (s1i4_c11 hu.le ht) (s1i4_c12 hu.le ht)
    (s1i4_c13 hu.le ht) (s1i4_c14 hu.le ht) (s1i4_c20 hu.le ht) (s1i4_c21 hu.le ht)
    (s1i4_c22 hu.le ht) (s1i4_c23 hu.le ht) (s1i4_c24 hu.le ht) (s1i4_c30 hu.le ht)
    (s1i4_c31 hu.le ht) (s1i4_c32 hu.le ht) (s1i4_c33 hu.le ht) (s1i4_c34 hu.le ht)
    (s1i4_c40 hu.le ht) (s1i4_c41 hu.le ht) (s1i4_c42 hu.le ht) (s1i4_c43 hu.le ht)
    (s1i4_c44 hu.le ht)

/-! ## The sheet `S1` -/

/-- **THEOREM A (b) OF SH1: THE POLYNOMIAL `Γ` OF THE SHEET `S1` IS NOT NEGATIVE WHERE
`x ν ≤ y + 1`.**  For `x, y > 0` and `μ, ν ≥ 0`.  The region is the union of the five boxes:
`x + 1 ≤ y μ` (`O`), and for `y μ < x + 1`: `y ≤ x` with `y μ < x - y` (`I1`) or `x - y ≤ y μ`
(`I2`), and `x ≤ y` with `x ν < y - x` (`I3`) or `y - x ≤ x ν` (`I4`).  Blind to the field. -/
theorem gamS1_nonneg {x y mu nu : ℝ} (hx : 0 < x) (hy : 0 < y) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (h1 : x * nu ≤ y + 1) : 0 ≤ gamS1 x y mu nu := by
  rcases le_or_gt (x + 1) (mu * y) with hO | hI
  · exact gamS1_boxO hx hy hnu hO (by linarith only [h1])
  rcases le_total y x with hxy | hxy
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = y + t := ⟨x - y, by ring⟩
    have ht : 0 ≤ t := by linarith only [hxy]
    rcases lt_or_ge (mu * y) t with h | h
    · exact gamS1_boxI1 hy (lt_of_le_of_lt (mul_nonneg hmu hy.le) h) hmu hnu h.le
        (by linarith only [h1])
    · exact gamS1_boxI2 hy ht hnu h (by linarith only [hI]) (by linarith only [h1])
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, y = x + t := ⟨y - x, by ring⟩
    have ht : 0 ≤ t := by linarith only [hxy]
    rcases lt_or_ge (nu * x) t with h | h
    · exact gamS1_boxI3 hx (lt_of_le_of_lt (mul_nonneg hnu hx.le) h) hmu hnu h.le
        (by linarith only [hI])
    · exact gamS1_boxI4 hx ht hmu h (by linarith only [h1]) (by linarith only [hI])

/-! ## The sheet `Sn`: the coefficients of `Γ_S1` with reversed exponents -/

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^0 ν^0` of `Γ_S1`. -/
def gS1r_00 (x y w : ℝ) : ℝ :=
  2 * x ^ 6 * y * w ^ 3 + 3 * x ^ 6 * w ^ 4 + 8 * x ^ 5 * y * w ^ 3 + 10 * x ^ 5 * w ^ 4
    - 2 * x ^ 4 * y ^ 3 * w - 6 * x ^ 4 * y ^ 2 * w ^ 2 + 8 * x ^ 4 * y * w ^ 3 + 11 * x ^ 4 * w ^ 4
    + 4 * x ^ 3 * y ^ 4 - 12 * x ^ 3 * y ^ 2 * w ^ 2 + 4 * x ^ 3 * w ^ 4 + 11 * x ^ 2 * y ^ 4
    + 8 * x ^ 2 * y ^ 3 * w - 6 * x ^ 2 * y ^ 2 * w ^ 2 - 2 * x ^ 2 * y * w ^ 3 + 10 * x * y ^ 4
    + 8 * x * y ^ 3 * w + 3 * y ^ 4 + 2 * y ^ 3 * w

/-- The polynomial `gS1r_00` is `x⁶ y⁴ gS1_00 (1 / x) (w / y)`. -/
theorem gS1_00_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_00 (1 / x) (w / y) = gS1r_00 x y w := by
  unfold gS1_00 gS1r_00
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^0 ν^1` of `Γ_S1`. -/
def gS1r_01 (x y w : ℝ) : ℝ :=
  x ^ 6 * w ^ 4 + 2 * x ^ 5 * y ^ 2 * w ^ 2 + 2 * x ^ 5 * y * w ^ 3 + 4 * x ^ 5 * w ^ 4
    - 6 * x ^ 4 * y ^ 3 * w - 4 * x ^ 4 * y ^ 2 * w ^ 2 + 5 * x ^ 4 * w ^ 4 + 10 * x ^ 3 * y ^ 4
    - 6 * x ^ 3 * y ^ 3 * w - 12 * x ^ 3 * y ^ 2 * w ^ 2 - 6 * x ^ 3 * y * w ^ 3 + 2 * x ^ 3 * w ^ 4
    + 27 * x ^ 2 * y ^ 4 + 8 * x ^ 2 * y ^ 3 * w - 4 * x ^ 2 * y ^ 2 * w ^ 2 - 4 * x ^ 2 * y * w ^ 3
    + 24 * x * y ^ 4 + 10 * x * y ^ 3 * w + 2 * x * y ^ 2 * w ^ 2 + 7 * y ^ 4 + 2 * y ^ 3 * w

/-- The polynomial `gS1r_01` is `x⁶ y⁴ gS1_01 (1 / x) (w / y)`. -/
theorem gS1_01_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_01 (1 / x) (w / y) = gS1r_01 x y w := by
  unfold gS1_01 gS1r_01
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^0 ν^2` of `Γ_S1`. -/
def gS1r_02 (x y w : ℝ) : ℝ :=
  2 * x ^ 5 * y ^ 2 * w ^ 2 + 2 * x ^ 5 * y * w ^ 3 - 4 * x ^ 4 * y ^ 3 * w
    + 2 * x ^ 4 * y ^ 2 * w ^ 2 + 4 * x ^ 4 * y * w ^ 3 + 8 * x ^ 3 * y ^ 4 - 4 * x ^ 3 * y ^ 3 * w
    + 2 * x ^ 3 * y * w ^ 3 + 21 * x ^ 2 * y ^ 4 + 4 * x ^ 2 * y ^ 3 * w + 2 * x ^ 2 * y ^ 2 * w ^ 2
    + 18 * x * y ^ 4 + 4 * x * y ^ 3 * w + 2 * x * y ^ 2 * w ^ 2 + 5 * y ^ 4

/-- The polynomial `gS1r_02` is `x⁶ y⁴ gS1_02 (1 / x) (w / y)`. -/
theorem gS1_02_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_02 (1 / x) (w / y) = gS1r_02 x y w := by
  unfold gS1_02 gS1r_02
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^0 ν^3` of `Γ_S1`. -/
def gS1r_03 (x y w : ℝ) : ℝ :=
  2 * x ^ 3 * y ^ 4 + 2 * x ^ 3 * y ^ 3 * w + 5 * x ^ 2 * y ^ 4 + 4 * x ^ 2 * y ^ 3 * w
    + 4 * x * y ^ 4 + 2 * x * y ^ 3 * w + y ^ 4

/-- The polynomial `gS1r_03` is `x⁶ y⁴ gS1_03 (1 / x) (w / y)`. -/
theorem gS1_03_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_03 (1 / x) (w / y) = gS1r_03 x y w := by
  unfold gS1_03 gS1r_03
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^1 ν^0` of `Γ_S1`. -/
def gS1r_10 (x y w : ℝ) : ℝ :=
  8 * x ^ 6 * y * w ^ 3 + 12 * x ^ 6 * w ^ 4 + 26 * x ^ 5 * y * w ^ 3 + 34 * x ^ 5 * w ^ 4
    - 6 * x ^ 4 * y ^ 2 * w ^ 2 + 26 * x ^ 4 * y * w ^ 3 + 32 * x ^ 4 * w ^ 4 + 2 * x ^ 3 * y ^ 4
    - 14 * x ^ 3 * y ^ 2 * w ^ 2 + 6 * x ^ 3 * y * w ^ 3 + 10 * x ^ 3 * w ^ 4 + 4 * x ^ 2 * y ^ 4
    - 10 * x ^ 2 * y ^ 2 * w ^ 2 - 2 * x ^ 2 * y * w ^ 3 + 2 * x * y ^ 4 - 2 * x * y ^ 2 * w ^ 2

/-- The polynomial `gS1r_10` is `x⁶ y⁴ gS1_10 (1 / x) (w / y)`. -/
theorem gS1_10_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_10 (1 / x) (w / y) = gS1r_10 x y w := by
  unfold gS1_10 gS1r_10
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^1 ν^1` of `Γ_S1`. -/
def gS1r_11 (x y w : ℝ) : ℝ :=
  2 * x ^ 6 * y * w ^ 3 + 6 * x ^ 6 * w ^ 4 + 4 * x ^ 5 * y ^ 2 * w ^ 2 + 10 * x ^ 5 * y * w ^ 3
    + 20 * x ^ 5 * w ^ 4 - 4 * x ^ 4 * y ^ 3 * w + 8 * x ^ 4 * y * w ^ 3 + 22 * x ^ 4 * w ^ 4
    + 6 * x ^ 3 * y ^ 4 - 12 * x ^ 3 * y ^ 3 * w - 16 * x ^ 3 * y ^ 2 * w ^ 2
    - 8 * x ^ 3 * y * w ^ 3 + 8 * x ^ 3 * w ^ 4 + 12 * x ^ 2 * y ^ 4 - 12 * x ^ 2 * y ^ 3 * w
    - 14 * x ^ 2 * y ^ 2 * w ^ 2 - 8 * x ^ 2 * y * w ^ 3 + 6 * x * y ^ 4 - 4 * x * y ^ 3 * w
    - 2 * x * y ^ 2 * w ^ 2

/-- The polynomial `gS1r_11` is `x⁶ y⁴ gS1_11 (1 / x) (w / y)`. -/
theorem gS1_11_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_11 (1 / x) (w / y) = gS1r_11 x y w := by
  unfold gS1_11 gS1r_11
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^1 ν^2` of `Γ_S1`. -/
def gS1r_12 (x y w : ℝ) : ℝ :=
  6 * x ^ 5 * y ^ 2 * w ^ 2 + 6 * x ^ 5 * y * w ^ 3 - 4 * x ^ 4 * y ^ 3 * w
    + 14 * x ^ 4 * y ^ 2 * w ^ 2 + 12 * x ^ 4 * y * w ^ 3 + 6 * x ^ 3 * y ^ 4
    - 12 * x ^ 3 * y ^ 3 * w + 8 * x ^ 3 * y ^ 2 * w ^ 2 + 4 * x ^ 3 * y * w ^ 3
    + 12 * x ^ 2 * y ^ 4 - 12 * x ^ 2 * y ^ 3 * w + 2 * x ^ 2 * y ^ 2 * w ^ 2
    - 2 * x ^ 2 * y * w ^ 3 + 6 * x * y ^ 4 - 4 * x * y ^ 3 * w + 2 * x * y ^ 2 * w ^ 2

/-- The polynomial `gS1r_12` is `x⁶ y⁴ gS1_12 (1 / x) (w / y)`. -/
theorem gS1_12_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_12 (1 / x) (w / y) = gS1r_12 x y w := by
  unfold gS1_12 gS1r_12
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^1 ν^3` of `Γ_S1`. -/
def gS1r_13 (x y w : ℝ) : ℝ :=
  2 * x ^ 3 * y ^ 4 - 2 * x ^ 3 * y ^ 2 * w ^ 2 + 4 * x ^ 2 * y ^ 4 - 2 * x ^ 2 * y ^ 2 * w ^ 2
    + 2 * x * y ^ 4

/-- The polynomial `gS1r_13` is `x⁶ y⁴ gS1_13 (1 / x) (w / y)`. -/
theorem gS1_13_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_13 (1 / x) (w / y) = gS1r_13 x y w := by
  unfold gS1_13 gS1r_13
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^2 ν^0` of `Γ_S1`. -/
def gS1r_20 (x y w : ℝ) : ℝ :=
  12 * x ^ 6 * y * w ^ 3 + 18 * x ^ 6 * w ^ 4 + 32 * x ^ 5 * y * w ^ 3 + 44 * x ^ 5 * w ^ 4
    - 7 * x ^ 4 * y ^ 2 * w ^ 2 + 22 * x ^ 4 * y * w ^ 3 + 33 * x ^ 4 * w ^ 4
    - 2 * x ^ 3 * y ^ 3 * w - 14 * x ^ 3 * y ^ 2 * w ^ 2 - 2 * x ^ 3 * y * w ^ 3 + 6 * x ^ 3 * w ^ 4
    - 2 * x ^ 2 * y ^ 3 * w - 6 * x ^ 2 * y ^ 2 * w ^ 2 - 2 * x ^ 2 * y * w ^ 3

/-- The polynomial `gS1r_20` is `x⁶ y⁴ gS1_20 (1 / x) (w / y)`. -/
theorem gS1_20_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_20 (1 / x) (w / y) = gS1r_20 x y w := by
  unfold gS1_20 gS1r_20
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^2 ν^1` of `Γ_S1`. -/
def gS1r_21 (x y w : ℝ) : ℝ :=
  6 * x ^ 6 * y * w ^ 3 + 12 * x ^ 6 * w ^ 4 + 4 * x ^ 5 * y ^ 2 * w ^ 2 + 22 * x ^ 5 * y * w ^ 3
    + 36 * x ^ 5 * w ^ 4 + x ^ 4 * y ^ 2 * w ^ 2 + 18 * x ^ 4 * y * w ^ 3 + 33 * x ^ 4 * w ^ 4
    - 6 * x ^ 3 * y ^ 3 * w - 12 * x ^ 3 * y ^ 2 * w ^ 2 - 4 * x ^ 3 * y * w ^ 3 + 8 * x ^ 3 * w ^ 4
    - 6 * x ^ 2 * y ^ 3 * w - 6 * x ^ 2 * y ^ 2 * w ^ 2 - 2 * x ^ 2 * y * w ^ 3

/-- The polynomial `gS1r_21` is `x⁶ y⁴ gS1_21 (1 / x) (w / y)`. -/
theorem gS1_21_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_21 (1 / x) (w / y) = gS1r_21 x y w := by
  unfold gS1_21 gS1r_21
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^2 ν^2` of `Γ_S1`. -/
def gS1r_22 (x y w : ℝ) : ℝ :=
  6 * x ^ 5 * y ^ 2 * w ^ 2 + 6 * x ^ 5 * y * w ^ 3 + 14 * x ^ 4 * y ^ 2 * w ^ 2
    + 8 * x ^ 4 * y * w ^ 3 - 6 * x ^ 3 * y ^ 3 * w + 6 * x ^ 3 * y ^ 2 * w ^ 2
    - 2 * x ^ 3 * y * w ^ 3 - 6 * x ^ 2 * y ^ 3 * w + x ^ 2 * y ^ 2 * w ^ 2 - 2 * x ^ 2 * y * w ^ 3

/-- The polynomial `gS1r_22` is `x⁶ y⁴ gS1_22 (1 / x) (w / y)`. -/
theorem gS1_22_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_22 (1 / x) (w / y) = gS1r_22 x y w := by
  unfold gS1_22 gS1r_22
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^2 ν^3` of `Γ_S1`. -/
def gS1r_23 (x y w : ℝ) : ℝ :=
  -2 * x ^ 3 * y ^ 3 * w - 2 * x ^ 3 * y ^ 2 * w ^ 2 - 2 * x ^ 2 * y ^ 3 * w - x ^ 2 * y ^ 2 * w ^ 2

/-- The polynomial `gS1r_23` is `x⁶ y⁴ gS1_23 (1 / x) (w / y)`. -/
theorem gS1_23_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_23 (1 / x) (w / y) = gS1r_23 x y w := by
  unfold gS1_23 gS1r_23
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^3 ν^0` of `Γ_S1`. -/
def gS1r_30 (x y w : ℝ) : ℝ :=
  8 * x ^ 6 * y * w ^ 3 + 12 * x ^ 6 * w ^ 4 + 18 * x ^ 5 * y * w ^ 3 + 26 * x ^ 5 * w ^ 4
    - 2 * x ^ 4 * y ^ 2 * w ^ 2 + 10 * x ^ 4 * y * w ^ 3 + 16 * x ^ 4 * w ^ 4
    - 2 * x ^ 3 * y ^ 2 * w ^ 2 + 2 * x ^ 3 * w ^ 4

/-- The polynomial `gS1r_30` is `x⁶ y⁴ gS1_30 (1 / x) (w / y)`. -/
theorem gS1_30_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_30 (1 / x) (w / y) = gS1r_30 x y w := by
  unfold gS1_30 gS1r_30
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^3 ν^1` of `Γ_S1`. -/
def gS1r_31 (x y w : ℝ) : ℝ :=
  6 * x ^ 6 * y * w ^ 3 + 10 * x ^ 6 * w ^ 4 + 2 * x ^ 5 * y ^ 2 * w ^ 2 + 18 * x ^ 5 * y * w ^ 3
    + 26 * x ^ 5 * w ^ 4 + 12 * x ^ 4 * y * w ^ 3 + 18 * x ^ 4 * w ^ 4 - 2 * x ^ 3 * y ^ 2 * w ^ 2
    + 2 * x ^ 3 * w ^ 4

/-- The polynomial `gS1r_31` is `x⁶ y⁴ gS1_31 (1 / x) (w / y)`. -/
theorem gS1_31_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_31 (1 / x) (w / y) = gS1r_31 x y w := by
  unfold gS1_31 gS1r_31
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^3 ν^2` of `Γ_S1`. -/
def gS1r_32 (x y w : ℝ) : ℝ :=
  2 * x ^ 5 * y ^ 2 * w ^ 2 + 2 * x ^ 5 * y * w ^ 3 + 2 * x ^ 4 * y ^ 2 * w ^ 2
    - 2 * x ^ 3 * y * w ^ 3

/-- The polynomial `gS1r_32` is `x⁶ y⁴ gS1_32 (1 / x) (w / y)`. -/
theorem gS1_32_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_32 (1 / x) (w / y) = gS1r_32 x y w := by
  unfold gS1_32 gS1r_32
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^4 ν^0` of `Γ_S1`. -/
def gS1r_40 (x y w : ℝ) : ℝ :=
  2 * x ^ 6 * y * w ^ 3 + 3 * x ^ 6 * w ^ 4 + 4 * x ^ 5 * y * w ^ 3 + 6 * x ^ 5 * w ^ 4
    + 2 * x ^ 4 * y * w ^ 3 + 3 * x ^ 4 * w ^ 4

/-- The polynomial `gS1r_40` is `x⁶ y⁴ gS1_40 (1 / x) (w / y)`. -/
theorem gS1_40_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_40 (1 / x) (w / y) = gS1r_40 x y w := by
  unfold gS1_40 gS1r_40
  field_simp
  ring

/-- The polynomial `x⁶ y⁴ g(1 / x, w / y)` for the coefficient `g` of `μ^4 ν^1` of `Γ_S1`. -/
def gS1r_41 (x y w : ℝ) : ℝ :=
  2 * x ^ 6 * y * w ^ 3 + 3 * x ^ 6 * w ^ 4 + 4 * x ^ 5 * y * w ^ 3 + 6 * x ^ 5 * w ^ 4
    + 2 * x ^ 4 * y * w ^ 3 + 3 * x ^ 4 * w ^ 4

/-- The polynomial `gS1r_41` is `x⁶ y⁴ gS1_41 (1 / x) (w / y)`. -/
theorem gS1_41_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : ℝ) :
    x ^ 6 * y ^ 4 * gS1_41 (1 / x) (w / y) = gS1r_41 x y w := by
  unfold gS1_41 gS1r_41
  field_simp
  ring

/-- The coefficients of `Γ_S1` with reversed exponents. -/
def gS1r (x y w : ℝ) : Coef :=
  ⟨(gS1r_00 x y w), (gS1r_01 x y w), (gS1r_02 x y w), (gS1r_03 x y w), 0,
    (gS1r_10 x y w), (gS1r_11 x y w), (gS1r_12 x y w), (gS1r_13 x y w), 0,
    (gS1r_20 x y w), (gS1r_21 x y w), (gS1r_22 x y w), (gS1r_23 x y w), 0,
    (gS1r_30 x y w), (gS1r_31 x y w), (gS1r_32 x y w), 0, 0,
    (gS1r_40 x y w), (gS1r_41 x y w), 0, 0, 0⟩

/-- **The polynomial `Γ_S1` at a point with inverse coordinates.**
`x⁶ y⁴ Γ_S1(1 / x, w / y, μ, ν)` is the polynomial with the reversed coefficients. -/
theorem gS1_rev {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w mu nu : ℝ) :
    x ^ 6 * y ^ 4 * gamS1 (1 / x) (w / y) mu nu = poly2 (gS1r x y w) mu nu := by
  simp only [gamS1, poly2, gS1, gS1r]
  linear_combination gS1_00_rev hx hy w + nu * gS1_01_rev hx hy w + nu ^ 2 * gS1_02_rev hx hy w
    + nu ^ 3 * gS1_03_rev hx hy w + mu * gS1_10_rev hx hy w + (mu * nu) * gS1_11_rev hx hy w
    + (mu * nu ^ 2) * gS1_12_rev hx hy w + (mu * nu ^ 3) * gS1_13_rev hx hy w
    + mu ^ 2 * gS1_20_rev hx hy w + (mu ^ 2 * nu) * gS1_21_rev hx hy w
    + (mu ^ 2 * nu ^ 2) * gS1_22_rev hx hy w + (mu ^ 2 * nu ^ 3) * gS1_23_rev hx hy w
    + mu ^ 3 * gS1_30_rev hx hy w + (mu ^ 3 * nu) * gS1_31_rev hx hy w
    + (mu ^ 3 * nu ^ 2) * gS1_32_rev hx hy w + mu ^ 4 * gS1_40_rev hx hy w
    + (mu ^ 4 * nu) * gS1_41_rev hx hy w

/-! ## The sheet `Sn` -/

/-- The coefficient of `μ^0 ν^0` of the polynomial `Γ` of the sheet `Sn`: 19 terms. -/
def gSn_00 (x y : ℝ) : ℝ :=
  2 * x ^ 6 * y - 2 * x ^ 4 * y ^ 3 + 4 * x ^ 3 * y ^ 4 + 3 * x ^ 6 + 8 * x ^ 5 * y
    - 6 * x ^ 4 * y ^ 2 + 11 * x ^ 2 * y ^ 4 + 10 * x ^ 5 + 8 * x ^ 4 * y - 12 * x ^ 3 * y ^ 2
    + 8 * x ^ 2 * y ^ 3 + 10 * x * y ^ 4 + 11 * x ^ 4 - 6 * x ^ 2 * y ^ 2 + 8 * x * y ^ 3
    + 3 * y ^ 4 + 4 * x ^ 3 - 2 * x ^ 2 * y + 2 * y ^ 3

/-- The coefficient of `μ^0 ν^1` of the polynomial `Γ` of the sheet `Sn`: 16 terms. -/
def gSn_01 (x y : ℝ) : ℝ :=
  8 * x ^ 6 * y + 2 * x ^ 3 * y ^ 4 + 12 * x ^ 6 + 26 * x ^ 5 * y - 6 * x ^ 4 * y ^ 2
    + 4 * x ^ 2 * y ^ 4 + 34 * x ^ 5 + 26 * x ^ 4 * y - 14 * x ^ 3 * y ^ 2 + 2 * x * y ^ 4
    + 32 * x ^ 4 + 6 * x ^ 3 * y - 10 * x ^ 2 * y ^ 2 + 10 * x ^ 3 - 2 * x ^ 2 * y - 2 * x * y ^ 2

/-- The coefficient of `μ^0 ν^2` of the polynomial `Γ` of the sheet `Sn`: 14 terms. -/
def gSn_02 (x y : ℝ) : ℝ :=
  12 * x ^ 6 * y + 18 * x ^ 6 + 32 * x ^ 5 * y - 7 * x ^ 4 * y ^ 2 - 2 * x ^ 3 * y ^ 3 + 44 * x ^ 5
    + 22 * x ^ 4 * y - 14 * x ^ 3 * y ^ 2 - 2 * x ^ 2 * y ^ 3 + 33 * x ^ 4 - 2 * x ^ 3 * y
    - 6 * x ^ 2 * y ^ 2 + 6 * x ^ 3 - 2 * x ^ 2 * y

/-- The coefficient of `μ^0 ν^3` of the polynomial `Γ` of the sheet `Sn`: 9 terms. -/
def gSn_03 (x y : ℝ) : ℝ :=
  8 * x ^ 6 * y + 12 * x ^ 6 + 18 * x ^ 5 * y - 2 * x ^ 4 * y ^ 2 + 26 * x ^ 5 + 10 * x ^ 4 * y
    - 2 * x ^ 3 * y ^ 2 + 16 * x ^ 4 + 2 * x ^ 3

/-- The coefficient of `μ^0 ν^4` of the polynomial `Γ` of the sheet `Sn`: 6 terms. -/
def gSn_04 (x y : ℝ) : ℝ :=
  2 * x ^ 6 * y + 3 * x ^ 6 + 4 * x ^ 5 * y + 6 * x ^ 5 + 2 * x ^ 4 * y + 3 * x ^ 4

/-- The coefficient of `μ^1 ν^0` of the polynomial `Γ` of the sheet `Sn`: 21 terms. -/
def gSn_10 (x y : ℝ) : ℝ :=
  2 * x ^ 6 * y + 2 * x ^ 5 * y ^ 2 - 4 * x ^ 4 * y ^ 3 + 2 * x ^ 3 * y ^ 4 + 7 * x ^ 6
    + 10 * x ^ 5 * y - 4 * x ^ 4 * y ^ 2 - 6 * x ^ 3 * y ^ 3 + 5 * x ^ 2 * y ^ 4 + 24 * x ^ 5
    + 8 * x ^ 4 * y - 12 * x ^ 3 * y ^ 2 + 4 * x * y ^ 4 + 27 * x ^ 4 - 6 * x ^ 3 * y
    - 4 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + y ^ 4 + 10 * x ^ 3 - 6 * x ^ 2 * y + 2 * x * y ^ 2

/-- The coefficient of `μ^1 ν^1` of the polynomial `Γ` of the sheet `Sn`: 20 terms. -/
def gSn_11 (x y : ℝ) : ℝ :=
  10 * x ^ 6 * y + 4 * x ^ 5 * y ^ 2 - 4 * x ^ 4 * y ^ 3 + 2 * x ^ 3 * y ^ 4 + 30 * x ^ 6
    + 36 * x ^ 5 * y - 12 * x ^ 3 * y ^ 3 + 4 * x ^ 2 * y ^ 4 + 88 * x ^ 5 + 34 * x ^ 4 * y
    - 16 * x ^ 3 * y ^ 2 - 12 * x ^ 2 * y ^ 3 + 2 * x * y ^ 4 + 86 * x ^ 4 - 2 * x ^ 3 * y
    - 14 * x ^ 2 * y ^ 2 - 4 * x * y ^ 3 + 28 * x ^ 3 - 10 * x ^ 2 * y - 2 * x * y ^ 2

/-- The coefficient of `μ^1 ν^2` of the polynomial `Γ` of the sheet `Sn`: 15 terms. -/
def gSn_12 (x y : ℝ) : ℝ :=
  18 * x ^ 6 * y + 4 * x ^ 5 * y ^ 2 + 48 * x ^ 6 + 54 * x ^ 5 * y + x ^ 4 * y ^ 2
    - 4 * x ^ 3 * y ^ 3 + 124 * x ^ 5 + 40 * x ^ 4 * y - 12 * x ^ 3 * y ^ 2 - 4 * x ^ 2 * y ^ 3
    + 99 * x ^ 4 - 6 * x ^ 3 * y - 6 * x ^ 2 * y ^ 2 + 20 * x ^ 3 - 4 * x ^ 2 * y

/-- The coefficient of `μ^1 ν^3` of the polynomial `Γ` of the sheet `Sn`: 9 terms. -/
def gSn_13 (x y : ℝ) : ℝ :=
  14 * x ^ 6 * y + 2 * x ^ 5 * y ^ 2 + 34 * x ^ 6 + 36 * x ^ 5 * y + 78 * x ^ 5 + 22 * x ^ 4 * y
    - 2 * x ^ 3 * y ^ 2 + 50 * x ^ 4 + 6 * x ^ 3

/-- The coefficient of `μ^1 ν^4` of the polynomial `Γ` of the sheet `Sn`: 6 terms. -/
def gSn_14 (x y : ℝ) : ℝ :=
  4 * x ^ 6 * y + 9 * x ^ 6 + 8 * x ^ 5 * y + 18 * x ^ 5 + 4 * x ^ 4 * y + 9 * x ^ 4

/-- The coefficient of `μ^2 ν^0` of the polynomial `Γ` of the sheet `Sn`: 15 terms. -/
def gSn_20 (x y : ℝ) : ℝ :=
  2 * x ^ 5 * y ^ 2 + 5 * x ^ 6 + 4 * x ^ 5 * y + 2 * x ^ 4 * y ^ 2 + 2 * x ^ 3 * y ^ 3 + 18 * x ^ 5
    + 4 * x ^ 4 * y + 4 * x ^ 2 * y ^ 3 + 21 * x ^ 4 - 4 * x ^ 3 * y + 2 * x ^ 2 * y ^ 2
    + 2 * x * y ^ 3 + 8 * x ^ 3 - 4 * x ^ 2 * y + 2 * x * y ^ 2

/-- The coefficient of `μ^2 ν^1` of the polynomial `Γ` of the sheet `Sn`: 14 terms. -/
def gSn_21 (x y : ℝ) : ℝ :=
  2 * x ^ 6 * y + 6 * x ^ 5 * y ^ 2 + 24 * x ^ 6 + 16 * x ^ 5 * y + 14 * x ^ 4 * y ^ 2 + 74 * x ^ 5
    + 20 * x ^ 4 * y + 8 * x ^ 3 * y ^ 2 + 76 * x ^ 4 - 4 * x ^ 3 * y + 2 * x ^ 2 * y ^ 2
    + 26 * x ^ 3 - 10 * x ^ 2 * y + 2 * x * y ^ 2

/-- The coefficient of `μ^2 ν^2` of the polynomial `Γ` of the sheet `Sn`: 15 terms. -/
def gSn_22 (x y : ℝ) : ℝ :=
  6 * x ^ 6 * y + 6 * x ^ 5 * y ^ 2 + 42 * x ^ 6 + 28 * x ^ 5 * y + 14 * x ^ 4 * y ^ 2
    - 2 * x ^ 3 * y ^ 3 + 116 * x ^ 5 + 26 * x ^ 4 * y + 6 * x ^ 3 * y ^ 2 - 2 * x ^ 2 * y ^ 3
    + 99 * x ^ 4 - 6 * x ^ 3 * y + x ^ 2 * y ^ 2 + 22 * x ^ 3 - 4 * x ^ 2 * y

/-- The coefficient of `μ^2 ν^3` of the polynomial `Γ` of the sheet `Sn`: 10 terms. -/
def gSn_23 (x y : ℝ) : ℝ :=
  6 * x ^ 6 * y + 2 * x ^ 5 * y ^ 2 + 32 * x ^ 6 + 20 * x ^ 5 * y + 2 * x ^ 4 * y ^ 2 + 78 * x ^ 5
    + 12 * x ^ 4 * y + 52 * x ^ 4 - 2 * x ^ 3 * y + 6 * x ^ 3

/-- The coefficient of `μ^2 ν^4` of the polynomial `Γ` of the sheet `Sn`: 6 terms. -/
def gSn_24 (x y : ℝ) : ℝ :=
  2 * x ^ 6 * y + 9 * x ^ 6 + 4 * x ^ 5 * y + 18 * x ^ 5 + 2 * x ^ 4 * y + 9 * x ^ 4

/-- The coefficient of `μ^3 ν^0` of the polynomial `Γ` of the sheet `Sn`: 7 terms. -/
def gSn_30 (x y : ℝ) : ℝ :=
  x ^ 6 + 2 * x ^ 5 * y + 4 * x ^ 5 + 4 * x ^ 4 * y + 5 * x ^ 4 + 2 * x ^ 3 * y + 2 * x ^ 3

/-- The coefficient of `μ^3 ν^1` of the polynomial `Γ` of the sheet `Sn`: 10 terms. -/
def gSn_31 (x y : ℝ) : ℝ :=
  6 * x ^ 6 + 6 * x ^ 5 * y + 20 * x ^ 5 + 12 * x ^ 4 * y - 2 * x ^ 3 * y ^ 2 + 22 * x ^ 4
    + 4 * x ^ 3 * y - 2 * x ^ 2 * y ^ 2 + 8 * x ^ 3 - 2 * x ^ 2 * y

/-- The coefficient of `μ^3 ν^2` of the polynomial `Γ` of the sheet `Sn`: 10 terms. -/
def gSn_32 (x y : ℝ) : ℝ :=
  12 * x ^ 6 + 6 * x ^ 5 * y + 36 * x ^ 5 + 8 * x ^ 4 * y - 2 * x ^ 3 * y ^ 2 + 33 * x ^ 4
    - 2 * x ^ 3 * y - x ^ 2 * y ^ 2 + 8 * x ^ 3 - 2 * x ^ 2 * y

/-- The coefficient of `μ^3 ν^3` of the polynomial `Γ` of the sheet `Sn`: 6 terms. -/
def gSn_33 (x y : ℝ) : ℝ :=
  10 * x ^ 6 + 2 * x ^ 5 * y + 26 * x ^ 5 + 18 * x ^ 4 - 2 * x ^ 3 * y + 2 * x ^ 3

/-- The coefficient of `μ^3 ν^4` of the polynomial `Γ` of the sheet `Sn`: 3 terms. -/
def gSn_34 (x _y : ℝ) : ℝ :=
  3 * x ^ 6 + 6 * x ^ 5 + 3 * x ^ 4

/-- The coefficients of the polynomial `Γ` of the sheet `Sn`. -/
def gSn (x y : ℝ) : Coef :=
  ⟨(gSn_00 x y), (gSn_01 x y), (gSn_02 x y), (gSn_03 x y), (gSn_04 x y),
    (gSn_10 x y), (gSn_11 x y), (gSn_12 x y), (gSn_13 x y), (gSn_14 x y),
    (gSn_20 x y), (gSn_21 x y), (gSn_22 x y), (gSn_23 x y), (gSn_24 x y),
    (gSn_30 x y), (gSn_31 x y), (gSn_32 x y), (gSn_33 x y), (gSn_34 x y),
    0, 0, 0, 0, 0⟩

/-- **The polynomial `Γ` of the sheet `Sn` of the class 97126** (the file
`gapfactors_97126.txt` of agent R7A, 231 terms): `Γ = Σ μᵏ νˡ gₖₗ(x, y)`. -/
def gamSn (x y mu nu : ℝ) : ℝ := poly2 (gSn x y) mu nu

/-- **THE SYMMETRY OF SH1 AS A POLYNOMIAL IDENTITY (the log `sym_97126.log`).**
`(1 + μ)² Γ_Sn(x, y, μ, ν)` is the polynomial with the reversed coefficients of `Γ_S1` at
`w = 1 + μ`, with the two variables exchanged.  Blind to the field. -/
theorem gamSn_eq (x y mu nu : ℝ) :
    (1 + mu) ^ 2 * gamSn x y mu nu = poly2 (gS1r x y (1 + mu)) nu mu := by
  simp only [gamSn, poly2, gSn, gSn_00, gSn_01, gSn_02, gSn_03, gSn_04, gSn_10, gSn_11, gSn_12,
    gSn_13, gSn_14, gSn_20, gSn_21, gSn_22, gSn_23, gSn_24, gSn_30, gSn_31, gSn_32, gSn_33, gSn_34,
    gS1r, gS1r_00, gS1r_01, gS1r_02, gS1r_03, gS1r_10, gS1r_11, gS1r_12, gS1r_13, gS1r_20, gS1r_21,
    gS1r_22, gS1r_23, gS1r_30, gS1r_31, gS1r_32, gS1r_40, gS1r_41]
  ring

/-- **THEOREM A (d) OF SH1: THE POLYNOMIAL `Γ` OF THE SHEET `Sn` IS NOT NEGATIVE WHERE
`y μ ≤ x (y + 1 + μ)`.**  For `x, y > 0` and `μ, ν ≥ 0`.  The point
`(1 / x, (1 + μ) / y, ν, μ)` is a point of the region of `gamS1_nonneg`, and
`(1 + μ)² Γ_Sn(x, y, μ, ν) = x⁶ y⁴ Γ_S1(1 / x, (1 + μ) / y, ν, μ)`. -/
theorem gamSn_nonneg {x y mu nu : ℝ} (hx : 0 < x) (hy : 0 < y) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (h1 : y * mu ≤ x * (y + 1 + mu)) : 0 ≤ gamSn x y mu nu := by
  have hw : 1 / x * mu ≤ (1 + mu) / y + 1 := by
    have e1 : 1 / x * mu = mu / x := by ring
    have hy' : y ≠ 0 := hy.ne'
    have e2 : (1 + mu) / y + 1 = (1 + mu + y) / y := by
      field_simp
    rw [e1, e2, div_le_div_iff₀ hx hy]
    linarith only [h1]
  have h := gamS1_nonneg (one_div_pos.mpr hx) (div_pos (by linarith only [hmu]) hy) hnu hmu hw
  have key : (1 + mu) ^ 2 * gamSn x y mu nu
      = x ^ 6 * y ^ 4 * gamS1 (1 / x) ((1 + mu) / y) nu mu := by
    rw [gamSn_eq, gS1_rev hx.ne' hy.ne']
  have hpos : 0 < (1 + mu) ^ 2 := by positivity
  refine (mul_nonneg_iff_of_pos_left hpos).mp ?_
  rw [key]
  exact mul_nonneg (by positivity) h

end ElevenC

end Gtz
