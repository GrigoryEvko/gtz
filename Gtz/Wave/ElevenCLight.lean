/-
# The light triple of the class 97126 in the pivot form (agent LA23)

## What this module does

In the pivot form of the class 97126 the light triple `x₁ x₂ x₃` is tight.  A null vector of its
gap gives a null vector of the matrix of the scaled readings with the diagonal `-1` (six
linear equations).  The module has, for the two cross blocks

    D2 = [[-1, 1, f], [e, -1, 1], [1, 1, -1]]    and    D3 = [[1, 1, f], [e, -1, 1], [1, 1, -1]],

the `3 × 3` matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple and the lemma "the determinant
of `T` is zero" (`lightD2_eq_zero`, `lightD3_eq_zero`).  No determinant of the size six is
necessary: this is the method of `Gtz.C12.lightDet_eq_zero` of the kernel text of the class
12.C.  The hand text of agent SH1 (report `sh1_report.txt`, sections 2.4, 2.6) and of agent R7A
(report `r7a_report.txt`, section 3.2) has `det LL = 0` from the minor rule.

On three strata the determinant is a product (the exact factor forms of R7A 3.2 and SH1 2.4 (c),
(d), which the kernel checks here):

* `sheet_of_lightD2`: the canonical stratum.  The three sheets `S1`, `S3`, `Sn`.
* `false_of_lightD2_aplus`: the pattern `A+` of SH1.  No factor is zero.
* `false_of_lightD3_cminus`: the pattern `C-` of SH1.  Each factor is positive if the outside
  triple `h₂ x₁ x₂` is below (`A₂ B₃ > 1`).

## Field status

Each identity is an identity of rational functions.  The sign statements use the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.LightEightTwelve

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

namespace ElevenC

/-! ## The cross block `D2` -/

/-- The entry `(1, 1)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_11 (L12 L13 _L23 K12 K13 _K23 e f : ℝ) : ℝ :=
  -L13 * K12 * e * f + L12 * K12 * f + L13 * K13 * e - L12 * K12 - 2 * L12 * K13 + L12 * f
    - L13 * K12 - L13 * K13 + L13 * f + K12 * e + K13 * e - e * f + L12 + L13 + K12 + K13 - e - f
    - 1

/-- The entry `(1, 2)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_12 (L12 _L13 L23 K12 K13 _K23 e f : ℝ) : ℝ :=
  -L23 * K12 * e * f - L12 * K12 * e - L12 * K13 * e + L23 * K13 * e + e ^ 2 * f - L12 * K12
    - L12 * K13 - L23 * K12 - L23 * K13 + L23 * f - K12 * f + e ^ 2 + e * f + L23 + K12 + 2 * K13
    + e - f - 1

/-- The entry `(1, 3)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_13 (_L12 L13 L23 K12 K13 _K23 e f : ℝ) : ℝ :=
  -L13 * K12 * e - L13 * K13 * e + L23 * K12 * f + K12 * e * f - L13 * K12 - L13 * K13 - L23 * K12
    - 2 * L23 * K13 + L23 * f - K13 * e + e * f + L23 + K12 + K13 + e

/-- The entry `(2, 1)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_21 (L12 L13 _L23 K12 _K13 K23 e f : ℝ) : ℝ :=
  -L12 * K12 * f - L13 * K12 * f + L13 * K23 * e + L13 * e * f - L12 * K12 - 2 * L12 * K23 - L12 * f
    - L13 * K12 - L13 * K23 + K23 * e + e * f + L12 + L13 + K23 + f

/-- The entry `(2, 2)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_22 (L12 _L13 L23 K12 _K13 K23 e f : ℝ) : ℝ :=
  -L12 * K23 * e - L23 * K12 * f + L23 * K23 * e + L23 * e * f - L12 * K23 + L12 * e - L23 * K12
    - L23 * K23 + K12 * f - e * f + L12 + L23 + K12 + 2 * K23 - e - 2

/-- The entry `(2, 3)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_23 (_L12 L13 L23 K12 _K13 K23 e f : ℝ) : ℝ :=
  -L13 * K23 * e - L23 * K12 * f - L13 * K23 + L13 * e - L23 * K12 - 2 * L23 * K23 - L23 * f
    + K12 * f - K23 * e + L13 + L23 + K12 + K23 + e + f

/-- The entry `(3, 1)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_31 (L12 L13 _L23 _K12 K13 K23 e f : ℝ) : ℝ :=
  -L13 * K23 * e * f - L12 * K13 * f + L12 * K23 * f - L13 * K13 * f + e * f ^ 2 - L12 * K13
    - L12 * K23 - L13 * K13 - L13 * K23 - L13 * e + K23 * e + e * f + f ^ 2 + 2 * L12 + L13 + K23
    - e + f - 1

/-- The entry `(3, 2)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_32 (L12 _L13 L23 _K12 K13 K23 e f : ℝ) : ℝ :=
  -L23 * K23 * e * f - L12 * K23 * e - L23 * K13 * f - L12 * K23 + L12 * e - L23 * K13 - L23 * K23
    - L23 * e + K13 * f - K23 * f + e * f + L12 + L23 + K13 + K23 + e + f - 1

/-- The entry `(3, 3)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD2_33 (_L12 L13 L23 _K12 K13 K23 e f : ℝ) : ℝ :=
  -L13 * K23 * e - L23 * K13 * f + L23 * K23 * f + K23 * e * f - L13 * K23 + L13 * e - L23 * K13
    - L23 * K23 + K13 * f - e * f + L13 + 2 * L23 + K13 + K23 - f - 2

/-- **The determinant of the matrix `T` of the light triple for the cross block
`[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`.**  It is `-det(E)²` times the determinant of the matrix of
the readings with the diagonal `-1`. -/
def lightD2 (L12 L13 L23 K12 K13 K23 e f : ℝ) : ℝ :=
  lightD2_11 L12 L13 L23 K12 K13 K23 e f
      * (lightD2_22 L12 L13 L23 K12 K13 K23 e f * lightD2_33 L12 L13 L23 K12 K13 K23 e f
        - lightD2_23 L12 L13 L23 K12 K13 K23 e f * lightD2_32 L12 L13 L23 K12 K13 K23 e f)
    - lightD2_12 L12 L13 L23 K12 K13 K23 e f
      * (lightD2_21 L12 L13 L23 K12 K13 K23 e f * lightD2_33 L12 L13 L23 K12 K13 K23 e f
        - lightD2_23 L12 L13 L23 K12 K13 K23 e f * lightD2_31 L12 L13 L23 K12 K13 K23 e f)
    + lightD2_13 L12 L13 L23 K12 K13 K23 e f
      * (lightD2_21 L12 L13 L23 K12 K13 K23 e f * lightD2_32 L12 L13 L23 K12 K13 K23 e f
        - lightD2_22 L12 L13 L23 K12 K13 K23 e f * lightD2_31 L12 L13 L23 K12 K13 K23 e f)

/-- **THE LIGHT TRIPLE IN THE PIVOT FORM FOR THE CROSS BLOCK
`[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`.**
Six numbers `a₁, a₂, a₃, b₁, b₂, b₃` are a null vector of the matrix of the readings with the
diagonal `-1`: the three equations `h` of the pivot rows and the three equations `k` of the
light rows.  The numbers are not all zero, and `det(E) = (e + 1) (f + 1)` is not zero.  Then
the determinant of the matrix `T` is zero.

The proof.  The pivot rows give `b`, and the light rows give `T a = 0`
(`det(E) k - B adj(E) h`).  If the determinant of `T` is not zero, then `a = 0`, and the pivot
rows give `det(E) b = 0`.  No determinant of the size six is necessary (the method of
`Gtz.C12.lightDet_eq_zero`).  Blind to the field. -/
theorem lightD2_eq_zero {L12 L13 L23 K12 K13 K23 e f a1 a2 a3 b1 b2 b3 : ℝ}
    (h1 : -a1 + L12 * a2 + L13 * a3 - b1 + b2 + f * b3 = 0)
    (h2 : L12 * a1 - a2 + L23 * a3 + e * b1 - b2 + b3 = 0)
    (h3 : L13 * a1 + L23 * a2 - a3 + b1 + b2 - b3 = 0)
    (k1 : -a1 + e * a2 + a3 - b1 + K12 * b2 + K13 * b3 = 0)
    (k2 : a1 - a2 + a3 + K12 * b1 - b2 + K23 * b3 = 0)
    (k3 : f * a1 + a2 - a3 + K13 * b1 + K23 * b2 - b3 = 0)
    (hE : (e + 1) * (f + 1) ≠ 0)
    (hne : ¬ (a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0)) :
    lightD2 L12 L13 L23 K12 K13 K23 e f = 0 := by
  have t1 : lightD2_11 L12 L13 L23 K12 K13 K23 e f * a1
    + lightD2_12 L12 L13 L23 K12 K13 K23 e f * a2
    + lightD2_13 L12 L13 L23 K12 K13 K23 e f * a3 = 0 := by
    simp only [lightD2_11, lightD2_12, lightD2_13]
    linear_combination (e * f + e + f + 1) * k1 - (K12 * e + K13 * e + K12 + K13) * h1 - (-K12 * f
      + K12 + 2 * K13 - f - 1) * h2 - (K12 * e * f - K13 * e + K12 + K13 - f - 1) * h3
  have t2 : lightD2_21 L12 L13 L23 K12 K13 K23 e f * a1
    + lightD2_22 L12 L13 L23 K12 K13 K23 e f * a2
    + lightD2_23 L12 L13 L23 K12 K13 K23 e f * a3 = 0 := by
    simp only [lightD2_21, lightD2_22, lightD2_23]
    linear_combination (e * f + e + f + 1) * k2 - (K23 * e + K23 - e - 1) * h1 - (K12 * f + K12
      + 2 * K23 + f - 1) * h2 - (K12 * f - K23 * e - e * f + K12 + K23 - 1) * h3
  have t3 : lightD2_31 L12 L13 L23 K12 K13 K23 e f * a1
    + lightD2_32 L12 L13 L23 K12 K13 K23 e f * a2
    + lightD2_33 L12 L13 L23 K12 K13 K23 e f * a3 = 0 := by
    simp only [lightD2_31, lightD2_32, lightD2_33]
    linear_combination (e * f + e + f + 1) * k3 - (K23 * e + K23 - e - 1) * h1 - (K13 * f - K23 * f
      + K13 + K23 - 2) * h2 - (K23 * e * f + K13 * f + K13 + K23 + e - 1) * h3
  obtain ⟨d1, d2, d3⟩ := Light8.det3_mul_eq_zero t1 t2 t3
  by_contra hD
  unfold lightD2 at hD
  have ha1 : a1 = 0 := (mul_eq_zero.mp d1).resolve_left hD
  have ha2 : a2 = 0 := (mul_eq_zero.mp d2).resolve_left hD
  have ha3 : a3 = 0 := (mul_eq_zero.mp d3).resolve_left hD
  subst ha1 ha2 ha3
  have z1 : (e * f + e + f + 1) * b1 = 0 := by
    linear_combination (f + 1) * h2 + (f + 1) * h3
  have z2 : (e * f + e + f + 1) * b2 = 0 := by
    linear_combination (e + 1) * h1 + (-f + 1) * h2 + (e * f + 1) * h3
  have z3 : (e * f + e + f + 1) * b3 = 0 := by
    linear_combination (e + 1) * h1 + (2) * h2 + (-e + 1) * h3
  have hE' : e * f + e + f + 1 ≠ 0 := by
    intro h0
    apply hE
    linear_combination h0
  exact hne ⟨rfl, rfl, rfl, (mul_eq_zero.mp z1).resolve_left hE',
    (mul_eq_zero.mp z2).resolve_left hE', (mul_eq_zero.mp z3).resolve_left hE'⟩

/-! ## The cross block `D3` -/

/-- The entry `(1, 1)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_11 (L12 L13 _L23 K12 K13 _K23 e f : ℝ) : ℝ :=
  -L13 * K12 * e * f + L12 * K12 * f + L13 * K13 * e + L12 * K12 + L12 * f + L13 * K12 + L13 * K13
    + L13 * f + K12 * e + K13 * e + e * f + L12 + L13 + K12 + K13 + e + f + 1

/-- The entry `(1, 2)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_12 (L12 _L13 L23 K12 K13 _K23 e f : ℝ) : ℝ :=
  -L23 * K12 * e * f - L12 * K12 * e - L12 * K13 * e + L23 * K13 * e + e ^ 2 * f - L12 * K12
    - L12 * K13 + L23 * K12 + L23 * K13 + L23 * f - K12 * f + e ^ 2 + e * f + L23 - K12 + e - f - 1

/-- The entry `(1, 3)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_13 (_L12 L13 L23 K12 K13 _K23 e f : ℝ) : ℝ :=
  -L13 * K12 * e - L13 * K13 * e + L23 * K12 * f + K12 * e * f - L13 * K12 - L13 * K13 + L23 * K12
    + L23 * f - K13 * e + e * f + L23 - K12 - K13 + e

/-- The entry `(2, 1)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_21 (L12 L13 _L23 K12 _K13 K23 e f : ℝ) : ℝ :=
  -L12 * K12 * f - L13 * K12 * f + L13 * K23 * e + L13 * e * f - L12 * K12 - L12 * f - L13 * K12
    + L13 * K23 + K23 * e + e * f - L12 - L13 + K23 + f

/-- The entry `(2, 2)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_22 (L12 _L13 L23 K12 _K13 K23 e f : ℝ) : ℝ :=
  -L12 * K23 * e - L23 * K12 * f + L23 * K23 * e + L23 * e * f - L12 * K23 + L12 * e - L23 * K12
    + L23 * K23 + K12 * f - e * f + L12 - L23 + K12 - e

/-- The entry `(2, 3)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_23 (_L12 L13 L23 K12 _K13 K23 e f : ℝ) : ℝ :=
  -L13 * K23 * e - L23 * K12 * f - L13 * K23 + L13 * e - L23 * K12 - L23 * f + K12 * f - K23 * e
    + L13 - L23 + K12 - K23 + e + f + 2

/-- The entry `(3, 1)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_31 (L12 L13 _L23 _K12 K13 K23 e f : ℝ) : ℝ :=
  -L13 * K23 * e * f - L12 * K13 * f + L12 * K23 * f - L13 * K13 * f + e * f ^ 2 - L12 * K13
    + L12 * K23 - L13 * K13 + L13 * K23 - L13 * e + K23 * e + e * f + f ^ 2 - L13 + K23 - e + f - 1

/-- The entry `(3, 2)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_32 (L12 _L13 L23 _K12 K13 K23 e f : ℝ) : ℝ :=
  -L23 * K23 * e * f - L12 * K23 * e - L23 * K13 * f - L12 * K23 + L12 * e - L23 * K13 + L23 * K23
    - L23 * e + K13 * f - K23 * f + e * f + L12 - L23 + K13 - K23 + e + f + 1

/-- The entry `(3, 3)` of the matrix `T = det(E) Eᵀ - B adj(E) A` of the light triple for the cross
block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`. -/
def lightD3_33 (_L12 L13 L23 _K12 K13 K23 e f : ℝ) : ℝ :=
  -L13 * K23 * e - L23 * K13 * f + L23 * K23 * f + K23 * e * f - L13 * K23 + L13 * e - L23 * K13
    + L23 * K23 + K13 * f - e * f + L13 + K13 - K23 - f

/-- **The determinant of the matrix `T` of the light triple for the cross block
`[[1, 1, f], [e, -1, 1], [1, 1, -1]]`.**  It is `-det(E)²` times the determinant of the matrix of
the readings with the diagonal `-1`. -/
def lightD3 (L12 L13 L23 K12 K13 K23 e f : ℝ) : ℝ :=
  lightD3_11 L12 L13 L23 K12 K13 K23 e f
      * (lightD3_22 L12 L13 L23 K12 K13 K23 e f * lightD3_33 L12 L13 L23 K12 K13 K23 e f
        - lightD3_23 L12 L13 L23 K12 K13 K23 e f * lightD3_32 L12 L13 L23 K12 K13 K23 e f)
    - lightD3_12 L12 L13 L23 K12 K13 K23 e f
      * (lightD3_21 L12 L13 L23 K12 K13 K23 e f * lightD3_33 L12 L13 L23 K12 K13 K23 e f
        - lightD3_23 L12 L13 L23 K12 K13 K23 e f * lightD3_31 L12 L13 L23 K12 K13 K23 e f)
    + lightD3_13 L12 L13 L23 K12 K13 K23 e f
      * (lightD3_21 L12 L13 L23 K12 K13 K23 e f * lightD3_32 L12 L13 L23 K12 K13 K23 e f
        - lightD3_22 L12 L13 L23 K12 K13 K23 e f * lightD3_31 L12 L13 L23 K12 K13 K23 e f)

/-- **THE LIGHT TRIPLE IN THE PIVOT FORM FOR THE CROSS BLOCK
`[[1, 1, f], [e, -1, 1], [1, 1, -1]]`.**
Six numbers `a₁, a₂, a₃, b₁, b₂, b₃` are a null vector of the matrix of the readings with the
diagonal `-1`: the three equations `h` of the pivot rows and the three equations `k` of the
light rows.  The numbers are not all zero, and `det(E) = (e + 1) (f + 1)` is not zero.  Then
the determinant of the matrix `T` is zero.

The proof.  The pivot rows give `b`, and the light rows give `T a = 0`
(`det(E) k - B adj(E) h`).  If the determinant of `T` is not zero, then `a = 0`, and the pivot
rows give `det(E) b = 0`.  No determinant of the size six is necessary (the method of
`Gtz.C12.lightDet_eq_zero`).  Blind to the field. -/
theorem lightD3_eq_zero {L12 L13 L23 K12 K13 K23 e f a1 a2 a3 b1 b2 b3 : ℝ}
    (h1 : -a1 + L12 * a2 + L13 * a3 + b1 + b2 + f * b3 = 0)
    (h2 : L12 * a1 - a2 + L23 * a3 + e * b1 - b2 + b3 = 0)
    (h3 : L13 * a1 + L23 * a2 - a3 + b1 + b2 - b3 = 0)
    (k1 : a1 + e * a2 + a3 - b1 + K12 * b2 + K13 * b3 = 0)
    (k2 : a1 - a2 + a3 + K12 * b1 - b2 + K23 * b3 = 0)
    (k3 : f * a1 + a2 - a3 + K13 * b1 + K23 * b2 - b3 = 0)
    (hE : (e + 1) * (f + 1) ≠ 0)
    (hne : ¬ (a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0)) :
    lightD3 L12 L13 L23 K12 K13 K23 e f = 0 := by
  have t1 : lightD3_11 L12 L13 L23 K12 K13 K23 e f * a1
    + lightD3_12 L12 L13 L23 K12 K13 K23 e f * a2
    + lightD3_13 L12 L13 L23 K12 K13 K23 e f * a3 = 0 := by
    simp only [lightD3_11, lightD3_12, lightD3_13]
    linear_combination (e * f + e + f + 1) * k1 - (K12 * e + K13 * e + K12 + K13) * h1 - (-K12 * f
      - K12 - f - 1) * h2 - (K12 * e * f - K13 * e - K12 - K13 - f - 1) * h3
  have t2 : lightD3_21 L12 L13 L23 K12 K13 K23 e f * a1
    + lightD3_22 L12 L13 L23 K12 K13 K23 e f * a2
    + lightD3_23 L12 L13 L23 K12 K13 K23 e f * a3 = 0 := by
    simp only [lightD3_21, lightD3_22, lightD3_23]
    linear_combination (e * f + e + f + 1) * k2 - (K23 * e + K23 - e - 1) * h1 - (K12 * f + K12 + f
      + 1) * h2 - (K12 * f - K23 * e - e * f + K12 - K23 + 1) * h3
  have t3 : lightD3_31 L12 L13 L23 K12 K13 K23 e f * a1
    + lightD3_32 L12 L13 L23 K12 K13 K23 e f * a2
    + lightD3_33 L12 L13 L23 K12 K13 K23 e f * a3 = 0 := by
    simp only [lightD3_31, lightD3_32, lightD3_33]
    linear_combination (e * f + e + f + 1) * k3 - (K23 * e + K23 - e - 1) * h1 - (K13 * f - K23 * f
      + K13 - K23) * h2 - (K23 * e * f + K13 * f + K13 - K23 + e + 1) * h3
  obtain ⟨d1, d2, d3⟩ := Light8.det3_mul_eq_zero t1 t2 t3
  by_contra hD
  unfold lightD3 at hD
  have ha1 : a1 = 0 := (mul_eq_zero.mp d1).resolve_left hD
  have ha2 : a2 = 0 := (mul_eq_zero.mp d2).resolve_left hD
  have ha3 : a3 = 0 := (mul_eq_zero.mp d3).resolve_left hD
  subst ha1 ha2 ha3
  have z1 : (e * f + e + f + 1) * b1 = 0 := by
    linear_combination (f + 1) * h2 + (f + 1) * h3
  have z2 : (e * f + e + f + 1) * b2 = 0 := by
    linear_combination (e + 1) * h1 + (-f - 1) * h2 + (e * f - 1) * h3
  have z3 : (e * f + e + f + 1) * b3 = 0 := by
    linear_combination (e + 1) * h1 + (-e - 1) * h3
  have hE' : e * f + e + f + 1 ≠ 0 := by
    intro h0
    apply hE
    linear_combination h0
  exact hne ⟨rfl, rfl, rfl, (mul_eq_zero.mp z1).resolve_left hE',
    (mul_eq_zero.mp z2).resolve_left hE', (mul_eq_zero.mp z3).resolve_left hE'⟩

/-! ## The three strata -/

/-- **THE DETERMINANT OF THE LIGHT TRIPLE ON THE CANONICAL STRATUM (R7A 3.2, the sheet lemma).**
The half entries are `A₂, B₂, A₃, B₃` and `B₁ = r₁`, `A₁ = 1 / r₁`, with `f = 2 A₂ B₂ - 1` and
`e = 2 A₃ B₃ - 1`.  The factors `r₁ - B₂`, `A₂ B₃ - 1` and `A₃ r₁ - 1` are the three sheets.
Blind to the field. -/
theorem lightD2_canonical {r1 : ℝ} (hr1 : r1 ≠ 0) (A2 B2 A3 B3 : ℝ) :
    lightD2 (-(1 + 2 * A3)) (-(1 + 2 * A2)) (-(1 + 2 / r1)) (-(1 + 2 * B3)) (-(1 + 2 * B2))
        (-(1 + 2 * r1)) (2 * A3 * B3 - 1) (2 * A2 * B2 - 1) * r1 ^ 2
      = 1024 * A2 ^ 2 * A3 ^ 2 * B2 ^ 2 * B3 ^ 2 * (r1 + 1)
        * ((A3 * B3 - 1) * r1 * (1 + A2) + (A2 * B2 - 1) * (B3 + 1))
        * ((r1 - B2) * (A2 * B3 - 1) * (A3 * r1 - 1)) := by
  simp only [lightD2, lightD2_11, lightD2_12, lightD2_13, lightD2_21, lightD2_22,
    lightD2_23, lightD2_31, lightD2_32, lightD2_33]
  field_simp
  ring

/-- **THE DETERMINANT OF THE LIGHT TRIPLE ON THE STRATUM OF THE PATTERN `C-` (SH1 2.4 (d)).**
In the canonical gauge the pattern `C-` is the cross block `D3` with the entries `P₂, P₃, Q₂, Q₃`
of the other sign.  With `f = 1 + 2 A₂ (1 + B₂)` and `e = 1 + 2 (1 + A₃) B₃` the two last
factors are positive if `A₂ B₃ > 1`.  Blind to the field. -/
theorem lightD3_cminus {r1 : ℝ} (hr1 : r1 ≠ 0) (A2 B2 A3 B3 : ℝ) :
    lightD3 (1 + 2 * A3) (1 + 2 * A2) (-(1 + 2 / r1)) (1 + 2 * B3) (1 + 2 * B2)
        (-(1 + 2 * r1)) (1 + 2 * (1 + A3) * B3) (1 + 2 * A2 * (1 + B2)) * r1 ^ 2
      = 1024 * (r1 + 1) * (A2 * B2 + A2 + 1) ^ 2 * (A3 * B3 + B3 + 1) ^ 2
        * (A3 * r1 + B2 + r1 + 1)
        * (B3 * (1 + A2) * (r1 + 1) + B2 * (A2 * B3 - 1))
        * (r1 * A3 * (A2 * B3 - 1) + r1 * A2 * B3 + r1 * A2 + A2 * B3 + A2) := by
  simp only [lightD3, lightD3_11, lightD3_12, lightD3_13, lightD3_21, lightD3_22,
    lightD3_23, lightD3_31, lightD3_32, lightD3_33]
  field_simp
  ring

/-- **THE THREE SHEETS OF THE CLASS 97126 (R7A 3.2).**  The entries `Pₖ, Qₖ` and the free entries
`e, f` are above one, the entries are on the canonical stratum, and the determinant of the
light triple is zero.  Then the point is on one of the sheets `S1` (`Q₁ = Q₂`), `S3`
(`(P₂ - 1) (Q₃ - 1) = 4`) or `Sn` (`(P₃ - 1) (Q₁ - 1) = 4`). -/
theorem sheet_of_lightD2 {P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hP2 : 1 < P2) (hP3 : 1 < P3)
    (hQ1 : 1 < Q1) (hQ2 : 1 < Q2) (hQ3 : 1 < Q3) (he : 1 < e) (hf : 1 < f)
    (ha : (P1 - 1) * (Q1 - 1) = 4) (hb : (P2 - 1) * (Q2 - 1) = 2 * (1 + f))
    (hc : (P3 - 1) * (Q3 - 1) = 2 * (1 + e))
    (hD : lightD2 (-P3) (-P2) (-P1) (-Q3) (-Q2) (-Q1) e f = 0) :
    (Q1 - Q2) * ((P2 - 1) * (Q3 - 1) - 4) * ((P3 - 1) * (Q1 - 1) - 4) = 0 := by
  obtain ⟨r1, rfl⟩ : ∃ r1 : ℝ, Q1 = 1 + 2 * r1 := ⟨(Q1 - 1) / 2, by ring⟩
  obtain ⟨A2, rfl⟩ : ∃ A2 : ℝ, P2 = 1 + 2 * A2 := ⟨(P2 - 1) / 2, by ring⟩
  obtain ⟨B2, rfl⟩ : ∃ B2 : ℝ, Q2 = 1 + 2 * B2 := ⟨(Q2 - 1) / 2, by ring⟩
  obtain ⟨A3, rfl⟩ : ∃ A3 : ℝ, P3 = 1 + 2 * A3 := ⟨(P3 - 1) / 2, by ring⟩
  obtain ⟨B3, rfl⟩ : ∃ B3 : ℝ, Q3 = 1 + 2 * B3 := ⟨(Q3 - 1) / 2, by ring⟩
  have hr1 : 0 < r1 := by linarith only [hQ1]
  have hA2 : 0 < A2 := by linarith only [hP2]
  have hB2 : 0 < B2 := by linarith only [hQ2]
  have hA3 : 0 < A3 := by linarith only [hP3]
  have hB3 : 0 < B3 := by linarith only [hQ3]
  have ef : f = 2 * A2 * B2 - 1 := by linear_combination (-1 / 2 : ℝ) * hb
  have ee : e = 2 * A3 * B3 - 1 := by linear_combination (-1 / 2 : ℝ) * hc
  subst ef ee
  have eP1 : P1 = 1 + 2 / r1 := by
    have h : (P1 - 1) * r1 = 2 := by linear_combination ha / 2
    have h' : P1 - 1 = 2 / r1 := (eq_div_iff hr1.ne').mpr h
    linarith only [h']
  subst eP1
  have key := lightD2_canonical hr1.ne' A2 B2 A3 B3
  rw [hD, zero_mul] at key
  have hn : 0 < A3 * B3 - 1 := by linarith only [he]
  have hm : 0 < A2 * B2 - 1 := by linarith only [hf]
  have h5 : 0 < (A3 * B3 - 1) * r1 * (1 + A2) + (A2 * B2 - 1) * (B3 + 1) :=
    add_pos (mul_pos (mul_pos hn hr1) (by linarith only [hA2]))
      (mul_pos hm (by linarith only [hB3]))
  have hc0 : 0 < 1024 * A2 ^ 2 * A3 ^ 2 * B2 ^ 2 * B3 ^ 2 * (r1 + 1)
      * ((A3 * B3 - 1) * r1 * (1 + A2) + (A2 * B2 - 1) * (B3 + 1)) :=
    mul_pos (by positivity) h5
  have hprod : (r1 - B2) * (A2 * B3 - 1) * (A3 * r1 - 1) = 0 :=
    (mul_eq_zero.mp key.symm).resolve_left hc0.ne'
  linear_combination 32 * hprod

/-- **THE PATTERN `A+` IS NOT POSSIBLE (SH1 2.4 (c)).**  The entries `Pₖ, Qₖ` are above one, the
stratum of the pattern `A+` holds (`(1 + P₂) (1 + Q₂) = 2 (1 + f)`,
`(1 + P₃) (1 + Q₃) = 2 (1 + e)`), and the determinant of the light triple is zero.  This is a
contradiction.  In the canonical gauge the pattern `A+` is the cross block `D2` with the entries
`P₂, P₃, Q₂, Q₃` of the other sign.  So the half entries `A₂, B₂, A₃, B₃` of `lightD2_canonical`
are below `-1`, and no factor of the determinant is zero.  No weight. -/
theorem false_of_lightD2_aplus {P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hP2 : 1 < P2) (hP3 : 1 < P3)
    (hQ1 : 1 < Q1) (hQ2 : 1 < Q2) (hQ3 : 1 < Q3) (ha : (P1 - 1) * (Q1 - 1) = 4)
    (hb : (1 + P2) * (1 + Q2) = 2 * (1 + f)) (hc : (1 + P3) * (1 + Q3) = 2 * (1 + e))
    (hD : lightD2 P3 P2 (-P1) Q3 Q2 (-Q1) e f = 0) : False := by
  obtain ⟨r1, rfl⟩ : ∃ r1 : ℝ, Q1 = 1 + 2 * r1 := ⟨(Q1 - 1) / 2, by ring⟩
  obtain ⟨A2, hA2d⟩ : ∃ A2 : ℝ, A2 = -(P2 + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨B2, hB2d⟩ : ∃ B2 : ℝ, B2 = -(Q2 + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨A3, hA3d⟩ : ∃ A3 : ℝ, A3 = -(P3 + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨B3, hB3d⟩ : ∃ B3 : ℝ, B3 = -(Q3 + 1) / 2 := ⟨_, rfl⟩
  have eP2 : P2 = -(1 + 2 * A2) := by
    rw [hA2d]
    ring
  have eQ2 : Q2 = -(1 + 2 * B2) := by
    rw [hB2d]
    ring
  have eP3 : P3 = -(1 + 2 * A3) := by
    rw [hA3d]
    ring
  have eQ3 : Q3 = -(1 + 2 * B3) := by
    rw [hB3d]
    ring
  have hr1 : 0 < r1 := by linarith only [hQ1]
  have hA2 : A2 < -1 := by
    rw [hA2d]
    linarith only [hP2]
  have hB2 : B2 < -1 := by
    rw [hB2d]
    linarith only [hQ2]
  have hA3 : A3 < -1 := by
    rw [hA3d]
    linarith only [hP3]
  have hB3 : B3 < -1 := by
    rw [hB3d]
    linarith only [hQ3]
  clear hA2d hB2d hA3d hB3d
  subst eP2 eQ2 eP3 eQ3
  have ef : f = 2 * A2 * B2 - 1 := by linear_combination (-1 / 2 : ℝ) * hb
  have ee : e = 2 * A3 * B3 - 1 := by linear_combination (-1 / 2 : ℝ) * hc
  subst ef ee
  have eP1 : P1 = 1 + 2 / r1 := by
    have h : (P1 - 1) * r1 = 2 := by linear_combination ha / 2
    have h' : P1 - 1 = 2 / r1 := (eq_div_iff hr1.ne').mpr h
    linarith only [h']
  subst eP1
  have key := lightD2_canonical hr1.ne' A2 B2 A3 B3
  rw [hD, zero_mul] at key
  have hA2ne : A2 ≠ 0 := by linarith only [hA2]
  have hB2ne : B2 ≠ 0 := by linarith only [hB2]
  have hA3ne : A3 ≠ 0 := by linarith only [hA3]
  have hB3ne : B3 ≠ 0 := by linarith only [hB3]
  have hc1 : 0 < 1024 * A2 ^ 2 * A3 ^ 2 * B2 ^ 2 * B3 ^ 2 * (r1 + 1) := by positivity
  have hn : 0 < A3 * B3 - 1 := by nlinarith only [hA3, hB3]
  have hm : 0 < A2 * B2 - 1 := by nlinarith only [hA2, hB2]
  have hx : 0 < A2 * B3 - 1 := by nlinarith only [hA2, hB3]
  have h5 : (A3 * B3 - 1) * r1 * (1 + A2) + (A2 * B2 - 1) * (B3 + 1) < 0 := by
    have t1 : (A3 * B3 - 1) * r1 * (1 + A2) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hn hr1) (by linarith only [hA2])
    have t2 : (A2 * B2 - 1) * (B3 + 1) < 0 :=
      mul_neg_of_pos_of_neg hm (by linarith only [hB3])
    linarith only [t1, t2]
  have h6 : (r1 - B2) * (A2 * B3 - 1) * (A3 * r1 - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith only [hr1, hB2]) hx)
      (by nlinarith only [hA3, hr1])
  have hpos : 0 < 1024 * A2 ^ 2 * A3 ^ 2 * B2 ^ 2 * B3 ^ 2 * (r1 + 1)
      * ((A3 * B3 - 1) * r1 * (1 + A2) + (A2 * B2 - 1) * (B3 + 1))
      * ((r1 - B2) * (A2 * B3 - 1) * (A3 * r1 - 1)) := by
    rw [mul_assoc]
    exact mul_pos hc1 (mul_pos_of_neg_of_neg h5 h6)
  linarith only [key, hpos]

/-- **THE PATTERN `C-` IS NOT POSSIBLE (SH1 2.4 (d)).**  The entries `Pₖ, Qₖ` are above one, the
stratum of the pattern `C-` holds (`(1 + Q₂) (1 - P₂) = 2 (1 - f)`,
`(1 - Q₃) (1 + P₃) = 2 (1 - e)`), the outside triple `h₂ x₁ x₂` is below
(`(P₂ - 1) (Q₃ - 1) > 4`), and the determinant of the light triple is zero.  This is a
contradiction.  No weight. -/
theorem false_of_lightD3_cminus {P1 P2 P3 Q1 Q2 Q3 e f : ℝ} (hP2 : 1 < P2) (hP3 : 1 < P3)
    (hQ1 : 1 < Q1) (hQ2 : 1 < Q2) (hQ3 : 1 < Q3) (ha : (P1 - 1) * (Q1 - 1) = 4)
    (hb : (1 + Q2) * (1 - P2) = 2 * (1 - f)) (hc : (1 - Q3) * (1 + P3) = 2 * (1 - e))
    (h234 : 4 < (P2 - 1) * (Q3 - 1))
    (hD : lightD3 P3 P2 (-P1) Q3 Q2 (-Q1) e f = 0) : False := by
  obtain ⟨r1, rfl⟩ : ∃ r1 : ℝ, Q1 = 1 + 2 * r1 := ⟨(Q1 - 1) / 2, by ring⟩
  obtain ⟨A2, rfl⟩ : ∃ A2 : ℝ, P2 = 1 + 2 * A2 := ⟨(P2 - 1) / 2, by ring⟩
  obtain ⟨B2, rfl⟩ : ∃ B2 : ℝ, Q2 = 1 + 2 * B2 := ⟨(Q2 - 1) / 2, by ring⟩
  obtain ⟨A3, rfl⟩ : ∃ A3 : ℝ, P3 = 1 + 2 * A3 := ⟨(P3 - 1) / 2, by ring⟩
  obtain ⟨B3, rfl⟩ : ∃ B3 : ℝ, Q3 = 1 + 2 * B3 := ⟨(Q3 - 1) / 2, by ring⟩
  have hr1 : 0 < r1 := by linarith only [hQ1]
  have hA2 : 0 < A2 := by linarith only [hP2]
  have hB2 : 0 < B2 := by linarith only [hQ2]
  have hA3 : 0 < A3 := by linarith only [hP3]
  have hB3 : 0 < B3 := by linarith only [hQ3]
  have ef : f = 1 + 2 * A2 * (1 + B2) := by linear_combination (1 / 2 : ℝ) * hb
  have ee : e = 1 + 2 * (1 + A3) * B3 := by linear_combination (1 / 2 : ℝ) * hc
  subst ef ee
  have eP1 : P1 = 1 + 2 / r1 := by
    have h : (P1 - 1) * r1 = 2 := by linear_combination ha / 2
    have h' : P1 - 1 = 2 / r1 := (eq_div_iff hr1.ne').mpr h
    linarith only [h']
  subst eP1
  have key := lightD3_cminus hr1.ne' A2 B2 A3 B3
  rw [hD, zero_mul] at key
  have h1 : 0 < A2 * B3 - 1 := by linarith only [h234]
  have hG1 : 0 < B3 * (1 + A2) * (r1 + 1) + B2 * (A2 * B3 - 1) :=
    add_pos (by positivity) (mul_pos hB2 h1)
  have hG2 : 0 < r1 * A3 * (A2 * B3 - 1) + r1 * A2 * B3 + r1 * A2 + A2 * B3 + A2 := by
    have h2 : 0 < r1 * A3 * (A2 * B3 - 1) := mul_pos (mul_pos hr1 hA3) h1
    have h3 : 0 < r1 * A2 * B3 + r1 * A2 + A2 * B3 + A2 := by positivity
    linarith only [h2, h3]
  have hpos : 0 < 1024 * (r1 + 1) * (A2 * B2 + A2 + 1) ^ 2 * (A3 * B3 + B3 + 1) ^ 2
      * (A3 * r1 + B2 + r1 + 1)
      * (B3 * (1 + A2) * (r1 + 1) + B2 * (A2 * B3 - 1))
      * (r1 * A3 * (A2 * B3 - 1) + r1 * A2 * B3 + r1 * A2 + A2 * B3 + A2) :=
    mul_pos (mul_pos (by positivity) hG1) hG2
  linarith only [key, hpos]

end ElevenC

end Gtz
