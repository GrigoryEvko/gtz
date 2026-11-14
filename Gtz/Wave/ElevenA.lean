/-
# The class 32504 (the class 12.G without the triple 345): the Lean text of Theorem A (agent VR7)

## What this module does

Theorem A of agent CF19 (report `cf19_report.txt`, section 3) says: six vectors of `ℝ³` with
the eleven triples `125 134 136 145 146 156 234 235 236 246 256` tight, the other triples not
positive semidefinite and Parseval weights have a weight total above one.  This module has
the parts of the proof that have a Lean text.

## The contents

1. **Three product formulas of sines** (`Gtz.ElevenA.sin_mul_sin_sum`,
   `Gtz.ElevenA.sin_mul_sin_sum'`, `Gtz.ElevenA.sin_mul_sin_diff`).  Each hand step
   "cos A - cos B" of the report is an instance.
2. **Lemma N, the pair normalization** (`Gtz.ElevenA.det3_mul_det3_swap`,
   `Gtz.ElevenA.pair_normalization`).  The Lean text has no `4 × 4` determinant: the four
   determinants of the labels `c, d` are products of the same four triple products.
3. **Lemma B, the balanced hub** (`Gtz.ElevenA.balanced_hub`): step 6 of Theorem A.
4. **Lemma Phi** (`Gtz.ElevenA.phi_pos`): the sign of the factor `Φ` on the cell `A`.
5. **The end of the cell** (`Gtz.ElevenA.one_lt_of_line`): step 11 of Theorem A.  The line of
   the weights and the scale `(N12)` give a weight total above one.

## Field status

The product formulas, Lemma N and Lemma B are blind to the field.  Lemma Phi and the end of
the cell use real angles.
-/
import Mathlib
import Gtz.Wave.PairIdentity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace ElevenA

open Pivot Real

/-! ## The product formulas of sines -/

/-- **The product formula, the sum type.**  If `A + B = C + D`, then
`sin A sin B = sin C sin D + sin (D - A) sin (A - C)`.  The two last angles are the inputs
`E` and `F`. -/
theorem sin_mul_sin_sum (A B C D E F : ℝ) (h1 : A + B = C + D) (h2 : E = D - A)
    (h3 : F = A - C) : sin A * sin B = sin C * sin D + sin E * sin F := by
  have hB : B = C + D - A := by linarith
  subst h2 h3 hB
  have hA := sin_sq_add_cos_sq A
  simp only [sin_sub, sin_add, cos_add]
  linear_combination sin C * sin D * hA

/-- **The product formula, the sum type, the two last angles with the other sign.**  If
`A + B = C + D`, then `sin A sin B = sin C sin D + sin (A - D) sin (C - A)`. -/
theorem sin_mul_sin_sum' (A B C D E F : ℝ) (h1 : A + B = C + D) (h2 : E = A - D)
    (h3 : F = C - A) : sin A * sin B = sin C * sin D + sin E * sin F := by
  have hB : B = C + D - A := by linarith
  subst h2 h3 hB
  have hA := sin_sq_add_cos_sq A
  simp only [sin_sub, sin_add, cos_add]
  linear_combination sin C * sin D * hA

/-- **The product formula, the difference type.**  If `A - B = C - D`, then
`sin A sin B = sin C sin D + sin (A + D) sin (A - C)`. -/
theorem sin_mul_sin_diff (A B C D E F : ℝ) (h1 : A - B = C - D) (h2 : E = A + D)
    (h3 : F = A - C) : sin A * sin B = sin C * sin D + sin E * sin F := by
  have hE : E = B + C := by linarith
  have hD : D = B + C - A := by linarith
  subst hE hD h3
  have hC := sin_sq_add_cos_sq C
  simp only [sin_sub, sin_add, cos_add]
  linear_combination -(sin A * sin B) * hC

/-- A sine is larger at `z` than at a positive angle `u` below `z` and below `π - z`. -/
theorem sin_lt_sin_of_lt_min {u z : ℝ} (hu : 0 < u) (h1 : u < z) (h2 : u < π - z) :
    sin u < sin z := by
  have hpi := pi_pos
  by_cases hz : z ≤ π / 2
  · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hz h1
  · have hz := not_le.mp hz
    rw [← sin_pi_sub z]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h2

/-! ## Lemma N: the pair normalization -/

/-- **The four determinants of a pair.**  For the labels `k, l | m, n` and the pair `c, d`
the product of the two determinants of the pair identity is the product of the two mixed
determinants.  Each of the four is a product of two triple products, and the four triple
products are the same. -/
theorem det3_mul_det3_swap (ak al am an ac ad : Fin 3 → ℝ) :
    det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ac ⬝ᵥ am)
          (ac ⬝ᵥ an) (ac ⬝ᵥ ac)
        * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ad) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ad) (ad ⬝ᵥ am)
          (ad ⬝ᵥ an) (ad ⬝ᵥ ad)
      = det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ad) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ad) (ac ⬝ᵥ am)
          (ac ⬝ᵥ an) (ac ⬝ᵥ ad)
        * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ad ⬝ᵥ am)
          (ad ⬝ᵥ an) (ad ⬝ᵥ ac) := by
  rw [← triple_mul_triple ak al ac am an ac, ← triple_mul_triple ak al ad am an ad,
    ← triple_mul_triple ak al ac am an ad, ← triple_mul_triple ak al ad am an ac]
  ring

/-- **LEMMA N, THE GENERAL FORM (CF21, section 4.1, the pair normalization `(N)`).**  Six vectors
with the labels `k, l, m, n, c, d` have a Parseval identity with the weights `q`.  With the
determinant `A_c` of the label `c` in the pair identity, the minor `D` and the two mixed
determinants `X`, `Y`: `q_c A_c (D - q_c A_c) = q_c q_d X Y`.  No hypothesis on `μ_c`.

In the letters of CF21 this is `D² = (D σ_c + θ_c μ_c)² + θ_c θ_d Δ Δ'` (put `2 q_c A_c - D` for
the first bracket).  The Lean text has no `4 × 4` minor of the Gram matrix: the product rule
`Gtz.ElevenA.det3_mul_det3_swap` has its place.  Blind to the field. -/
theorem pair_normalization_general {ak al am an ac ad : Fin 3 → ℝ} {qk ql qm qn qc qd : ℝ}
    (hpars : qk • atomMatrix ak + ql • atomMatrix al + qm • atomMatrix am + qn • atomMatrix an
      + qc • atomMatrix ac + qd • atomMatrix ad = 1) :
    qc * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ac ⬝ᵥ am)
          (ac ⬝ᵥ an) (ac ⬝ᵥ ac)
        * ((ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am)
          - qc * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac)
            (ac ⬝ᵥ am) (ac ⬝ᵥ an) (ac ⬝ᵥ ac))
      = qc * qd * (det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ad) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ad)
          (ac ⬝ᵥ am) (ac ⬝ᵥ an) (ac ⬝ᵥ ad)
        * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ad ⬝ᵥ am)
          (ad ⬝ᵥ an) (ad ⬝ᵥ ac)) := by
  have h1 := pair_identity hpars
  have h2 := det3_mul_det3_swap ak al am an ac ad
  linear_combination qc * qd * h2
    - qc * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ac ⬝ᵥ am)
      (ac ⬝ᵥ an) (ac ⬝ᵥ ac) * h1

/-- **LEMMA N IN SCALARS (CF19, section 2.2).**  The pair identity `h1` of a pair `c, d` with
the minor `D`, and the product rule `h2` of the four determinants.  The determinant of `c` is
`n_c D + r_c` with `r_c = -D` (the number `μ_c` is zero).  Then
`D² s_c (1 - s_c) = q_c q_d X Y` with `s_c = q_c (n_c - 1)`. -/
theorem pair_normalization_scalar {qc qd nc nd D rc rd XY : ℝ} (hmu : rc = -D)
    (h1 : qc * (nc * D + rc) + qd * (nd * D + rd) = D)
    (h2 : (nc * D + rc) * (nd * D + rd) = XY) :
    D ^ 2 * (qc * (nc - 1) * (1 - qc * (nc - 1))) = qc * qd * XY := by
  subst hmu
  linear_combination qc * qd * h2 - qc * (nc - 1) * D * h1

/-- **LEMMA N, THE PAIR NORMALIZATION (CF19, section 2.2).**  Six vectors with the labels
`k, l, m, n, c, d` have a Parseval identity with the weights `q`.  The number `μ_c` of the
pair identity of `c, d` is zero (the hypothesis `hmu`: the determinant of `c` with the entry
`a_c ⬝ a_c` replaced by one is zero).  Then
`D² s_c (1 - s_c) = q_c q_d X Y` with `s_c = q_c (a_c ⬝ a_c - 1)`, the minor `D` and the two
mixed determinants `X`, `Y`.  The mixed determinants hold no diagonal entry of the Gram
matrix.  Blind to the field. -/
theorem pair_normalization {ak al am an ac ad : Fin 3 → ℝ} {qk ql qm qn qc qd : ℝ}
    (hpars : qk • atomMatrix ak + ql • atomMatrix al + qm • atomMatrix am + qn • atomMatrix an
      + qc • atomMatrix ac + qd • atomMatrix ad = 1)
    (hmu : (ak ⬝ᵥ ac) * ((al ⬝ᵥ am) * (ac ⬝ᵥ an) - (al ⬝ᵥ an) * (ac ⬝ᵥ am))
        - (al ⬝ᵥ ac) * ((ak ⬝ᵥ am) * (ac ⬝ᵥ an) - (ak ⬝ᵥ an) * (ac ⬝ᵥ am))
      = -((ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am))) :
    ((ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am)) ^ 2
        * (qc * (ac ⬝ᵥ ac - 1) * (1 - qc * (ac ⬝ᵥ ac - 1)))
      = qc * qd * (det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ad) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ad)
          (ac ⬝ᵥ am) (ac ⬝ᵥ an) (ac ⬝ᵥ ad)
        * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ad ⬝ᵥ am)
          (ad ⬝ᵥ an) (ad ⬝ᵥ ac)) := by
  have h1 := pair_identity hpars
  have h2 := det3_mul_det3_swap ak al am an ac ad
  rw [det3_eq_add (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac)
    (ac ⬝ᵥ am) (ac ⬝ᵥ an) (ac ⬝ᵥ ac),
    det3_eq_add (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ad) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ad)
    (ad ⬝ᵥ am) (ad ⬝ᵥ an) (ad ⬝ᵥ ad)] at h1 h2
  exact pair_normalization_scalar hmu h1 h2

/-! ## Lemma B: the balanced hub -/

/-- **LEMMA B, THE BALANCED HUB (CF19, section 2.3).**  Six vectors have a Parseval identity
with the weights `q`.  The hub `6` has phases `ψ₁ .. ψ₅`: the dot product of `b₆` with `b_u`
is `cos ψ_u`, and each of the six pairs `(u, v)` of `{1, 2} × {3, 4, 5}` has the dot product
`cos (ψ_u + ψ_v)`.  The minor `D` of the pairs `14, 25, 15, 24` is not zero.  Then
`b₆ ⬝ b₆ = 1` or the weight `q₆ (b₆ ⬝ b₆ - 1)` is one.

For the vectors `b_c` of the report (`b_c ⬝ b_c = 1 + E_c`, `s_c = q_c E_c`) this is `E₆ = 0`
or `s₆ = 1`.  The proof: the matrix of the rows `1, 2, 6` and the columns `4, 5, 3` has the
rank two, so `b₆` is in the plane of `b₁, b₂` or `b₃` is in the plane of `b₄, b₅`.  The pair
identity of the pair `3, 6` has `μ₆ = 0`.  Blind to the field, given the phases. -/
theorem balanced_hub {b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ} {q1 q2 q3 q4 q5 q6 ψ1 ψ2 ψ3 ψ4 ψ5 : ℝ}
    (hpars : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4
      + q5 • atomMatrix b5 + q6 • atomMatrix b6 = 1)
    (h61 : b1 ⬝ᵥ b6 = cos ψ1) (h62 : b2 ⬝ᵥ b6 = cos ψ2) (h63 : b6 ⬝ᵥ b3 = cos ψ3)
    (h64 : b6 ⬝ᵥ b4 = cos ψ4) (h65 : b6 ⬝ᵥ b5 = cos ψ5)
    (h13 : b1 ⬝ᵥ b3 = cos (ψ1 + ψ3)) (h14 : b1 ⬝ᵥ b4 = cos (ψ1 + ψ4))
    (h15 : b1 ⬝ᵥ b5 = cos (ψ1 + ψ5)) (h23 : b2 ⬝ᵥ b3 = cos (ψ2 + ψ3))
    (h24 : b2 ⬝ᵥ b4 = cos (ψ2 + ψ4)) (h25 : b2 ⬝ᵥ b5 = cos (ψ2 + ψ5))
    (hD : cos (ψ1 + ψ4) * cos (ψ2 + ψ5) - cos (ψ1 + ψ5) * cos (ψ2 + ψ4) ≠ 0) :
    b6 ⬝ᵥ b6 = 1 ∨ q6 * (b6 ⬝ᵥ b6 - 1) = 1 := by
  have hpars' : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q4 • atomMatrix b4
      + q5 • atomMatrix b5 + q3 • atomMatrix b3 + q6 • atomMatrix b6 = 1 := by
    rw [← hpars]
    abel
  have hp := pair_identity hpars'
  -- the determinant of the label 6 is `(b₆ ⬝ b₆ - 1) D`
  have h6 : det3 (b1 ⬝ᵥ b4) (b1 ⬝ᵥ b5) (b1 ⬝ᵥ b6) (b2 ⬝ᵥ b4) (b2 ⬝ᵥ b5) (b2 ⬝ᵥ b6)
      (b6 ⬝ᵥ b4) (b6 ⬝ᵥ b5) (b6 ⬝ᵥ b6)
      = (b6 ⬝ᵥ b6 - 1)
        * (cos (ψ1 + ψ4) * cos (ψ2 + ψ5) - cos (ψ1 + ψ5) * cos (ψ2 + ψ4)) := by
    rw [h14, h15, h61, h24, h25, h62, h64, h65]
    simp only [det3, cos_add]
    ring
  -- the matrix of the rows 1, 2, 6 and the columns 4, 5, 3 has the determinant zero
  have h0 : (b6 ⬝ᵥ (b1 ⨯₃ b2)) * (b3 ⬝ᵥ (b4 ⨯₃ b5)) = 0 := by
    rw [triple_mul_triple b1 b2 b6 b4 b5 b3, h14, h15, h13, h24, h25, h23, h64, h65, h63]
    simp only [det3, cos_add]
    ring
  rw [h6, ← triple_mul_triple b1 b2 b3 b4 b5 b3, h14, h15, h24, h25] at hp
  rcases mul_eq_zero.mp h0 with h | h
  · left
    have h6' := triple_mul_triple b1 b2 b6 b4 b5 b6
    rw [h, zero_mul, h6] at h6'
    have h7 := (mul_eq_zero.mp h6'.symm).resolve_right hD
    linarith
  · right
    rw [h, mul_zero, mul_zero, zero_add] at hp
    have h7 : (q6 * (b6 ⬝ᵥ b6 - 1) - 1)
        * (cos (ψ1 + ψ4) * cos (ψ2 + ψ5) - cos (ψ1 + ψ5) * cos (ψ2 + ψ4)) = 0 := by
      linear_combination hp
    have h8 := (mul_eq_zero.mp h7).resolve_right hD
    linarith

/-! ## Lemma Phi -/

/-- **LEMMA PHI (CF16 step 11, CF19 step 11 (d)).**  On the cell `A` of the chart `(3,-)` the
factor `Φ = sin (2a + d) sin (a + z) - sin y sin (a + z + y + d)` is positive (`z = x + y`).
The second form of `Φ` is `sin (a + d) sin z + sin (a - y) sin (2a + z + y + d)`.  Three
cases: `a + z + y + d ≥ π`, then `y ≥ a`, then `y < a` with two monotone steps of the sine. -/
theorem phi_pos {a x y d : ℝ} (ha : 0 < a) (hy : 0 < y) (hd : 0 < d)
    (hza : a < x + y) (hz : x + y < π - a) (hyd : a + y + d < π)
    (hzd : π < 2 * a + x + y + d) (h2ad : 2 * a + d < π) :
    0 < sin (2 * a + d) * sin (a + x + y) - sin y * sin (a + x + 2 * y + d) := by
  have hpi := pi_pos
  have G1 := sin_mul_sin_diff (2 * a + d) (a + x + y) (a + d) (x + y) (2 * a + x + y + d) a
    (by ring) (by ring) (by ring)
  have G2 := sin_mul_sin_diff (2 * a + x + y + d) a (a + x + 2 * y + d) y
    (2 * a + x + 2 * y + d) (a - y) (by ring) (by ring) (by ring)
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have hsz : 0 < sin (x + y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsad : 0 < sin (a + d) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2ad : 0 < sin (2 * a + d) := sin_pos_of_pos_of_lt_pi (by linarith) h2ad
  have hsaz : 0 < sin (a + x + y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  by_cases h1 : π ≤ a + x + 2 * y + d
  · have h := sin_nonpos_of_nonpos_of_neg_pi_le (x := a + x + 2 * y + d - 2 * π)
      (by linarith) (by linarith)
    rw [sin_sub_two_pi] at h
    have h3 := mul_pos hs2ad hsaz
    have h4 := mul_nonneg hsy.le (neg_nonneg.mpr h)
    have e : sin y * -sin (a + x + 2 * y + d) = -(sin y * sin (a + x + 2 * y + d)) := by ring
    rw [e] at h4
    linarith
  · have h1 := not_le.mp h1
    have key : sin (2 * a + d) * sin (a + x + y) - sin y * sin (a + x + 2 * y + d)
        = sin (a + d) * sin (x + y) + sin (a - y) * sin (2 * a + x + 2 * y + d) := by
      linear_combination G1 + G2
    rw [key]
    have h3 := mul_pos hsad hsz
    by_cases h5 : a ≤ y
    · have h2 := sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * a + x + 2 * y + d - 2 * π)
        (by linarith) (by linarith)
      rw [sin_sub_two_pi] at h2
      have h4 := sin_nonpos_of_nonpos_of_neg_pi_le (x := a - y) (by linarith) (by linarith)
      have h6 := mul_nonneg (neg_nonneg.mpr h4) (neg_nonneg.mpr h2)
      have e : -sin (a - y) * -sin (2 * a + x + 2 * y + d)
          = sin (a - y) * sin (2 * a + x + 2 * y + d) := by ring
      rw [e] at h6
      linarith
    · have h5 := not_le.mp h5
      have hu : sin (2 * a + x + 2 * y + d - π) = -sin (2 * a + x + 2 * y + d) := sin_sub_pi _
      have hr := sin_lt_sin_of_lt_min (u := 2 * a + x + 2 * y + d - π) (z := x + y)
        (by linarith) (by linarith) (by linarith)
      have hr0 : 0 < sin (2 * a + x + 2 * y + d - π) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hp := sin_lt_sin_of_lt_min (u := a - y) (z := a + d) (by linarith) (by linarith)
        (by linarith)
      have hp0 : 0 < sin (a - y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hm := mul_lt_mul'' hp hr hp0.le hr0.le
      rw [hu] at hm
      have e : sin (a - y) * -sin (2 * a + x + 2 * y + d)
          = -(sin (a - y) * sin (2 * a + x + 2 * y + d)) := by ring
      rw [e] at hm
      linarith

/-! ## The end of the cell: step 11 of Theorem A -/

/-- **The end of the cell in scalars.**  The letters are the sines of the angles of the cell
`A`: `sz = sin (x + y)`, `sad = sin (a + d)`, `s2axd = sin (2a + d - x)` and so on.  The
hypotheses `J`, `F1`, `F2`, `F3` are four product formulas.  `hPhi` is Lemma Phi.  `hA`, `hB`,
`hC` say that `q₂`, `2 s₁ - 1` and `W - 3` are on the line of the weights with the unit
`q₁`.  `hN` is the scale `(N12)`.  Then `1 < W`.

The proof: the identity `(IW)`, the gap `4 N₀ - Q₀² = 8 sa² ε (Q₀ Φ + 2 ε Π²)`, the scale
`q̂₁² = N₀ q₁²`, and then `q̂₁² (4 - (W - 3)²) > 0`. -/
theorem one_lt_of_line_scalar
    {sa sx sy sz sad sax saz sayd syd saxd s2axd s2ad sxd sazyd q1 q2 s1 W : ℝ}
    (hsa : 0 < sa) (hsx : 0 < sx) (hsz : 0 < sz) (hsad : 0 < sad)
    (hsax : 0 < sax) (hsayd : 0 < sayd) (hsyd : 0 < syd) (hsaxd : 0 < saxd)
    (hs2axd : 0 < s2axd)
    (J : sax * sz = sx * saz + sy * sa) (F1 : sz * sad = sx * sayd + saxd * sy)
    (F2 : sa * sz = sayd * sxd + saxd * syd) (F3 : saz * sayd = sz * syd + sazyd * sa)
    (hPhi : 0 < s2ad * saz - sy * sazyd)
    (hA : sa * sz * sayd * syd * q2 = sa * sy * sad * s2axd * q1)
    (hB : sa * sz * sayd * syd * (2 * s1 - 1)
      = (-2 * sa ^ 2 * sy * sz * sad * sayd - 2 * sa * sx * sy * sz * sayd * sxd
        - 2 * sa * sx ^ 2 * saz * sayd ^ 2 - 2 * sa ^ 2 * sx * saz * s2ad * saxd
        + 2 * sa ^ 2 * sx * sy * sz ^ 2) * q1)
    (hC : sa * sz * sayd * syd * (W - 3) = -(4 * sa * sz ^ 2 * sad * sayd * sax * q1))
    (hN : s2axd * (s1 * (1 - s1)) = 4 * sx * sz ^ 2 * saxd * sax * (q1 * q2)) : 1 < W := by
  obtain ⟨w1, hw1⟩ : ∃ w : ℝ, w = -2 * sa ^ 2 * sy * sz * sad * sayd
      - 2 * sa * sx * sy * sz * sayd * sxd - 2 * sa * sx ^ 2 * saz * sayd ^ 2
      - 2 * sa ^ 2 * sx * saz * s2ad * saxd + 2 * sa ^ 2 * sx * sy * sz ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ w : ℝ, w = 4 * sa * sz ^ 2 * sad * sayd * sax := ⟨_, rfl⟩
  obtain ⟨qh1, hqh1⟩ : ∃ w : ℝ, w = sa * sz * sayd * syd := ⟨_, rfl⟩
  obtain ⟨ph, hph⟩ : ∃ w : ℝ, w = s2ad * saz - sy * sazyd := ⟨_, rfl⟩
  obtain ⟨ep, hep⟩ : ∃ w : ℝ, w = sx * saxd := ⟨_, rfl⟩
  obtain ⟨Pi, hPi⟩ : ∃ w : ℝ, w = sa * ph - 2 * sy * sz * syd := ⟨_, rfl⟩
  obtain ⟨N0, hN0⟩ : ∃ w : ℝ,
      w = w1 ^ 2 + 16 * sa ^ 2 * sx * sy * sz ^ 3 * sad * sayd * syd * saxd * sax := ⟨_, rfl⟩
  rw [← hw1, ← hqh1] at hB
  rw [← hqh1] at hA
  rw [← hQ0, ← hqh1] at hC
  rw [← hph] at hPhi
  have hqh1pos : 0 < qh1 := by rw [hqh1]; positivity
  have hQ0pos : 0 < Q0 := by rw [hQ0]; positivity
  have heppos : 0 < ep := by rw [hep]; positivity
  -- the identity (IW)
  have IW : 2 * w1 + Q0 = -4 * sa * ep * Pi := by
    rw [hw1, hQ0, hPi, hph, hep]
    linear_combination 4 * sa * sx * saxd * sy * F3 + 4 * sa * sx * saz * sayd * F1
      + 4 * sa * sx * sy * sz * F2 + 4 * sa * sz * sad * sayd * J
  -- the gap
  have GAP : 4 * N0 - Q0 ^ 2 = 8 * sa ^ 2 * ep * (Q0 * ph + 2 * ep * Pi ^ 2) := by
    have hX : 4 * (16 * sa ^ 2 * sx * sy * sz ^ 3 * sad * sayd * syd * saxd * sax)
        = 16 * sa * ep * sy * sz * syd * Q0 := by
      rw [hep, hQ0]
      ring
    rw [hN0]
    linear_combination (2 * w1 - Q0 - 4 * sa * ep * Pi) * IW + hX + 8 * sa * ep * Q0 * hPi
  -- the scale
  have hS : s2axd * (qh1 ^ 2 - N0 * q1 ^ 2) = 0 := by
    have hq : 16 * sx * sz ^ 2 * saxd * sax * qh1 * (sa * sy * sad * s2axd)
        = s2axd * (16 * sa ^ 2 * sx * sy * sz ^ 3 * sad * sayd * syd * saxd * sax) := by
      rw [hqh1]
      ring
    rw [hN0]
    linear_combination s2axd * (qh1 * (2 * s1 - 1) + w1 * q1) * hB + 4 * qh1 ^ 2 * hN
      + 16 * sx * sz ^ 2 * saxd * sax * qh1 * q1 * hA + q1 ^ 2 * hq
  have hE : qh1 ^ 2 = N0 * q1 ^ 2 := by
    have := (mul_eq_zero.mp hS).resolve_left hs2axd.ne'
    linarith
  have hq1 : q1 ≠ 0 := by
    intro h
    have h0 : qh1 ^ 2 = 0 := by
      rw [hE, h]
      ring
    exact (pow_ne_zero 2 hqh1pos.ne') h0
  have hG : 0 < 8 * sa ^ 2 * ep * (Q0 * ph + 2 * ep * Pi ^ 2) := by
    have h1 := mul_pos hQ0pos hPhi
    have h2 : 0 ≤ 2 * ep * Pi ^ 2 := by positivity
    have h3 : 0 < 8 * sa ^ 2 * ep := by positivity
    exact mul_pos h3 (by linarith)
  have key : qh1 ^ 2 * (4 - (W - 3) ^ 2)
      = 8 * sa ^ 2 * ep * (Q0 * ph + 2 * ep * Pi ^ 2) * q1 ^ 2 := by
    linear_combination 4 * hE - (qh1 * (W - 3) - Q0 * q1) * hC + q1 ^ 2 * GAP
  have hpos : 0 < qh1 ^ 2 * (4 - (W - 3) ^ 2) := by
    rw [key]
    exact mul_pos hG (lt_of_le_of_ne (sq_nonneg q1) (Ne.symm (pow_ne_zero 2 hq1)))
  have h4 : 0 < 4 - (W - 3) ^ 2 := (pos_iff_pos_of_mul_pos hpos).mp (pow_pos hqh1pos 2)
  nlinarith [sq_nonneg (W - 1)]

/-- **THE END OF THE CELL (CF19, step 11).**  The angles `a, x, y, d` are in the cell `A` of
the chart `(3,-)`.  The numbers `q₁, q₂, s₁, W` are on the line of the weights:
`q̂₁ q₂ = q̂₂ q₁`, `q̂₁ (2 s₁ - 1) = w₁ q₁`, `q̂₁ (W - 3) = -Q₀ q₁` with the products of the
report, and the scale `(N12)` holds.  Then `1 < W`.

No sign of a weight is a hypothesis. -/
theorem one_lt_of_line {a x y d q1 q2 s1 W : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (hza : a < x + y) (hz : x + y < π - a) (hxa : x < a + d)
    (hyd : a + y + d < π) (hzd : π < 2 * a + x + y + d) (h2ad : 2 * a + d < π)
    (hA : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q2
      = sin a * sin y * sin (a + d) * sin (2 * a + d - x) * q1)
    (hB : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (2 * s1 - 1)
      = (-2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d)
        - 2 * sin a * sin x * sin y * sin (x + y) * sin (a + y + d) * sin (x - d)
        - 2 * sin a * sin x ^ 2 * sin (a + x + y) * sin (a + y + d) ^ 2
        - 2 * sin a ^ 2 * sin x * sin (a + x + y) * sin (2 * a + d) * sin (a + d - x)
        + 2 * sin a ^ 2 * sin x * sin y * sin (x + y) ^ 2) * q1)
    (hC : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (W - 3)
      = -(4 * sin a * sin (x + y) ^ 2 * sin (a + d) * sin (a + y + d) * sin (a + x) * q1))
    (hN : sin (2 * a + d - x) * (s1 * (1 - s1))
      = 4 * sin x * sin (x + y) ^ 2 * sin (a + d - x) * sin (a + x) * (q1 * q2)) : 1 < W := by
  have hpi := pi_pos
  exact one_lt_of_line_scalar
    (sin_pos_of_pos_of_lt_pi (x := a) ha (by linarith))
    (sin_pos_of_pos_of_lt_pi (x := x) hx (by linarith))
    (sin_pos_of_pos_of_lt_pi (x := x + y) (by linarith) (by linarith))
    (sin_pos_of_pos_of_lt_pi (x := a + d) (by linarith) (by linarith))
    (sin_pos_of_pos_of_lt_pi (x := a + x) (by linarith) (by linarith))
    (sin_pos_of_pos_of_lt_pi (x := a + y + d) (by linarith) hyd)
    (sin_pos_of_pos_of_lt_pi (x := y + d) (by linarith) (by linarith))
    (sin_pos_of_pos_of_lt_pi (x := a + d - x) (by linarith) (by linarith))
    (sin_pos_of_pos_of_lt_pi (x := 2 * a + d - x) (by linarith) (by linarith))
    (sin_mul_sin_sum (a + x) (x + y) x (a + x + y) y a (by ring) (by ring) (by ring))
    (sin_mul_sin_sum (x + y) (a + d) x (a + y + d) (a + d - x) y (by ring) (by ring)
      (by ring))
    (sin_mul_sin_sum' a (x + y) (a + y + d) (x - d) (a + d - x) (y + d) (by ring) (by ring)
      (by ring))
    (sin_mul_sin_diff (a + x + y) (a + y + d) (x + y) (y + d) (a + x + 2 * y + d) a
      (by ring) (by ring) (by ring))
    (phi_pos ha hy hd hza hz hyd hzd h2ad) hA hB hC hN

/-! ## The chart `(3,-)`: the generated identities -/

/-! The lemmas of this section come from the script `scratchpad/fakecrux/fresh/vr7_gen_core.jl`.
Each trigonometric identity has its certificate: after the expansion in the sines and cosines
of `a, x, y, d` it is a combination of the four relations `sin² + cos² = 1`.  The script finds
the multipliers by exact division.  The Lean kernel checks each one. -/

/-- The pair identity `12 | 35 | 46` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i1 (a x y d q1 q2 n1 n2 : ℝ)
    (h : q1 * det3 (cos (a + d)) (cos (2 * a + y + d)) (cos (2 * a + d)) (cos (a - x)) (cos (x
    + y)) (cos x) (cos a) (cos y) n1 + q2 * det3 (cos (a + d)) (cos (2 * a + y + d)) (cos (a + y
    + d)) (cos (a - x)) (cos (x + y)) (cos (a + x + y)) (cos y) (cos a) n2 = cos (a + d) * cos (x
    + y) - cos (2 * a + y + d) * cos (a - x))
    :
    sin (a + y) * sin (2 * a + d - x) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1) + 2 * sin a * sin (x
    + y) * sin (a + y) * sin (a + y + d) * q2
      = 0 := by
  have key :
      sin (a + y) * sin (2 * a + d - x) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1) + 2 * sin a * sin (x
      + y) * sin (a + y) * sin (a + y + d) * q2 - 0
      = (1) * (q1 * det3 (cos (a + d)) (cos (2 * a + y + d)) (cos (2 * a + d)) (cos (a
      - x)) (cos (x + y)) (cos x) (cos a) (cos y) n1 + q2 * det3 (cos (a + d)) (cos (2 * a + y
      + d)) (cos (a + y + d)) (cos (a - x)) (cos (x + y)) (cos (a + x + y)) (cos y) (cos a) n2
      - (cos (a + d) * cos (x + y) - cos (2 * a + y + d) * cos (a - x))) := by
    have ha := sin_sq_add_cos_sq a
    have hy := sin_sq_add_cos_sq y
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_sub, sin_two_mul]
    linear_combination
        (-2 * sin a * sin x * cos y ^ 2 * sin y * sin d * q2
        + 2 * sin a * sin x * cos y ^ 3 * cos d * q2
        - 2 * sin a * cos x * cos y * sin y ^ 2 * sin d * q2
        + 2 * sin a * cos x * cos y ^ 2 * sin y * cos d * q2 + 2 * cos a * sin x * sin y * cos d
        + cos a * sin x * sin y * cos d * q2 - 2 * cos a * sin x * sin y * cos d * q2 * n2
        - 2 * cos a * sin x * sin y * cos d * q1 * n1
        - 2 * cos a * sin x * cos y * sin y ^ 2 * sin d * q2
        + 2 * cos a * sin x * cos y ^ 2 * sin y * cos d * q2 + cos a * cos x * sin y * sin d * q2
        - 2 * cos a * cos x * sin y ^ 3 * sin d * q2 - 2 * cos a * cos x * cos y * cos d
        - 2 * cos a * cos x * cos y * cos d * q2 + 2 * cos a * cos x * cos y * cos d * q2 * n2
        - 2 * cos a * cos x * cos y * cos d * q1 + 2 * cos a * cos x * cos y * cos d * q1 * n1
        + 2 * cos a * cos x * cos y * sin y ^ 2 * cos d * q2) * ha
        +
        (sin a * sin x * cos y * cos d * q2 - sin a * cos x * cos y * sin d * q2
        - 2 * cos a * cos x * sin y * sin d * q2 + 2 * cos a * cos x * cos y * cos d * q2
        + 2 * cos a ^ 2 * sin a * cos x * sin y * cos d * q2
        + 2 * cos a ^ 2 * sin a * cos x * cos y * sin d * q2
        + 2 * cos a ^ 3 * cos x * sin y * sin d * q2
        - 2 * cos a ^ 3 * cos x * cos y * cos d * q2) * hy
  linear_combination
      key + (1) * h

/-- The pair identity `12 | 36 | 45` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i2 (a x y d q1 q2 n1 n2 : ℝ)
    (h : q1 * det3 (cos (a + d)) (cos (x - d)) (cos (2 * a + d)) (cos (a - y)) (cos (x
    + y)) (cos y) (cos a) (cos x) n1 + q2 * det3 (cos (a + d)) (cos (x - d)) (cos (a + y
    + d)) (cos (a - y)) (cos (x + y)) (cos a) (cos y) (cos (a + x + y)) n2 = cos (a + d) * cos (x
    + y) - cos (x - d) * cos (a - y))
    :
    (-(sin (a + x) * sin (y + d))) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1)
    + (-(2 * sin a * sin y * sin (a + d) * sin (a + x))) * q1
      = 0 := by
  have key :
      (-(sin (a + x) * sin (y + d))) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1)
      + (-(2 * sin a * sin y * sin (a + d) * sin (a + x))) * q1 - 0
      = (1) * (q1 * det3 (cos (a + d)) (cos (x - d)) (cos (2 * a + d)) (cos (a - y)) (cos (x
      + y)) (cos y) (cos a) (cos x) n1 + q2 * det3 (cos (a + d)) (cos (x - d)) (cos (a + y
      + d)) (cos (a - y)) (cos (x + y)) (cos a) (cos y) (cos (a + x + y)) n2 - (cos (a
      + d) * cos (x + y) - cos (x - d) * cos (a - y))) := by
    have ha := sin_sq_add_cos_sq a
    have hy := sin_sq_add_cos_sq y
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_two_mul]
    linear_combination
        (-sin a * sin x * cos y * sin y ^ 2 * cos d * q2
        - sin a * sin x * cos y ^ 2 * sin y * sin d * q2 - 2 * sin a * cos x * sin y * cos d * q1
        - sin a * cos x * sin y ^ 3 * cos d * q2 - sin a * cos x * cos y * sin y ^ 2 * sin d * q2
        - 2 * cos a * sin x * sin y * cos d * q1 - cos a * sin x * sin y ^ 3 * cos d * q2
        + cos a * sin x * cos y * sin d * q2 - 2 * cos a * sin x * cos y * sin y ^ 2 * sin d * q2
        - cos a * sin x * cos y ^ 3 * sin d * q2 + cos a * cos x * sin y * sin d * q2
        - cos a * cos x * sin y ^ 3 * sin d * q2
        + cos a * cos x * cos y * sin y ^ 2 * cos d * q2) * ha
        +
        (-sin a * cos x * sin y * cos d * q2 - sin a * cos x * cos y * sin d * q2
        - cos a * sin x * sin y * cos d * q2 - cos a * sin x * cos y * sin d * q2
        - cos a * cos x * sin y * sin d * q2 + cos a * cos x * cos y * cos d * q2
        - cos a ^ 2 * sin a * sin x * sin y * sin d * q2
        + cos a ^ 2 * sin a * sin x * cos y * cos d * q2
        + cos a ^ 2 * sin a * cos x * sin y * cos d * q2
        + cos a ^ 2 * sin a * cos x * cos y * sin d * q2 + cos a ^ 3 * sin x * sin y * cos d * q2
        + cos a ^ 3 * sin x * cos y * sin d * q2 + cos a ^ 3 * cos x * sin y * sin d * q2
        - cos a ^ 3 * cos x * cos y * cos d * q2) * hy
  linear_combination
      key + (1) * h

/-- The pair identity `13 | 25 | 46` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i3 (a x y d q1 q3 n1 n3 : ℝ)
    (h : q1 * det3 (cos y) (cos a) (cos (a + 2 * x + y)) (cos (a - x)) (cos (x
    + y)) (cos x) (cos a) (cos y) n1 + q3 * det3 (cos y) (cos a) (cos (a + y + d)) (cos (a
    - x)) (cos (x + y)) (cos (x - d)) (cos (a + d)) (cos (2 * a + y + d)) n3 = cos y * cos (x + y)
    - cos a * cos (a - x))
    :
    (-(sin (a + y) * sin (x + y - a))) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1)
    + (-(2 * sin x * sin (x + y) * sin (a + x) * sin (a + y))) * q1 + 2 * sin a * sin (a
    + y) * sin (a + y + d) * sin (a + d - x) * q3
      = 0 := by
  have key :
      (-(sin (a + y) * sin (x + y - a))) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1)
      + (-(2 * sin x * sin (x + y) * sin (a + x) * sin (a + y))) * q1 + 2 * sin a * sin (a
      + y) * sin (a + y + d) * sin (a + d - x) * q3 - 0
      = (1) * (q1 * det3 (cos y) (cos a) (cos (a + 2 * x + y)) (cos (a - x)) (cos (x
      + y)) (cos x) (cos a) (cos y) n1 + q3 * det3 (cos y) (cos a) (cos (a + y + d)) (cos (a
      - x)) (cos (x + y)) (cos (x - d)) (cos (a + d)) (cos (2 * a + y + d)) n3 - (cos y * cos (x
      + y) - cos a * cos (a - x))) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    have hd := sin_sq_add_cos_sq d
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_sub, sin_two_mul]
    linear_combination
        (sin x * cos y * sin y + sin x * cos y * sin y * q3 - sin x * cos y * sin y * q3 * n3
        - sin x * cos y * sin y * q1 * n1 - 2 * sin x * cos y * sin y * sin d ^ 2 * q3
        - sin x * cos y * sin y * cos d ^ 2 * q3 + sin x * cos y ^ 2 * cos d * sin d * q3
        - cos x * cos y * sin y * cos d * sin d * q3 - cos x * cos y ^ 2 - cos x * cos y ^ 2 * q3
        + cos x * cos y ^ 2 * q3 * n3 - cos x * cos y ^ 2 * q1 + cos x * cos y ^ 2 * q1 * n1
        + cos x * cos y ^ 2 * sin d ^ 2 * q3 + 2 * cos x * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * sin a ^ 2 * sin x * cos y * sin y * sin d ^ 2 * q3
        + 2 * sin a ^ 2 * sin x * cos y ^ 2 * cos d * sin d * q3
        - 2 * sin a ^ 2 * cos x * cos y * sin y * cos d * sin d * q3
        + 2 * sin a ^ 2 * cos x * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a * sin a * sin x * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a * sin a * sin x * sin y ^ 2 * cos d ^ 2 * q3
        + 2 * cos a * sin a * sin x * cos y * sin y * cos d * sin d * q3
        - 2 * cos a * sin a * sin x * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a * sin a * cos x * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a * sin a * cos x * cos y * sin y * sin d ^ 2 * q3
        + 4 * cos a * sin a * cos x * cos y * sin y * cos d ^ 2 * q3
        + 4 * cos a * sin a * cos x * cos y ^ 2 * cos d * sin d * q3
        - 2 * cos a ^ 2 * cos x * sin y ^ 2 * sin d ^ 2 * q3
        + 4 * cos a ^ 2 * cos x * cos y * sin y * cos d * sin d * q3
        - 2 * cos a ^ 2 * cos x * cos y ^ 2 * cos d ^ 2 * q3) * ha
        +
        (-2 * cos a * sin a * sin x * cos y ^ 2 * q1
        - 2 * cos a ^ 2 * sin x * cos y * sin y * q1) * hx
        +
        (cos a * sin a * sin x + cos a * sin a * sin x * q3 - cos a * sin a * sin x * q3 * n3
        - cos a * sin a * sin x * q1 * n1 - 2 * cos a * sin a * sin x * sin d ^ 2 * q3
        - cos a * sin a * sin x * cos d ^ 2 * q3 - cos a * sin a * cos x * cos d * sin d * q3
        + cos a ^ 2 * sin x * cos d * sin d * q3 + cos a ^ 2 * cos x + cos a ^ 2 * cos x * q3
        - cos a ^ 2 * cos x * q3 * n3 + cos a ^ 2 * cos x * q1 - cos a ^ 2 * cos x * q1 * n1
        - cos a ^ 2 * cos x * sin d ^ 2 * q3) * hy
        +
        (-sin x * cos y * sin y * q3 + cos x * cos y ^ 2 * q3 - cos a * sin a * sin x * q3
        - cos a ^ 2 * cos x * q3) * hd
  linear_combination
      key + (1) * h

/-- The pair identity `13 | 26 | 45` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i4 (a x y d q1 q3 n1 n3 : ℝ)
    (h : q1 * det3 (cos y) (cos (a + x + y)) (cos (a + 2 * x + y)) (cos (a - y)) (cos (x
    + y)) (cos y) (cos a) (cos x) n1 + q3 * det3 (cos y) (cos (a + x + y)) (cos (a + y
    + d)) (cos (a - y)) (cos (x + y)) (cos (2 * a + y + d)) (cos (a + d)) (cos (x - d)) n3
    = cos y * cos (x + y) - cos (a + x + y) * cos (a - y))
    :
    sin a * sin (a + x) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1) + (-(2 * sin x * sin y * sin (a
    + x) * sin (a + x + y))) * q1 + 2 * sin a * sin (a + x) * sin (a + y + d) ^ 2 * q3
      = 0 := by
  have key :
      sin a * sin (a + x) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1) + (-(2 * sin x * sin y * sin (a
      + x) * sin (a + x + y))) * q1 + 2 * sin a * sin (a + x) * sin (a + y + d) ^ 2 * q3 - 0
      = (1) * (q1 * det3 (cos y) (cos (a + x + y)) (cos (a + 2 * x + y)) (cos (a - y)) (cos (x
      + y)) (cos y) (cos a) (cos x) n1 + q3 * det3 (cos y) (cos (a + x + y)) (cos (a + y
      + d)) (cos (a - y)) (cos (x + y)) (cos (2 * a + y + d)) (cos (a + d)) (cos (x - d)) n3
      - (cos y * cos (x + y) - cos (a + x + y) * cos (a - y))) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    have hd := sin_sq_add_cos_sq d
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_two_mul]
    linear_combination
        ((sin x * cos y * sin y - sin x * cos y * sin y * q3 * n3
        - sin x * cos y * sin y * q1 * n1 - sin x * cos y * sin y * sin d ^ 2 * q3
        + sin x * cos y ^ 2 * cos d * sin d * q3 - cos x - cos x * q3 + cos x * q3 * n3
        - cos x * q1 + cos x * q1 * n1 + cos x * sin y ^ 2 - cos x * sin y ^ 2 * q3 * n3
        - cos x * sin y ^ 2 * q1 - cos x * sin y ^ 2 * q1 * n1
        + cos x * sin y ^ 2 * sin d ^ 2 * q3 + cos x * sin y ^ 2 * cos d ^ 2 * q3
        - cos x * cos y * sin y * cos d * sin d * q3 + cos x * cos y ^ 2 * sin d ^ 2 * q3
        + 2 * cos x * cos y ^ 2 * cos d ^ 2 * q3 + 2 * cos x * sin x ^ 2 * sin y ^ 2 * q1
        + 2 * cos x ^ 3 * sin y ^ 2 * q1 + 2 * sin a ^ 2 * cos x * sin y ^ 2 * sin d ^ 2 * q3
        - 4 * sin a ^ 2 * cos x * cos y * sin y * cos d * sin d * q3
        + 2 * sin a ^ 2 * cos x * cos y ^ 2 * cos d ^ 2 * q3
        + 2 * cos a * sin a * sin x * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a * sin a * sin x * cos y * sin y * cos d * sin d * q3
        + 2 * cos a * sin a * sin x * cos y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a * sin a * sin x * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a * sin a * cos x * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a * sin a * cos x * cos y * sin y * sin d ^ 2 * q3)
        + (4 * cos a * sin a * cos x * cos y * sin y * cos d ^ 2 * q3
        + 4 * cos a * sin a * cos x * cos y ^ 2 * cos d * sin d * q3
        - 2 * cos a ^ 2 * sin x * sin y ^ 2 * cos d * sin d * q3
        + 2 * cos a ^ 2 * sin x * cos y * sin y * cos d ^ 2 * q3
        + 2 * cos a ^ 2 * cos x * cos y * sin y * cos d * sin d * q3
        - 2 * cos a ^ 2 * cos x * cos y ^ 2 * cos d ^ 2 * q3)) * ha
        +
        (2 * cos x * sin y ^ 2 * q1 + 2 * cos a * sin a * sin x * sin y ^ 2 * q1
        - 2 * cos a * sin a * cos x * cos y * sin y * q1
        - 2 * cos a ^ 2 * sin x * cos y * sin y * q1
        - 2 * cos a ^ 2 * cos x * sin y ^ 2 * q1) * hx
        +
        (cos x - cos x * q3 * n3 + cos x * q1 - cos x * q1 * n1 + cos x * sin d ^ 2 * q3
        + cos x * cos d ^ 2 * q3 + cos a * sin a * sin x - cos a * sin a * sin x * q3 * n3
        + cos a * sin a * sin x * q1 - cos a * sin a * sin x * q1 * n1
        + cos a * sin a * sin x * sin d ^ 2 * q3 + cos a * sin a * sin x * cos d ^ 2 * q3
        - cos a ^ 2 * cos x + cos a ^ 2 * cos x * q3 * n3 - cos a ^ 2 * cos x * q1
        + cos a ^ 2 * cos x * q1 * n1 - cos a ^ 2 * cos x * sin d ^ 2 * q3
        - cos a ^ 2 * cos x * cos d ^ 2 * q3) * hy
        +
        (cos x * q3 + cos a * sin a * sin x * q3 - cos a ^ 2 * cos x * q3) * hd
  linear_combination
      key + (1) * h

/-- The pair identity `23 | 16 | 45` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i7 (a x y d q2 q3 n2 n3 : ℝ)
    (h : q2 * det3 (cos a) (cos x) (cos (a + 2 * x + y)) (cos (a - y)) (cos (x
    + y)) (cos a) (cos y) (cos (a + x + y)) n2 + q3 * det3 (cos a) (cos x) (cos (2 * a
    + d)) (cos (a - y)) (cos (x + y)) (cos (2 * a + y + d)) (cos (a + d)) (cos (x - d)) n3
    = cos a * cos (x + y) - cos x * cos (a - y))
    :
    (-(sin y * sin (a + x))) * (q2 * (n2 - 1) + q3 * (n3 - 1) - 1) + 2 * sin a * sin x * sin (a
    + x) * sin (a + x + y) * q2 + (-(2 * sin a ^ 2 * sin y * sin (a + x))) * q3
      = 0 := by
  have key :
      (-(sin y * sin (a + x))) * (q2 * (n2 - 1) + q3 * (n3 - 1) - 1) + 2 * sin a * sin x * sin (a
      + x) * sin (a + x + y) * q2 + (-(2 * sin a ^ 2 * sin y * sin (a + x))) * q3 - 0
      = (1) * (q2 * det3 (cos a) (cos x) (cos (a + 2 * x + y)) (cos (a - y)) (cos (x
      + y)) (cos a) (cos y) (cos (a + x + y)) n2 + q3 * det3 (cos a) (cos x) (cos (2 * a
      + d)) (cos (a - y)) (cos (x + y)) (cos (2 * a + y + d)) (cos (a + d)) (cos (x - d)) n3
      - (cos a * cos (x + y) - cos x * cos (a - y))) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    have hd := sin_sq_add_cos_sq d
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_two_mul]
    linear_combination
        (sin a * sin x * cos y * sin y ^ 2 * q2 - 2 * sin a * cos x * sin y * q3
        + sin a * cos x * sin y ^ 3 * q2 - 2 * sin a * cos x * sin x ^ 2 * sin y * q2
        - 2 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin y * q2
        + 2 * sin a * cos x ^ 2 * sin x * cos y * q2
        - 4 * sin a * cos x ^ 2 * sin x * cos y * sin y ^ 2 * q2
        - 2 * sin a * cos x ^ 3 * sin y ^ 3 * q2 - 2 * cos a * sin x * sin y * q3
        + cos a * sin x * sin y ^ 3 * q2 - 2 * cos a * sin x ^ 3 * sin y * q2
        - cos a * cos x * cos y * sin y ^ 2 * q2 + 4 * cos a * cos x * sin x ^ 2 * cos y * q2
        - 4 * cos a * cos x * sin x ^ 2 * cos y * sin y ^ 2 * q2
        - 2 * cos a * cos x * sin x ^ 2 * cos y ^ 3 * q2
        + 2 * cos a * cos x ^ 2 * sin x * sin y * q2
        - 4 * cos a * cos x ^ 2 * sin x * sin y ^ 3 * q2
        + 2 * cos a * cos x ^ 3 * cos y * sin y ^ 2 * q2) * ha
        +
        (-2 * sin a * cos x * sin y * q2 - 2 * cos a * sin x * sin y * q2
        + 4 * cos a * cos x * cos y * q2 - 2 * cos a * cos x * cos y * sin y ^ 2 * q2
        - 2 * cos a * cos x * cos y ^ 3 * q2 + 2 * cos a ^ 2 * sin a * sin x * cos y * q2
        + 4 * cos a ^ 2 * sin a * cos x * sin y * q2
        - 2 * cos a ^ 2 * sin a * cos x * sin y ^ 3 * q2
        - 2 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * sin y * q2
        + 2 * cos a ^ 3 * sin x * sin y * q2 - 4 * cos a ^ 3 * cos x * cos y * q2
        + 2 * cos a ^ 3 * cos x * cos y * sin y ^ 2 * q2
        + 2 * cos a ^ 3 * cos x * cos y ^ 3 * q2) * hx
        +
        (sin a * cos x * sin y * q2 - 2 * sin a * cos x ^ 2 * sin x * cos y * q2
        - 2 * sin a * cos x ^ 3 * sin y * q2 + cos a * sin x * sin y * q2
        - 3 * cos a * cos x * cos y * q2 - 4 * cos a * cos x ^ 2 * sin x * sin y * q2
        + 4 * cos a * cos x ^ 3 * cos y * q2 - cos a ^ 2 * sin a * sin x * cos y * q2
        - 3 * cos a ^ 2 * sin a * cos x * sin y * q2
        + 4 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y * q2
        + 4 * cos a ^ 2 * sin a * cos x ^ 3 * sin y * q2 - cos a ^ 3 * sin x * sin y * q2
        + 3 * cos a ^ 3 * cos x * cos y * q2 + 4 * cos a ^ 3 * cos x ^ 2 * sin x * sin y * q2
        - 4 * cos a ^ 3 * cos x ^ 3 * cos y * q2) * hy
        +
        (sin a * cos x * sin y * q3 + cos a * sin x * sin y * q3
        - 2 * cos a ^ 2 * sin a * cos x * sin y * q3 - 2 * cos a ^ 3 * sin x * sin y * q3) * hd
  linear_combination
      key + (1) * h

/-- The pair identity `36 | 12 | 45` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i13 (a x y d q3 q6 n3 n6 : ℝ)
    (h : q3 * det3 (cos a) (cos x) (cos (2 * a + d)) (cos y) (cos (a + x + y)) (cos (a + y
    + d)) (cos (a + d)) (cos (x - d)) n3 + q6 * det3 (cos a) (cos x) (cos y) (cos y) (cos (a + x
    + y)) (cos a) (cos (a - y)) (cos (x + y)) n6 = cos a * cos (a + x + y) - cos x * cos y)
    :
    (-(sin (a + x) * sin (a + y))) * (q3 * (n3 - 1) + q6 * (n6 - 1) - 1) + (-(2 * sin a * sin (a
    + d) * sin (a + x) * sin (a + y + d))) * q3
      = 0 := by
  have key :
      (-(sin (a + x) * sin (a + y))) * (q3 * (n3 - 1) + q6 * (n6 - 1) - 1) + (-(2 * sin a * sin (a
      + d) * sin (a + x) * sin (a + y + d))) * q3 - 0
      = (1) * (q3 * det3 (cos a) (cos x) (cos (2 * a + d)) (cos y) (cos (a + x + y)) (cos (a + y
      + d)) (cos (a + d)) (cos (x - d)) n3 + q6 * det3 (cos a) (cos x) (cos y) (cos y) (cos (a + x
      + y)) (cos a) (cos (a - y)) (cos (x + y)) n6 - (cos a * cos (a + x + y) - cos x * cos y)) := by
    have ha := sin_sq_add_cos_sq a
    have hy := sin_sq_add_cos_sq y
    have hd := sin_sq_add_cos_sq d
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_two_mul]
    linear_combination
        (-sin x * cos y * cos d * sin d * q3 - sin x * cos y ^ 2 * sin y * q6 + cos x * cos y
        + cos x * cos y * q6 - cos x * cos y * q6 * n6 + cos x * cos y * q3
        - cos x * cos y * q3 * n3 - cos x * cos y * sin d ^ 2 * q3
        - 2 * cos x * cos y * cos d ^ 2 * q3 - cos x * cos y * sin y ^ 2 * q6
        + 2 * sin a ^ 2 * cos x * sin y * cos d * sin d * q3
        - 2 * sin a ^ 2 * cos x * cos y * cos d ^ 2 * q3
        + 2 * cos a * sin a * sin x * sin y * cos d * sin d * q3
        - 2 * cos a * sin a * sin x * cos y * sin d ^ 2 * q3
        - 2 * cos a * sin a * sin x * cos y * cos d ^ 2 * q3
        - 2 * cos a * sin a * cos x * sin y * cos d ^ 2 * q3
        - 4 * cos a * sin a * cos x * cos y * cos d * sin d * q3
        - 2 * cos a ^ 2 * sin x * sin y * cos d ^ 2 * q3
        + 2 * cos a ^ 2 * cos x * cos y * cos d ^ 2 * q3) * ha
        +
        (-cos x * cos y * q6 - cos a * sin a * sin x * cos y * q6
        + cos a ^ 2 * cos x * cos y * q6) * hy
        +
        (-cos x * cos y * q3 - cos a * sin a * sin x * cos y * q3
        - cos a * sin a * cos x * sin y * q3 - cos a ^ 2 * sin x * sin y * q3
        + cos a ^ 2 * cos x * cos y * q3) * hd
  linear_combination
      key + (1) * h

/-- The pair identity `35 | 12 | 46` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i12 (a x y d q3 q5 n3 n5 : ℝ)
    (h : q3 * det3 (cos a) (cos y) (cos (2 * a + d)) (cos y) (cos a) (cos (a + y + d)) (cos (a
    + d)) (cos (2 * a + y + d)) n3 + q5 * det3 (cos a) (cos y) (cos x) (cos y) (cos a) (cos (a + x
    + y)) (cos (a - x)) (cos (x + y)) n5 = cos a * cos a - cos y * cos y)
    :
    (-(sin (a - y) * sin (a + y))) * (q3 * (n3 - 1) + q5 * (n5 - 1) - 1)
    + (-(2 * sin a * sin x * sin (x + y) * sin (a + y))) * q5
      = 0 := by
  have key :
      (-(sin (a - y) * sin (a + y))) * (q3 * (n3 - 1) + q5 * (n5 - 1) - 1)
      + (-(2 * sin a * sin x * sin (x + y) * sin (a + y))) * q5 - 0
      = (1) * (q3 * det3 (cos a) (cos y) (cos (2 * a + d)) (cos y) (cos a) (cos (a + y
      + d)) (cos (a + d)) (cos (2 * a + y + d)) n3
      + q5 * det3 (cos a) (cos y) (cos x) (cos y) (cos a) (cos (a + x + y)) (cos (a - x)) (cos (x
      + y)) n5 - (cos a * cos a - cos y * cos y)) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    have hd := sin_sq_add_cos_sq d
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_sub, sin_two_mul]
    linear_combination
        (-cos y * sin y * cos d * sin d * q3 + cos y ^ 2 + cos y ^ 2 * q5 - cos y ^ 2 * q5 * n5
        + cos y ^ 2 * q3 - cos y ^ 2 * q3 * n3 - cos y ^ 2 * sin d ^ 2 * q3
        - sin x ^ 2 * cos y ^ 2 * q5 - cos x * sin x * cos y * sin y * q5
        + 2 * cos a ^ 2 * sin d ^ 2 * q3 + 2 * cos a ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * cos y ^ 2 * sin d ^ 2 * q3) * ha
        +
        (-cos y ^ 2 * q5 + cos a ^ 2 * sin y ^ 2 * q5 + cos a ^ 2 * cos y ^ 2 * q5) * hx
        +
        (-cos a * sin a * cos d * sin d * q3 - cos a * sin a * cos x * sin x * q5 - cos a ^ 2
        + cos a ^ 2 * q5 * n5 - cos a ^ 2 * q3 + cos a ^ 2 * q3 * n3 - cos a ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 2 * cos d ^ 2 * q3 - cos a ^ 2 * cos x ^ 2 * q5
        + 4 * cos a ^ 3 * sin a * cos d * sin d * q3 + 2 * cos a ^ 4 * sin d ^ 2 * q3
        - 2 * cos a ^ 4 * cos d ^ 2 * q3) * hy
        +
        (-cos y ^ 2 * q3 + cos a ^ 2 * q3) * hd
  linear_combination
      key + (1) * h

/-- The pair identity `15 | 23 | 46` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i5 (a x y d q1 q5 n1 n5 : ℝ)
    (h : q1 * det3 (cos y) (cos a) (cos (a + 2 * x + y)) (cos (a + d)) (cos (2 * a + y
    + d)) (cos (2 * a + d)) (cos a) (cos y) n1 + q5 * det3 (cos y) (cos a) (cos (a + x
    + y)) (cos (a + d)) (cos (2 * a + y + d)) (cos (x - d)) (cos (a - x)) (cos (x + y)) n5
    = cos y * cos (2 * a + y + d) - cos a * cos (a + d))
    :
    (-(sin (a + y) * sin (a + y + d))) * (q1 * (n1 - 1) + q5 * (n5 - 1) - 1) + (-(2 * sin (x
    + y) * sin (a + x) * sin (a + y) * sin (2 * a + d))) * q1 + (-(2 * sin a ^ 2 * sin (a
    + y) * sin (a + y + d))) * q5
      = 0 := by
  have key :
      (-(sin (a + y) * sin (a + y + d))) * (q1 * (n1 - 1) + q5 * (n5 - 1) - 1) + (-(2 * sin (x
      + y) * sin (a + x) * sin (a + y) * sin (2 * a + d))) * q1 + (-(2 * sin a ^ 2 * sin (a
      + y) * sin (a + y + d))) * q5 - 0
      = (1) * (q1 * det3 (cos y) (cos a) (cos (a + 2 * x + y)) (cos (a + d)) (cos (2 * a + y
      + d)) (cos (2 * a + d)) (cos a) (cos y) n1 + q5 * det3 (cos y) (cos a) (cos (a + x
      + y)) (cos (a + d)) (cos (2 * a + y + d)) (cos (x - d)) (cos (a - x)) (cos (x + y)) n5
      - (cos y * cos (2 * a + y + d) - cos a * cos (a + d))) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_two_mul]
    linear_combination
        ((-cos y * sin y * sin d + cos y * sin y * sin d * q5 + cos y * sin y * sin d * q5 * n5
        + cos y * sin y * sin d * q1 * n1 + cos y ^ 2 * cos d - cos y ^ 2 * cos d * q5
        - cos y ^ 2 * cos d * q5 * n5 + cos y ^ 2 * cos d * q1 - cos y ^ 2 * cos d * q1 * n1
        + sin x ^ 2 * cos y ^ 2 * cos d * q5 + cos x * sin x * cos y * sin y * cos d * q5
        - cos x * sin x * cos y ^ 2 * sin d * q5 - cos x ^ 2 * cos y * sin y * sin d * q5
        + 2 * sin a ^ 2 * cos y * sin y * sin d * q5 - 2 * sin a ^ 2 * cos y ^ 2 * cos d * q5
        + 2 * cos a * sin a * sin y ^ 2 * sin d * q5
        - 4 * cos a * sin a * cos y * sin y * cos d * q5
        - 2 * cos a * sin a * cos y ^ 2 * sin d * q5
        + 2 * cos a * sin a * sin x ^ 2 * cos y * sin y * cos d * q5
        + 2 * cos a * sin a * sin x ^ 2 * cos y ^ 2 * sin d * q5
        + 2 * cos a * sin a * cos x * sin x * sin y ^ 2 * cos d * q5
        + 2 * cos a * sin a * cos x * sin x * cos y * sin y * sin d * q5
        - 4 * cos a * sin a * cos x * sin x * cos y ^ 2 * cos d * q1
        - 4 * cos a * sin a * cos x ^ 2 * cos y * sin y * cos d * q1
        - 2 * cos a ^ 2 * sin y ^ 2 * cos d * q5 - 2 * cos a ^ 2 * sin y ^ 2 * cos d * q1
        - 4 * cos a ^ 2 * cos y * sin y * sin d * q5 - 2 * cos a ^ 2 * cos y * sin y * sin d * q1
        + 2 * cos a ^ 2 * cos y ^ 2 * cos d * q5
        + 2 * cos a ^ 2 * sin x ^ 2 * sin y ^ 2 * cos d * q5)
        + (4 * cos a ^ 2 * sin x ^ 2 * cos y * sin y * sin d * q5
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * cos d * q5
        - 4 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * cos d * q1
        + 2 * cos a ^ 2 * cos x * sin x * sin y ^ 2 * sin d * q5
        - 2 * cos a ^ 2 * cos x * sin x * cos y * sin y * cos d * q5
        - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y * cos d * q1
        + 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2 * cos d * q5
        + 2 * cos a ^ 2 * cos x ^ 2 * cos y * sin y * sin d * q5)) * ha
        +
        (-cos y * sin y * sin d * q5 + cos y ^ 2 * cos d * q5 - cos a * sin a * sin d * q5
        + 2 * cos a * sin a * cos y * sin y * cos d * q5
        + 2 * cos a * sin a * cos y ^ 2 * sin d * q5 + 2 * cos a * sin a * cos y ^ 2 * sin d * q1
        + cos a ^ 2 * sin y ^ 2 * cos d * q5 + 4 * cos a ^ 2 * cos y * sin y * sin d * q5
        + 2 * cos a ^ 2 * cos y * sin y * sin d * q1 - 3 * cos a ^ 2 * cos y ^ 2 * cos d * q5
        - 4 * cos a ^ 2 * cos y ^ 2 * cos d * q1 + 2 * cos a ^ 3 * sin a * sin y ^ 2 * sin d * q5
        - 4 * cos a ^ 3 * sin a * cos y * sin y * cos d * q5
        - 4 * cos a ^ 3 * sin a * cos y * sin y * cos d * q1
        - 2 * cos a ^ 3 * sin a * cos y ^ 2 * sin d * q5
        - 4 * cos a ^ 3 * sin a * cos y ^ 2 * sin d * q1 - 2 * cos a ^ 4 * sin y ^ 2 * cos d * q5
        - 4 * cos a ^ 4 * cos y * sin y * sin d * q5 - 4 * cos a ^ 4 * cos y * sin y * sin d * q1
        + 2 * cos a ^ 4 * cos y ^ 2 * cos d * q5 + 4 * cos a ^ 4 * cos y ^ 2 * cos d * q1) * hx
        +
        (-cos a * sin a * sin d + cos a * sin a * sin d * q5 + cos a * sin a * sin d * q5 * n5
        + cos a * sin a * sin d * q1 * n1 + cos a * sin a * cos x * sin x * cos d * q5
        - cos a * sin a * cos x ^ 2 * sin d * q5 + cos a ^ 2 * cos d - cos a ^ 2 * cos d * q5 * n5
        - cos a ^ 2 * cos d * q1 - cos a ^ 2 * cos d * q1 * n1
        + cos a ^ 2 * cos x * sin x * sin d * q5 + cos a ^ 2 * cos x ^ 2 * cos d * q5
        - 2 * cos a ^ 3 * sin a * sin d * q1 + 2 * cos a ^ 4 * cos d * q1) * hy
  linear_combination
      key + (1) * h

/-- The pair identity `24 | 16 | 35` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i8 (a x y d q2 q4 n2 n4 : ℝ)
    (h : q2 * det3 (cos (2 * a + d)) (cos x) (cos (a + 2 * x + y)) (cos (2 * a + y + d)) (cos (x
    + y)) (cos a) (cos (a + y + d)) (cos (a + x + y)) n2 + q4 * det3 (cos (2 * a
    + d)) (cos x) (cos a) (cos (2 * a + y + d)) (cos (x + y)) (cos (a - y)) (cos (a + d)) (cos (a
    - x)) n4 = cos (2 * a + d) * cos (x + y) - cos x * cos (2 * a + y + d))
    :
    sin y * sin (2 * a + d - x) * (q2 * (n2 - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (x
    + y) * sin (a + x + y) * sin (2 * a + x + y + d) * q2 + 2 * sin a ^ 2 * sin y * sin (2 * a + d
    - x) * q4
      = 0 := by
  have key :
      sin y * sin (2 * a + d - x) * (q2 * (n2 - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (x
      + y) * sin (a + x + y) * sin (2 * a + x + y + d) * q2 + 2 * sin a ^ 2 * sin y * sin (2 * a
      + d - x) * q4 - 0
      = (1) * (q2 * det3 (cos (2 * a + d)) (cos x) (cos (a + 2 * x + y)) (cos (2 * a + y
      + d)) (cos (x + y)) (cos a) (cos (a + y + d)) (cos (a + x + y)) n2 + q4 * det3 (cos (2 * a
      + d)) (cos x) (cos a) (cos (2 * a + y + d)) (cos (x + y)) (cos (a - y)) (cos (a
      + d)) (cos (a - x)) n4 - (cos (2 * a + d) * cos (x + y) - cos x * cos (2 * a + y + d))) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_sub, sin_two_mul]
    linear_combination
        ((sin x * sin y * cos d * q4 + sin x * sin y ^ 3 * cos d * q2
        + 2 * sin x * cos y * sin y ^ 2 * sin d * q2 - sin x * cos y ^ 2 * sin y * cos d * q2
        - 2 * sin x ^ 3 * cos y * sin y ^ 2 * sin d * q2
        + 2 * sin x ^ 3 * cos y ^ 2 * sin y * cos d * q2 - cos x * sin y * sin d * q4
        + cos x * sin y ^ 3 * sin d * q2 - 2 * cos x * cos y * sin y ^ 2 * cos d * q2
        - cos x * cos y ^ 2 * sin y * sin d * q2 - 2 * cos x * sin x ^ 2 * sin y ^ 3 * sin d * q2
        + 2 * cos x * sin x ^ 2 * cos y * sin y ^ 2 * cos d * q2
        - 2 * cos x ^ 2 * sin x * cos y * sin y ^ 2 * sin d * q2
        + 2 * cos x ^ 2 * sin x * cos y ^ 2 * sin y * cos d * q2
        - 2 * cos x ^ 3 * sin y ^ 3 * sin d * q2 + 2 * cos x ^ 3 * cos y * sin y ^ 2 * cos d * q2
        + 2 * cos a * sin a * sin x * sin y * sin d * q4
        - 2 * cos a * sin a * sin x * cos y * sin y ^ 2 * cos d * q2
        - 2 * cos a * sin a * sin x * cos y ^ 2 * sin y * sin d * q2
        + 4 * cos a * sin a * sin x ^ 3 * cos y * sin y ^ 2 * cos d * q2
        + 4 * cos a * sin a * sin x ^ 3 * cos y ^ 2 * sin y * sin d * q2
        + 4 * cos a * sin a * cos x * sin y * cos d * q4
        - 2 * cos a * sin a * cos x * sin y ^ 3 * cos d * q2
        - 2 * cos a * sin a * cos x * cos y * sin y ^ 2 * sin d * q2
        + 4 * cos a * sin a * cos x * sin x ^ 2 * sin y ^ 3 * cos d * q2
        + 8 * cos a * sin a * cos x * sin x ^ 2 * cos y * sin y ^ 2 * sin d * q2
        - 4 * cos a * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin y * cos d * q2
        + 4 * cos a * sin a * cos x ^ 2 * sin x * sin y ^ 3 * sin d * q2
        + 4 * cos a * sin a * cos x ^ 2 * sin x * cos y ^ 3 * cos d * q2
        + 4 * cos a * sin a * cos x ^ 3 * sin y ^ 3 * cos d * q2)
        + (4 * cos a * sin a * cos x ^ 3 * cos y ^ 2 * sin y * cos d * q2
        - 2 * cos a ^ 2 * sin x * sin y ^ 3 * cos d * q2
        + 2 * cos a ^ 2 * sin x * cos y * sin d * q2
        - 4 * cos a ^ 2 * sin x * cos y * sin y ^ 2 * sin d * q2
        + 4 * cos a ^ 2 * sin x * cos y ^ 2 * sin y * cos d * q2
        + 2 * cos a ^ 2 * sin x * cos y ^ 3 * sin d * q2
        + 4 * cos a ^ 2 * sin x ^ 3 * cos y * sin y ^ 2 * sin d * q2
        - 8 * cos a ^ 2 * sin x ^ 3 * cos y ^ 2 * sin y * cos d * q2
        - 4 * cos a ^ 2 * sin x ^ 3 * cos y ^ 3 * sin d * q2
        + 2 * cos a ^ 2 * cos x * sin y * sin d * q4 + 2 * cos a ^ 2 * cos x * sin y * sin d * q2
        - 2 * cos a ^ 2 * cos x * sin y ^ 3 * sin d * q2
        + 6 * cos a ^ 2 * cos x * cos y * sin y ^ 2 * cos d * q2
        + 4 * cos a ^ 2 * cos x * cos y ^ 2 * sin y * sin d * q2
        + 4 * cos a ^ 2 * cos x * sin x ^ 2 * sin y ^ 3 * sin d * q2
        - 8 * cos a ^ 2 * cos x * sin x ^ 2 * cos y * sin y ^ 2 * cos d * q2
        - 8 * cos a ^ 2 * cos x * sin x ^ 2 * cos y ^ 2 * sin y * sin d * q2
        + 4 * cos a ^ 2 * cos x * sin x ^ 2 * cos y ^ 3 * cos d * q2
        - 4 * cos a ^ 2 * cos x ^ 2 * sin x * cos y * sin y ^ 2 * sin d * q2
        - 4 * cos a ^ 2 * cos x ^ 2 * sin x * cos y ^ 3 * sin d * q2
        - 4 * cos a ^ 2 * cos x ^ 3 * cos y * sin y ^ 2 * cos d * q2
        - 4 * cos a ^ 2 * cos x ^ 3 * cos y ^ 2 * sin y * sin d * q2)) * ha
        +
        (-2 * sin x * cos y * sin y ^ 2 * sin d * q2 + 2 * sin x * cos y ^ 2 * sin y * cos d * q2
        - 2 * cos x * sin y ^ 3 * sin d * q2 + 2 * cos x * cos y * sin y ^ 2 * cos d * q2
        + 4 * cos a * sin a * sin x * cos y * sin y ^ 2 * cos d * q2
        + 6 * cos a * sin a * sin x * cos y ^ 2 * sin y * sin d * q2
        - 2 * cos a * sin a * sin x * cos y ^ 3 * cos d * q2
        + 2 * cos a * sin a * cos x * sin y ^ 3 * cos d * q2
        + 4 * cos a * sin a * cos x * cos y * sin y ^ 2 * sin d * q2
        - 4 * cos a * sin a * cos x * cos y ^ 2 * sin y * cos d * q2
        - 2 * cos a * sin a * cos x * cos y ^ 3 * sin d * q2
        + 6 * cos a ^ 2 * sin x * cos y * sin y ^ 2 * sin d * q2
        - 10 * cos a ^ 2 * sin x * cos y ^ 2 * sin y * cos d * q2
        - 4 * cos a ^ 2 * sin x * cos y ^ 3 * sin d * q2
        + 2 * cos a ^ 2 * cos x * sin y ^ 3 * sin d * q2
        - 6 * cos a ^ 2 * cos x * cos y * sin y ^ 2 * cos d * q2
        - 8 * cos a ^ 2 * cos x * cos y ^ 2 * sin y * sin d * q2
        + 4 * cos a ^ 2 * cos x * cos y ^ 3 * cos d * q2
        - 4 * cos a ^ 3 * sin a * sin x * cos y * sin y ^ 2 * cos d * q2
        - 8 * cos a ^ 3 * sin a * sin x * cos y ^ 2 * sin y * sin d * q2
        + 4 * cos a ^ 3 * sin a * sin x * cos y ^ 3 * cos d * q2
        - 4 * cos a ^ 3 * sin a * cos x * cos y * sin y ^ 2 * sin d * q2
        + 8 * cos a ^ 3 * sin a * cos x * cos y ^ 2 * sin y * cos d * q2
        + 4 * cos a ^ 3 * sin a * cos x * cos y ^ 3 * sin d * q2
        - 4 * cos a ^ 4 * sin x * cos y * sin y ^ 2 * sin d * q2
        + 8 * cos a ^ 4 * sin x * cos y ^ 2 * sin y * cos d * q2
        + 4 * cos a ^ 4 * sin x * cos y ^ 3 * sin d * q2
        + 4 * cos a ^ 4 * cos x * cos y * sin y ^ 2 * cos d * q2
        + 8 * cos a ^ 4 * cos x * cos y ^ 2 * sin y * sin d * q2
        - 4 * cos a ^ 4 * cos x * cos y ^ 3 * cos d * q2) * hx
        +
        (sin x * sin y * cos d * q2 - cos x * sin y * sin d * q2
        + 2 * cos a * sin a * sin x * sin y * sin d * q2
        - cos a * sin a * sin x * cos y * cos d * q2 - cos a * sin a * cos x * cos y * sin d * q2
        - 3 * cos a ^ 2 * sin x * sin y * cos d * q2 - 2 * cos a ^ 2 * sin x * cos y * sin d * q2
        - cos a ^ 2 * cos x * sin y * sin d * q2 + 2 * cos a ^ 2 * cos x * cos y * cos d * q2
        - 2 * cos a ^ 3 * sin a * sin x * sin y * sin d * q2
        + 2 * cos a ^ 3 * sin a * sin x * cos y * cos d * q2
        + 2 * cos a ^ 3 * sin a * cos x * sin y * cos d * q2
        + 2 * cos a ^ 3 * sin a * cos x * cos y * sin d * q2
        + 2 * cos a ^ 4 * sin x * sin y * cos d * q2 + 2 * cos a ^ 4 * sin x * cos y * sin d * q2
        + 2 * cos a ^ 4 * cos x * sin y * sin d * q2
        - 2 * cos a ^ 4 * cos x * cos y * cos d * q2) * hy
  linear_combination
      key + (1) * h

/-- The pair identity `34 | 12 | 56` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i11 (a x y d q3 q4 n3 n4 : ℝ)
    (h : q3 * det3 (cos x) (cos y) (cos (2 * a + d)) (cos (a + x + y)) (cos a) (cos (a + y
    + d)) (cos (x - d)) (cos (2 * a + y + d)) n3 + q4 * det3 (cos x) (cos y) (cos a) (cos (a + x
    + y)) (cos a) (cos y) (cos (a - x)) (cos (a - y)) n4 = cos x * cos a - cos y * cos (a + x
    + y))
    :
    sin (x + y) * sin (a + y) * (q3 * (n3 - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (a
    + x) * sin (a + y + d) * sin (2 * a + y + d) * q3 + 2 * sin a * sin x * sin (a - y) * sin (a
    + y) * q4
      = 0 := by
  have key :
      sin (x + y) * sin (a + y) * (q3 * (n3 - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (a
      + x) * sin (a + y + d) * sin (2 * a + y + d) * q3 + 2 * sin a * sin x * sin (a - y) * sin (a
      + y) * q4 - 0
      = (1) * (q3 * det3 (cos x) (cos y) (cos (2 * a + d)) (cos (a + x + y)) (cos a) (cos (a + y
      + d)) (cos (x - d)) (cos (2 * a + y + d)) n3 + q4 * det3 (cos x) (cos y) (cos a) (cos (a + x
      + y)) (cos a) (cos y) (cos (a - x)) (cos (a - y)) n4 - (cos x * cos a - cos y * cos (a + x
      + y))) := by
    have ha := sin_sq_add_cos_sq a
    have hy := sin_sq_add_cos_sq y
    have hd := sin_sq_add_cos_sq d
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_sub, sin_two_mul]
    linear_combination
        (2 * sin a * sin x * cos y ^ 2 * q4 + 2 * sin a * cos x * sin y ^ 2 * cos d * sin d * q3
        + 2 * sin a * cos x * cos y * sin y * sin d ^ 2 * q3
        - 2 * sin a * cos x * cos y * sin y * cos d ^ 2 * q3
        - 2 * sin a * cos x * cos y ^ 2 * cos d * sin d * q3
        + 2 * cos a * sin x * sin y ^ 2 * cos d * sin d * q3 + cos a * sin x * cos y * sin y * q4
        + 2 * cos a * sin x * cos y ^ 2 * cos d * sin d * q3 + cos a * cos x * sin y ^ 2 * q4
        + 2 * cos a * cos x * sin y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a * cos x * sin y ^ 2 * cos d ^ 2 * q3
        - 4 * cos a * cos x * cos y * sin y * cos d * sin d * q3
        + 4 * cos a * cos x * cos y ^ 2 * cos d ^ 2 * q3
        + 4 * cos a * sin a ^ 2 * cos x * sin y ^ 2 * sin d ^ 2 * q3
        - 8 * cos a * sin a ^ 2 * cos x * cos y * sin y * cos d * sin d * q3
        + 4 * cos a * sin a ^ 2 * cos x * cos y ^ 2 * cos d ^ 2 * q3
        + 4 * cos a ^ 2 * sin a * sin x * sin y ^ 2 * sin d ^ 2 * q3
        - 4 * cos a ^ 2 * sin a * sin x * cos y * sin y * cos d * sin d * q3
        + 4 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * sin d ^ 2 * q3
        + 4 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * cos d ^ 2 * q3
        - 4 * cos a ^ 2 * sin a * cos x * sin y ^ 2 * cos d * sin d * q3
        - 4 * cos a ^ 2 * sin a * cos x * cos y * sin y * sin d ^ 2 * q3
        + 8 * cos a ^ 2 * sin a * cos x * cos y * sin y * cos d ^ 2 * q3
        + 8 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * cos d * sin d * q3
        - 4 * cos a ^ 3 * sin x * sin y ^ 2 * cos d * sin d * q3
        + 4 * cos a ^ 3 * sin x * cos y * sin y * cos d ^ 2 * q3
        + 4 * cos a ^ 3 * cos x * cos y * sin y * cos d * sin d * q3
        - 4 * cos a ^ 3 * cos x * cos y ^ 2 * cos d ^ 2 * q3) * ha
        +
        (cos a * sin x * cos d * sin d * q3 - cos a * cos x + cos a * cos x * q4 * n4
        - cos a * cos x * q3 + cos a * cos x * q3 * n3 + cos a * cos x * sin d ^ 2 * q3
        + 2 * cos a * cos x * cos d ^ 2 * q3 - cos a ^ 2 * sin a * sin x * q4
        + 2 * cos a ^ 2 * sin a * sin x * sin d ^ 2 * q3
        + 2 * cos a ^ 2 * sin a * cos x * cos d * sin d * q3
        - 2 * cos a ^ 3 * sin x * cos d * sin d * q3 - cos a ^ 3 * cos x * q4
        - 2 * cos a ^ 3 * cos x * cos d ^ 2 * q3) * hy
        +
        (sin a * sin x * cos y ^ 2 * q3 + sin a * cos x * cos y * sin y * q3
        + cos a * sin x * cos y * sin y * q3 + cos a * cos x * q3
        - cos a * cos x * cos y ^ 2 * q3) * hd
  linear_combination
      key + (1) * h

/-- The pair identity `45 | 12 | 36` of the chart `(3,-)` in the clean form (CF19, step 9). -/
theorem clean_i14 (a x y d q4 q5 n4 n5 : ℝ)
    (h : q4 * det3 (cos (2 * a + d)) (cos y) (cos a) (cos (a + y + d)) (cos a) (cos y) (cos (a
    + d)) (cos (a - y)) n4 + q5 * det3 (cos (2 * a + d)) (cos y) (cos x) (cos (a + y
    + d)) (cos a) (cos (a + x + y)) (cos (x - d)) (cos (x + y)) n5 = cos (2 * a + d) * cos a
    - cos y * cos (a + y + d))
    :
    (-(sin (a - y) * sin (2 * a + y + d))) * (q4 * (n4 - 1) + q5 * (n5 - 1) - 1)
    + 2 * sin a * sin y * sin (a + d) * sin (a - y) * q4 + (-(2 * sin a * sin (x + y) * sin (a
    + d) * sin (a + x + y))) * q5
      = 0 := by
  have key :
      (-(sin (a - y) * sin (2 * a + y + d))) * (q4 * (n4 - 1) + q5 * (n5 - 1) - 1)
      + 2 * sin a * sin y * sin (a + d) * sin (a - y) * q4 + (-(2 * sin a * sin (x + y) * sin (a
      + d) * sin (a + x + y))) * q5 - 0
      = (1) * (q4 * det3 (cos (2 * a + d)) (cos y) (cos a) (cos (a + y
      + d)) (cos a) (cos y) (cos (a + d)) (cos (a - y)) n4 + q5 * det3 (cos (2 * a
      + d)) (cos y) (cos x) (cos (a + y + d)) (cos a) (cos (a + x + y)) (cos (x - d)) (cos (x
      + y)) n5 - (cos (2 * a + d) * cos a - cos y * cos (a + y + d))) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_sub, sin_two_mul]
    linear_combination
        (2 * sin a * cos y * sin y * cos d * q4
        + 2 * sin a * sin x ^ 2 * cos y * sin y * cos d * q5
        + 2 * sin a * cos x * sin x * sin y ^ 2 * cos d * q5
        - 2 * sin a * cos x * sin x * cos y ^ 2 * cos d * q5
        - 2 * sin a * cos x ^ 2 * cos y * sin y * cos d * q5 - cos a * sin y ^ 2 * cos d * q4
        - 2 * cos a * cos y * sin y * sin d - 2 * cos a * cos y * sin y * sin d * q5
        + 2 * cos a * cos y * sin y * sin d * q5 * n5 - cos a * cos y * sin y * sin d * q4
        + 2 * cos a * cos y * sin y * sin d * q4 * n4 + 2 * cos a * cos y ^ 2 * cos d
        + 2 * cos a * cos y ^ 2 * cos d * q5 - 2 * cos a * cos y ^ 2 * cos d * q5 * n5
        + 2 * cos a * cos y ^ 2 * cos d * q4 - 2 * cos a * cos y ^ 2 * cos d * q4 * n4
        - 2 * cos a * sin x ^ 2 * cos y ^ 2 * cos d * q5
        - 4 * cos a * cos x * sin x * cos y * sin y * cos d * q5
        - 2 * cos a * cos x ^ 2 * sin y ^ 2 * cos d * q5) * ha
        +
        (sin a * cos y * sin y * cos d * q5 + sin a * cos y ^ 2 * sin d * q5
        - cos a * sin y ^ 2 * cos d * q5 + cos a * cos y * sin y * sin d * q5
        - 2 * cos a * cos y ^ 2 * cos d * q5 - 2 * cos a ^ 2 * sin a * sin y ^ 2 * sin d * q5
        - 2 * cos a ^ 2 * sin a * cos y ^ 2 * sin d * q5 + 2 * cos a ^ 3 * sin y ^ 2 * cos d * q5
        + 2 * cos a ^ 3 * cos y ^ 2 * cos d * q5) * hx
        +
        (cos a * cos d - cos a * cos d * q5 * n5 - cos a * cos d * q4 * n4
        - cos a * cos x * sin x * sin d * q5 - cos a * cos x ^ 2 * cos d * q5
        + 2 * cos a ^ 2 * sin a * sin d - 2 * cos a ^ 2 * sin a * sin d * q5 * n5
        + cos a ^ 2 * sin a * sin d * q4 - 2 * cos a ^ 2 * sin a * sin d * q4 * n4
        - 2 * cos a ^ 3 * cos d + 2 * cos a ^ 3 * cos d * q5 * n5 - cos a ^ 3 * cos d * q4
        + 2 * cos a ^ 3 * cos d * q4 * n4) * hy
  linear_combination
      key + (1) * h

/-- The number `μ` of the first label of the pair `1, 2` is zero (the 4-cycle `3-4-5-6` of the hub 1). -/
theorem mu_zero_12 (a x y d : ℝ) :
    cos (2 * a + d) * (cos (a - x) * cos y - cos (x + y) * cos a) - cos x * (cos (a + d) * cos y
    - cos (2 * a + y + d) * cos a)
      = -(cos (a + d) * cos (x + y) - cos (2 * a + y + d) * cos (a - x)) := by
  have ha := sin_sq_add_cos_sq a
  simp only [cos_add, cos_sub, cos_two_mul, sin_add, sin_two_mul]
  linear_combination
      (2 * cos a * sin x * sin y * cos d) * ha

/-- The minor `D` of the pair `1, 2` in the scale of Lemma N. -/
theorem scale_d_12 (a x y d : ℝ) :
    cos (a + d) * cos (x + y) - cos (2 * a + y + d) * cos (a - x)
      = sin (a + y) * sin (2 * a + d - x) := by
  have ha := sin_sq_add_cos_sq a
  simp only [cos_add, cos_sub, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (2 * cos a * sin x * sin y * cos d - 2 * cos a * cos x * cos y * cos d) * ha

/-- The first mixed determinant of the pair `1, 2` in the scale of Lemma N: a product of four sines. -/
theorem scale_x_12 (a x y d : ℝ) :
    det3 (cos (a + d)) (cos (2 * a + y + d)) (cos (a + y + d)) (cos (a - x)) (cos (x + y)) (cos (a
    + x + y)) (cos a) (cos y) (cos (a + 2 * x + y))
      = -(2 * sin x * sin (x + y) * sin (a + d - x) * sin (a + y)) := by
  have ha := sin_sq_add_cos_sq a
  have hx := sin_sq_add_cos_sq x
  simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (-2 * sin x * cos y ^ 2 * sin d + 2 * sin x ^ 3 * cos y ^ 2 * sin d
      - 2 * cos x * cos y * sin y * sin d + 2 * cos x * sin x ^ 2 * cos y * sin y * sin d
      + 2 * cos x ^ 2 * sin x * cos y ^ 2 * sin d + 2 * cos x ^ 3 * cos y * sin y * sin d
      + 2 * cos a * sin a * sin x * sin y ^ 2 * cos d
      + 2 * cos a * sin a * sin x * cos y * sin y * sin d
      - 4 * cos a * sin a * cos x * sin x ^ 2 * cos y * sin y * cos d
      - 4 * cos a * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin d
      - 4 * cos a * sin a * cos x ^ 2 * sin x * sin y ^ 2 * cos d
      - 4 * cos a * sin a * cos x ^ 2 * sin x * cos y * sin y * sin d
      + 2 * cos a ^ 2 * sin x * sin y ^ 2 * sin d - 2 * cos a ^ 2 * sin x * cos y * sin y * cos d
      + 4 * cos a ^ 2 * cos x * sin y ^ 2 * cos d + 4 * cos a ^ 2 * cos x * cos y * sin y * sin d
      - 4 * cos a ^ 2 * cos x * sin x ^ 2 * sin y ^ 2 * cos d
      - 8 * cos a ^ 2 * cos x * sin x ^ 2 * cos y * sin y * sin d
      + 4 * cos a ^ 2 * cos x * sin x ^ 2 * cos y ^ 2 * cos d
      - 4 * cos a ^ 2 * cos x ^ 2 * sin x * sin y ^ 2 * sin d
      + 4 * cos a ^ 2 * cos x ^ 2 * sin x * cos y * sin y * cos d
      - 4 * cos a ^ 2 * cos x ^ 3 * sin y ^ 2 * cos d
      - 4 * cos a ^ 2 * cos x ^ 3 * cos y * sin y * sin d) * ha
      +
      (2 * sin x * cos y ^ 2 * sin d + 2 * cos x * cos y * sin y * sin d
      + 2 * cos a * sin a * sin x * cos y * sin y * sin d
      - 2 * cos a * sin a * sin x * cos y ^ 2 * cos d
      + 2 * cos a * sin a * cos x * sin y ^ 2 * sin d
      - 4 * cos a * sin a * cos x * cos y * sin y * cos d
      - 2 * cos a * sin a * cos x * cos y ^ 2 * sin d
      - 2 * cos a ^ 2 * sin x * cos y * sin y * cos d - 2 * cos a ^ 2 * sin x * cos y ^ 2 * sin d
      - 4 * cos a ^ 2 * cos x * sin y ^ 2 * cos d - 8 * cos a ^ 2 * cos x * cos y * sin y * sin d
      + 4 * cos a ^ 2 * cos x * cos y ^ 2 * cos d
      - 4 * cos a ^ 3 * sin a * cos x * sin y ^ 2 * sin d
      + 8 * cos a ^ 3 * sin a * cos x * cos y * sin y * cos d
      + 4 * cos a ^ 3 * sin a * cos x * cos y ^ 2 * sin d
      + 4 * cos a ^ 4 * cos x * sin y ^ 2 * cos d + 8 * cos a ^ 4 * cos x * cos y * sin y * sin d
      - 4 * cos a ^ 4 * cos x * cos y ^ 2 * cos d) * hx

/-- The second mixed determinant of the pair `1, 2` in the scale of Lemma N: a product of four sines. -/
theorem scale_y_12 (a x y d : ℝ) :
    det3 (cos (a + d)) (cos (2 * a + y + d)) (cos (2 * a + d)) (cos (a - x)) (cos (x
    + y)) (cos x) (cos y) (cos a) (cos (a + 2 * x + y))
      = -(2 * sin (x + y) * sin (a + x) * sin (a + y) * sin (2 * a + d - x)) := by
  have ha := sin_sq_add_cos_sq a
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (sin x * cos y * sin y * cos d - cos x * cos y * sin y * sin d
      + 2 * cos a * sin a * sin x * sin y ^ 2 * cos d
      + 2 * cos a * sin a * sin x * cos y * sin y * sin d
      - 4 * cos a * sin a * cos x * sin x ^ 2 * cos y * sin y * cos d
      - 4 * cos a * sin a * cos x ^ 2 * sin x * sin y ^ 2 * cos d
      + 4 * cos a * sin a * cos x ^ 2 * sin x * cos y ^ 2 * cos d
      + 4 * cos a * sin a * cos x ^ 3 * cos y * sin y * cos d - 2 * cos a ^ 2 * sin x * sin d
      + 2 * cos a ^ 2 * sin x * sin y ^ 2 * sin d - 4 * cos a ^ 2 * sin x * cos y * sin y * cos d
      - 2 * cos a ^ 2 * sin x * cos y ^ 2 * sin d + 4 * cos a ^ 2 * sin x ^ 3 * cos y ^ 2 * sin d
      + 2 * cos a ^ 2 * cos x * sin y ^ 2 * cos d + 2 * cos a ^ 2 * cos x * cos y * sin y * sin d
      - 4 * cos a ^ 2 * cos x * sin x ^ 2 * sin y ^ 2 * cos d
      + 4 * cos a ^ 2 * cos x * sin x ^ 2 * cos y ^ 2 * cos d
      + 8 * cos a ^ 2 * cos x ^ 2 * sin x * cos y * sin y * cos d
      + 4 * cos a ^ 2 * cos x ^ 2 * sin x * cos y ^ 2 * sin d) * ha
      +
      (2 * cos a * sin a * sin x * cos y ^ 2 * cos d
      - 2 * cos a * sin a * cos x * cos y ^ 2 * sin d
      + 2 * cos a ^ 2 * sin x * cos y * sin y * cos d + 4 * cos a ^ 2 * sin x * cos y ^ 2 * sin d
      - 2 * cos a ^ 2 * cos x * cos y * sin y * sin d + 4 * cos a ^ 2 * cos x * cos y ^ 2 * cos d
      + 4 * cos a ^ 3 * sin a * sin x * cos y * sin y * sin d
      - 4 * cos a ^ 3 * sin a * sin x * cos y ^ 2 * cos d
      + 4 * cos a ^ 3 * sin a * cos x * cos y * sin y * cos d
      + 4 * cos a ^ 3 * sin a * cos x * cos y ^ 2 * sin d
      - 4 * cos a ^ 4 * sin x * cos y * sin y * cos d - 4 * cos a ^ 4 * sin x * cos y ^ 2 * sin d
      + 4 * cos a ^ 4 * cos x * cos y * sin y * sin d
      - 4 * cos a ^ 4 * cos x * cos y ^ 2 * cos d) * hx
      +
      (cos a * sin a * sin x * cos d - cos a * sin a * cos x * sin d
      + 2 * cos a ^ 2 * sin x * sin d + 2 * cos a ^ 2 * cos x * cos d
      - 2 * cos a ^ 3 * sin a * sin x * cos d + 2 * cos a ^ 3 * sin a * cos x * sin d
      - 2 * cos a ^ 4 * sin x * sin d - 2 * cos a ^ 4 * cos x * cos d) * hy

/-- The number `μ` of the first label of the pair `6, 3` is zero (the 4-cycle `1-4-2-5` of the hub 6). -/
theorem mu_zero_63 (a x y _d : ℝ) :
    cos y * (cos y * cos (x + y) - cos (a + x + y) * cos (a - y)) - cos a * (cos a * cos (x + y)
    - cos x * cos (a - y))
      = -(cos a * cos (a + x + y) - cos x * cos y) := by
  have ha := sin_sq_add_cos_sq a
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_sub, sin_add]
  linear_combination
      (sin x * cos y ^ 2 * sin y + cos x * cos y * sin y ^ 2) * ha
      +
      (cos x * cos y + cos a * sin a * sin x * cos y - cos a ^ 2 * cos x * cos y) * hy

/-- The minor `D` of the pair `6, 3` in the scale of Lemma N. -/
theorem scale_d_63 (a x y _d : ℝ) :
    cos a * cos (a + x + y) - cos x * cos y
      = -(sin (a + x) * sin (a + y)) := by
  have ha := sin_sq_add_cos_sq a
  simp only [cos_add, sin_add]
  linear_combination
      (cos x * cos y) * ha

/-- The first mixed determinant of the pair `6, 3` in the scale of Lemma N: a product of four sines. -/
theorem scale_x_63 (a x y d : ℝ) :
    det3 (cos a) (cos x) (cos (2 * a + d)) (cos y) (cos (a + x + y)) (cos (a + y + d)) (cos (a
    - y)) (cos (x + y)) (cos (2 * a + y + d))
      = 2 * sin a * sin y * sin (a + x) * sin (2 * a + y + d) := by
  have ha := sin_sq_add_cos_sq a
  simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_two_mul]
  linear_combination
      (-sin x * cos y * sin y * cos d + cos x * cos y * sin y * sin d
      - 2 * cos a * sin a * sin x * cos y * sin y * sin d
      + 2 * cos a * sin a * cos x * sin y ^ 2 * sin d
      - 4 * cos a * sin a * cos x * cos y * sin y * cos d
      + 2 * cos a ^ 2 * sin x * sin y ^ 2 * sin d
      - 2 * cos a ^ 2 * cos x * cos y * sin y * sin d) * ha

/-- The second mixed determinant of the pair `6, 3` in the scale of Lemma N: a product of four sines. -/
theorem scale_y_63 (a x y d : ℝ) :
    det3 (cos a) (cos x) (cos y) (cos y) (cos (a + x + y)) (cos a) (cos (a + d)) (cos (x
    - d)) (cos (2 * a + y + d))
      = 2 * sin a * sin (a + x) * sin (a + y) * sin (a + y + d) := by
  have ha := sin_sq_add_cos_sq a
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_sub, cos_two_mul, det3, sin_add, sin_two_mul]
  linear_combination
      (-sin x * cos y ^ 2 * sin d + cos x * cos y * sin y * sin d - 2 * cos x * cos y ^ 2 * cos d
      + 2 * sin a ^ 2 * cos x * cos y * sin y * sin d - 2 * sin a ^ 2 * cos x * cos y ^ 2 * cos d
      + 2 * cos a * sin a * sin x * cos y * sin y * sin d
      - 2 * cos a * sin a * sin x * cos y ^ 2 * cos d
      + 2 * cos a * sin a * cos x * sin y ^ 2 * sin d
      - 4 * cos a * sin a * cos x * cos y * sin y * cos d
      - 2 * cos a * sin a * cos x * cos y ^ 2 * sin d + 2 * cos a ^ 2 * sin x * sin y ^ 2 * sin d
      - 2 * cos a ^ 2 * sin x * cos y * sin y * cos d
      - 2 * cos a ^ 2 * cos x * cos y * sin y * sin d
      + 2 * cos a ^ 2 * cos x * cos y ^ 2 * cos d) * ha
      +
      (cos a * sin a * cos x * sin d + cos a ^ 2 * sin x * sin d) * hy

/-- The pair sum of `1, 2` on the line of the weights (CF19, step 10 (a)). -/
theorem line_p12 (a x y d q1 q2 n1 n2 : ℝ)
    (i2 : (-(sin (a + x) * sin (y + d))) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1)
    + (-(2 * sin a * sin y * sin (a + d) * sin (a + x))) * q1 = 0)
    :
    sin (a + x) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q2 * (n2
    - 1) - 1) - (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))) * q1)
      = 0 := by
  have key :
      sin (a + x) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1)
      + q2 * (n2 - 1) - 1) - (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y
      + d))) * q1) - 0
      = (-(sin a * sin (x + y) * sin (a + y + d))) * ((-(sin (a + x) * sin (y + d))) * (q1 * (n1
      - 1) + q2 * (n2 - 1) - 1) + (-(2 * sin a * sin y * sin (a + d) * sin (a + x))) * q1 - 0) := by
    simp only [cos_add, sin_add]
    ring
  linear_combination
      key + (-(sin a * sin (x + y) * sin (a + y + d))) * i2

/-- The relation `(R1)`: the weight `q₂` on the line of the weights (CF19, step 10 (a)). -/
theorem line_q2 (a x y d q1 q2 n1 n2 : ℝ)
    (i1 : sin (a + y) * sin (2 * a + d - x) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1)
    + 2 * sin a * sin (x + y) * sin (a + y) * sin (a + y + d) * q2 = 0)
    (i2 : (-(sin (a + x) * sin (y + d))) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1)
    + (-(2 * sin a * sin y * sin (a + d) * sin (a + x))) * q1 = 0)
    :
    2 * sin (a + x) * sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q2
    - sin a * sin y * sin (a + d) * sin (2 * a + d - x) * q1)
      = 0 := by
  have key :
      2 * sin (a + x) * sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q2
      - sin a * sin y * sin (a + d) * sin (2 * a + d - x) * q1) - 0
      = (sin (a + x) * sin (y + d)) * (sin (a + y) * sin (2 * a + d - x) * (q1 * (n1 - 1)
      + q2 * (n2 - 1) - 1) + 2 * sin a * sin (x + y) * sin (a + y) * sin (a + y + d) * q2 - 0)
      + (sin (a + y) * sin (2 * a + d - x)) * ((-(sin (a + x) * sin (y + d))) * (q1 * (n1 - 1)
      + q2 * (n2 - 1) - 1) + (-(2 * sin a * sin y * sin (a + d) * sin (a + x))) * q1 - 0) := by
    simp only [cos_add, cos_two_mul, sin_add, sin_sub, sin_two_mul]
    ring
  linear_combination
      key + (sin (a + x) * sin (y + d)) * i1 + (sin (a + y) * sin (2 * a + d - x)) * i2

/-- The relation `(R3)`: the weight `q₃` on the line of the weights (CF19, step 10 (b)). -/
theorem line_q3 (a x y d q1 q3 n1 n3 : ℝ)
    (i3 : (-(sin (a + y) * sin (x + y - a))) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1)
    + (-(2 * sin x * sin (x + y) * sin (a + x) * sin (a + y))) * q1 + 2 * sin a * sin (a
    + y) * sin (a + y + d) * sin (a + d - x) * q3 = 0)
    (i4 : sin a * sin (a + x) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1)
    + (-(2 * sin x * sin y * sin (a + x) * sin (a + x + y))) * q1 + 2 * sin a * sin (a
    + x) * sin (a + y + d) ^ 2 * q3 = 0)
    :
    2 * sin (a + x) * sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
    - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1)
      = 0 := by
  have key :
      2 * sin (a + x) * sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
      - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1) - 0
      = (sin a * sin (a + x)) * ((-(sin (a + y) * sin (x + y - a))) * (q1 * (n1 - 1) + q3 * (n3
      - 1) - 1) + (-(2 * sin x * sin (x + y) * sin (a + x) * sin (a + y))) * q1
      + 2 * sin a * sin (a + y) * sin (a + y + d) * sin (a + d - x) * q3 - 0) + (sin (x + y
      - a) * sin (a + y)) * (sin a * sin (a + x) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1)
      + (-(2 * sin x * sin y * sin (a + x) * sin (a + x + y))) * q1 + 2 * sin a * sin (a
      + x) * sin (a + y + d) ^ 2 * q3 - 0) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    simp only [cos_add, sin_add, sin_sub]
    linear_combination
        ((2 * cos x * sin x * cos y * sin y * sin d ^ 2 * q3
        - 2 * cos x * sin x * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 2 * cos x * sin x * cos y ^ 2 * cos d * sin d * q3
        + 2 * cos x * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos x * sin x * cos y ^ 3 * sin y * sin d ^ 2 * q3
        + 2 * cos x * sin x * cos y ^ 4 * cos d * sin d * q3
        + 2 * cos x * sin x ^ 3 * cos y * sin y * q1
        - 2 * cos x * sin x ^ 3 * cos y * sin y ^ 3 * q1
        - 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y * q1
        + 2 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        - 2 * cos x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        + 2 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        - 2 * cos x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * cos x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3 + 2 * cos x ^ 3 * sin x * cos y * sin y * q1
        - 2 * cos x ^ 3 * sin x * cos y * sin y ^ 3 * q1
        - 2 * cos x ^ 3 * sin x * cos y ^ 3 * sin y * q1
        + 2 * sin a ^ 2 * cos x * sin x * cos y * sin y * sin d ^ 2 * q3
        - 2 * sin a ^ 2 * cos x * sin x * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 2 * sin a ^ 2 * cos x * sin x * cos y ^ 2 * cos d * sin d * q3
        + 2 * sin a ^ 2 * cos x * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * sin a ^ 2 * cos x * sin x * cos y ^ 3 * sin y * sin d ^ 2 * q3
        + 2 * sin a ^ 2 * cos x * sin x * cos y ^ 4 * cos d * sin d * q3
        + 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y * q1
        - 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 3 * q1
        + 2 * sin a ^ 2 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        - 2 * sin a ^ 2 * cos x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        + 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q3)
        + (-2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3
        + 4 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * q1
        + 2 * sin a ^ 2 * cos x ^ 3 * sin x * cos y * sin y * q1
        - 2 * sin a ^ 2 * cos x ^ 3 * sin x * cos y ^ 3 * sin y * q1
        + 2 * sin a ^ 4 * cos x * sin x * cos y * sin y * sin d ^ 2 * q3
        - 2 * sin a ^ 4 * cos x * sin x * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 2 * sin a ^ 4 * cos x * sin x * cos y ^ 2 * cos d * sin d * q3
        + 4 * sin a ^ 4 * cos x * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * sin a ^ 4 * cos x * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q3
        + 2 * sin a ^ 4 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        - 2 * sin a ^ 4 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        + 2 * sin a ^ 4 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        - 4 * sin a ^ 4 * cos x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * sin a ^ 4 * cos x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3
        + 2 * cos a * sin a * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q3
        - 2 * cos a * sin a * sin x ^ 2 * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 2 * cos a * sin a * sin x ^ 2 * cos y ^ 2 * cos d * sin d * q3
        + 2 * cos a * sin a * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a * sin a * sin x ^ 2 * cos y ^ 3 * sin y * sin d ^ 2 * q3
        + 2 * cos a * sin a * sin x ^ 2 * cos y ^ 4 * cos d * sin d * q3
        + 2 * cos a * sin a * sin x ^ 4 * cos y * sin y * q1
        - 2 * cos a * sin a * sin x ^ 4 * cos y * sin y ^ 3 * q1
        + 2 * cos a * sin a * cos x * sin x * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a * sin a * cos x * sin x * sin y ^ 4 * sin d ^ 2 * q3
        - 4 * cos a * sin a * cos x * sin x * cos y * sin y * cos d * sin d * q3
        + 4 * cos a * sin a * cos x * sin x * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a * sin a * cos x * sin x * cos y ^ 2 * sin d ^ 2 * q3
        + 4 * cos a * sin a * cos x * sin x * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * cos a * sin a * cos x * sin x * cos y ^ 4 * sin d ^ 2 * q3)
        + (2 * cos a * sin a * cos x * sin x ^ 3 * sin y ^ 2 * q1
        - 2 * cos a * sin a * cos x * sin x ^ 3 * sin y ^ 4 * q1
        + 4 * cos a * sin a * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a * sin a * cos x ^ 2 * sin y ^ 4 * cos d * sin d * q3
        + 2 * cos a * sin a * cos x ^ 2 * cos y * sin y * sin d ^ 2 * q3
        - 4 * cos a * sin a * cos x ^ 2 * cos y * sin y * cos d ^ 2 * q3
        - 2 * cos a * sin a * cos x ^ 2 * cos y * sin y ^ 3 * sin d ^ 2 * q3
        + 4 * cos a * sin a * cos x ^ 2 * cos y * sin y ^ 3 * cos d ^ 2 * q3
        - 4 * cos a * sin a * cos x ^ 2 * cos y ^ 2 * cos d * sin d * q3
        + 2 * cos a * sin a * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a * sin a * cos x ^ 2 * cos y ^ 3 * sin y * sin d ^ 2 * q3
        + 4 * cos a * sin a * cos x ^ 2 * cos y ^ 3 * sin y * cos d ^ 2 * q3
        + 4 * cos a * sin a * cos x ^ 2 * cos y ^ 4 * cos d * sin d * q3
        + 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y * q1
        + 4 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 3 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y * q1
        + 2 * cos a * sin a * cos x ^ 3 * sin x * sin y ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 2 * q1
        + 2 * cos a * sin a ^ 3 * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q3
        - 2 * cos a * sin a ^ 3 * sin x ^ 2 * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 2 * cos a * sin a ^ 3 * sin x ^ 2 * cos y ^ 2 * cos d * sin d * q3
        + 4 * cos a * sin a ^ 3 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a * sin a ^ 3 * sin x ^ 2 * cos y ^ 3 * sin y * cos d ^ 2 * q3
        + 2 * cos a * sin a ^ 3 * cos x * sin x * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a * sin a ^ 3 * cos x * sin x * sin y ^ 4 * sin d ^ 2 * q3
        - 4 * cos a * sin a ^ 3 * cos x * sin x * cos y * sin y * cos d * sin d * q3
        + 8 * cos a * sin a ^ 3 * cos x * sin x * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a * sin a ^ 3 * cos x * sin x * cos y ^ 2 * sin d ^ 2 * q3
        + 4 * cos a * sin a ^ 3 * cos x * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q3)
        + (-6 * cos a * sin a ^ 3 * cos x * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        - 4 * cos a * sin a ^ 3 * cos x * sin x * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * cos a * sin a ^ 3 * cos x ^ 2 * sin y ^ 2 * cos d * sin d * q3
        + 2 * cos a * sin a ^ 3 * cos x ^ 2 * cos y * sin y * sin d ^ 2 * q3
        - 4 * cos a * sin a ^ 3 * cos x ^ 2 * cos y * sin y * cos d ^ 2 * q3
        - 4 * cos a * sin a ^ 3 * cos x ^ 2 * cos y ^ 2 * cos d * sin d * q3
        - 4 * cos a * sin a ^ 3 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 4 * cos a * sin a ^ 3 * cos x ^ 2 * cos y ^ 3 * sin y * sin d ^ 2 * q3
        + 4 * cos a * sin a ^ 3 * cos x ^ 2 * cos y ^ 3 * sin y * cos d ^ 2 * q3
        + 4 * cos a * sin a ^ 3 * cos x ^ 2 * cos y ^ 4 * cos d * sin d * q3
        + 2 * cos a ^ 2 * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 2 * sin x ^ 2 * sin y ^ 4 * sin d ^ 2 * q3
        - 6 * cos a ^ 2 * sin x ^ 2 * cos y * sin y * cos d * sin d * q3
        + 6 * cos a ^ 2 * sin x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        + 6 * cos a ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 4 * sin d ^ 2 * q3
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3
        + 2 * cos a ^ 2 * sin x ^ 4 * sin y ^ 2 * q1 - 2 * cos a ^ 2 * sin x ^ 4 * sin y ^ 4 * q1
        - 2 * cos a ^ 2 * cos x * sin x * sin y ^ 2 * cos d * sin d * q3
        + 2 * cos a ^ 2 * cos x * sin x * sin y ^ 4 * cos d * sin d * q3
        - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y * sin d ^ 2 * q3
        + 4 * cos a ^ 2 * cos x * sin x * cos y * sin y ^ 3 * sin d ^ 2 * q3
        + 2 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * cos d * sin d * q3
        + 4 * cos a ^ 2 * cos x * sin x * cos y ^ 3 * sin y * sin d ^ 2 * q3
        - 2 * cos a ^ 2 * cos x * sin x * cos y ^ 4 * cos d * sin d * q3
        - 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y * sin y * q1)
        + (6 * cos a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 3 * q1
        + 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y * q1
        + 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 4 * sin d ^ 2 * q3
        + 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 4 * cos d ^ 2 * q3
        - 10 * cos a ^ 2 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        + 10 * cos a ^ 2 * cos x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a ^ 2 * cos x ^ 2 * cos y ^ 2 * sin d ^ 2 * q3
        + 4 * cos a ^ 2 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        + 10 * cos a ^ 2 * cos x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * cos a ^ 2 * cos x ^ 2 * cos y ^ 4 * sin d ^ 2 * q3
        - 4 * cos a ^ 2 * cos x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3
        + 2 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * q1
        - 2 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * q1
        - 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y * sin y * q1
        + 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y * sin y ^ 3 * q1
        + 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y ^ 3 * sin y * q1
        + 2 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * sin y ^ 4 * sin d ^ 2 * q3
        - 6 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * cos y * sin y * cos d * sin d * q3
        + 8 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        + 2 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        - 6 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * sin x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * cos x * sin x * sin y ^ 2 * cos d * sin d * q3
        + 4 * cos a ^ 2 * sin a ^ 2 * cos x * sin x * sin y ^ 4 * cos d * sin d * q3)
        + (-2 * cos a ^ 2 * sin a ^ 2 * cos x * sin x * cos y * sin y * sin d ^ 2 * q3
        + 4 * cos a ^ 2 * sin a ^ 2 * cos x * sin x * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 6 * cos a ^ 2 * sin a ^ 2 * cos x * sin x * cos y * sin y ^ 3 * cos d ^ 2 * q3
        - 8 * cos a ^ 2 * sin a ^ 2 * cos x * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * cos x * sin x * cos y ^ 3 * sin y * sin d ^ 2 * q3
        + 2 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * sin y ^ 4 * sin d ^ 2 * q3
        - 8 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        + 4 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        + 8 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 4 * sin d ^ 2 * q3
        - 2 * cos a ^ 2 * sin a ^ 2 * cos x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * sin x ^ 2 * sin y ^ 2 * cos d * sin d * q3
        + 4 * cos a ^ 3 * sin a * sin x ^ 2 * sin y ^ 4 * cos d * sin d * q3
        - 4 * cos a ^ 3 * sin a * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q3
        + 4 * cos a ^ 3 * sin a * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q3
        + 4 * cos a ^ 3 * sin a * sin x ^ 2 * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 6 * cos a ^ 3 * sin a * sin x ^ 2 * cos y * sin y ^ 3 * cos d ^ 2 * q3
        + 4 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 2 * cos d * sin d * q3
        - 4 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        + 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 3 * sin y * sin d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 3 * sin y * cos d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 4 * cos d * sin d * q3
        - 2 * cos a ^ 3 * sin a * cos x * sin x * sin y ^ 4 * cos d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * cos x * sin x * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a ^ 3 * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q3)
        + (-4 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 2 * cos d * sin d * q3
        + 4 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 4 * cos d * sin d * q3
        - 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y * sin y * sin d ^ 2 * q3
        + 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y * sin y * cos d ^ 2 * q3
        + 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y * sin y ^ 3 * cos d ^ 2 * q3
        + 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 2 * cos d * sin d * q3
        + 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 3 * sin y * sin d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 3 * sin y * cos d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 4 * cos d * sin d * q3
        - 2 * cos a ^ 4 * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 4 * sin x ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        + 2 * cos a ^ 4 * sin x ^ 2 * sin y ^ 4 * sin d ^ 2 * q3
        - 2 * cos a ^ 4 * sin x ^ 2 * sin y ^ 4 * cos d ^ 2 * q3
        + 8 * cos a ^ 4 * sin x ^ 2 * cos y * sin y * cos d * sin d * q3
        - 8 * cos a ^ 4 * sin x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        + 2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        - 8 * cos a ^ 4 * sin x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3
        - 2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 4 * sin d ^ 2 * q3
        + 2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3
        - 2 * cos a ^ 4 * cos x ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 4 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        + 2 * cos a ^ 4 * cos x ^ 2 * sin y ^ 4 * sin d ^ 2 * q3
        - 2 * cos a ^ 4 * cos x ^ 2 * sin y ^ 4 * cos d ^ 2 * q3
        + 8 * cos a ^ 4 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        - 8 * cos a ^ 4 * cos x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        + 2 * cos a ^ 4 * cos x ^ 2 * cos y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 4 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        - 8 * cos a ^ 4 * cos x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3)
        + (-2 * cos a ^ 4 * cos x ^ 2 * cos y ^ 4 * sin d ^ 2 * q3
        + 2 * cos a ^ 4 * cos x ^ 2 * cos y ^ 4 * cos d ^ 2 * q3)) * ha
        +
        ((2 * cos x * sin x * cos y * sin y * q1 - 2 * cos x * sin x * cos y * sin y ^ 3 * q1
        - 2 * cos x * sin x * cos y ^ 3 * sin y * q1 + 2 * cos a * sin a * cos y * sin y * q1
        + 2 * cos a * sin a * cos y * sin y * sin d ^ 2 * q3
        - 2 * cos a * sin a * cos y * sin y ^ 3 * q1
        - 2 * cos a * sin a * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 2 * cos a * sin a * cos y ^ 2 * cos d * sin d * q3
        + 2 * cos a * sin a * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a * sin a * cos y ^ 3 * sin y * q1
        - 2 * cos a * sin a * cos y ^ 3 * sin y * sin d ^ 2 * q3
        + 2 * cos a * sin a * cos y ^ 4 * cos d * sin d * q3
        + 2 * cos a * sin a * sin x ^ 2 * cos y * sin y * q1
        - 2 * cos a * sin a * sin x ^ 2 * cos y * sin y ^ 3 * q1
        - 2 * cos a * sin a * sin x ^ 2 * cos y ^ 3 * sin y * q1
        + 2 * cos a * sin a * cos x * sin x * sin y ^ 2 * q1
        - 2 * cos a * sin a * cos x * sin x * sin y ^ 4 * q1
        - 2 * cos a * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2 * q1
        + 2 * cos a ^ 2 * sin y ^ 2 * q1 + 2 * cos a ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 2 * sin y ^ 4 * q1 - 2 * cos a ^ 2 * sin y ^ 4 * sin d ^ 2 * q3
        - 6 * cos a ^ 2 * cos y * sin y * cos d * sin d * q3
        + 6 * cos a ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a ^ 2 * cos y ^ 2 * sin d ^ 2 * q3 + 2 * cos a ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 2 * cos y ^ 2 * sin y ^ 2 * q1
        - 2 * cos a ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        + 6 * cos a ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * cos a ^ 2 * cos y ^ 4 * sin d ^ 2 * q3)
        + (-2 * cos a ^ 2 * cos y ^ 4 * cos d ^ 2 * q3
        + 2 * cos a ^ 2 * sin x ^ 2 * sin y ^ 2 * q1 - 2 * cos a ^ 2 * sin x ^ 2 * sin y ^ 4 * q1
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * q1
        - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y * q1
        + 4 * cos a ^ 2 * cos x * sin x * cos y * sin y ^ 3 * q1
        + 4 * cos a ^ 2 * cos x * sin x * cos y ^ 3 * sin y * q1
        - 4 * cos a ^ 3 * sin a * sin y ^ 2 * cos d * sin d * q3
        + 4 * cos a ^ 3 * sin a * sin y ^ 4 * cos d * sin d * q3
        - 2 * cos a ^ 3 * sin a * cos y * sin y * q1
        - 6 * cos a ^ 3 * sin a * cos y * sin y * sin d ^ 2 * q3
        + 4 * cos a ^ 3 * sin a * cos y * sin y * cos d ^ 2 * q3
        + 2 * cos a ^ 3 * sin a * cos y * sin y ^ 3 * q1
        + 6 * cos a ^ 3 * sin a * cos y * sin y ^ 3 * sin d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * cos y * sin y ^ 3 * cos d ^ 2 * q3
        + 6 * cos a ^ 3 * sin a * cos y ^ 2 * cos d * sin d * q3
        - 2 * cos a ^ 3 * sin a * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q3
        + 2 * cos a ^ 3 * sin a * cos y ^ 3 * sin y * q1
        + 6 * cos a ^ 3 * sin a * cos y ^ 3 * sin y * sin d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * cos y ^ 3 * sin y * cos d ^ 2 * q3
        - 6 * cos a ^ 3 * sin a * cos y ^ 4 * cos d * sin d * q3
        - 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y * sin y * q1
        + 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y * sin y ^ 3 * q1
        + 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 3 * sin y * q1
        - 2 * cos a ^ 3 * sin a * cos x * sin x * sin y ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x * sin x * sin y ^ 4 * q1
        + 2 * cos a ^ 3 * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2 * q1
        - 2 * cos a ^ 4 * sin y ^ 2 * q1 - 4 * cos a ^ 4 * sin y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 4 * sin y ^ 2 * cos d ^ 2 * q3) + (2 * cos a ^ 4 * sin y ^ 4 * q1
        + 4 * cos a ^ 4 * sin y ^ 4 * sin d ^ 2 * q3 - 2 * cos a ^ 4 * sin y ^ 4 * cos d ^ 2 * q3
        + 14 * cos a ^ 4 * cos y * sin y * cos d * sin d * q3
        - 14 * cos a ^ 4 * cos y * sin y ^ 3 * cos d * sin d * q3
        + 4 * cos a ^ 4 * cos y ^ 2 * sin d ^ 2 * q3 - 4 * cos a ^ 4 * cos y ^ 2 * cos d ^ 2 * q3
        + 2 * cos a ^ 4 * cos y ^ 2 * sin y ^ 2 * q1
        + 2 * cos a ^ 4 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        - 14 * cos a ^ 4 * cos y ^ 3 * sin y * cos d * sin d * q3
        - 4 * cos a ^ 4 * cos y ^ 4 * sin d ^ 2 * q3 + 4 * cos a ^ 4 * cos y ^ 4 * cos d ^ 2 * q3
        - 2 * cos a ^ 4 * sin x ^ 2 * sin y ^ 2 * q1 + 2 * cos a ^ 4 * sin x ^ 2 * sin y ^ 4 * q1
        + 2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * q1
        + 2 * cos a ^ 4 * cos x * sin x * cos y * sin y * q1
        - 2 * cos a ^ 4 * cos x * sin x * cos y * sin y ^ 3 * q1
        - 2 * cos a ^ 4 * cos x * sin x * cos y ^ 3 * sin y * q1
        + 4 * cos a ^ 5 * sin a * sin y ^ 2 * cos d * sin d * q3
        - 4 * cos a ^ 5 * sin a * sin y ^ 4 * cos d * sin d * q3
        + 4 * cos a ^ 5 * sin a * cos y * sin y * sin d ^ 2 * q3
        - 4 * cos a ^ 5 * sin a * cos y * sin y * cos d ^ 2 * q3
        - 4 * cos a ^ 5 * sin a * cos y * sin y ^ 3 * sin d ^ 2 * q3
        + 4 * cos a ^ 5 * sin a * cos y * sin y ^ 3 * cos d ^ 2 * q3
        - 4 * cos a ^ 5 * sin a * cos y ^ 2 * cos d * sin d * q3
        - 4 * cos a ^ 5 * sin a * cos y ^ 3 * sin y * sin d ^ 2 * q3
        + 4 * cos a ^ 5 * sin a * cos y ^ 3 * sin y * cos d ^ 2 * q3
        + 4 * cos a ^ 5 * sin a * cos y ^ 4 * cos d * sin d * q3
        + 2 * cos a ^ 6 * sin y ^ 2 * sin d ^ 2 * q3 - 2 * cos a ^ 6 * sin y ^ 2 * cos d ^ 2 * q3)
        + (-2 * cos a ^ 6 * sin y ^ 4 * sin d ^ 2 * q3
        + 2 * cos a ^ 6 * sin y ^ 4 * cos d ^ 2 * q3
        - 8 * cos a ^ 6 * cos y * sin y * cos d * sin d * q3
        + 8 * cos a ^ 6 * cos y * sin y ^ 3 * cos d * sin d * q3
        - 2 * cos a ^ 6 * cos y ^ 2 * sin d ^ 2 * q3 + 2 * cos a ^ 6 * cos y ^ 2 * cos d ^ 2 * q3
        + 8 * cos a ^ 6 * cos y ^ 3 * sin y * cos d * sin d * q3
        + 2 * cos a ^ 6 * cos y ^ 4 * sin d ^ 2 * q3
        - 2 * cos a ^ 6 * cos y ^ 4 * cos d ^ 2 * q3)) * hx
        +
        ((-2 * cos x * sin x * cos y * sin y * q1
        - 2 * cos x * sin x * cos y * sin y * sin d ^ 2 * q3
        + 2 * cos x * sin x * cos y ^ 2 * cos d * sin d * q3
        - 2 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        + 2 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3 - 2 * cos a * sin a * cos y * sin y * q1
        - 2 * cos a * sin a * cos y * sin y * sin d ^ 2 * q3
        + 2 * cos a * sin a * cos y ^ 2 * cos d * sin d * q3
        - 2 * cos a * sin a * cos x * sin x * sin y ^ 2 * q1
        - 2 * cos a * sin a * cos x * sin x * sin y ^ 2 * sin d ^ 2 * q3
        + 4 * cos a * sin a * cos x * sin x * cos y * sin y * cos d * sin d * q3
        + 2 * cos a * sin a * cos x * sin x * cos y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a * sin a * cos x ^ 2 * sin y ^ 2 * cos d * sin d * q3
        + 2 * cos a * sin a * cos x ^ 2 * cos y * sin y * q1
        + 4 * cos a * sin a * cos x ^ 2 * cos y * sin y * cos d ^ 2 * q3
        + 2 * cos a * sin a * cos x ^ 2 * cos y ^ 2 * cos d * sin d * q3
        - 2 * cos a ^ 2 * sin y ^ 2 * q1 - 2 * cos a ^ 2 * sin y ^ 2 * sin d ^ 2 * q3
        + 6 * cos a ^ 2 * cos y * sin y * cos d * sin d * q3
        + 2 * cos a ^ 2 * cos y ^ 2 * sin d ^ 2 * q3 - 2 * cos a ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        + 2 * cos a ^ 2 * cos x * sin x * sin y ^ 2 * cos d * sin d * q3
        + 4 * cos a ^ 2 * cos x * sin x * cos y * sin y * q1
        + 6 * cos a ^ 2 * cos x * sin x * cos y * sin y * sin d ^ 2 * q3
        - 4 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * cos d * sin d * q3
        + 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        + 6 * cos a ^ 2 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        - 4 * cos a ^ 2 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        + 4 * cos a ^ 3 * sin a * sin y ^ 2 * cos d * sin d * q3)
        + (2 * cos a ^ 3 * sin a * cos y * sin y * q1
        + 6 * cos a ^ 3 * sin a * cos y * sin y * sin d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * cos y * sin y * cos d ^ 2 * q3
        - 6 * cos a ^ 3 * sin a * cos y ^ 2 * cos d * sin d * q3
        + 2 * cos a ^ 3 * sin a * cos x * sin x * sin y ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x * sin x * sin y ^ 2 * sin d ^ 2 * q3
        - 4 * cos a ^ 3 * sin a * cos x * sin x * cos y * sin y * cos d * sin d * q3
        - 2 * cos a ^ 3 * sin a * cos x * sin x * cos y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y * sin y * q1
        - 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y * sin y * cos d ^ 2 * q3
        - 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 2 * cos d * sin d * q3
        + 2 * cos a ^ 4 * sin y ^ 2 * q1 + 4 * cos a ^ 4 * sin y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 4 * sin y ^ 2 * cos d ^ 2 * q3
        - 14 * cos a ^ 4 * cos y * sin y * cos d * sin d * q3
        - 4 * cos a ^ 4 * cos y ^ 2 * sin d ^ 2 * q3 + 4 * cos a ^ 4 * cos y ^ 2 * cos d ^ 2 * q3
        - 2 * cos a ^ 4 * cos x * sin x * sin y ^ 2 * cos d * sin d * q3
        - 2 * cos a ^ 4 * cos x * sin x * cos y * sin y * q1
        - 4 * cos a ^ 4 * cos x * sin x * cos y * sin y * sin d ^ 2 * q3
        + 2 * cos a ^ 4 * cos x * sin x * cos y ^ 2 * cos d * sin d * q3
        - 2 * cos a ^ 4 * cos x ^ 2 * sin y ^ 2 * q1
        - 2 * cos a ^ 4 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 * q3
        - 4 * cos a ^ 4 * cos x ^ 2 * cos y * sin y * cos d * sin d * q3
        + 2 * cos a ^ 4 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 * q3
        - 4 * cos a ^ 5 * sin a * sin y ^ 2 * cos d * sin d * q3
        - 4 * cos a ^ 5 * sin a * cos y * sin y * sin d ^ 2 * q3
        + 4 * cos a ^ 5 * sin a * cos y * sin y * cos d ^ 2 * q3
        + 4 * cos a ^ 5 * sin a * cos y ^ 2 * cos d * sin d * q3)
        + (-2 * cos a ^ 6 * sin y ^ 2 * sin d ^ 2 * q3
        + 2 * cos a ^ 6 * sin y ^ 2 * cos d ^ 2 * q3
        + 8 * cos a ^ 6 * cos y * sin y * cos d * sin d * q3
        + 2 * cos a ^ 6 * cos y ^ 2 * sin d ^ 2 * q3
        - 2 * cos a ^ 6 * cos y ^ 2 * cos d ^ 2 * q3)) * hy
  linear_combination
      key + (sin a * sin (a + x)) * i3 + (sin (x + y - a) * sin (a + y)) * i4

/-- The pair sum of `1, 3` on the line of the weights (CF19, step 10 (c)). -/
theorem line_p13 (a x y d q1 q3 n1 n3 : ℝ)
    (i4 : sin a * sin (a + x) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1)
    + (-(2 * sin x * sin y * sin (a + x) * sin (a + x + y))) * q1 + 2 * sin a * sin (a
    + x) * sin (a + y + d) ^ 2 * q3 = 0)
    (r3 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
    - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1 = 0)
    :
    sin a * sin (a + x) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1)
    + q3 * (n3 - 1) - 1) - (-(2 * sin a * sin x * sin (a + y + d) * (sin y * sin (x + y) * sin (x
    - d) + sin x * sin (a + x + y) * sin (a + y + d)))) * q1)
      = 0 := by
  have key :
      sin a * sin (a + x) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1)
      + q3 * (n3 - 1) - 1) - (-(2 * sin a * sin x * sin (a + y + d) * (sin y * sin (x
      + y) * sin (x - d) + sin x * sin (a + x + y) * sin (a + y + d)))) * q1) - 0
      = (sin a * sin (x + y) * sin (a + y + d) * sin (y + d)) * (sin a * sin (a + x) * (q1 * (n1
      - 1) + q3 * (n3 - 1) - 1) + (-(2 * sin x * sin y * sin (a + x) * sin (a + x + y))) * q1
      + 2 * sin a * sin (a + x) * sin (a + y + d) ^ 2 * q3 - 0) + (-(2 * sin a * sin (a
      + x) * sin (a + y + d) ^ 2)) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
      - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1 - 0) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    simp only [cos_add, sin_add, sin_sub]
    linear_combination
        ((-2 * cos x * sin x ^ 3 * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos x * sin x ^ 3 * cos y * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos x * sin x ^ 3 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos x * sin x ^ 3 * cos y ^ 4 * sin y * cos d ^ 2 * q1
        - 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 5 * cos d * sin d * q1
        + 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 4 * sin d ^ 2 * q1
        - 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        - 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        + 4 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 4 * sin y * cos d * sin d * q1
        + 2 * cos x ^ 3 * sin x * sin y ^ 3 * sin d ^ 2 * q1
        - 2 * cos x ^ 3 * sin x * sin y ^ 5 * sin d ^ 2 * q1
        - 2 * cos x ^ 3 * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos x ^ 3 * sin x * cos y * sin y ^ 4 * cos d * sin d * q1
        - 2 * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos x ^ 3 * sin x * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 4 * cos d * sin d * q1
        + 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y ^ 4 * sin y * cos d ^ 2 * q1
        - 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 3 * cos d * sin d * q1)
        + (2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 5 * cos d * sin d * q1
        + 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 4 * sin d ^ 2 * q1
        - 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        - 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        + 4 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 4 * sin y * cos d * sin d * q1
        + 2 * sin a ^ 2 * cos x ^ 3 * sin x * sin y ^ 3 * sin d ^ 2 * q1
        - 2 * sin a ^ 2 * cos x ^ 3 * sin x * sin y ^ 5 * sin d ^ 2 * q1
        - 2 * sin a ^ 2 * cos x ^ 3 * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a ^ 2 * cos x ^ 3 * sin x * cos y * sin y ^ 4 * cos d * sin d * q1
        - 2 * sin a ^ 2 * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * sin a ^ 2 * cos x ^ 3 * sin x * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * sin a * sin x ^ 4 * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * sin a * sin x ^ 4 * cos y * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a * sin a * sin x ^ 4 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos a * sin a * sin x ^ 4 * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a * sin a * sin x ^ 4 * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * sin a * sin x ^ 4 * cos y ^ 4 * sin y * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x * sin x ^ 3 * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a * sin a * cos x * sin x ^ 3 * sin y ^ 5 * cos d * sin d * q1
        + 2 * cos a * sin a * cos x * sin x ^ 3 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a * sin a * cos x * sin x ^ 3 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x * sin x ^ 3 * cos y * sin y ^ 4 * sin d ^ 2 * q1
        - 4 * cos a * sin a * cos x * sin x ^ 3 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a * sin a * cos x * sin x ^ 3 * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1)
        + (-4 * cos a * sin a * cos x * sin x ^ 3 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * sin y ^ 5 * sin d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * sin y ^ 5 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 4 * cos d * sin d * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y * sin d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y ^ 4 * sin y * sin d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 3 * sin x * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a * sin a * cos x ^ 3 * sin x * sin y ^ 5 * cos d * sin d * q1
        - 2 * cos a * sin a * cos x ^ 3 * sin x * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 3 * sin x * cos y * sin y ^ 4 * sin d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a * sin a * cos x ^ 3 * sin x * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin x ^ 4 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * sin x ^ 4 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * sin x ^ 4 * cos y ^ 2 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin x ^ 4 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin x ^ 4 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * sin x ^ 4 * cos y ^ 4 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 2 * cos x * sin x ^ 3 * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x * sin x ^ 3 * sin y ^ 5 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 4 * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y ^ 2 * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 3 * sin d ^ 2 * q1)
        + (-2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y ^ 4 * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x * sin x ^ 3 * cos y ^ 4 * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 4 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 4 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 4 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos x ^ 3 * sin x * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 3 * sin x * sin y ^ 5 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1)) * ha
        +
        ((-2 * cos x * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos x * sin x * cos y * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos x * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos x * sin x * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos x * sin x * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos x * sin x * cos y ^ 4 * sin y * cos d ^ 2 * q1
        - 2 * cos x ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos x ^ 2 * sin y ^ 5 * cos d * sin d * q1
        + 2 * cos x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos x ^ 2 * cos y * sin y ^ 4 * sin d ^ 2 * q1
        - 2 * cos x ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        - 2 * cos x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        + 4 * cos x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos x ^ 2 * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos x ^ 2 * cos y ^ 4 * sin y * cos d * sin d * q1
        - 2 * cos a * sin a * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * sin a * cos y * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a * sin a * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * sin a * cos y ^ 4 * sin y * cos d ^ 2 * q1
        - 2 * cos a * sin a * sin x ^ 2 * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * sin a * sin x ^ 2 * cos y * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a * sin a * sin x ^ 2 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos a * sin a * sin x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a * sin a * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * sin a * sin x ^ 2 * cos y ^ 4 * sin y * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x * sin x * sin y ^ 3 * cos d * sin d * q1)
        + (2 * cos a * sin a * cos x * sin x * sin y ^ 5 * cos d * sin d * q1
        + 2 * cos a * sin a * cos x * sin x * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a * sin a * cos x * sin x * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x * sin x * cos y * sin y ^ 4 * sin d ^ 2 * q1
        - 4 * cos a * sin a * cos x * sin x * cos y * sin y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a * sin a * cos x * sin x * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a * sin a * cos x * sin x * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin y ^ 5 * sin d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin y ^ 5 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * cos y ^ 2 * sin y * sin d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 2 * cos y ^ 4 * sin y * sin d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 2 * cos y ^ 4 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos y ^ 4 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 4 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 2 * cos x * sin x * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x * sin x * sin y ^ 5 * cos d ^ 2 * q1)
        + (4 * cos a ^ 2 * cos x * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y ^ 4 * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * cos x * sin x * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 2 * cos x * sin x * cos y ^ 4 * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 2 * cos x * sin x * cos y ^ 4 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 5 * cos d * sin d * q1
        - 6 * cos a ^ 2 * cos x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        - 6 * cos a ^ 2 * cos x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 6 * cos a ^ 2 * cos x ^ 2 * cos y * sin y ^ 4 * sin d ^ 2 * q1
        + 6 * cos a ^ 2 * cos x ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        - 4 * cos a ^ 2 * cos x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 6 * cos a ^ 2 * cos x ^ 2 * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 6 * cos a ^ 2 * cos x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x ^ 2 * cos y ^ 4 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin a * cos y * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin a * cos y * sin y ^ 4 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin a * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin a * cos y ^ 4 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y * sin y ^ 4 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d ^ 2 * q1)
        + (-2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 4 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x * sin x * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin a * cos x * sin x * sin y ^ 5 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin a * cos x * sin x * cos y * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * sin a * cos x * sin x * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x * sin x * cos y * sin y ^ 4 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin a * cos x * sin x * cos y * sin y ^ 4 * cos d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin a * cos x * sin x * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin a * cos x * sin x * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 5 * sin d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 5 * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 2 * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 4 * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 4 * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 4 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        - 2 * cos a ^ 4 * cos y ^ 2 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 4 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a ^ 4 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * cos y ^ 4 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 4 * sin x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * sin x ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        - 2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1)
        + (2 * cos a ^ 4 * sin x ^ 2 * cos y ^ 4 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 4 * cos x * sin x * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * cos x * sin x * sin y ^ 5 * cos d ^ 2 * q1
        - 2 * cos a ^ 4 * cos x * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 4 * cos x * sin x * cos y * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a ^ 4 * cos x * sin x * cos y ^ 2 * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 4 * cos x * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 4 * cos x * sin x * cos y ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos a ^ 4 * cos x * sin x * cos y ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 4 * cos x * sin x * cos y ^ 4 * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * cos x * sin x * cos y ^ 4 * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 4 * cos x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 4 * cos x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 4 * cos x ^ 2 * cos y * sin y ^ 4 * sin d ^ 2 * q1
        - 4 * cos a ^ 4 * cos x ^ 2 * cos y * sin y ^ 4 * cos d ^ 2 * q1
        - 4 * cos a ^ 4 * cos x ^ 2 * cos y ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 4 * cos x ^ 2 * cos y ^ 3 * sin y ^ 2 * cos d ^ 2 * q1)) * hx
        +
        ((2 * cos x * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos x * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos x ^ 2 * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        - 2 * cos x ^ 3 * sin x * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos x ^ 3 * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos x ^ 4 * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos x ^ 4 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos x ^ 4 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos x ^ 4 * cos y ^ 2 * sin y * cos d * sin d * q1
        + 2 * cos a * sin a * cos y * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * sin a * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos x * sin x * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a * sin a * cos x * sin x * cos y * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a * sin a * cos x * sin x * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 2 * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * sin a * cos x ^ 2 * cos y ^ 2 * sin y * sin d ^ 2 * q1
        + 4 * cos a * sin a * cos x ^ 2 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 4 * cos a * sin a * cos x ^ 3 * sin x * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a * sin a * cos x ^ 3 * sin x * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 4 * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos a * sin a * cos x ^ 4 * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 4 * cos y ^ 2 * sin y * sin d ^ 2 * q1
        - 2 * cos a * sin a * cos x ^ 4 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1)
        + (-2 * cos a ^ 2 * cos x * sin x * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 3 * cos d * sin d * q1
        + 6 * cos a ^ 2 * cos x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 8 * cos a ^ 2 * cos x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 2 * cos x ^ 3 * sin x * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 3 * sin x * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y ^ 2 * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 2 * cos x ^ 3 * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 4 * sin y ^ 3 * cos d * sin d * q1
        - 6 * cos a ^ 2 * cos x ^ 4 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        - 6 * cos a ^ 2 * cos x ^ 4 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * cos x ^ 4 * cos y ^ 2 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin a * cos y * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin a * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos x * sin x * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin a * cos x * sin x * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin a * cos x * sin x * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 3 * sin d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x ^ 2 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 2 * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * sin a * cos x ^ 2 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 3 * sin a * cos x ^ 3 * sin x * cos y * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * sin a * cos x ^ 3 * sin x * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos x ^ 4 * sin y ^ 3 * sin d ^ 2 * q1
        - 2 * cos a ^ 3 * sin a * cos x ^ 4 * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * sin a * cos x ^ 4 * cos y ^ 2 * sin y * sin d ^ 2 * q1)
        + (2 * cos a ^ 3 * sin a * cos x ^ 4 * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * cos y ^ 2 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 4 * cos x * sin x * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * cos x * sin x * cos y * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 4 * cos x * sin x * cos y ^ 2 * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * cos x * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 4 * cos x ^ 2 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        - 6 * cos a ^ 4 * cos x ^ 2 * cos y * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 4 * cos x ^ 2 * cos y ^ 2 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 4 * cos x ^ 3 * sin x * sin y ^ 3 * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * cos x ^ 3 * sin x * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * cos x ^ 3 * sin x * cos y ^ 2 * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 4 * cos x ^ 3 * sin x * cos y ^ 2 * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 4 * cos x ^ 4 * cos y * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 4 * cos x ^ 4 * cos y * sin y ^ 2 * cos d ^ 2 * q1)) * hy
  linear_combination
      key + (sin a * sin (x + y) * sin (a + y + d) * sin (y + d)) * i4 + (-(2 * sin a * sin (a
      + x) * sin (a + y + d) ^ 2)) * r3

/-- The pair sum of `2, 3` on the line of the weights (CF19, step 10 (c)). -/
theorem line_p23 (a x y d q1 q2 q3 n2 n3 : ℝ)
    (i7 : (-(sin y * sin (a + x))) * (q2 * (n2 - 1) + q3 * (n3 - 1) - 1)
    + 2 * sin a * sin x * sin (a + x) * sin (a + x + y) * q2 + (-(2 * sin a ^ 2 * sin y * sin (a
    + x))) * q3 = 0)
    (r2 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q2 - sin a * sin y * sin (a
    + d) * sin (2 * a + d - x) * q1 = 0)
    (r3 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
    - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1 = 0)
    :
    sin y * sin (a + x) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q2 * (n2 - 1)
    + q3 * (n3 - 1) - 1) - 2 * sin a ^ 2 * sin x * (sin (a + x + y) * sin (2 * a + d) * sin (a + d
    - x) - sin y * sin (x + y) ^ 2) * q1)
      = 0 := by
  have key :
      sin y * sin (a + x) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q2 * (n2 - 1)
      + q3 * (n3 - 1) - 1) - 2 * sin a ^ 2 * sin x * (sin (a + x + y) * sin (2 * a + d) * sin (a
      + d - x) - sin y * sin (x + y) ^ 2) * q1) - 0
      = (-(sin a * sin (x + y) * sin (a + y + d) * sin (y + d))) * ((-(sin y * sin (a
      + x))) * (q2 * (n2 - 1) + q3 * (n3 - 1) - 1) + 2 * sin a * sin x * sin (a + x) * sin (a + x
      + y) * q2 + (-(2 * sin a ^ 2 * sin y * sin (a + x))) * q3 - 0) + (2 * sin a * sin x * sin (a
      + x) * sin (a + x + y)) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q2
      - sin a * sin y * sin (a + d) * sin (2 * a + d - x) * q1 - 0)
      + (-(2 * sin a ^ 2 * sin y * sin (a + x))) * (sin a * sin (x + y) * sin (a + y + d) * sin (y
      + d) * q3 - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1 - 0) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    have hd := sin_sq_add_cos_sq d
    simp only [cos_add, cos_two_mul, sin_add, sin_sub, sin_two_mul]
    linear_combination
        ((2 * sin a * cos x * sin x ^ 3 * sin y ^ 2 * q1
        - 2 * sin a * cos x * sin x ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * sin a * cos x * sin x ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y * q1
        + 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        + 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        + 2 * sin a ^ 3 * cos x * sin x ^ 3 * sin y ^ 2 * q1
        - 2 * sin a ^ 3 * cos x * sin x ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * sin a ^ 3 * cos x * sin x ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * sin a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y * sin y * q1
        + 2 * sin a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        + 2 * sin a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        + 2 * cos a * sin x ^ 4 * sin y ^ 2 * q1
        - 2 * cos a * sin x ^ 4 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a * sin x ^ 4 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a * cos x * sin x ^ 3 * cos y * sin y * q1
        + 4 * cos a * cos x * sin x ^ 3 * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a * cos x * sin x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        - 2 * cos a * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * q1
        + 2 * cos a * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin a ^ 2 * sin x ^ 4 * sin y ^ 2 * q1
        - 2 * cos a * sin a ^ 2 * sin x ^ 4 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a * sin a ^ 2 * sin x ^ 4 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y * q1
        + 4 * cos a * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        - 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * q1
        + 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1)
        + (-2 * cos a ^ 2 * sin a * sin x ^ 4 * cos y * sin y * q1
        + 2 * cos a ^ 2 * sin a * sin x ^ 4 * cos y * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * sin x ^ 4 * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * cos x * sin x ^ 3 * sin y ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * cos x * sin x ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * cos x * sin x ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y * q1
        - 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 3 * sin x ^ 4 * sin y ^ 2 * q1
        + 2 * cos a ^ 3 * sin x ^ 4 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 3 * sin x ^ 4 * sin y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 3 * cos x * sin x ^ 3 * cos y * sin y * q1
        - 4 * cos a ^ 3 * cos x * sin x ^ 3 * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x * sin x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 3 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * q1
        - 2 * cos a ^ 3 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 3 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1)) * ha
        +
        ((2 * sin a * cos x * sin x * sin y ^ 2 * q1
        - 2 * sin a * cos x * sin x * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * sin a * cos x * sin x * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * sin a * cos x ^ 2 * cos y * sin y * q1
        + 2 * sin a * cos x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        + 2 * sin a * cos x ^ 2 * cos y * sin y * cos d ^ 2 * q1 + 2 * cos a * sin y ^ 2 * q1
        - 2 * cos a * sin y ^ 2 * sin d ^ 2 * q1 - 2 * cos a * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin x ^ 2 * sin y ^ 2 * q1
        - 2 * cos a * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a * sin x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a * cos x * sin x * cos y * sin y * q1
        + 4 * cos a * cos x * sin x * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a * cos x * sin x * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a * cos x ^ 2 * sin y ^ 2 * q1
        + 4 * cos a * cos x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos y * sin y * q1
        + 2 * cos a ^ 2 * sin a * cos y * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * cos y * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * sin x ^ 2 * cos y * sin y * q1
        + 2 * cos a ^ 2 * sin a * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        - 6 * cos a ^ 2 * sin a * cos x * sin x * sin y ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * cos x * sin x * sin y ^ 2 * sin d ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * cos x * sin x * sin y ^ 2 * cos d ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * cos x ^ 2 * cos y * sin y * q1
        - 6 * cos a ^ 2 * sin a * cos x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        - 6 * cos a ^ 2 * sin a * cos x ^ 2 * cos y * sin y * cos d ^ 2 * q1)
        + (-4 * cos a ^ 3 * sin y ^ 2 * q1 + 4 * cos a ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin y ^ 2 * cos d ^ 2 * q1 - 4 * cos a ^ 3 * sin x ^ 2 * sin y ^ 2 * q1
        + 4 * cos a ^ 3 * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 8 * cos a ^ 3 * cos x * sin x * cos y * sin y * q1
        - 8 * cos a ^ 3 * cos x * sin x * cos y * sin y * sin d ^ 2 * q1
        - 8 * cos a ^ 3 * cos x * sin x * cos y * sin y * cos d ^ 2 * q1
        + 8 * cos a ^ 3 * cos x ^ 2 * sin y ^ 2 * q1
        - 8 * cos a ^ 3 * cos x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 8 * cos a ^ 3 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * sin a * cos y * sin y * q1
        - 2 * cos a ^ 4 * sin a * cos y * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * sin a * cos y * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 4 * sin a * sin x ^ 2 * cos y * sin y * q1
        - 2 * cos a ^ 4 * sin a * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * sin a * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 4 * sin a * cos x * sin x * sin y ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * cos x * sin x * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * cos x * sin x * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * cos x ^ 2 * cos y * sin y * q1
        + 4 * cos a ^ 4 * sin a * cos x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 4 * sin a * cos x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        + 2 * cos a ^ 5 * sin y ^ 2 * q1 - 2 * cos a ^ 5 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 5 * sin y ^ 2 * cos d ^ 2 * q1 + 2 * cos a ^ 5 * sin x ^ 2 * sin y ^ 2 * q1
        - 2 * cos a ^ 5 * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 5 * sin x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1)
        + (-4 * cos a ^ 5 * cos x * sin x * cos y * sin y * q1
        + 4 * cos a ^ 5 * cos x * sin x * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 5 * cos x * sin x * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 5 * cos x ^ 2 * sin y ^ 2 * q1
        + 4 * cos a ^ 5 * cos x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 5 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1)) * hx
        +
        ((2 * sin a * cos x * sin x * q1 - 2 * sin a * cos x * sin x * sin d ^ 2 * q1
        - 2 * sin a * cos x * sin x * cos d ^ 2 * q1 - 2 * sin a * cos x ^ 3 * sin x * q1
        + 2 * sin a * cos x ^ 3 * sin x * sin d ^ 2 * q1
        + 2 * sin a * cos x ^ 3 * sin x * cos d ^ 2 * q1 + 2 * cos a * q1
        - 2 * cos a * sin d ^ 2 * q1 - 2 * cos a * cos d ^ 2 * q1 - 6 * cos a * cos x ^ 2 * q1
        + 6 * cos a * cos x ^ 2 * sin d ^ 2 * q1 + 6 * cos a * cos x ^ 2 * cos d ^ 2 * q1
        + 4 * cos a * cos x ^ 4 * q1 - 4 * cos a * cos x ^ 4 * sin d ^ 2 * q1
        - 4 * cos a * cos x ^ 4 * cos d ^ 2 * q1 - 6 * cos a ^ 2 * sin a * cos x * sin x * q1
        + 6 * cos a ^ 2 * sin a * cos x * sin x * sin d ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * cos x * sin x * cos d ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * q1
        - 6 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * sin d ^ 2 * q1
        - 6 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * cos d ^ 2 * q1 - 4 * cos a ^ 3 * q1
        + 4 * cos a ^ 3 * sin d ^ 2 * q1 + 4 * cos a ^ 3 * cos d ^ 2 * q1
        + 12 * cos a ^ 3 * cos x ^ 2 * q1 - 12 * cos a ^ 3 * cos x ^ 2 * sin d ^ 2 * q1
        - 12 * cos a ^ 3 * cos x ^ 2 * cos d ^ 2 * q1 - 8 * cos a ^ 3 * cos x ^ 4 * q1
        + 8 * cos a ^ 3 * cos x ^ 4 * sin d ^ 2 * q1 + 8 * cos a ^ 3 * cos x ^ 4 * cos d ^ 2 * q1)
        + (4 * cos a ^ 4 * sin a * cos x * sin x * q1
        - 4 * cos a ^ 4 * sin a * cos x * sin x * sin d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * cos x * sin x * cos d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * cos x ^ 3 * sin x * q1
        + 4 * cos a ^ 4 * sin a * cos x ^ 3 * sin x * sin d ^ 2 * q1
        + 4 * cos a ^ 4 * sin a * cos x ^ 3 * sin x * cos d ^ 2 * q1 + 2 * cos a ^ 5 * q1
        - 2 * cos a ^ 5 * sin d ^ 2 * q1 - 2 * cos a ^ 5 * cos d ^ 2 * q1
        - 6 * cos a ^ 5 * cos x ^ 2 * q1 + 6 * cos a ^ 5 * cos x ^ 2 * sin d ^ 2 * q1
        + 6 * cos a ^ 5 * cos x ^ 2 * cos d ^ 2 * q1 + 4 * cos a ^ 5 * cos x ^ 4 * q1
        - 4 * cos a ^ 5 * cos x ^ 4 * sin d ^ 2 * q1
        - 4 * cos a ^ 5 * cos x ^ 4 * cos d ^ 2 * q1)) * hy
        +
        ((-2 * sin a * cos x * sin x * q1 + 2 * sin a * cos x * sin x * cos y ^ 2 * q1
        + 2 * sin a * cos x ^ 2 * cos y * sin y * q1 + 2 * sin a * cos x ^ 3 * sin x * q1
        - 2 * sin a * cos x ^ 3 * sin x * cos y ^ 2 * q1
        - 2 * sin a * cos x ^ 4 * cos y * sin y * q1 - 2 * cos a * q1 + 2 * cos a * cos y ^ 2 * q1
        + 4 * cos a * cos x * sin x * cos y * sin y * q1 + 6 * cos a * cos x ^ 2 * q1
        - 6 * cos a * cos x ^ 2 * cos y ^ 2 * q1
        - 4 * cos a * cos x ^ 3 * sin x * cos y * sin y * q1 - 4 * cos a * cos x ^ 4 * q1
        + 4 * cos a * cos x ^ 4 * cos y ^ 2 * q1 + 2 * cos a ^ 2 * sin a * cos y * sin y * q1
        + 6 * cos a ^ 2 * sin a * cos x * sin x * q1
        - 6 * cos a ^ 2 * sin a * cos x * sin x * cos y ^ 2 * q1
        - 8 * cos a ^ 2 * sin a * cos x ^ 2 * cos y * sin y * q1
        - 6 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * q1
        + 6 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * cos y ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * cos x ^ 4 * cos y * sin y * q1 + 4 * cos a ^ 3 * q1
        - 4 * cos a ^ 3 * cos y ^ 2 * q1 - 8 * cos a ^ 3 * cos x * sin x * cos y * sin y * q1
        - 12 * cos a ^ 3 * cos x ^ 2 * q1 + 12 * cos a ^ 3 * cos x ^ 2 * cos y ^ 2 * q1
        + 8 * cos a ^ 3 * cos x ^ 3 * sin x * cos y * sin y * q1 + 8 * cos a ^ 3 * cos x ^ 4 * q1
        - 8 * cos a ^ 3 * cos x ^ 4 * cos y ^ 2 * q1 - 2 * cos a ^ 4 * sin a * cos y * sin y * q1)
        + (-4 * cos a ^ 4 * sin a * cos x * sin x * q1
        + 4 * cos a ^ 4 * sin a * cos x * sin x * cos y ^ 2 * q1
        + 6 * cos a ^ 4 * sin a * cos x ^ 2 * cos y * sin y * q1
        + 4 * cos a ^ 4 * sin a * cos x ^ 3 * sin x * q1
        - 4 * cos a ^ 4 * sin a * cos x ^ 3 * sin x * cos y ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * cos x ^ 4 * cos y * sin y * q1 - 2 * cos a ^ 5 * q1
        + 2 * cos a ^ 5 * cos y ^ 2 * q1 + 4 * cos a ^ 5 * cos x * sin x * cos y * sin y * q1
        + 6 * cos a ^ 5 * cos x ^ 2 * q1 - 6 * cos a ^ 5 * cos x ^ 2 * cos y ^ 2 * q1
        - 4 * cos a ^ 5 * cos x ^ 3 * sin x * cos y * sin y * q1 - 4 * cos a ^ 5 * cos x ^ 4 * q1
        + 4 * cos a ^ 5 * cos x ^ 4 * cos y ^ 2 * q1)) * hd
  linear_combination
      key + (-(sin a * sin (x + y) * sin (a + y + d) * sin (y + d))) * i7
      + (2 * sin a * sin x * sin (a + x) * sin (a + x + y)) * r2
      + (-(2 * sin a ^ 2 * sin y * sin (a + x))) * r3

/-- The weight `s₁` on the line of the weights: `q̂₁ (2 s₁ - 1) = w₁ q₁` (CF19, step 10 (c)). -/
theorem line_s1 (a x y d q1 q2 q3 n1 n2 n3 : ℝ)
    (t12 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q2 * (n2 - 1)
    - 1) - (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))) * q1 = 0)
    (t13 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q3 * (n3 - 1)
    - 1) - (-(2 * sin a * sin x * sin (a + y + d) * (sin y * sin (x + y) * sin (x - d)
    + sin x * sin (a + x + y) * sin (a + y + d)))) * q1 = 0)
    (t23 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q2 * (n2 - 1) + q3 * (n3 - 1)
    - 1) - 2 * sin a ^ 2 * sin x * (sin (a + x + y) * sin (2 * a + d) * sin (a + d - x)
    - sin y * sin (x + y) ^ 2) * q1 = 0)
    :
    sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (2 * (q1 * (n1 - 1)) - 1)
      = ((-2) * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d)
      - 2 * sin a * sin x * sin y * sin (x + y) * sin (a + y + d) * sin (x - d)
      - 2 * sin a * sin x ^ 2 * sin (a + x + y) * sin (a + y + d) ^ 2
      - 2 * sin a ^ 2 * sin x * sin (a + x + y) * sin (2 * a + d) * sin (a + d - x)
      + 2 * sin a ^ 2 * sin x * sin y * sin (x + y) ^ 2) * q1 := by
  linear_combination
      (1) * t12 + (1) * t13 + (-1) * t23

/-- The pair sum of `3, 6` on the line of the weights (CF19, step 10 (d)). -/
theorem line_p36 (a x y d q1 q3 q6 n3 n6 : ℝ)
    (i13 : (-(sin (a + x) * sin (a + y))) * (q3 * (n3 - 1) + q6 * (n6 - 1) - 1)
    + (-(2 * sin a * sin (a + d) * sin (a + x) * sin (a + y + d))) * q3 = 0)
    (r3 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
    - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1 = 0)
    :
    sin (a + x) * (sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d)) * (q3 * (n3
    - 1) + q6 * (n6 - 1) - 1) - (-(2 * sin a * sin x * sin (a + d) * sin (a + y
    + d) * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2))) * q1)
      = 0 := by
  have key :
      sin (a + x) * (sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y
      + d)) * (q3 * (n3 - 1) + q6 * (n6 - 1) - 1) - (-(2 * sin a * sin x * sin (a + d) * sin (a
      + y + d) * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2))) * q1) - 0
      = (-(sin a * sin (x + y) * sin (a + y + d) * sin (y + d))) * ((-(sin (a + x) * sin (a
      + y))) * (q3 * (n3 - 1) + q6 * (n6 - 1) - 1) + (-(2 * sin a * sin (a + d) * sin (a
      + x) * sin (a + y + d))) * q3 - 0) + (-(2 * sin a * sin (a + d) * sin (a + x) * sin (a + y
      + d))) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
      - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1 - 0) := by
    simp only [cos_add, sin_add]
    ring
  linear_combination
      key + (-(sin a * sin (x + y) * sin (a + y + d) * sin (y + d))) * i13 + (-(2 * sin a * sin (a
      + d) * sin (a + x) * sin (a + y + d))) * r3

/-- The relation `(Q5)`: the weight `q₅` on the line of the weights (CF19, step 10 (f)). -/
theorem line_q5 (a x y d q1 q2 q3 q5 n1 n2 n3 n5 : ℝ)
    (t12 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q2 * (n2 - 1)
    - 1) - (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))) * q1 = 0)
    (t23 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q2 * (n2 - 1) + q3 * (n3 - 1)
    - 1) - 2 * sin a ^ 2 * sin x * (sin (a + x + y) * sin (2 * a + d) * sin (a + d - x)
    - sin y * sin (x + y) ^ 2) * q1 = 0)
    (i5 : (-(sin (a + y) * sin (a + y + d))) * (q1 * (n1 - 1) + q5 * (n5 - 1) - 1) + (-(2 * sin (x
    + y) * sin (a + x) * sin (a + y) * sin (2 * a + d))) * q1 + (-(2 * sin a ^ 2 * sin (a
    + y) * sin (a + y + d))) * q5 = 0)
    (i12 : (-(sin (a - y) * sin (a + y))) * (q3 * (n3 - 1) + q5 * (n5 - 1) - 1)
    + (-(2 * sin a * sin x * sin (x + y) * sin (a + y))) * q5 = 0)
    :
    2 * sin a * sin (a + y) * sin (a + y + d) * (sin (a + x) * sin (x + y - a) * (sin a * sin (x
    + y) * sin (a + y + d) * sin (y + d) * q5) - sin (a - y) * (-(sin a * sin y * sin (x
    + y) * sin (a + d) * sin (a + y + d)) - sin a * sin x * sin (a + x + y) * sin (2 * a
    + d) * sin (a + d - x) + sin a * sin x * sin y * sin (x + y) ^ 2 + sin (x + y) ^ 2 * sin (a
    + x) * sin (2 * a + d) * sin (y + d)) * q1)
      = 0 := by
  have key :
      2 * sin a * sin (a + y) * sin (a + y + d) * (sin (a + x) * sin (x + y - a) * (sin a * sin (x
      + y) * sin (a + y + d) * sin (y + d) * q5) - sin (a - y) * (-(sin a * sin y * sin (x
      + y) * sin (a + d) * sin (a + y + d)) - sin a * sin x * sin (a + x + y) * sin (2 * a
      + d) * sin (a + d - x) + sin a * sin x * sin y * sin (x + y) ^ 2 + sin (x + y) ^ 2 * sin (a
      + x) * sin (2 * a + d) * sin (y + d)) * q1) - 0
      = (sin (a - y) * sin (a + y) * sin (a + y + d)) * (sin a * sin (x + y) * sin (a + y
      + d) * sin (y + d) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1) - (-(2 * sin a ^ 2 * sin y * sin (x
      + y) * sin (a + d) * sin (a + y + d))) * q1 - 0) + (-(sin (a - y) * sin (a + y) * sin (a + y
      + d))) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q2 * (n2 - 1) + q3 * (n3
      - 1) - 1) - 2 * sin a ^ 2 * sin x * (sin (a + x + y) * sin (2 * a + d) * sin (a + d - x)
      - sin y * sin (x + y) ^ 2) * q1 - 0) + (sin a * sin (x + y) * sin (a + y + d) * sin (y
      + d) * sin (a - y)) * ((-(sin (a + y) * sin (a + y + d))) * (q1 * (n1 - 1) + q5 * (n5 - 1)
      - 1) + (-(2 * sin (x + y) * sin (a + x) * sin (a + y) * sin (2 * a + d))) * q1
      + (-(2 * sin a ^ 2 * sin (a + y) * sin (a + y + d))) * q5 - 0) + (-(sin a * sin (x
      + y) * sin (a + y + d) * sin (y + d) * sin (a + y + d))) * ((-(sin (a - y) * sin (a
      + y))) * (q3 * (n3 - 1) + q5 * (n5 - 1) - 1) + (-(2 * sin a * sin x * sin (x + y) * sin (a
      + y))) * q5 - 0) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    simp only [cos_add, cos_two_mul, sin_add, sin_sub, sin_two_mul]
    linear_combination
        ((2 * sin a * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 2 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 4 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * sin a * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * sin a * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 2 * sin a * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 2 * sin a * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 2 * sin a * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 4 * sin a * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * sin a * sin x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * sin a * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * sin a * sin x ^ 3 * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * sin a * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 2 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 4 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * sin a * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 2 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 2 * sin a * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * sin a * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * sin a * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 2 * sin a * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 2 * sin a * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 4 * sin a * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * sin a * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * sin a * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * sin a * cos x ^ 2 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5)
        + (-2 * sin a * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 2 * sin a * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * sin a * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * sin a * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * sin a * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * sin a * cos x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 2 * sin a ^ 3 * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 3 * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 4 * sin a ^ 3 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * sin a ^ 3 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 3 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 2 * sin a ^ 3 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 4 * sin a ^ 3 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * sin a ^ 3 * sin x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * sin a ^ 3 * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 3 * cos x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * sin a ^ 3 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 4 * sin a ^ 3 * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 3 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * sin a ^ 3 * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5)
        + (-2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 4 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * sin a ^ 3 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * sin a ^ 3 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 2 * sin a ^ 5 * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 5 * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 4 * sin a ^ 5 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * sin a ^ 5 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 5 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 2 * sin a ^ 5 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * sin a ^ 5 * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 5 * cos x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * sin a ^ 5 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 4 * sin a ^ 5 * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 5 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * sin a ^ 5 * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 2 * sin a ^ 5 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 5 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * sin a ^ 5 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 4 * sin a ^ 5 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 5 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * sin a ^ 5 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5)
        + (2 * sin a ^ 5 * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 6 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 2 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 2 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 6 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * sin a ^ 5 * cos x ^ 2 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 2 * sin a ^ 5 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 5 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * sin a ^ 5 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * sin a ^ 5 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * sin a ^ 5 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * sin a ^ 5 * cos x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 8 * cos a * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 4 * cos a * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 8 * cos a * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 8 * cos a * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a * sin x ^ 3 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin x ^ 3 * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 8 * cos a * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5)
        + (4 * cos a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 4 * cos a * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 8 * cos a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * cos a * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 8 * cos a * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 8 * cos a * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a * cos x ^ 2 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a * cos x ^ 2 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 8 * cos a * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a * cos x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin a ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 8 * cos a * sin a ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 4 * cos a * sin a ^ 2 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 8 * cos a * sin a ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a * sin a ^ 2 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 8 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5)
        + (-4 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin a ^ 2 * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 8 * cos a * sin a ^ 2 * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 2 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 4 * cos a * sin a ^ 2 * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 8 * cos a * sin a ^ 2 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * cos a * sin a ^ 2 * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 8 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 8 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 2 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a * sin a ^ 2 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin a ^ 2 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a * sin a ^ 2 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 8 * cos a * sin a ^ 2 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin a ^ 2 * cos x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin a ^ 4 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 8 * cos a * sin a ^ 4 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5)
        + (4 * cos a * sin a ^ 4 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 4 * cos a * sin a ^ 4 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 8 * cos a * sin a ^ 4 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a * sin a ^ 4 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a * sin a ^ 4 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 2 * cos a * sin a ^ 4 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * cos a * sin a ^ 4 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin a ^ 4 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * cos a * sin a ^ 4 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * cos a * sin a ^ 4 * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin a ^ 4 * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 8 * cos a * sin a ^ 4 * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 4 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 4 * cos a * sin a ^ 4 * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 8 * cos a * sin a ^ 4 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * cos a * sin a ^ 4 * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 4 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 4 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 12 * cos a * sin a ^ 4 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 16 * cos a * sin a ^ 4 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 8 * cos a * sin a ^ 4 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 4 * cos a * sin a ^ 4 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 12 * cos a * sin a ^ 4 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * cos a * sin a ^ 4 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y * sin y ^ 5 * sin d ^ 3 * q5
        - 8 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 12 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 6 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 4 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5)
        + (14 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 12 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin a ^ 4 * cos x ^ 2 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a * sin a ^ 4 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a * sin a ^ 4 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin a ^ 4 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a * sin a ^ 4 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 8 * cos a * sin a ^ 4 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin a ^ 4 * cos x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 4 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 2 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 12 * cos a ^ 2 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 14 * cos a ^ 2 * sin a * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 2 * sin a * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a * sin x * cos y ^ 6 * sin d ^ 3 * q5
        - 4 * cos a ^ 2 * sin a * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a * sin x ^ 3 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 12 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 14 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 6 * sin d ^ 3 * q5
        + 4 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 6 * cos d ^ 2 * sin d * q5)
        + (-2 * cos a ^ 2 * sin a * cos x * sin y ^ 6 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a * cos x * cos y * sin y ^ 5 * sin d ^ 3 * q5
        + 4 * cos a ^ 2 * sin a * cos x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 2 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 12 * cos a ^ 2 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 14 * cos a ^ 2 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 2 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a * cos x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 4 * cos a ^ 2 * sin a * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y * sin y ^ 5 * sin d ^ 3 * q5
        - 4 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 12 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 14 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 4 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 12 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 14 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 6 * sin d ^ 3 * q5
        + 4 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a * cos x ^ 3 * cos y * sin y ^ 5 * sin d ^ 3 * q5
        - 4 * cos a ^ 2 * sin a * cos x ^ 3 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5)
        + (4 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 12 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 14 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 4 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 4 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 8 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 10 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 6 * sin d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 8 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 10 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 6 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 6 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x * sin y ^ 6 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x * cos y * sin y ^ 5 * sin d ^ 3 * q5
        + 4 * cos a ^ 2 * sin a ^ 3 * cos x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5)
        + (8 * cos a ^ 2 * sin a ^ 3 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 10 * cos a ^ 2 * sin a ^ 3 * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * sin d ^ 3 * q5
        - 12 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 18 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 12 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 6 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 20 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 10 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * sin y ^ 6 * cos d ^ 2 * sin d * q5
        - 6 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 6 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 10 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 8 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 10 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 6 * sin d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y * sin y ^ 5 * sin d ^ 3 * q5)
        + (-4 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 8 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 10 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 2 * cos a ^ 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 3 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        + 4 * cos a ^ 3 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 12 * cos a ^ 3 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 8 * cos a ^ 3 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 8 * cos a ^ 3 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 16 * cos a ^ 3 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin x ^ 3 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 12 * cos a ^ 3 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 3 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 8 * cos a ^ 3 * sin x ^ 3 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 16 * cos a ^ 3 * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * sin x ^ 3 * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * cos x * sin y ^ 6 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * cos x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * cos x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        + 4 * cos a ^ 3 * cos x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5)
        + (12 * cos a ^ 3 * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 8 * cos a ^ 3 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 8 * cos a ^ 3 * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 16 * cos a ^ 3 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * cos x * sin x ^ 2 * sin y ^ 6 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 12 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 8 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 16 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 12 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 8 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 16 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * cos x ^ 3 * sin y ^ 6 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * cos x ^ 3 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * cos x ^ 3 * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 12 * cos a ^ 3 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 3 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 8 * cos a ^ 3 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5)
        + (16 * cos a ^ 3 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * cos x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 6 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 10 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 8 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * sin x ^ 3 * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x * sin y ^ 6 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * sin a ^ 2 * cos x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5)
        + (-8 * cos a ^ 3 * sin a ^ 2 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * sin y ^ 6 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 16 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 8 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * sin y ^ 6 * cos d ^ 3 * q5
        + 2 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 2 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 2 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 8 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * sin y ^ 6 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5)
        + (8 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 3 * sin a ^ 2 * cos x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 4 * sin a * sin x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        + 2 * cos a ^ 4 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 10 * cos a ^ 4 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 4 * sin a * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 8 * cos a ^ 4 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 10 * cos a ^ 4 * sin a * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * sin x * cos y ^ 6 * sin d ^ 3 * q5
        + 2 * cos a ^ 4 * sin a * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 2 * cos a ^ 4 * sin a * sin x ^ 3 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * sin x ^ 3 * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 10 * cos a ^ 4 * sin a * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 4 * sin a * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 4 * sin a * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 10 * cos a ^ 4 * sin a * sin x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 4 * sin a * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 2 * cos a ^ 4 * sin a * sin x ^ 3 * cos y ^ 6 * sin d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * sin x ^ 3 * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 4 * sin a * cos x * sin y ^ 6 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 4 * sin a * cos x * sin y ^ 6 * cos d ^ 3 * q5
        + 2 * cos a ^ 4 * sin a * cos x * cos y * sin y ^ 5 * sin d ^ 3 * q5
        - 10 * cos a ^ 4 * sin a * cos x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 4 * sin a * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 8 * cos a ^ 4 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 10 * cos a ^ 4 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5)
        + (-2 * cos a ^ 4 * sin a * cos x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 2 * cos a ^ 4 * sin a * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 2 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * sin y ^ 6 * cos d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * cos y * sin y ^ 5 * sin d ^ 3 * q5
        + 10 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 10 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 2 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 2 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 10 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 10 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 2 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 6 * sin d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 2 * cos a ^ 4 * sin a * cos x ^ 3 * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * cos x ^ 3 * sin y ^ 6 * cos d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * cos x ^ 3 * cos y * sin y ^ 5 * sin d ^ 3 * q5
        + 10 * cos a ^ 4 * sin a * cos x ^ 3 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 4 * sin a * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 4 * sin a * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 10 * cos a ^ 4 * sin a * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 4 * sin a * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5)
        + (2 * cos a ^ 4 * sin a * cos x ^ 3 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 2 * cos a ^ 4 * sin a * cos x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 5 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 5 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 5 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 4 * cos a ^ 5 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * cos a ^ 5 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 5 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 5 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 4 * cos a ^ 5 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 8 * cos a ^ 5 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 5 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 5 * sin x ^ 3 * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 5 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * sin x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        + 4 * cos a ^ 5 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * cos a ^ 5 * sin x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 5 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * sin x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a ^ 5 * sin x ^ 3 * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a ^ 5 * sin x ^ 3 * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 5 * sin x ^ 3 * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * cos x * sin y ^ 6 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 5 * cos x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 5 * cos x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 4 * cos a ^ 5 * cos x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 4 * cos a ^ 5 * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 5 * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 5 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 4 * cos a ^ 5 * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5)
        + (8 * cos a ^ 5 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 5 * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 5 * cos x * sin x ^ 2 * sin y ^ 6 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 5 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * cos x * sin x ^ 2 * cos y * sin y ^ 5 * cos d ^ 3 * q5
        + 4 * cos a ^ 5 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * cos a ^ 5 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 5 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * cos x * sin x ^ 2 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a ^ 5 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 8 * cos a ^ 5 * cos x * sin x ^ 2 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 5 * cos x * sin x ^ 2 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 5 * cos x ^ 2 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        + 4 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 5 * cos x ^ 3 * sin y ^ 6 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 5 * cos x ^ 3 * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * cos x ^ 3 * cos y * sin y ^ 5 * cos d ^ 3 * q5
        + 4 * cos a ^ 5 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * cos a ^ 5 * cos x ^ 3 * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 5 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 5 * cos x ^ 3 * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a ^ 5 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5)
        + (-8 * cos a ^ 5 * cos x ^ 3 * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 5 * cos x ^ 3 * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5)) * ha
        +
        ((-2 * sin a * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 2 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 4 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * sin a * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 2 * sin a * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * sin a * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 2 * sin a * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 2 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 4 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 2 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * sin a * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 8 * cos a * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 4 * cos a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 8 * cos a * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 4 * cos a * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 4 * cos a * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 8 * cos a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 4 * cos a * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 6 * cos a ^ 2 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 16 * cos a ^ 2 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5)
        + (-18 * cos a ^ 2 * sin a * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 6 * cos a ^ 2 * sin a * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a * sin x * cos y ^ 6 * sin d ^ 3 * q5
        + 6 * cos a ^ 2 * sin a * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a * cos x * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 2 * sin a * cos x * cos y * sin y ^ 5 * sin d ^ 3 * q5
        - 4 * cos a ^ 2 * sin a * cos x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 6 * cos a ^ 2 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 16 * cos a ^ 2 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 18 * cos a ^ 2 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 6 * cos a ^ 2 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * cos a ^ 2 * sin a * cos x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 6 * cos a ^ 2 * sin a * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 3 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        - 4 * cos a ^ 3 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 20 * cos a ^ 3 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 12 * cos a ^ 3 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 12 * cos a ^ 3 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 24 * cos a ^ 3 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 12 * cos a ^ 3 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 3 * cos x * sin y ^ 6 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 3 * cos x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 3 * cos x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 4 * cos a ^ 3 * cos x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * cos a ^ 3 * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 20 * cos a ^ 3 * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5)
        + (12 * cos a ^ 3 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 12 * cos a ^ 3 * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 24 * cos a ^ 3 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 12 * cos a ^ 3 * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 4 * sin a * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * sin x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 4 * cos a ^ 4 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 14 * cos a ^ 4 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 4 * sin a * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 4 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 20 * cos a ^ 4 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 24 * cos a ^ 4 * sin a * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        - 6 * cos a ^ 4 * sin a * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        + 4 * cos a ^ 4 * sin a * sin x * cos y ^ 6 * sin d ^ 3 * q5
        - 6 * cos a ^ 4 * sin a * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 4 * sin a * cos x * sin y ^ 6 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 4 * sin a * cos x * sin y ^ 6 * cos d ^ 3 * q5
        - 4 * cos a ^ 4 * sin a * cos x * cos y * sin y ^ 5 * sin d ^ 3 * q5
        + 14 * cos a ^ 4 * sin a * cos x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 4 * sin a * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 4 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 20 * cos a ^ 4 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 24 * cos a ^ 4 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 6 * cos a ^ 4 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 4 * cos a ^ 4 * sin a * cos x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 6 * cos a ^ 4 * sin a * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 8 * cos a ^ 5 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        + 16 * cos a ^ 5 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 8 * cos a ^ 5 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        + 8 * cos a ^ 5 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5)
        + (-4 * cos a ^ 5 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        + 16 * cos a ^ 5 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        - 12 * cos a ^ 5 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        + 12 * cos a ^ 5 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        - 24 * cos a ^ 5 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 12 * cos a ^ 5 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        + 8 * cos a ^ 5 * cos x * sin y ^ 6 * cos d ^ 2 * sin d * q5
        + 16 * cos a ^ 5 * cos x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 8 * cos a ^ 5 * cos x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        + 8 * cos a ^ 5 * cos x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 4 * cos a ^ 5 * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        + 16 * cos a ^ 5 * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 12 * cos a ^ 5 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        + 12 * cos a ^ 5 * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        - 24 * cos a ^ 5 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 12 * cos a ^ 5 * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 6 * sin a * sin x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 6 * sin a * sin x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        + 2 * cos a ^ 6 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        - 10 * cos a ^ 6 * sin a * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 6 * sin a * sin x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        - 8 * cos a ^ 6 * sin a * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        - 10 * cos a ^ 6 * sin a * sin x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 6 * sin a * sin x * cos y ^ 5 * sin y * cos d ^ 3 * q5
        - 2 * cos a ^ 6 * sin a * sin x * cos y ^ 6 * sin d ^ 3 * q5
        + 2 * cos a ^ 6 * sin a * sin x * cos y ^ 6 * cos d ^ 2 * sin d * q5
        + 2 * cos a ^ 6 * sin a * cos x * sin y ^ 6 * cos d * sin d ^ 2 * q5
        - 2 * cos a ^ 6 * sin a * cos x * sin y ^ 6 * cos d ^ 3 * q5
        + 2 * cos a ^ 6 * sin a * cos x * cos y * sin y ^ 5 * sin d ^ 3 * q5
        - 10 * cos a ^ 6 * sin a * cos x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5)
        + (-8 * cos a ^ 6 * sin a * cos x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        - 8 * cos a ^ 6 * sin a * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 10 * cos a ^ 6 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 2 * cos a ^ 6 * sin a * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 2 * cos a ^ 6 * sin a * cos x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 2 * cos a ^ 6 * sin a * cos x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 7 * sin x * cos y * sin y ^ 5 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 7 * sin x * cos y ^ 2 * sin y ^ 4 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 7 * sin x * cos y ^ 2 * sin y ^ 4 * cos d ^ 3 * q5
        - 4 * cos a ^ 7 * sin x * cos y ^ 3 * sin y ^ 3 * sin d ^ 3 * q5
        + 4 * cos a ^ 7 * sin x * cos y ^ 3 * sin y ^ 3 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 7 * sin x * cos y ^ 4 * sin y ^ 2 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 7 * sin x * cos y ^ 4 * sin y ^ 2 * cos d ^ 3 * q5
        - 4 * cos a ^ 7 * sin x * cos y ^ 5 * sin y * sin d ^ 3 * q5
        + 8 * cos a ^ 7 * sin x * cos y ^ 5 * sin y * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 7 * sin x * cos y ^ 6 * cos d * sin d ^ 2 * q5
        - 4 * cos a ^ 7 * cos x * sin y ^ 6 * cos d ^ 2 * sin d * q5
        - 8 * cos a ^ 7 * cos x * cos y * sin y ^ 5 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 7 * cos x * cos y * sin y ^ 5 * cos d ^ 3 * q5
        - 4 * cos a ^ 7 * cos x * cos y ^ 2 * sin y ^ 4 * sin d ^ 3 * q5
        + 4 * cos a ^ 7 * cos x * cos y ^ 2 * sin y ^ 4 * cos d ^ 2 * sin d * q5
        - 4 * cos a ^ 7 * cos x * cos y ^ 3 * sin y ^ 3 * cos d * sin d ^ 2 * q5
        + 4 * cos a ^ 7 * cos x * cos y ^ 3 * sin y ^ 3 * cos d ^ 3 * q5
        - 4 * cos a ^ 7 * cos x * cos y ^ 4 * sin y ^ 2 * sin d ^ 3 * q5
        + 8 * cos a ^ 7 * cos x * cos y ^ 4 * sin y ^ 2 * cos d ^ 2 * sin d * q5
        + 4 * cos a ^ 7 * cos x * cos y ^ 5 * sin y * cos d * sin d ^ 2 * q5)) * hx
  linear_combination
      key + (sin (a - y) * sin (a + y) * sin (a + y + d)) * t12 + (-(sin (a - y) * sin (a
      + y) * sin (a + y + d))) * t23 + (sin a * sin (x + y) * sin (a + y + d) * sin (y
      + d) * sin (a - y)) * i5 + (-(sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * sin (a
      + y + d))) * i12

/-- The relation `(Q4)`: the weight `q₄` on the line of the weights (CF19, step 10 (g)). -/
theorem line_q4 (a x y d q1 q2 q3 q4 n1 n2 n3 n4 : ℝ)
    (t12 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q2 * (n2 - 1)
    - 1) - (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))) * q1 = 0)
    (t13 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q3 * (n3 - 1)
    - 1) - (-(2 * sin a * sin x * sin (a + y + d) * (sin y * sin (x + y) * sin (x - d)
    + sin x * sin (a + x + y) * sin (a + y + d)))) * q1 = 0)
    (r2 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q2 - sin a * sin y * sin (a
    + d) * sin (2 * a + d - x) * q1 = 0)
    (r3 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
    - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1 = 0)
    (i8 : sin y * sin (2 * a + d - x) * (q2 * (n2 - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (x
    + y) * sin (a + x + y) * sin (2 * a + x + y + d) * q2 + 2 * sin a ^ 2 * sin y * sin (2 * a + d
    - x) * q4 = 0)
    (i11 : sin (x + y) * sin (a + y) * (q3 * (n3 - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (a
    + x) * sin (a + y + d) * sin (2 * a + y + d) * q3 + 2 * sin a * sin x * sin (a - y) * sin (a
    + y) * q4 = 0)
    :
    sin y * sin (2 * a + d - x) * ((-(2 * sin a * sin y * sin (a + x) * sin (a
    + y))) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q4) - (sin (x + y) * sin (a
    + y) * (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))
    + 2 * sin a * sin x * sin y * sin (x + y) * sin (a + y + d) * sin (x - d)
    + 2 * sin a * sin x ^ 2 * sin (a + x + y) * sin (a + y + d) ^ 2 + 2 * sin a ^ 2 * sin (x
    + y) * sin (a + x + y) * sin (a + d) * sin (2 * a + x + y + d)) - 2 * sin a * sin x * sin (a
    + x) * sin (a + y + d) * sin (2 * a + y + d) * (sin a * sin x * sin (a + x + y)
    + sin y * sin (x + y) ^ 2)) * q1)
      = 0 := by
  have key :
      sin y * sin (2 * a + d - x) * ((-(2 * sin a * sin y * sin (a + x) * sin (a
      + y))) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q4) - (sin (x + y) * sin (a
      + y) * (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))
      + 2 * sin a * sin x * sin y * sin (x + y) * sin (a + y + d) * sin (x - d)
      + 2 * sin a * sin x ^ 2 * sin (a + x + y) * sin (a + y + d) ^ 2 + 2 * sin a ^ 2 * sin (x
      + y) * sin (a + x + y) * sin (a + d) * sin (2 * a + x + y + d)) - 2 * sin a * sin x * sin (a
      + x) * sin (a + y + d) * sin (2 * a + y + d) * (sin a * sin x * sin (a + x + y)
      + sin y * sin (x + y) ^ 2)) * q1) - 0
      = (sin y * sin (x + y) * sin (a + y) * sin (2 * a + d - x)) * (sin a * sin (x + y) * sin (a
      + y + d) * sin (y + d) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1)
      - (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))) * q1 - 0)
      + (-(sin y * sin (x + y) * sin (a + y) * sin (2 * a + d - x))) * (sin a * sin (x
      + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1)
      - (-(2 * sin a * sin x * sin (a + y + d) * (sin y * sin (x + y) * sin (x - d)
      + sin x * sin (a + x + y) * sin (a + y + d)))) * q1 - 0) + (2 * sin a * sin (x
      + y) ^ 2 * sin (a + y) * sin (a + x + y) * sin (2 * a + x + y + d)) * (sin a * sin (x
      + y) * sin (a + y + d) * sin (y + d) * q2 - sin a * sin y * sin (a + d) * sin (2 * a + d
      - x) * q1 - 0) + (-(2 * sin a * sin y * sin (a + x) * sin (a + y + d) * sin (2 * a + y
      + d) * sin (2 * a + d - x))) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * q3
      - sin x * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2) * q1 - 0)
      + (-(sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * sin (x + y) * sin (a
      + y))) * (sin y * sin (2 * a + d - x) * (q2 * (n2 - 1) + q4 * (n4 - 1) - 1)
      + 2 * sin a * sin (x + y) * sin (a + x + y) * sin (2 * a + x + y + d) * q2
      + 2 * sin a ^ 2 * sin y * sin (2 * a + d - x) * q4 - 0) + (sin a * sin (x + y) * sin (a + y
      + d) * sin (y + d) * sin y * sin (2 * a + d - x)) * (sin (x + y) * sin (a + y) * (q3 * (n3
      - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (a + x) * sin (a + y + d) * sin (2 * a + y
      + d) * q3 + 2 * sin a * sin x * sin (a - y) * sin (a + y) * q4 - 0) := by
    simp only [cos_add, cos_two_mul, sin_add, sin_sub, sin_two_mul]
    ring
  linear_combination
      key + (sin y * sin (x + y) * sin (a + y) * sin (2 * a + d - x)) * t12 + (-(sin y * sin (x
      + y) * sin (a + y) * sin (2 * a + d - x))) * t13 + (2 * sin a * sin (x + y) ^ 2 * sin (a
      + y) * sin (a + x + y) * sin (2 * a + x + y + d)) * r2 + (-(2 * sin a * sin y * sin (a
      + x) * sin (a + y + d) * sin (2 * a + y + d) * sin (2 * a + d - x))) * r3
      + (-(sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * sin (x + y) * sin (a + y))) * i8
      + (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * sin y * sin (2 * a + d - x)) * i11

/-- The closing identity `(IQ)`: the coefficient of `u²` is zero (the zero `d₂` of CF19). -/
theorem iq_coeff_uu (a x y : ℝ) :
    (-(2 * sin a * cos a * sin y * sin (x + y) ^ 2)) * sin a * sin (a + y)
    - sin x * sin y * sin (x + y) * sin (x + y - a) * sin a * sin (2 * a + x + y)
    + sin x ^ 2 * sin (x + y - a) * sin (a + x + y) * sin a ^ 2 - sin a * sin (x + y) * sin (x + y
    - a) * sin (a + x + y) * sin x * sin (a + y) + (-(sin a * sin x * sin (a + x
    + y) ^ 2)) * sin y * sin (a + x + y) + sin a * sin x * sin y * sin (x + y) ^ 2 * sin (a + x
    + y) + sin (x + y) ^ 2 * sin (a + x) * sin (a + x + y) * sin y * sin (2 * a)
      = 0 := by
  have ha := sin_sq_add_cos_sq a
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      ((-sin x ^ 4 * sin y ^ 2 + sin x ^ 4 * sin y ^ 4 + sin x ^ 4 * cos y ^ 2 * sin y ^ 2
      + 2 * cos x * sin x ^ 3 * cos y * sin y - 2 * cos x * sin x ^ 3 * cos y * sin y ^ 3
      - 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y - cos x ^ 2 * sin x ^ 2 * cos y ^ 2
      + cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 + cos x ^ 2 * sin x ^ 2 * cos y ^ 4
      - sin a ^ 2 * sin x ^ 4 * sin y ^ 2 + sin a ^ 2 * sin x ^ 4 * sin y ^ 4
      + sin a ^ 2 * sin x ^ 4 * cos y ^ 2 * sin y ^ 2
      + 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y
      - 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 3
      - 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y
      - sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2
      + sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2
      + sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 4
      - 2 * cos a * sin a * sin x ^ 2 * cos y ^ 3 * sin y
      - 4 * cos a * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2
      - 2 * cos a * sin a * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 2
      - 2 * cos a * sin a * cos x ^ 2 * cos y * sin y ^ 3
      - 4 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 3
      + 2 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y
      - 2 * cos a * sin a * cos x ^ 3 * sin x * sin y ^ 4
      + 4 * cos a * sin a * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 2
      + 2 * cos a * sin a * cos x ^ 4 * cos y * sin y ^ 3
      - 2 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 + cos a ^ 2 * sin x ^ 4 * sin y ^ 2
      - cos a ^ 2 * sin x ^ 4 * sin y ^ 4) + (cos a ^ 2 * sin x ^ 4 * cos y ^ 2
      - cos a ^ 2 * sin x ^ 4 * cos y ^ 4 - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y ^ 3
      + 4 * cos a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 3
      - 2 * cos a ^ 2 * cos x ^ 2 * sin y ^ 4 + cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2
      + cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 4
      + cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2
      - cos a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 4
      + 4 * cos a ^ 2 * cos x ^ 3 * sin x * cos y * sin y ^ 3
      + 2 * cos a ^ 2 * cos x ^ 4 * sin y ^ 4)) * ha
      +
      ((-sin y ^ 2 + sin y ^ 4 + cos y ^ 2 * sin y ^ 2 - sin x ^ 2 * sin y ^ 2
      + sin x ^ 2 * sin y ^ 4 + sin x ^ 2 * cos y ^ 2 * sin y ^ 2
      + 2 * cos x * sin x * cos y * sin y - 2 * cos x * sin x * cos y * sin y ^ 3
      - 2 * cos x * sin x * cos y ^ 3 * sin y + cos x ^ 2 * sin y ^ 2 - cos x ^ 2 * sin y ^ 4
      - cos x ^ 2 * cos y ^ 2 + cos x ^ 2 * cos y ^ 4
      + 2 * cos a * sin a * sin x ^ 2 * cos y ^ 3 * sin y
      + 4 * cos a * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2
      + 2 * cos a * sin a * cos x ^ 2 * cos y * sin y ^ 3 + 2 * cos a ^ 2 * sin y ^ 2
      - 2 * cos a ^ 2 * sin y ^ 4 + cos a ^ 2 * cos y ^ 2 - 3 * cos a ^ 2 * cos y ^ 2 * sin y ^ 2
      - cos a ^ 2 * cos y ^ 4 + 2 * cos a ^ 2 * sin x ^ 2 * sin y ^ 2
      - 2 * cos a ^ 2 * sin x ^ 2 * sin y ^ 4 + cos a ^ 2 * sin x ^ 2 * cos y ^ 2
      - cos a ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 - cos a ^ 2 * sin x ^ 2 * cos y ^ 4
      - 2 * cos a ^ 2 * cos x * sin x * cos y * sin y
      + 6 * cos a ^ 2 * cos x * sin x * cos y * sin y ^ 3
      + 2 * cos a ^ 2 * cos x * sin x * cos y ^ 3 * sin y - cos a ^ 2 * cos x ^ 2 * sin y ^ 2)
      + (3 * cos a ^ 2 * cos x ^ 2 * sin y ^ 4 + cos a ^ 2 * cos x ^ 2 * cos y ^ 2
      - cos a ^ 2 * cos x ^ 2 * cos y ^ 4 - 2 * cos a ^ 3 * sin a * sin x ^ 2 * cos y ^ 3 * sin y
      - 4 * cos a ^ 3 * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2
      - 2 * cos a ^ 3 * sin a * cos x ^ 2 * cos y * sin y ^ 3 - cos a ^ 4 * sin y ^ 2
      + cos a ^ 4 * sin y ^ 4 - cos a ^ 4 * cos y ^ 2 + 2 * cos a ^ 4 * cos y ^ 2 * sin y ^ 2
      + cos a ^ 4 * cos y ^ 4 - cos a ^ 4 * sin x ^ 2 * sin y ^ 2
      + cos a ^ 4 * sin x ^ 2 * sin y ^ 4 - cos a ^ 4 * sin x ^ 2 * cos y ^ 2
      + cos a ^ 4 * sin x ^ 2 * cos y ^ 4 - 4 * cos a ^ 4 * cos x * sin x * cos y * sin y ^ 3
      - 2 * cos a ^ 4 * cos x ^ 2 * sin y ^ 4)) * hx
      +
      (sin y ^ 2 - 2 * cos x * sin x * cos y * sin y - 2 * cos x ^ 2 * sin y ^ 2
      + cos x ^ 2 * cos y ^ 2 + 2 * cos x ^ 3 * sin x * cos y * sin y + cos x ^ 4 * sin y ^ 2
      - cos x ^ 4 * cos y ^ 2 - 2 * cos a ^ 2 * sin y ^ 2 - cos a ^ 2 * cos y ^ 2
      + 2 * cos a ^ 2 * cos x * sin x * cos y * sin y + 3 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2
      - 2 * cos a ^ 2 * cos x ^ 3 * sin x * cos y * sin y - cos a ^ 2 * cos x ^ 4 * sin y ^ 2
      + cos a ^ 2 * cos x ^ 4 * cos y ^ 2 + cos a ^ 4 * sin y ^ 2 + cos a ^ 4 * cos y ^ 2
      - cos a ^ 4 * cos x ^ 2 * sin y ^ 2 - cos a ^ 4 * cos x ^ 2 * cos y ^ 2) * hy

/-- The closing identity `(IQ)`: the coefficient of `v²` is zero (the zero `d₁` of CF19). -/
theorem iq_coeff_vv (a x y : ℝ) :
    -(sin a * sin (x + y) * sin (x + y - a) * sin (a + x + y) * sin y * sin (a + x))
    - (-(sin a * sin x * sin (a + x + y) ^ 2)) * sin (a - y) * sin (x + y)
    + sin a * sin x * sin y * sin (x + y) ^ 2 * sin (a + x + y) - sin (x + y) ^ 2 * sin (a
    + x) * sin (a + x + y) * sin a * sin (a - y)
      = 0 := by
  have ha := sin_sq_add_cos_sq a
  simp only [cos_add, sin_add, sin_sub]
  linear_combination
      (sin a ^ 2 * sin x ^ 4 * cos y ^ 2 * sin y ^ 2
      + 2 * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 3
      - sin a ^ 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y
      + sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 4
      - 2 * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2
      - sin a ^ 2 * cos x ^ 3 * sin x * cos y * sin y ^ 3
      - cos a * sin a * sin x ^ 4 * cos y ^ 3 * sin y
      - 3 * cos a * sin a * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 2
      - 3 * cos a * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 3
      - cos a * sin a * cos x ^ 3 * sin x * sin y ^ 4) * ha

/-- The closing identity `(IQ)`: the coefficient of `u v` is zero. -/
theorem iq_coeff_uv (a x y : ℝ) :
    -((-(2 * sin a * cos a * sin y * sin (x + y) ^ 2)) * sin a * sin y) + sin x * sin y * sin (x
    + y) * sin (x + y - a) * sin a * sin (a + x + y) + sin a * sin (x + y) * sin (x + y
    - a) * sin (a + x + y) * (sin (a + x) * sin (a + y) + sin x * sin y) + (-(sin (x + y
    - a) * sin (a + x) * (sin (x + y) * sin (a + x) + sin x * sin (a + x + y)))) * sin a ^ 2
    + (-(sin a * sin x * sin (a + x + y) ^ 2)) * (sin (a - y) * sin (a + x + y) - sin y * sin (x
    + y)) - 2 * cos a * (sin a * sin x * sin y * sin (x + y) ^ 2 * sin (a + x + y)) + sin (x
    + y) ^ 2 * sin (a + x) * sin (a + x + y) * (sin (a - y) * sin (2 * a) - sin a * sin y)
      = 0 := by
  have ha := sin_sq_add_cos_sq a
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, sin_add, sin_sub, sin_two_mul]
  linear_combination
      ((sin a * cos x * sin x ^ 3 * sin y ^ 2 - sin a * cos x * sin x ^ 3 * sin y ^ 4
      - sin a * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 2
      - 3 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y
      + 3 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 3
      + 3 * sin a * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y
      - sin a * cos x ^ 3 * sin x * sin y ^ 2 + sin a * cos x ^ 3 * sin x * sin y ^ 4
      + 2 * sin a * cos x ^ 3 * sin x * cos y ^ 2
      - sin a * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 2
      - 2 * sin a * cos x ^ 3 * sin x * cos y ^ 4 + sin a * cos x ^ 4 * cos y * sin y
      - sin a * cos x ^ 4 * cos y * sin y ^ 3 - sin a * cos x ^ 4 * cos y ^ 3 * sin y
      + sin a ^ 3 * sin x ^ 4 * cos y * sin y ^ 3 + sin a ^ 3 * cos x * sin x ^ 3 * sin y ^ 2
      - 4 * sin a ^ 3 * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 2
      - 3 * sin a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y * sin y
      - sin a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 3
      + 5 * sin a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y
      - sin a ^ 3 * cos x ^ 3 * sin x * sin y ^ 2 + 2 * sin a ^ 3 * cos x ^ 3 * sin x * cos y ^ 2
      + 2 * sin a ^ 3 * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 2
      - 2 * sin a ^ 3 * cos x ^ 3 * sin x * cos y ^ 4 + sin a ^ 3 * cos x ^ 4 * cos y * sin y
      - sin a ^ 3 * cos x ^ 4 * cos y ^ 3 * sin y + 2 * cos a * sin x ^ 2 * cos y ^ 2 * sin y ^ 2
      + cos a * sin x ^ 4 * sin y ^ 2 - cos a * sin x ^ 4 * sin y ^ 4
      - 3 * cos a * sin x ^ 4 * cos y ^ 2 * sin y ^ 2)
      + (4 * cos a * cos x * sin x * cos y * sin y ^ 3
      - 4 * cos a * cos x * sin x ^ 3 * cos y * sin y
      + 4 * cos a * cos x * sin x ^ 3 * cos y ^ 3 * sin y + 2 * cos a * cos x ^ 2 * sin y ^ 4
      - 2 * cos a * cos x ^ 2 * sin x ^ 2 * sin y ^ 2
      + 2 * cos a * cos x ^ 2 * sin x ^ 2 * cos y ^ 2
      - 2 * cos a * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2
      - 2 * cos a * cos x ^ 2 * sin x ^ 2 * cos y ^ 4
      - 4 * cos a * cos x ^ 3 * sin x * cos y * sin y ^ 3 - cos a * cos x ^ 4 * sin y ^ 2
      - cos a * cos x ^ 4 * sin y ^ 4 + cos a * cos x ^ 4 * cos y ^ 2 * sin y ^ 2
      + cos a * sin a ^ 2 * sin x ^ 4 * sin y ^ 2 - cos a * sin a ^ 2 * sin x ^ 4 * sin y ^ 4
      - 4 * cos a * sin a ^ 2 * sin x ^ 4 * cos y ^ 2 * sin y ^ 2
      - 4 * cos a * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y
      - 2 * cos a * sin a ^ 2 * cos x * sin x ^ 3 * cos y * sin y ^ 3
      + 6 * cos a * sin a ^ 2 * cos x * sin x ^ 3 * cos y ^ 3 * sin y
      - 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2
      - cos a * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * sin y ^ 4
      + 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2
      + 3 * cos a * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2
      - 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x ^ 2 * cos y ^ 4
      - cos a * sin a ^ 2 * cos x ^ 4 * sin y ^ 2
      + cos a * sin a ^ 2 * cos x ^ 4 * cos y ^ 2 * sin y ^ 2
      - cos a ^ 2 * sin a * sin x ^ 4 * cos y * sin y
      + cos a ^ 2 * sin a * sin x ^ 4 * cos y * sin y ^ 3
      + cos a ^ 2 * sin a * sin x ^ 4 * cos y ^ 3 * sin y
      - 2 * cos a ^ 2 * sin a * cos x * sin x ^ 3 * sin y ^ 2
      + 2 * cos a ^ 2 * sin a * cos x * sin x ^ 3 * sin y ^ 4)
      + (-2 * cos a ^ 2 * sin a * cos x * sin x ^ 3 * cos y ^ 2
      + 4 * cos a ^ 2 * sin a * cos x * sin x ^ 3 * cos y ^ 2 * sin y ^ 2
      + 2 * cos a ^ 2 * sin a * cos x * sin x ^ 3 * cos y ^ 4
      - 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y
      + 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y * sin y ^ 3
      + 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x ^ 2 * cos y ^ 3 * sin y
      - 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * sin y ^ 2
      + 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * sin y ^ 4
      - 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * cos y ^ 2
      + 4 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * cos y ^ 2 * sin y ^ 2
      + 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * cos y ^ 4
      - cos a ^ 2 * sin a * cos x ^ 4 * cos y * sin y
      + cos a ^ 2 * sin a * cos x ^ 4 * cos y * sin y ^ 3
      + cos a ^ 2 * sin a * cos x ^ 4 * cos y ^ 3 * sin y - cos a ^ 3 * sin x ^ 4 * sin y ^ 2
      + cos a ^ 3 * sin x ^ 4 * sin y ^ 4 - 2 * cos a ^ 3 * sin x ^ 4 * cos y ^ 2
      + 3 * cos a ^ 3 * sin x ^ 4 * cos y ^ 2 * sin y ^ 2 + 2 * cos a ^ 3 * sin x ^ 4 * cos y ^ 4
      - 2 * cos a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2
      + 2 * cos a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2
      + 2 * cos a ^ 3 * cos x ^ 2 * sin x ^ 2 * cos y ^ 4 + cos a ^ 3 * cos x ^ 4 * sin y ^ 2
      - cos a ^ 3 * cos x ^ 4 * sin y ^ 4 - cos a ^ 3 * cos x ^ 4 * cos y ^ 2 * sin y ^ 2)) * ha
      +
      ((sin a * cos x * sin x * sin y ^ 2 - sin a * cos x * sin x * sin y ^ 4
      - sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2 - 3 * sin a * cos x ^ 2 * cos y * sin y
      + 3 * sin a * cos x ^ 2 * cos y * sin y ^ 3 + 3 * sin a * cos x ^ 2 * cos y ^ 3 * sin y
      + cos a * sin y ^ 2 - cos a * sin y ^ 4 - cos a * cos y ^ 2 * sin y ^ 2
      + cos a * sin x ^ 2 * sin y ^ 2 - cos a * sin x ^ 2 * sin y ^ 4
      - 3 * cos a * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 - 4 * cos a * cos x * sin x * cos y * sin y
      + 4 * cos a * cos x * sin x * cos y ^ 3 * sin y - 3 * cos a * cos x ^ 2 * sin y ^ 2
      + cos a * cos x ^ 2 * sin y ^ 4 + 2 * cos a * cos x ^ 2 * cos y ^ 2
      + cos a * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 - 2 * cos a * cos x ^ 2 * cos y ^ 4
      - cos a ^ 2 * sin a * cos y * sin y + cos a ^ 2 * sin a * cos y * sin y ^ 3
      + cos a ^ 2 * sin a * cos y ^ 3 * sin y - cos a ^ 2 * sin a * sin x ^ 2 * cos y * sin y
      + cos a ^ 2 * sin a * sin x ^ 2 * cos y * sin y ^ 3
      + cos a ^ 2 * sin a * sin x ^ 2 * cos y ^ 3 * sin y
      - 3 * cos a ^ 2 * sin a * cos x * sin x * sin y ^ 2
      + 3 * cos a ^ 2 * sin a * cos x * sin x * sin y ^ 4
      - 2 * cos a ^ 2 * sin a * cos x * sin x * cos y ^ 2
      + 5 * cos a ^ 2 * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2
      + 2 * cos a ^ 2 * sin a * cos x * sin x * cos y ^ 4)
      + (2 * cos a ^ 2 * sin a * cos x ^ 2 * cos y * sin y
      - 2 * cos a ^ 2 * sin a * cos x ^ 2 * cos y * sin y ^ 3
      - 2 * cos a ^ 2 * sin a * cos x ^ 2 * cos y ^ 3 * sin y - 2 * cos a ^ 3 * sin y ^ 2
      + 2 * cos a ^ 3 * sin y ^ 4 - 2 * cos a ^ 3 * cos y ^ 2
      + 4 * cos a ^ 3 * cos y ^ 2 * sin y ^ 2 + 2 * cos a ^ 3 * cos y ^ 4
      - 2 * cos a ^ 3 * sin x ^ 2 * sin y ^ 2 + 2 * cos a ^ 3 * sin x ^ 2 * sin y ^ 4
      - 2 * cos a ^ 3 * sin x ^ 2 * cos y ^ 2 + 6 * cos a ^ 3 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2
      + 2 * cos a ^ 3 * sin x ^ 2 * cos y ^ 4 + 4 * cos a ^ 3 * cos x * sin x * cos y * sin y
      - 4 * cos a ^ 3 * cos x * sin x * cos y ^ 3 * sin y + 4 * cos a ^ 3 * cos x ^ 2 * sin y ^ 2
      - 2 * cos a ^ 3 * cos x ^ 2 * sin y ^ 4 - 2 * cos a ^ 3 * cos x ^ 2 * cos y ^ 2
      - 2 * cos a ^ 3 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 + 2 * cos a ^ 3 * cos x ^ 2 * cos y ^ 4
      + cos a ^ 4 * sin a * cos y * sin y - cos a ^ 4 * sin a * cos y * sin y ^ 3
      - cos a ^ 4 * sin a * cos y ^ 3 * sin y + cos a ^ 4 * sin a * sin x ^ 2 * cos y * sin y
      - cos a ^ 4 * sin a * sin x ^ 2 * cos y * sin y ^ 3
      - cos a ^ 4 * sin a * sin x ^ 2 * cos y ^ 3 * sin y
      + 2 * cos a ^ 4 * sin a * cos x * sin x * sin y ^ 2
      - 2 * cos a ^ 4 * sin a * cos x * sin x * sin y ^ 4
      + 2 * cos a ^ 4 * sin a * cos x * sin x * cos y ^ 2
      - 4 * cos a ^ 4 * sin a * cos x * sin x * cos y ^ 2 * sin y ^ 2)
      + (-2 * cos a ^ 4 * sin a * cos x * sin x * cos y ^ 4
      + cos a ^ 4 * sin a * cos x ^ 2 * cos y * sin y
      - cos a ^ 4 * sin a * cos x ^ 2 * cos y * sin y ^ 3
      - cos a ^ 4 * sin a * cos x ^ 2 * cos y ^ 3 * sin y + cos a ^ 5 * sin y ^ 2
      - cos a ^ 5 * sin y ^ 4 + 2 * cos a ^ 5 * cos y ^ 2 - 3 * cos a ^ 5 * cos y ^ 2 * sin y ^ 2
      - 2 * cos a ^ 5 * cos y ^ 4 + cos a ^ 5 * sin x ^ 2 * sin y ^ 2
      - cos a ^ 5 * sin x ^ 2 * sin y ^ 4 + 2 * cos a ^ 5 * sin x ^ 2 * cos y ^ 2
      - 3 * cos a ^ 5 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 - 2 * cos a ^ 5 * sin x ^ 2 * cos y ^ 4
      - cos a ^ 5 * cos x ^ 2 * sin y ^ 2 + cos a ^ 5 * cos x ^ 2 * sin y ^ 4
      + cos a ^ 5 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2)) * hx
      +
      ((-sin a * cos x * sin x * sin y ^ 2 + 3 * sin a * cos x ^ 2 * cos y * sin y
      + 2 * sin a * cos x ^ 3 * sin x * sin y ^ 2 - 2 * sin a * cos x ^ 3 * sin x * cos y ^ 2
      - 4 * sin a * cos x ^ 4 * cos y * sin y - cos a * sin y ^ 2
      + 4 * cos a * cos x * sin x * cos y * sin y + 4 * cos a * cos x ^ 2 * sin y ^ 2
      - 2 * cos a * cos x ^ 2 * cos y ^ 2 - 4 * cos a * cos x ^ 3 * sin x * cos y * sin y
      - 2 * cos a * cos x ^ 4 * sin y ^ 2 + 2 * cos a * cos x ^ 4 * cos y ^ 2
      + cos a ^ 2 * sin a * cos y * sin y + 3 * cos a ^ 2 * sin a * cos x * sin x * sin y ^ 2
      + 2 * cos a ^ 2 * sin a * cos x * sin x * cos y ^ 2
      - 3 * cos a ^ 2 * sin a * cos x ^ 2 * cos y * sin y
      - 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * sin y ^ 2
      + 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin x * cos y ^ 2
      + 4 * cos a ^ 2 * sin a * cos x ^ 4 * cos y * sin y + 2 * cos a ^ 3 * sin y ^ 2
      + 2 * cos a ^ 3 * cos y ^ 2 - 4 * cos a ^ 3 * cos x * sin x * cos y * sin y
      - 6 * cos a ^ 3 * cos x ^ 2 * sin y ^ 2 + 4 * cos a ^ 3 * cos x ^ 3 * sin x * cos y * sin y
      + 2 * cos a ^ 3 * cos x ^ 4 * sin y ^ 2 - 2 * cos a ^ 3 * cos x ^ 4 * cos y ^ 2
      - cos a ^ 4 * sin a * cos y * sin y - 2 * cos a ^ 4 * sin a * cos x * sin x * sin y ^ 2
      - 2 * cos a ^ 4 * sin a * cos x * sin x * cos y ^ 2 - cos a ^ 5 * sin y ^ 2)
      + (-2 * cos a ^ 5 * cos y ^ 2 + 2 * cos a ^ 5 * cos x ^ 2 * sin y ^ 2
      + 2 * cos a ^ 5 * cos x ^ 2 * cos y ^ 2)) * hy

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_ad (a _x y d : ℝ) :
    sin a * sin (a + d)
      = sin (a + y) * sin (a + y + d) - sin y * sin (2 * a + y + d) := by
  have ha := sin_sq_add_cos_sq a
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_two_mul, sin_add, sin_two_mul]
  linear_combination
      (cos d + cos y * sin y * sin d - cos y ^ 2 * cos d) * ha
      +
      (-cos d - cos a * sin a * sin d + cos a ^ 2 * cos d) * hy

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_xd (a x y d : ℝ) :
    sin a * sin (x - d)
      = sin (a + x + y) * sin (2 * a + y + d) - sin (2 * a + x + y) * sin (a + y + d) := by
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (-sin a * sin x * cos d + sin a * cos x * sin d) * hy

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_2azd (a x y d : ℝ) :
    sin a * sin (2 * a + x + y + d)
      = sin (a + x) * sin (2 * a + y + d) - sin x * sin (a + y + d) := by
  have ha := sin_sq_add_cos_sq a
  simp only [cos_add, cos_two_mul, sin_add, sin_two_mul]
  linear_combination
      (-2 * cos a * sin x * sin y * cos d - 2 * cos a * sin x * cos y * sin d) * ha

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_2ad (a _x y d : ℝ) :
    sin a * sin (2 * a + d)
      = sin (a - y) * sin (2 * a + y + d) + sin y * sin (a + y + d) := by
  have ha := sin_sq_add_cos_sq a
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (2 * cos a * cos d + 2 * cos a * cos y * sin y * sin d - 2 * cos a * cos y ^ 2 * cos d) * ha
      +
      (sin a * sin d - 2 * cos a * cos d - 2 * cos a ^ 2 * sin a * sin d
      + 2 * cos a ^ 3 * cos d) * hy

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_axd (a x y d : ℝ) :
    sin a * sin (a + d - x)
      = sin (a + x + y) * sin (a + y + d) - sin (x + y) * sin (2 * a + y + d) := by
  have ha := sin_sq_add_cos_sq a
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (sin x * sin d - sin x * sin y ^ 2 * sin d + sin x * cos y * sin y * cos d + cos x * cos d
      + cos x * cos y * sin y * sin d - cos x * cos y ^ 2 * cos d) * ha
      +
      (-sin x * sin d - cos x * cos d + cos a * sin a * sin x * cos d
      - cos a * sin a * cos x * sin d + cos a ^ 2 * sin x * sin d
      + cos a ^ 2 * cos x * cos d) * hy

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_yd (a _x y d : ℝ) :
    sin a * sin (y + d)
      = sin (2 * a) * sin (a + y + d) - sin a * sin (2 * a + y + d) := by
  simp only [cos_add, cos_two_mul, sin_add, sin_two_mul]
  ring

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_unit (a _x y d : ℝ) :
    sin a ^ 2
      = sin (a + y + d) ^ 2 + sin (2 * a + y + d) ^ 2 - 2 * cos a * sin (a + y + d) * sin (2 * a
      + y + d) := by
  have ha := sin_sq_add_cos_sq a
  have hy := sin_sq_add_cos_sq y
  have hd := sin_sq_add_cos_sq d
  simp only [cos_add, cos_two_mul, sin_add, sin_two_mul]
  linear_combination
      (1 - sin y ^ 2 * sin d ^ 2 + 2 * cos y * sin y * cos d * sin d - cos y ^ 2 * cos d ^ 2) * ha
      +
      (-sin d ^ 2 - cos d ^ 2 + cos a ^ 2 * sin d ^ 2 + cos a ^ 2 * cos d ^ 2) * hy
      +
      (-1 + cos a ^ 2) * hd

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_k1 (a x y : ℝ) :
    sin (a + x) * sin (a + y)
      = sin x * sin y + sin a * sin (a + x + y) := by
  have ha := sin_sq_add_cos_sq a
  simp only [cos_add, sin_add]
  linear_combination
      (sin x * sin y) * ha

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_k7 (a x y : ℝ) :
    sin (x + y) * sin (a + y)
      = sin a * sin x + sin y * sin (a + x + y) := by
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, sin_add]
  linear_combination
      (sin a * sin x) * hy

/-- A product formula of the closing identity `(IQ)`: the sines of the angles with `d` in the basis `u = sin (a + y + d)`, `v = sin (2a + y + d)`, or a formula in `a, x, y`. -/
theorem form_k10 (a x y : ℝ) :
    sin (x + y - a) + sin (a + x + y)
      = 2 * sin (x + y) * cos a := by
  simp only [cos_add, sin_add, sin_sub]
  ring

/-- **THE CLOSING IDENTITY `(IQ)` (CF19, step 10 (i)), times `sin a ^ 2`.**  The Lean proof has no
frequency step: the sines of the angles with `d` are in the basis `u = sin (a + y + d)`,
`v = sin (2a + y + d)`, and the three coefficients of `u²`, `u v`, `v²` are zero. -/
theorem closing_identity (a x y d : ℝ) :
    sin a ^ 2 * (sin (x + y - a) * (sin (x + y) * sin (a + y) * (-(2 * sin a ^ 2 * sin y * sin (x
    + y) * sin (a + d) * sin (a + y + d)) + 2 * sin a * sin x * sin y * sin (x + y) * sin (a + y
    + d) * sin (x - d) + 2 * sin a * sin x ^ 2 * sin (a + x + y) * sin (a + y + d) ^ 2
    + 2 * sin a ^ 2 * sin (x + y) * sin (a + x + y) * sin (a + d) * sin (2 * a + x + y + d))
    - 2 * sin a * sin x * sin (a + x) * sin (a + y + d) * sin (2 * a + y
    + d) * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2)) + 2 * sin a * sin (x
    + y) * sin (a + y) * sin (a + x + y) * (-(sin a * sin y * sin (x + y) * sin (a + d) * sin (a
    + y + d)) - sin a * sin x * sin (a + x + y) * sin (2 * a + d) * sin (a + d - x)
    + sin a * sin x * sin y * sin (x + y) ^ 2 + sin (x + y) ^ 2 * sin (a + x) * sin (2 * a
    + d) * sin (y + d)))
      = sin a ^ 2 * (2 * sin a * sin (a + x) * sin (x + y - a) * sin (a + x + y) * sin (2 * a + y
      + d) * sin (a + y + d) * (sin a * sin (x + y) ^ 2 + sin x * sin y * sin (a + x + y))) := by
  linear_combination
      (2 * sin a * sin (x + y) * sin (a + y) * ((-(2 * sin a * cos a * sin y * sin (x
      + y) ^ 2)) * sin a * sin (a + y + d) + sin a * sin (x + y) * sin (x + y - a) * sin (a + x
      + y) * sin a * sin (2 * a + x + y + d))) * (form_ad a x y d) + (2 * sin a * sin (x
      + y) * sin (a + y) * (sin x * sin y * sin (x + y) * sin (x + y - a) * sin a * sin (a + y
      + d))) * (form_xd a x y d) + (2 * sin a * sin (x + y) * sin (a + y) * (sin a * sin (x
      + y) * sin (x + y - a) * sin (a + x + y) * (sin (a + y) * sin (a + y + d)
      - sin y * sin (2 * a + y + d)))) * (form_2azd a x y d) + (2 * sin a * sin (x + y) * sin (a
      + y) * ((-(sin a * sin x * sin (a + x + y) ^ 2)) * sin a * sin (a + d - x) + sin (x
      + y) ^ 2 * sin (a + x) * sin (a + x + y) * sin a * sin (y + d))) * (form_2ad a x y d)
      + (2 * sin a * sin (x + y) * sin (a + y) * ((-(sin a * sin x * sin (a + x
      + y) ^ 2)) * (sin (a - y) * sin (2 * a + y + d) + sin y * sin (a + y
      + d)))) * (form_axd a x y d) + (2 * sin a * sin (x + y) * sin (a + y) * (sin (x
      + y) ^ 2 * sin (a + x) * sin (a + x + y) * (sin (a - y) * sin (2 * a + y + d)
      + sin y * sin (a + y + d)))) * (form_yd a x y d) + (2 * sin a * sin (x + y) * sin (a
      + y) * (sin a * sin x * sin y * sin (x + y) ^ 2 * sin (a + x + y))) * (form_unit a x y d)
      + (2 * sin a * sin (x + y) * sin (a + y) * sin (a + y + d) ^ 2) * (iq_coeff_uu a x y)
      + (2 * sin a * sin (x + y) * sin (a + y) * (sin (a + y + d) * sin (2 * a + y
      + d))) * (iq_coeff_uv a x y) + (2 * sin a * sin (x + y) * sin (a + y) * sin (2 * a + y
      + d) ^ 2) * (iq_coeff_vv a x y) + (-(2 * sin a ^ 4 * sin y * sin (x + y) ^ 2 * sin (a
      + y) * sin (a + d) * sin (a + y + d))) * (form_k10 a x y) + (2 * sin a ^ 3 * sin (x + y
      - a) * sin (a + x) * sin (a + y + d) * sin (2 * a + y + d) * sin (x
      + y) ^ 2) * (form_k1 a x y) + (2 * sin a ^ 3 * sin (x + y - a) * sin (a + x) * sin (a + y
      + d) * sin (2 * a + y + d) * (sin x * sin (a + x + y))) * (form_k7 a x y)

/-- The pair sum of `4, 5` on the line of the weights, from the closing identity `(IQ)` (CF19, step 10 (h)). -/
theorem line_p45 (a x y d q1 q4 q5 n4 n5 : ℝ)
    (r4 : (-(2 * sin a * sin y * sin (a + x) * sin (a + y))) * (sin a * sin (x + y) * sin (a + y
    + d) * sin (y + d) * q4) - (sin (x + y) * sin (a + y) * (-(2 * sin a ^ 2 * sin y * sin (x
    + y) * sin (a + d) * sin (a + y + d)) + 2 * sin a * sin x * sin y * sin (x + y) * sin (a + y
    + d) * sin (x - d) + 2 * sin a * sin x ^ 2 * sin (a + x + y) * sin (a + y + d) ^ 2
    + 2 * sin a ^ 2 * sin (x + y) * sin (a + x + y) * sin (a + d) * sin (2 * a + x + y + d))
    - 2 * sin a * sin x * sin (a + x) * sin (a + y + d) * sin (2 * a + y
    + d) * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2)) * q1 = 0)
    (r5 : sin (a + x) * sin (x + y - a) * (sin a * sin (x + y) * sin (a + y + d) * sin (y
    + d) * q5) - sin (a - y) * (-(sin a * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))
    - sin a * sin x * sin (a + x + y) * sin (2 * a + d) * sin (a + d - x)
    + sin a * sin x * sin y * sin (x + y) ^ 2 + sin (x + y) ^ 2 * sin (a + x) * sin (2 * a
    + d) * sin (y + d)) * q1 = 0)
    (i14 : (-(sin (a - y) * sin (2 * a + y + d))) * (q4 * (n4 - 1) + q5 * (n5 - 1) - 1)
    + 2 * sin a * sin y * sin (a + d) * sin (a - y) * q4 + (-(2 * sin a * sin (x + y) * sin (a
    + d) * sin (a + x + y))) * q5 = 0)
    (hIQ : sin (x + y - a) * (sin (x + y) * sin (a + y) * (-(2 * sin a ^ 2 * sin y * sin (x
    + y) * sin (a + d) * sin (a + y + d)) + 2 * sin a * sin x * sin y * sin (x + y) * sin (a + y
    + d) * sin (x - d) + 2 * sin a * sin x ^ 2 * sin (a + x + y) * sin (a + y + d) ^ 2
    + 2 * sin a ^ 2 * sin (x + y) * sin (a + x + y) * sin (a + d) * sin (2 * a + x + y + d))
    - 2 * sin a * sin x * sin (a + x) * sin (a + y + d) * sin (2 * a + y
    + d) * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2)) + 2 * sin a * sin (x
    + y) * sin (a + y) * sin (a + x + y) * (-(sin a * sin y * sin (x + y) * sin (a + d) * sin (a
    + y + d)) - sin a * sin x * sin (a + x + y) * sin (2 * a + d) * sin (a + d - x)
    + sin a * sin x * sin y * sin (x + y) ^ 2 + sin (x + y) ^ 2 * sin (a + x) * sin (2 * a
    + d) * sin (y + d)) = 2 * sin a * sin (a + x) * sin (x + y - a) * sin (a + x + y) * sin (2 * a
    + y + d) * sin (a + y + d) * (sin a * sin (x + y) ^ 2 + sin x * sin y * sin (a + x + y)))
    :
    sin (a - y) * sin (2 * a + y + d) * sin (a + x) * sin (x + y - a) * (sin (a
    + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d)) * (q4 * (n4 - 1) + q5 * (n5 - 1)
    - 1) - (-(2 * sin a * sin (a + d) * sin (a + y + d) * sin (a + x + y) * (sin a * sin (x
    + y) ^ 2 + sin x * sin y * sin (a + x + y)))) * q1)
      = 0 := by
  linear_combination
      (-(sin (a + d) * sin (a - y) * sin (x + y - a))) * r4 + (-(2 * sin a * sin (x + y) * sin (a
      + d) * sin (a + x + y) * sin (a + y))) * r5 + (-(sin a * sin (x + y) * sin (a + y
      + d) * sin (y + d) * sin (a + x) * sin (a + y) * sin (x + y - a))) * i14 + (-(sin (a
      + d) * sin (a - y) * q1)) * hIQ

/-- The weight total on the line of the weights: `q̂₁ (W - 3) = -Q₀ q₁` (CF19, step 10 (j)). -/
theorem line_total (a x y d q1 q2 q3 q4 q5 q6 n1 n2 n3 n4 n5 n6 : ℝ)
    (t12 : sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q2 * (n2 - 1)
    - 1) - (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y + d))) * q1 = 0)
    (t36 : sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d)) * (q3 * (n3 - 1)
    + q6 * (n6 - 1) - 1) - (-(2 * sin a * sin x * sin (a + d) * sin (a + y
    + d) * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2))) * q1 = 0)
    (t45 : sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d)) * (q4 * (n4 - 1)
    + q5 * (n5 - 1) - 1) - (-(2 * sin a * sin (a + d) * sin (a + y + d) * sin (a + x
    + y) * (sin a * sin (x + y) ^ 2 + sin x * sin y * sin (a + x + y)))) * q1 = 0)
    :
    sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1) + q2 * (n2
    - 1) + q3 * (n3 - 1) + q4 * (n4 - 1) + q5 * (n5 - 1) + q6 * (n6 - 1) - 3) + 4 * sin a * sin (x
    + y) ^ 2 * sin (a + d) * sin (a + y + d) * sin (a + x) * q1)
      = 0 := by
  have key :
      sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1)
      + q2 * (n2 - 1) + q3 * (n3 - 1) + q4 * (n4 - 1) + q5 * (n5 - 1) + q6 * (n6 - 1) - 3)
      + 4 * sin a * sin (x + y) ^ 2 * sin (a + d) * sin (a + y + d) * sin (a + x) * q1) - 0
      = (sin (a + y)) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d) * (q1 * (n1 - 1)
      + q2 * (n2 - 1) - 1) - (-(2 * sin a ^ 2 * sin y * sin (x + y) * sin (a + d) * sin (a + y
      + d))) * q1 - 0) + (1) * (sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y
      + d)) * (q3 * (n3 - 1) + q6 * (n6 - 1) - 1) - (-(2 * sin a * sin x * sin (a + d) * sin (a
      + y + d) * (sin a * sin x * sin (a + x + y) + sin y * sin (x + y) ^ 2))) * q1 - 0)
      + (1) * (sin (a + y) * (sin a * sin (x + y) * sin (a + y + d) * sin (y + d)) * (q4 * (n4
      - 1) + q5 * (n5 - 1) - 1) - (-(2 * sin a * sin (a + d) * sin (a + y + d) * sin (a + x
      + y) * (sin a * sin (x + y) ^ 2 + sin x * sin y * sin (a + x + y)))) * q1 - 0) := by
    have ha := sin_sq_add_cos_sq a
    have hx := sin_sq_add_cos_sq x
    have hy := sin_sq_add_cos_sq y
    simp only [cos_add, sin_add]
    linear_combination
        ((2 * sin a * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 2 * sin a * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        - 2 * sin a * sin x ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a * sin x ^ 3 * sin y ^ 4 * cos d * sin d * q1
        + 2 * sin a * sin x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        - 2 * sin a * sin x ^ 3 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * sin a * cos x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * sin a * cos x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * sin a * cos x * sin x ^ 2 * cos y * sin y * cos d * sin d * q1
        - 4 * sin a * cos x * sin x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * cos d ^ 2 * q1
        + 4 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * sin a * cos x * sin x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * cos d ^ 2 * q1
        - 2 * sin a * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a * cos x ^ 2 * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        - 2 * sin a * cos x ^ 3 * cos y * sin y ^ 3 * cos d * sin d * q1
        + 2 * sin a * cos x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * sin a ^ 3 * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 2 * sin a ^ 3 * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        - 2 * sin a ^ 3 * sin x ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a ^ 3 * sin x ^ 3 * sin y ^ 4 * cos d * sin d * q1
        + 2 * sin a ^ 3 * sin x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        - 2 * sin a ^ 3 * sin x ^ 3 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a ^ 3 * sin x ^ 3 * cos y ^ 3 * sin y * cos d ^ 2 * q1
        + 2 * sin a ^ 3 * cos x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * sin a ^ 3 * cos x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y * sin y * cos d * sin d * q1
        - 8 * sin a ^ 3 * cos x * sin x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q1)
        + (-2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 2 * cos d ^ 2 * q1
        + 8 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * sin a ^ 3 * cos x * sin x ^ 2 * cos y ^ 4 * cos d ^ 2 * q1
        - 2 * sin a ^ 3 * cos x ^ 2 * sin x * sin y ^ 4 * cos d * sin d * q1
        + 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a ^ 3 * cos x ^ 2 * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        - 2 * sin a ^ 3 * cos x ^ 3 * cos y * sin y ^ 3 * cos d * sin d * q1
        + 2 * sin a ^ 3 * cos x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        - 2 * cos a * sin x ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a * sin x ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin x ^ 3 * sin y ^ 4 * sin d ^ 2 * q1
        - 2 * cos a * sin x ^ 3 * sin y ^ 4 * cos d ^ 2 * q1
        + 6 * cos a * sin x ^ 3 * cos y * sin y * cos d * sin d * q1
        - 8 * cos a * sin x ^ 3 * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a * sin x ^ 3 * cos y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a * sin x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a * sin x ^ 3 * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * cos a * sin x ^ 3 * cos y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a * cos x * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a * cos x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        - 4 * cos a * cos x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a * cos x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * cos x * sin x ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a * cos x * sin x ^ 2 * sin y ^ 4 * cos d * sin d * q1)
        + (2 * cos a * cos x * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a * cos x * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a * cos x * sin x ^ 2 * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 8 * cos a * cos x * sin x ^ 2 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a * cos x * sin x ^ 2 * cos y ^ 2 * cos d * sin d * q1
        + 6 * cos a * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * cos x * sin x ^ 2 * cos y ^ 3 * sin y * sin d ^ 2 * q1
        + 4 * cos a * cos x * sin x ^ 2 * cos y ^ 3 * sin y * cos d ^ 2 * q1
        + 4 * cos a * cos x * sin x ^ 2 * cos y ^ 4 * cos d * sin d * q1
        - 2 * cos a * cos x ^ 2 * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a * cos x ^ 2 * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        - 2 * cos a * cos x ^ 3 * sin y ^ 4 * cos d * sin d * q1
        - 2 * cos a * cos x ^ 3 * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 4 * cos a * cos x ^ 3 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        + 4 * cos a * cos x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * sin a ^ 2 * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a * sin a ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a * sin a ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a * sin a ^ 2 * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        - 2 * cos a * sin a ^ 2 * sin x ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a * sin a ^ 2 * sin x ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin a ^ 2 * sin x ^ 3 * sin y ^ 4 * sin d ^ 2 * q1
        - 2 * cos a * sin a ^ 2 * sin x ^ 3 * sin y ^ 4 * cos d ^ 2 * q1
        + 6 * cos a * sin a ^ 2 * sin x ^ 3 * cos y * sin y * cos d * sin d * q1
        - 8 * cos a * sin a ^ 2 * sin x ^ 3 * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 6 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1)
        + (2 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * cos a * sin a ^ 2 * sin x ^ 3 * cos y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a * sin a ^ 2 * cos x * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a * sin a ^ 2 * cos x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        - 4 * cos a * sin a ^ 2 * cos x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a * sin a ^ 2 * cos x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        - 8 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 12 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 2 * cos d * sin d * q1
        + 14 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 3 * sin y * sin d ^ 2 * q1
        + 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 3 * sin y * cos d ^ 2 * q1
        + 4 * cos a * sin a ^ 2 * cos x * sin x ^ 2 * cos y ^ 4 * cos d * sin d * q1
        - 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * sin y ^ 4 * sin d ^ 2 * q1
        + 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * sin y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a * sin a ^ 2 * cos x ^ 2 * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        - 2 * cos a * sin a ^ 2 * cos x ^ 3 * sin y ^ 4 * cos d * sin d * q1
        - 2 * cos a * sin a ^ 2 * cos x ^ 3 * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 4 * cos a * sin a ^ 2 * cos x ^ 3 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        + 4 * cos a * sin a ^ 2 * cos x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * sin x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * sin x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 8 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1)
        + (-2 * cos a ^ 2 * sin a * sin x * cos y ^ 3 * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * sin x ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a ^ 2 * sin a * sin x ^ 3 * sin y ^ 4 * cos d * sin d * q1
        + 4 * cos a ^ 2 * sin a * sin x ^ 3 * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * sin x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        - 6 * cos a ^ 2 * sin a * sin x ^ 3 * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * sin x ^ 3 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 2 * cos d * sin d * q1
        + 10 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 3 * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * sin x ^ 3 * cos y ^ 4 * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x * sin y ^ 4 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x * sin y ^ 4 * cos d ^ 2 * q1
        - 8 * cos a ^ 2 * sin a * cos x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * sin y ^ 4 * sin d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * sin y ^ 4 * cos d ^ 2 * q1
        - 8 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y * sin y * cos d * sin d * q1
        + 20 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * cos d ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 8 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x * sin x ^ 2 * cos y ^ 4 * cos d ^ 2 * q1)
        + (2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        + 8 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 3 * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin y ^ 4 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin y ^ 4 * cos d ^ 2 * q1
        + 8 * cos a ^ 2 * sin a * cos x ^ 3 * cos y * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 3 * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 4 * cos a ^ 3 * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin x ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 3 * sin x ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 3 * sin x ^ 3 * sin y ^ 4 * sin d ^ 2 * q1
        + 2 * cos a ^ 3 * sin x ^ 3 * sin y ^ 4 * cos d ^ 2 * q1
        - 8 * cos a ^ 3 * sin x ^ 3 * cos y * sin y * cos d * sin d * q1
        + 12 * cos a ^ 3 * sin x ^ 3 * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin x ^ 3 * cos y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 3 * sin x ^ 3 * cos y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x ^ 3 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * sin x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x ^ 3 * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin x ^ 3 * cos y ^ 4 * sin d ^ 2 * q1
        - 2 * cos a ^ 3 * sin x ^ 3 * cos y ^ 4 * cos d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x * sin y ^ 4 * cos d * sin d * q1
        - 4 * cos a ^ 3 * cos x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * cos x * cos y * sin y ^ 3 * cos d ^ 2 * q1)
        + (4 * cos a ^ 3 * cos x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a ^ 3 * cos x * sin x ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 8 * cos a ^ 3 * cos x * sin x ^ 2 * sin y ^ 4 * cos d * sin d * q1
        - 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y * sin y * cos d ^ 2 * q1
        + 8 * cos a ^ 3 * cos x * sin x ^ 2 * cos y * sin y ^ 3 * sin d ^ 2 * q1
        - 8 * cos a ^ 3 * cos x * sin x ^ 2 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        + 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 2 * cos d * sin d * q1
        - 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 3 * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x * sin x ^ 2 * cos y ^ 4 * cos d * sin d * q1
        + 4 * cos a ^ 3 * cos x ^ 2 * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        + 4 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        + 4 * cos a ^ 3 * cos x ^ 3 * sin y ^ 4 * cos d * sin d * q1
        + 4 * cos a ^ 3 * cos x ^ 3 * cos y * sin y ^ 3 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x ^ 3 * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x ^ 3 * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1)) * ha
        +
        ((-2 * sin a * sin x * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a * sin x * sin y ^ 4 * cos d * sin d * q1
        + 2 * sin a * sin x * cos y * sin y * cos d ^ 2 * q1
        - 2 * sin a * sin x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        + 2 * sin a * cos x * cos y * sin y * cos d * sin d * q1
        - 4 * sin a * cos x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * sin a * cos x * cos y ^ 2 * cos d ^ 2 * q1
        + 4 * sin a * cos x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * sin a * cos x * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * sin a * cos x * cos y ^ 4 * cos d ^ 2 * q1
        - 2 * cos a * sin x * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a * sin x * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin x * sin y ^ 4 * sin d ^ 2 * q1
        - 2 * cos a * sin x * sin y ^ 4 * cos d ^ 2 * q1
        + 6 * cos a * sin x * cos y * sin y * cos d * sin d * q1
        - 8 * cos a * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a * sin x * cos y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * cos a * sin x * cos y ^ 4 * cos d ^ 2 * q1
        + 2 * cos a * cos x * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a * cos x * sin y ^ 4 * cos d * sin d * q1
        + 2 * cos a * cos x * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a * cos x * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a * cos x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 8 * cos a * cos x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a * cos x * cos y ^ 2 * cos d * sin d * q1
        + 6 * cos a * cos x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * cos x * cos y ^ 3 * sin y * sin d ^ 2 * q1
        + 4 * cos a * cos x * cos y ^ 3 * sin y * cos d ^ 2 * q1)
        + (4 * cos a * cos x * cos y ^ 4 * cos d * sin d * q1
        + 6 * cos a ^ 2 * sin a * sin x * sin y ^ 2 * cos d * sin d * q1
        - 6 * cos a ^ 2 * sin a * sin x * sin y ^ 4 * cos d * sin d * q1
        + 4 * cos a ^ 2 * sin a * sin x * cos y * sin y * sin d ^ 2 * q1
        - 6 * cos a ^ 2 * sin a * sin x * cos y * sin y * cos d ^ 2 * q1
        - 6 * cos a ^ 2 * sin a * sin x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 8 * cos a ^ 2 * sin a * sin x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * cos d * sin d * q1
        + 8 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin a * sin x * cos y ^ 3 * sin y * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * sin x * cos y ^ 4 * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * cos x * sin y ^ 4 * sin d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * cos x * sin y ^ 4 * cos d ^ 2 * q1
        - 10 * cos a ^ 2 * sin a * cos x * cos y * sin y * cos d * sin d * q1
        + 20 * cos a ^ 2 * sin a * cos x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 6 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 10 * cos a ^ 2 * sin a * cos x * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x * cos y ^ 4 * sin d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * cos x * cos y ^ 4 * cos d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * sin x * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 3 * sin x * sin y ^ 4 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x * sin y ^ 4 * cos d ^ 2 * q1
        - 14 * cos a ^ 3 * sin x * cos y * sin y * cos d * sin d * q1)
        + (20 * cos a ^ 3 * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        - 2 * cos a ^ 3 * sin x * cos y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x * cos y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        - 8 * cos a ^ 3 * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        + 6 * cos a ^ 3 * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin x * cos y ^ 4 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * sin x * cos y ^ 4 * cos d ^ 2 * q1
        - 6 * cos a ^ 3 * cos x * sin y ^ 2 * cos d * sin d * q1
        + 12 * cos a ^ 3 * cos x * sin y ^ 4 * cos d * sin d * q1
        - 6 * cos a ^ 3 * cos x * cos y * sin y * sin d ^ 2 * q1
        + 8 * cos a ^ 3 * cos x * cos y * sin y * cos d ^ 2 * q1
        + 12 * cos a ^ 3 * cos x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        - 16 * cos a ^ 3 * cos x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        + 8 * cos a ^ 3 * cos x * cos y ^ 2 * cos d * sin d * q1
        - 10 * cos a ^ 3 * cos x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 6 * cos a ^ 3 * cos x * cos y ^ 3 * sin y * sin d ^ 2 * q1
        - 8 * cos a ^ 3 * cos x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        - 8 * cos a ^ 3 * cos x * cos y ^ 4 * cos d * sin d * q1
        - 4 * cos a ^ 4 * sin a * sin x * sin y ^ 2 * cos d * sin d * q1
        + 4 * cos a ^ 4 * sin a * sin x * sin y ^ 4 * cos d * sin d * q1
        - 4 * cos a ^ 4 * sin a * sin x * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 4 * sin a * sin x * cos y * sin y * cos d ^ 2 * q1
        + 6 * cos a ^ 4 * sin a * sin x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        - 6 * cos a ^ 4 * sin a * sin x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        + 4 * cos a ^ 4 * sin a * sin x * cos y ^ 2 * cos d * sin d * q1
        - 8 * cos a ^ 4 * sin a * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 4 * sin a * sin x * cos y ^ 3 * sin y * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * sin a * sin x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * sin x * cos y ^ 4 * cos d * sin d * q1)
        + (-2 * cos a ^ 4 * sin a * cos x * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 4 * sin a * cos x * sin y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 4 * sin a * cos x * sin y ^ 4 * sin d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * cos x * sin y ^ 4 * cos d ^ 2 * q1
        + 8 * cos a ^ 4 * sin a * cos x * cos y * sin y * cos d * sin d * q1
        - 16 * cos a ^ 4 * sin a * cos x * cos y * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a ^ 4 * sin a * cos x * cos y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * sin a * cos x * cos y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a ^ 4 * sin a * cos x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 4 * sin a * cos x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 8 * cos a ^ 4 * sin a * cos x * cos y ^ 3 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 4 * sin a * cos x * cos y ^ 4 * sin d ^ 2 * q1
        + 2 * cos a ^ 4 * sin a * cos x * cos y ^ 4 * cos d ^ 2 * q1
        - 2 * cos a ^ 5 * sin x * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 5 * sin x * sin y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 5 * sin x * sin y ^ 4 * sin d ^ 2 * q1
        - 2 * cos a ^ 5 * sin x * sin y ^ 4 * cos d ^ 2 * q1
        + 8 * cos a ^ 5 * sin x * cos y * sin y * cos d * sin d * q1
        - 12 * cos a ^ 5 * sin x * cos y * sin y ^ 3 * cos d * sin d * q1
        + 2 * cos a ^ 5 * sin x * cos y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 5 * sin x * cos y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 5 * sin x * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 5 * sin x * cos y ^ 2 * sin y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 5 * sin x * cos y ^ 3 * sin y * cos d * sin d * q1
        - 2 * cos a ^ 5 * sin x * cos y ^ 4 * sin d ^ 2 * q1
        + 2 * cos a ^ 5 * sin x * cos y ^ 4 * cos d ^ 2 * q1
        + 4 * cos a ^ 5 * cos x * sin y ^ 2 * cos d * sin d * q1
        - 8 * cos a ^ 5 * cos x * sin y ^ 4 * cos d * sin d * q1
        + 4 * cos a ^ 5 * cos x * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 5 * cos x * cos y * sin y * cos d ^ 2 * q1)
        + (-8 * cos a ^ 5 * cos x * cos y * sin y ^ 3 * sin d ^ 2 * q1
        + 8 * cos a ^ 5 * cos x * cos y * sin y ^ 3 * cos d ^ 2 * q1
        - 4 * cos a ^ 5 * cos x * cos y ^ 2 * cos d * sin d * q1
        + 4 * cos a ^ 5 * cos x * cos y ^ 2 * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a ^ 5 * cos x * cos y ^ 3 * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 5 * cos x * cos y ^ 3 * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 5 * cos x * cos y ^ 4 * cos d * sin d * q1)) * hx
        +
        ((2 * sin a * sin x * sin y ^ 2 * cos d * sin d * q1
        - 2 * sin a * sin x * cos y * sin y * cos d ^ 2 * q1
        - 2 * sin a * cos x * cos y * sin y * cos d * sin d * q1
        + 2 * sin a * cos x * cos y ^ 2 * cos d ^ 2 * q1
        - 2 * sin a * cos x ^ 2 * sin x * sin y ^ 2 * cos d * sin d * q1
        + 2 * sin a * cos x ^ 2 * sin x * cos y * sin y * cos d ^ 2 * q1
        + 2 * sin a * cos x ^ 3 * cos y * sin y * cos d * sin d * q1
        - 2 * sin a * cos x ^ 3 * cos y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * sin x * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a * sin x * sin y ^ 2 * cos d ^ 2 * q1
        - 6 * cos a * sin x * cos y * sin y * cos d * sin d * q1
        + 2 * cos a * sin x * cos y ^ 2 * cos d ^ 2 * q1
        - 2 * cos a * cos x * sin y ^ 2 * cos d * sin d * q1
        - 2 * cos a * cos x * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a * cos x * cos y * sin y * cos d ^ 2 * q1
        + 4 * cos a * cos x * cos y ^ 2 * cos d * sin d * q1
        - 2 * cos a * cos x ^ 2 * sin x * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a * cos x ^ 2 * sin x * sin y ^ 2 * cos d ^ 2 * q1
        + 6 * cos a * cos x ^ 2 * sin x * cos y * sin y * cos d * sin d * q1
        - 2 * cos a * cos x ^ 2 * sin x * cos y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a * cos x ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 2 * cos a * cos x ^ 3 * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a * cos x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a * cos x ^ 3 * cos y ^ 2 * cos d * sin d * q1
        - 6 * cos a ^ 2 * sin a * sin x * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a ^ 2 * sin a * sin x * cos y * sin y * sin d ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * sin x * cos y * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * sin x * cos y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin a * cos x * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 2 * sin a * cos x * sin y ^ 2 * cos d ^ 2 * q1)
        + (10 * cos a ^ 2 * sin a * cos x * cos y * sin y * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * cos x * cos y ^ 2 * cos d ^ 2 * q1
        + 6 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * sin y ^ 2 * cos d * sin d * q1
        + 4 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y * sin y * sin d ^ 2 * q1
        - 6 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 2 * sin a * cos x ^ 2 * sin x * cos y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 2 * sin a * cos x ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        - 10 * cos a ^ 2 * sin a * cos x ^ 3 * cos y * sin y * cos d * sin d * q1
        - 2 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 2 * sin a * cos x ^ 3 * cos y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 3 * sin x * sin y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * sin x * sin y ^ 2 * cos d ^ 2 * q1
        + 14 * cos a ^ 3 * sin x * cos y * sin y * cos d * sin d * q1
        + 2 * cos a ^ 3 * sin x * cos y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * sin x * cos y ^ 2 * cos d ^ 2 * q1
        + 6 * cos a ^ 3 * cos x * sin y ^ 2 * cos d * sin d * q1
        + 6 * cos a ^ 3 * cos x * cos y * sin y * sin d ^ 2 * q1
        - 8 * cos a ^ 3 * cos x * cos y * sin y * cos d ^ 2 * q1
        - 8 * cos a ^ 3 * cos x * cos y ^ 2 * cos d * sin d * q1
        + 4 * cos a ^ 3 * cos x ^ 2 * sin x * sin y ^ 2 * sin d ^ 2 * q1
        - 4 * cos a ^ 3 * cos x ^ 2 * sin x * sin y ^ 2 * cos d ^ 2 * q1
        - 14 * cos a ^ 3 * cos x ^ 2 * sin x * cos y * sin y * cos d * sin d * q1
        - 2 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * sin d ^ 2 * q1
        + 4 * cos a ^ 3 * cos x ^ 2 * sin x * cos y ^ 2 * cos d ^ 2 * q1
        - 6 * cos a ^ 3 * cos x ^ 3 * sin y ^ 2 * cos d * sin d * q1
        - 6 * cos a ^ 3 * cos x ^ 3 * cos y * sin y * sin d ^ 2 * q1
        + 8 * cos a ^ 3 * cos x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        + 8 * cos a ^ 3 * cos x ^ 3 * cos y ^ 2 * cos d * sin d * q1)
        + (4 * cos a ^ 4 * sin a * sin x * sin y ^ 2 * cos d * sin d * q1
        + 4 * cos a ^ 4 * sin a * sin x * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * sin x * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * sin x * cos y ^ 2 * cos d * sin d * q1
        + 2 * cos a ^ 4 * sin a * cos x * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * sin a * cos x * sin y ^ 2 * cos d ^ 2 * q1
        - 8 * cos a ^ 4 * sin a * cos x * cos y * sin y * cos d * sin d * q1
        - 2 * cos a ^ 4 * sin a * cos x * cos y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 4 * sin a * cos x * cos y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 4 * sin a * cos x ^ 2 * sin x * cos y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 4 * sin a * cos x ^ 3 * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 4 * sin a * cos x ^ 3 * sin y ^ 2 * cos d ^ 2 * q1
        + 8 * cos a ^ 4 * sin a * cos x ^ 3 * cos y * sin y * cos d * sin d * q1
        + 2 * cos a ^ 4 * sin a * cos x ^ 3 * cos y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 4 * sin a * cos x ^ 3 * cos y ^ 2 * cos d ^ 2 * q1
        + 2 * cos a ^ 5 * sin x * sin y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 5 * sin x * sin y ^ 2 * cos d ^ 2 * q1
        - 8 * cos a ^ 5 * sin x * cos y * sin y * cos d * sin d * q1
        - 2 * cos a ^ 5 * sin x * cos y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 5 * sin x * cos y ^ 2 * cos d ^ 2 * q1
        - 4 * cos a ^ 5 * cos x * sin y ^ 2 * cos d * sin d * q1
        - 4 * cos a ^ 5 * cos x * cos y * sin y * sin d ^ 2 * q1
        + 4 * cos a ^ 5 * cos x * cos y * sin y * cos d ^ 2 * q1
        + 4 * cos a ^ 5 * cos x * cos y ^ 2 * cos d * sin d * q1
        - 2 * cos a ^ 5 * cos x ^ 2 * sin x * sin y ^ 2 * sin d ^ 2 * q1
        + 2 * cos a ^ 5 * cos x ^ 2 * sin x * sin y ^ 2 * cos d ^ 2 * q1
        + 8 * cos a ^ 5 * cos x ^ 2 * sin x * cos y * sin y * cos d * sin d * q1)
        + (2 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 2 * sin d ^ 2 * q1
        - 2 * cos a ^ 5 * cos x ^ 2 * sin x * cos y ^ 2 * cos d ^ 2 * q1
        + 4 * cos a ^ 5 * cos x ^ 3 * sin y ^ 2 * cos d * sin d * q1
        + 4 * cos a ^ 5 * cos x ^ 3 * cos y * sin y * sin d ^ 2 * q1
        - 4 * cos a ^ 5 * cos x ^ 3 * cos y * sin y * cos d ^ 2 * q1
        - 4 * cos a ^ 5 * cos x ^ 3 * cos y ^ 2 * cos d * sin d * q1)) * hy
  linear_combination
      key + (sin (a + y)) * t12 + (1) * t36 + (1) * t45

/-- **The pair identities of the chart `(3,-)` in scalars.**  The eleven clean pair identities of CF19
step 9 and the two scales of Lemma N.  The letters `n_c` are the squares `b_c ⬝ b_c`, and the weight
`s_c` is `q_c (n_c - 1)`. -/
structure ChartPairs (a x y d q1 q2 q3 q4 q5 q6 n1 n2 n3 n4 n5 n6 : ℝ) : Prop where
  /-- The clean pair identity `i1`. -/
  i1 :
      sin (a + y) * sin (2 * a + d - x) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1) + 2 * sin a * sin (x
      + y) * sin (a + y) * sin (a + y + d) * q2 = 0
  /-- The clean pair identity `i2`. -/
  i2 :
      (-(sin (a + x) * sin (y + d))) * (q1 * (n1 - 1) + q2 * (n2 - 1) - 1)
      + (-(2 * sin a * sin y * sin (a + d) * sin (a + x))) * q1 = 0
  /-- The clean pair identity `i3`. -/
  i3 :
      (-(sin (a + y) * sin (x + y - a))) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1)
      + (-(2 * sin x * sin (x + y) * sin (a + x) * sin (a + y))) * q1 + 2 * sin a * sin (a
      + y) * sin (a + y + d) * sin (a + d - x) * q3 = 0
  /-- The clean pair identity `i4`. -/
  i4 :
      sin a * sin (a + x) * (q1 * (n1 - 1) + q3 * (n3 - 1) - 1) + (-(2 * sin x * sin y * sin (a
      + x) * sin (a + x + y))) * q1 + 2 * sin a * sin (a + x) * sin (a + y + d) ^ 2 * q3 = 0
  /-- The clean pair identity `i7`. -/
  i7 :
      (-(sin y * sin (a + x))) * (q2 * (n2 - 1) + q3 * (n3 - 1) - 1) + 2 * sin a * sin x * sin (a
      + x) * sin (a + x + y) * q2 + (-(2 * sin a ^ 2 * sin y * sin (a + x))) * q3 = 0
  /-- The clean pair identity `i13`. -/
  i13 :
      (-(sin (a + x) * sin (a + y))) * (q3 * (n3 - 1) + q6 * (n6 - 1) - 1) + (-(2 * sin a * sin (a
      + d) * sin (a + x) * sin (a + y + d))) * q3 = 0
  /-- The clean pair identity `i12`. -/
  i12 :
      (-(sin (a - y) * sin (a + y))) * (q3 * (n3 - 1) + q5 * (n5 - 1) - 1)
      + (-(2 * sin a * sin x * sin (x + y) * sin (a + y))) * q5 = 0
  /-- The clean pair identity `i5`. -/
  i5 :
      (-(sin (a + y) * sin (a + y + d))) * (q1 * (n1 - 1) + q5 * (n5 - 1) - 1) + (-(2 * sin (x
      + y) * sin (a + x) * sin (a + y) * sin (2 * a + d))) * q1 + (-(2 * sin a ^ 2 * sin (a
      + y) * sin (a + y + d))) * q5 = 0
  /-- The clean pair identity `i8`. -/
  i8 :
      sin y * sin (2 * a + d - x) * (q2 * (n2 - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (x
      + y) * sin (a + x + y) * sin (2 * a + x + y + d) * q2 + 2 * sin a ^ 2 * sin y * sin (2 * a
      + d - x) * q4 = 0
  /-- The clean pair identity `i11`. -/
  i11 :
      sin (x + y) * sin (a + y) * (q3 * (n3 - 1) + q4 * (n4 - 1) - 1) + 2 * sin a * sin (a
      + x) * sin (a + y + d) * sin (2 * a + y + d) * q3 + 2 * sin a * sin x * sin (a - y) * sin (a
      + y) * q4 = 0
  /-- The clean pair identity `i14`. -/
  i14 :
      (-(sin (a - y) * sin (2 * a + y + d))) * (q4 * (n4 - 1) + q5 * (n5 - 1) - 1)
      + 2 * sin a * sin y * sin (a + d) * sin (a - y) * q4 + (-(2 * sin a * sin (x + y) * sin (a
      + d) * sin (a + x + y))) * q5 = 0
  /-- The scale of Lemma N for the pair `12`. -/
  s12 :
      (sin (a + y) * sin (2 * a + d - x)) ^ 2 * (q1 * (n1 - 1) * (1 - q1 * (n1 - 1)))
        = q1 * q2 * ((-(2 * sin x * sin (x + y) * sin (a + d - x) * sin (a + y))) * (-(2 * sin (x
        + y) * sin (a + x) * sin (a + y) * sin (2 * a + d - x))))
  /-- The scale of Lemma N for the pair `63`. -/
  s63 :
      (-(sin (a + x) * sin (a + y))) ^ 2 * (q6 * (n6 - 1) * (1 - q6 * (n6 - 1)))
        = q6 * q3 * (2 * sin a * sin y * sin (a + x) * sin (2 * a + y + d) * (2 * sin a * sin (a
        + x) * sin (a + y) * sin (a + y + d)))

/-- **THE PAIR IDENTITIES FROM THE CHART (CF19, step 9).**  Six vectors with a Parseval identity and the
fifteen dot products of the chart `(3,-)` in the angles `a, x, y, d`.  Then the eleven clean pair
identities and the two scales hold.  Each one is an instance of `Gtz.Pivot.pair_identity` or of
`Gtz.ElevenA.pair_normalization`, with one identity of trigonometric polynomials. -/
theorem chartPairs_of_chart {b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ} {q1 q2 q3 q4 q5 q6 a x y d : ℝ}
    (hpars : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4
      + q5 • atomMatrix b5 + q6 • atomMatrix b6 = 1)
    (h12 : b1 ⬝ᵥ b2 = cos (a + 2 * x + y)) (h13 : b1 ⬝ᵥ b3 = cos (2 * a + d)) (h14 : b1 ⬝ᵥ b4 = cos a)
    (h15 : b1 ⬝ᵥ b5 = cos x) (h16 : b1 ⬝ᵥ b6 = cos y) (h23 : b2 ⬝ᵥ b3 = cos (a + y + d))
    (h24 : b2 ⬝ᵥ b4 = cos y) (h25 : b2 ⬝ᵥ b5 = cos (a + x + y)) (h26 : b2 ⬝ᵥ b6 = cos a)
    (h34 : b3 ⬝ᵥ b4 = cos (a + d)) (h35 : b3 ⬝ᵥ b5 = cos (x - d)) (h36 : b3 ⬝ᵥ b6 = cos (2 * a + y + d))
    (h45 : b4 ⬝ᵥ b5 = cos (a - x)) (h46 : b4 ⬝ᵥ b6 = cos (a - y)) (h56 : b5 ⬝ᵥ b6 = cos (x + y))
    : ChartPairs a x y d q1 q2 q3 q4 q5 q6 (b1 ⬝ᵥ b1) (b2 ⬝ᵥ b2) (b3 ⬝ᵥ b3) (b4 ⬝ᵥ b4) (b5 ⬝ᵥ b5) (b6 ⬝ᵥ b6) := by
  have h21 : b2 ⬝ᵥ b1 = cos (a + 2 * x + y) := (dotProduct_comm b2 b1).trans h12
  have h31 : b3 ⬝ᵥ b1 = cos (2 * a + d) := (dotProduct_comm b3 b1).trans h13
  have h32 : b3 ⬝ᵥ b2 = cos (a + y + d) := (dotProduct_comm b3 b2).trans h23
  have h43 : b4 ⬝ᵥ b3 = cos (a + d) := (dotProduct_comm b4 b3).trans h34
  have h51 : b5 ⬝ᵥ b1 = cos x := (dotProduct_comm b5 b1).trans h15
  have h52 : b5 ⬝ᵥ b2 = cos (a + x + y) := (dotProduct_comm b5 b2).trans h25
  have h53 : b5 ⬝ᵥ b3 = cos (x - d) := (dotProduct_comm b5 b3).trans h35
  have h54 : b5 ⬝ᵥ b4 = cos (a - x) := (dotProduct_comm b5 b4).trans h45
  have h61 : b6 ⬝ᵥ b1 = cos y := (dotProduct_comm b6 b1).trans h16
  have h62 : b6 ⬝ᵥ b2 = cos a := (dotProduct_comm b6 b2).trans h26
  have h63 : b6 ⬝ᵥ b3 = cos (2 * a + y + d) := (dotProduct_comm b6 b3).trans h36
  have h64 : b6 ⬝ᵥ b4 = cos (a - y) := (dotProduct_comm b6 b4).trans h46
  have h65 : b6 ⬝ᵥ b5 = cos (x + y) := (dotProduct_comm b6 b5).trans h56
  have pi1 : q3 • atomMatrix b3 + q5 • atomMatrix b5 + q4 • atomMatrix b4 + q6 • atomMatrix b6
      + q1 • atomMatrix b1 + q2 • atomMatrix b2 = 1 := by
    rw [← hpars]
    abel
  have ei1 := pair_identity pi1
  rw [
      h34, h36, h31, h54, h56, h51, h14, h16, h32, h52, h24, h26] at ei1
  have pi2 : q3 • atomMatrix b3 + q6 • atomMatrix b6 + q4 • atomMatrix b4 + q5 • atomMatrix b5
      + q1 • atomMatrix b1 + q2 • atomMatrix b2 = 1 := by
    rw [← hpars]
    abel
  have ei2 := pair_identity pi2
  rw [
      h34, h35, h31, h64, h65, h61, h14, h15, h32, h62, h24, h25] at ei2
  have pi3 : q2 • atomMatrix b2 + q5 • atomMatrix b5 + q4 • atomMatrix b4 + q6 • atomMatrix b6
      + q1 • atomMatrix b1 + q3 • atomMatrix b3 = 1 := by
    rw [← hpars]
    abel
  have ei3 := pair_identity pi3
  rw [
      h24, h26, h21, h54, h56, h51, h14, h16, h23, h53, h34, h36] at ei3
  have pi4 : q2 • atomMatrix b2 + q6 • atomMatrix b6 + q4 • atomMatrix b4 + q5 • atomMatrix b5
      + q1 • atomMatrix b1 + q3 • atomMatrix b3 = 1 := by
    rw [← hpars]
    abel
  have ei4 := pair_identity pi4
  rw [
      h24, h25, h21, h64, h65, h61, h14, h15, h23, h63, h34, h35] at ei4
  have pi7 : q1 • atomMatrix b1 + q6 • atomMatrix b6 + q4 • atomMatrix b4 + q5 • atomMatrix b5
      + q2 • atomMatrix b2 + q3 • atomMatrix b3 = 1 := by
    rw [← hpars]
    abel
  have ei7 := pair_identity pi7
  rw [
      h14, h15, h12, h64, h65, h62, h24, h25, h13, h63, h34, h35] at ei7
  have pi13 : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q4 • atomMatrix b4 + q5 • atomMatrix b5
      + q3 • atomMatrix b3 + q6 • atomMatrix b6 = 1 := by
    rw [← hpars]
    abel
  have ei13 := pair_identity pi13
  rw [
      h14, h15, h13, h24, h25, h23, h34, h35, h16, h26, h64, h65] at ei13
  have pi12 : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q4 • atomMatrix b4 + q6 • atomMatrix b6
      + q3 • atomMatrix b3 + q5 • atomMatrix b5 = 1 := by
    rw [← hpars]
    abel
  have ei12 := pair_identity pi12
  rw [
      h14, h16, h13, h24, h26, h23, h34, h36, h15, h25, h54, h56] at ei12
  have pi5 : q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4 + q6 • atomMatrix b6
      + q1 • atomMatrix b1 + q5 • atomMatrix b5 = 1 := by
    rw [← hpars]
    abel
  have ei5 := pair_identity pi5
  rw [
      h24, h26, h21, h34, h36, h31, h14, h16, h25, h35, h54, h56] at ei5
  have pi8 : q1 • atomMatrix b1 + q6 • atomMatrix b6 + q3 • atomMatrix b3 + q5 • atomMatrix b5
      + q2 • atomMatrix b2 + q4 • atomMatrix b4 = 1 := by
    rw [← hpars]
    abel
  have ei8 := pair_identity pi8
  rw [
      h13, h15, h12, h63, h65, h62, h23, h25, h14, h64, h43, h45] at ei8
  have pi11 : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q5 • atomMatrix b5 + q6 • atomMatrix b6
      + q3 • atomMatrix b3 + q4 • atomMatrix b4 = 1 := by
    rw [← hpars]
    abel
  have ei11 := pair_identity pi11
  rw [
      h15, h16, h13, h25, h26, h23, h35, h36, h14, h24, h45, h46] at ei11
  have pi14 : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix b3 + q6 • atomMatrix b6
      + q4 • atomMatrix b4 + q5 • atomMatrix b5 = 1 := by
    rw [← hpars]
    abel
  have ei14 := pair_identity pi14
  rw [
      h13, h16, h14, h23, h26, h24, h43, h46, h15, h25, h53, h56] at ei14
  have ps12 : q3 • atomMatrix b3 + q5 • atomMatrix b5 + q4 • atomMatrix b4 + q6 • atomMatrix b6
      + q1 • atomMatrix b1 + q2 • atomMatrix b2 = 1 := by
    rw [← hpars]
    abel
  have m12 : (b3 ⬝ᵥ b1) * ((b5 ⬝ᵥ b4) * (b1 ⬝ᵥ b6) - (b5 ⬝ᵥ b6) * (b1 ⬝ᵥ b4))
      - (b5 ⬝ᵥ b1) * ((b3 ⬝ᵥ b4) * (b1 ⬝ᵥ b6) - (b3 ⬝ᵥ b6) * (b1 ⬝ᵥ b4))
      = -((b3 ⬝ᵥ b4) * (b5 ⬝ᵥ b6) - (b3 ⬝ᵥ b6) * (b5 ⬝ᵥ b4)) := by
    rw [
      h31, h54, h16, h56, h14, h51, h34, h36]
    exact mu_zero_12 a x y d
  have f12 := pair_normalization ps12 m12
  rw [
      h34, h56, h36, h54, h32, h52, h14, h16, h12, h31, h51, h24, h26, h21,
      scale_d_12 a x y d, scale_x_12 a x y d, scale_y_12 a x y d] at f12
  have ps63 : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q4 • atomMatrix b4 + q5 • atomMatrix b5
      + q6 • atomMatrix b6 + q3 • atomMatrix b3 = 1 := by
    rw [← hpars]
    abel
  have m63 : (b1 ⬝ᵥ b6) * ((b2 ⬝ᵥ b4) * (b6 ⬝ᵥ b5) - (b2 ⬝ᵥ b5) * (b6 ⬝ᵥ b4))
      - (b2 ⬝ᵥ b6) * ((b1 ⬝ᵥ b4) * (b6 ⬝ᵥ b5) - (b1 ⬝ᵥ b5) * (b6 ⬝ᵥ b4))
      = -((b1 ⬝ᵥ b4) * (b2 ⬝ᵥ b5) - (b1 ⬝ᵥ b5) * (b2 ⬝ᵥ b4)) := by
    rw [
      h16, h24, h65, h25, h64, h26, h14, h15]
    exact mu_zero_63 a x y d
  have f63 := pair_normalization ps63 m63
  rw [
      h14, h25, h15, h24, h13, h23, h64, h65, h63, h16, h26, h34, h35, h36,
      scale_d_63 a x y d, scale_x_63 a x y d, scale_y_63 a x y d] at f63
  exact ⟨clean_i1 a x y d q1 q2 _ _ ei1,
    clean_i2 a x y d q1 q2 _ _ ei2,
    clean_i3 a x y d q1 q3 _ _ ei3,
    clean_i4 a x y d q1 q3 _ _ ei4,
    clean_i7 a x y d q2 q3 _ _ ei7,
    clean_i13 a x y d q3 q6 _ _ ei13,
    clean_i12 a x y d q3 q5 _ _ ei12,
    clean_i5 a x y d q1 q5 _ _ ei5,
    clean_i8 a x y d q2 q4 _ _ ei8,
    clean_i11 a x y d q3 q4 _ _ ei11,
    clean_i14 a x y d q4 q5 _ _ ei14,
    f12, f63⟩


/-- **THE CELL `A` OF THE CHART `(3,-)` IN SCALARS (CF19, steps 10 and 11).**  The eleven clean pair
identities and the two scales of the chart hold, the angles are in the cell `A`, and the weights
have `q₅ ≠ 0`, `s₆ ≠ 0`, `s₆ ≠ 1`.  Then the weight total is above one.

The proof is the triangular system of CF19 step 10: the pair sums of `12`, `13`, `23`, `36`, the
weights `q₂`, `q₃`, `q₅`, `q₄`, the pair sum of `45` with the closing identity `(IQ)`, the weight
total, and then `Gtz.ElevenA.one_lt_of_line`.  No Lemma U and no independence of the dyads. -/
theorem one_lt_of_chartPairs {a x y d q1 q2 q3 q4 q5 q6 n1 n2 n3 n4 n5 n6 : ℝ}
    (P : ChartPairs a x y d q1 q2 q3 q4 q5 q6 n1 n2 n3 n4 n5 n6)
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hza : a < x + y) (hz : x + y < π - a)
    (hxa : x < a + d) (hyd : a + y + d < π) (hzd : π < 2 * a + x + y + d) (h2ad : 2 * a + d < π)
    (hq5 : q5 ≠ 0) (hs6 : q6 * (n6 - 1) ≠ 0) (hs6' : q6 * (n6 - 1) ≠ 1) :
    1 < q1 * (n1 - 1) + q2 * (n2 - 1) + q3 * (n3 - 1) + q4 * (n4 - 1) + q5 * (n5 - 1)
      + q6 * (n6 - 1) := by
  have hpi := pi_pos
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have hsz : 0 < sin (x + y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsax : 0 < sin (a + x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsay : 0 < sin (a + y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsayd : 0 < sin (a + y + d) := sin_pos_of_pos_of_lt_pi (by linarith) hyd
  have hs2axd : 0 < sin (2 * a + d - x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hszma : 0 < sin (x + y - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have t12 := (mul_eq_zero.mp (line_p12 a x y d q1 q2 n1 n2 P.i2)).resolve_left hsax.ne'
  have r2 := (mul_eq_zero.mp (line_q2 a x y d q1 q2 n1 n2 P.i1 P.i2)).resolve_left (by positivity)
  have r3 := (mul_eq_zero.mp (line_q3 a x y d q1 q3 n1 n3 P.i3 P.i4)).resolve_left (by positivity)
  have t13 := (mul_eq_zero.mp (line_p13 a x y d q1 q3 n1 n3 P.i4 r3)).resolve_left
    (by positivity)
  have t23 := (mul_eq_zero.mp (line_p23 a x y d q1 q2 q3 n2 n3 P.i7 r2 r3)).resolve_left
    (by positivity)
  have hB := line_s1 a x y d q1 q2 q3 n1 n2 n3 t12 t13 t23
  have t36 := (mul_eq_zero.mp (line_p36 a x y d q1 q3 q6 n3 n6 P.i13 r3)).resolve_left hsax.ne'
  have r5 := (mul_eq_zero.mp
    (line_q5 a x y d q1 q2 q3 q5 n1 n2 n3 n5 t12 t23 P.i5 P.i12)).resolve_left (by positivity)
  have r4 := (mul_eq_zero.mp
    (line_q4 a x y d q1 q2 q3 q4 n1 n2 n3 n4 t12 t13 r2 r3 P.i8 P.i11)).resolve_left
    (by positivity)
  -- `y ≠ a`: if not, the pair identity `35 | 12 | 46` gives `q₅ = 0`
  have hsamy : sin (a - y) ≠ 0 := by
    intro h
    have h12' := P.i12
    rw [h] at h12'
    have h0 : sin a * sin x * sin (x + y) * sin (a + y) * q5 = 0 := by
      linear_combination (-1 / 2 : ℝ) * h12'
    have hpos : sin a * sin x * sin (x + y) * sin (a + y) ≠ 0 := by positivity
    exact hq5 ((mul_eq_zero.mp h0).resolve_left hpos)
  -- `sin (2a + y + d) ≠ 0`: the scale `(N36)` and `s₆ (1 - s₆) ≠ 0`
  have hs2ayd : sin (2 * a + y + d) ≠ 0 := by
    intro h
    have h63 := P.s63
    rw [h] at h63
    have h0 : (sin (a + x) * sin (a + y)) ^ 2 * (q6 * (n6 - 1) * (1 - q6 * (n6 - 1))) = 0 := by
      linear_combination h63
    have h1 : q6 * (n6 - 1) * (1 - q6 * (n6 - 1)) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity)
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hs6 h2
    · exact hs6' (by linarith)
  have hIQ := mul_left_cancel₀ (pow_ne_zero 2 hsa.ne') (closing_identity a x y d)
  have t45 := (mul_eq_zero.mp (line_p45 a x y d q1 q4 q5 n4 n5 r4 r5 P.i14 hIQ)).resolve_left
    (by positivity)
  have hC := (mul_eq_zero.mp
    (line_total a x y d q1 q2 q3 q4 q5 q6 n1 n2 n3 n4 n5 n6 t12 t36 t45)).resolve_left hsay.ne'
  have hN : sin (a + y) ^ 2 * sin (2 * a + d - x)
      * (sin (2 * a + d - x) * (q1 * (n1 - 1) * (1 - q1 * (n1 - 1)))
        - 4 * sin x * sin (x + y) ^ 2 * sin (a + d - x) * sin (a + x) * (q1 * q2)) = 0 := by
    linear_combination P.s12
  have hN' := (mul_eq_zero.mp hN).resolve_left (by positivity)
  refine one_lt_of_line (q1 := q1) (q2 := q2) (s1 := q1 * (n1 - 1)) ha hx hy hd hza hz hxa hyd
    hzd h2ad ?_ ?_ ?_ ?_
  · linear_combination r2
  · linear_combination hB
  · linear_combination hC
  · linear_combination hN'

/-- **THEOREM A ON THE CHART: THE CELL `A` OF THE CHART `(3,-)` (CF19, steps 7 to 11).**  Six vectors
`b_c` of `ℝ³` have a Parseval identity `Σ q_c b_c b_cᵀ = 1`, and their fifteen dot products are the
cosines of the chart `(3,-)` in four angles `a, x, y, d` of the cell `A`.  The weights
`s_c = q_c (b_c ⬝ b_c - 1)` have `q₅ ≠ 0`, `s₆ ≠ 0`, `s₆ ≠ 1`.  Then the weight total is above one.

For the atoms `a_c` of a configuration the vectors are `b_c = a_c / √(a_c ⬝ a_c - 1)` and
`q_c = s_c (a_c ⬝ a_c - 1)`.  The theorem uses no sign of a weight, no independence of the dyads
and no Lemma U.  Field: real-only (the cell and Lemma Phi). -/
theorem one_lt_of_chart {b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ} {q1 q2 q3 q4 q5 q6 a x y d : ℝ}
    (hpars : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4
      + q5 • atomMatrix b5 + q6 • atomMatrix b6 = 1)
    (h12 : b1 ⬝ᵥ b2 = cos (a + 2 * x + y)) (h13 : b1 ⬝ᵥ b3 = cos (2 * a + d))
    (h14 : b1 ⬝ᵥ b4 = cos a) (h15 : b1 ⬝ᵥ b5 = cos x) (h16 : b1 ⬝ᵥ b6 = cos y)
    (h23 : b2 ⬝ᵥ b3 = cos (a + y + d)) (h24 : b2 ⬝ᵥ b4 = cos y)
    (h25 : b2 ⬝ᵥ b5 = cos (a + x + y)) (h26 : b2 ⬝ᵥ b6 = cos a)
    (h34 : b3 ⬝ᵥ b4 = cos (a + d)) (h35 : b3 ⬝ᵥ b5 = cos (x - d))
    (h36 : b3 ⬝ᵥ b6 = cos (2 * a + y + d)) (h45 : b4 ⬝ᵥ b5 = cos (a - x))
    (h46 : b4 ⬝ᵥ b6 = cos (a - y)) (h56 : b5 ⬝ᵥ b6 = cos (x + y))
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hza : a < x + y) (hz : x + y < π - a)
    (hxa : x < a + d) (hyd : a + y + d < π) (hzd : π < 2 * a + x + y + d) (h2ad : 2 * a + d < π)
    (hq5 : q5 ≠ 0) (hs6 : q6 * (b6 ⬝ᵥ b6 - 1) ≠ 0) (hs6' : q6 * (b6 ⬝ᵥ b6 - 1) ≠ 1) :
    1 < q1 * (b1 ⬝ᵥ b1 - 1) + q2 * (b2 ⬝ᵥ b2 - 1) + q3 * (b3 ⬝ᵥ b3 - 1) + q4 * (b4 ⬝ᵥ b4 - 1)
      + q5 * (b5 ⬝ᵥ b5 - 1) + q6 * (b6 ⬝ᵥ b6 - 1) :=
  one_lt_of_chartPairs
    (chartPairs_of_chart hpars h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56)
    ha hx hy hd hza hz hxa hyd hzd h2ad hq5 hs6 hs6'

/-! ## Step 7 of Theorem A: the cell `A` from the signs, and the chart in the phases of the hub 1 -/

/-- The atom matrix of `-b` is the atom matrix of `b`. -/
theorem atomMatrix_neg (b : Fin 3 → ℝ) : atomMatrix (-b) = atomMatrix b := by
  ext i j
  simp only [atomMatrix, Matrix.vecMulVec_apply, Pi.neg_apply]
  ring

/-- `cos w = -cos u` if `w + u` is an odd multiple of `π`. -/
theorem cos_of_add_odd {u w : ℝ} (n : ℤ) (h : w + u = (2 * n + 1) * π) : cos w = -cos u := by
  have hw : w = π - u + n * (2 * π) := by linear_combination h
  rw [hw, cos_add_int_mul_two_pi, cos_pi_sub]

/-- `cos w = cos u` if `w + u` is an even multiple of `π`. -/
theorem cos_of_add_even {u w : ℝ} (n : ℤ) (h : w + u = 2 * n * π) : cos w = cos u := by
  have hw : w = -u + n * (2 * π) := by linear_combination h
  rw [hw, cos_add_int_mul_two_pi, cos_neg]

/-- `cos w = -cos u` if `w - u` is an odd multiple of `π`. -/
theorem cos_of_sub_odd {u w : ℝ} (n : ℤ) (h : w - u = (2 * n + 1) * π) : cos w = -cos u := by
  have hw : w = u + π + n * (2 * π) := by linear_combination h
  rw [hw, cos_add_int_mul_two_pi, cos_add_pi]

/-- `cos w = cos u` if `w - u` is an even multiple of `π`. -/
theorem cos_of_sub_even {u w : ℝ} (n : ℤ) (h : w - u = 2 * n * π) : cos w = cos u := by
  have hw : w = u + n * (2 * π) := by linear_combination h
  rw [hw, cos_add_int_mul_two_pi]

/-- `sin w = sin u` if `w + u` is an odd multiple of `π`. -/
theorem sin_of_add_odd {u w : ℝ} (n : ℤ) (h : w + u = (2 * n + 1) * π) : sin w = sin u := by
  have hw : w = π - u + n * (2 * π) := by linear_combination h
  rw [hw, sin_add_int_mul_two_pi, sin_pi_sub]

/-- `sin w = -sin u` if `w + u` is an even multiple of `π`. -/
theorem sin_of_add_even {u w : ℝ} (n : ℤ) (h : w + u = 2 * n * π) : sin w = -sin u := by
  have hw : w = -u + n * (2 * π) := by linear_combination h
  rw [hw, sin_add_int_mul_two_pi, sin_neg]

/-- A positive sine at an angle of `(-π, 2π)`: the angle is in `(0, π)`. -/
theorem pos_lt_pi_of_sin_pos {θ : ℝ} (h1 : -π < θ) (h2 : θ < 2 * π) (hs : 0 < sin θ) :
    0 < θ ∧ θ < π := by
  constructor
  · by_contra h
    have h3 := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h) h1.le
    linarith
  · by_contra h
    have h' := not_lt.mp h
    have h3 := sin_nonpos_of_nonpos_of_neg_pi_le (x := θ - 2 * π) (by linarith) (by linarith)
    rw [sin_sub_two_pi] at h3
    linarith

/-- A negative sine: the angle is below zero or above `π`. -/
theorem neg_or_pi_lt_of_sin_neg {θ : ℝ} (hs : sin θ < 0) : θ < 0 ∨ π < θ := by
  rcases lt_or_ge θ 0 with h | h
  · exact Or.inl h
  · right
    by_contra h'
    have h3 := sin_nonneg_of_nonneg_of_le_pi h (not_lt.mp h')
    linarith

/-- **THE CELL FROM THE SIGNS (CF19, step 7, the case `sin (x + y) > 0`).**  The four phases
`v, t, x, y` of the hub 1 are in `(0, π)`.  The nine sign conditions of the outside triples and
of the two five-sets hold, and `sin (x + y) > 0`.  Then the six inequalities of the cell hold:
`x + y < t`, `x + y + t > π`, `v + 2t > 2π`, `v + t - x > π`, `v + t + y < 2π`, `v + x + y > π`. -/
theorem cell_of_signs {v t x y : ℝ} (hv : 0 < v) (hv' : v < π) (ht : 0 < t) (ht' : t < π)
    (hx : 0 < x) (hx' : x < π) (hy : 0 < y) (hy' : y < π) (hp : 0 < sin (x + y))
    (s1 : sin (x + y - t) < 0) (s2 : sin (v + t - x) < 0)
    (s3 : 0 < sin (x + y) * sin (t - x)) (s4 : sin (x + y) * sin (y - t) < 0)
    (s5 : sin (x + y + t) < 0) (s6 : 0 < sin (v + t) * sin (x - t)) (s7 : 0 < sin (v + 2 * t))
    (s8 : sin (v + t + y) < 0) (s9 : 0 < sin (v + x + y) * sin (x + y) * sin (x - t)) :
    x + y < t ∧ π < x + y + t ∧ 2 * π < v + 2 * t ∧ π < v + t - x ∧ v + t + y < 2 * π
      ∧ π < v + x + y := by
  have hpi := pi_pos
  have h1 : x + y < π := (pos_lt_pi_of_sin_pos (by linarith) (by linarith) hp).2
  have h2 : 0 < sin (t - x) := (pos_iff_pos_of_mul_pos s3).mp hp
  have h3 : x < t := by
    have h := (pos_lt_pi_of_sin_pos (θ := t - x) (by linarith) (by linarith) h2).1
    linarith
  have h4 : sin (y - t) < 0 := neg_of_mul_neg_right s4 hp.le
  have h6 : x + y < t := by
    rcases neg_or_pi_lt_of_sin_neg s1 with h | h <;> linarith
  have h7 : π < x + y + t := by
    rcases neg_or_pi_lt_of_sin_neg s5 with h | h <;> linarith
  have h8 : sin (x - t) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have h9 : sin (v + t) < 0 := by
    rcases mul_pos_iff.mp s6 with ⟨_, hb⟩ | ⟨ha, _⟩
    · linarith
    · exact ha
  have h10 : π < v + t := by
    rcases neg_or_pi_lt_of_sin_neg h9 with h | h <;> linarith
  have h11 : 2 * π < v + 2 * t := by
    have e : sin (v + 2 * t - 2 * π) = sin (v + 2 * t) := sin_sub_two_pi _
    have h := (pos_lt_pi_of_sin_pos (θ := v + 2 * t - 2 * π) (by linarith) (by linarith)
      (by rw [e]; exact s7)).1
    linarith
  have h12 : v + t + y < 2 * π := by
    have e : sin (v + t + y - 2 * π) = sin (v + t + y) := sin_sub_two_pi _
    rcases neg_or_pi_lt_of_sin_neg (θ := v + t + y - 2 * π) (by rw [e]; exact s8) with h | h
      <;> linarith
  have h13 : sin (v + x + y) < 0 := by
    rcases mul_pos_iff.mp s9 with ⟨_, hb⟩ | ⟨ha, _⟩
    · linarith
    · exact neg_of_mul_neg_left ha hp.le
  have h14 : π < v + x + y := by
    rcases neg_or_pi_lt_of_sin_neg h13 with h | h <;> linarith
  have h15 : π < v + t - x := by
    rcases neg_or_pi_lt_of_sin_neg s2 with h | h <;> linarith
  exact ⟨h6, h7, h11, h15, h12, h14⟩

/-- **THE CHART `(3,-)` IN THE PHASES OF THE HUB 1, THE CASE `sin (x + y) > 0` (CF19, steps 7 to
11).**  The fifteen dot products are the cosines of CF19 step 7 in the phases `v, t, x, y` of
`(0, π)`, the nine sign conditions hold and `sin (x + y) > 0`.  Then the weight total is above
one.  The proof changes the signs of `b₂`, `b₄` and uses `a = π - t`, `d = v + 2t - 2π` in
`Gtz.ElevenA.one_lt_of_chart`. -/
theorem one_lt_of_phase_chart_pos {b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ}
    {q1 q2 q3 q4 q5 q6 v t x y : ℝ}
    (hpars : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4
      + q5 • atomMatrix b5 + q6 • atomMatrix b6 = 1)
    (h12 : b1 ⬝ᵥ b2 = cos (2 * x + y - t)) (h13 : b1 ⬝ᵥ b3 = cos v) (h14 : b1 ⬝ᵥ b4 = cos t)
    (h15 : b1 ⬝ᵥ b5 = cos x) (h16 : b1 ⬝ᵥ b6 = cos y) (h23 : b2 ⬝ᵥ b3 = cos (v + t + y))
    (h24 : b2 ⬝ᵥ b4 = cos y) (h25 : b2 ⬝ᵥ b5 = cos (t - x - y)) (h26 : b2 ⬝ᵥ b6 = cos t)
    (h34 : b3 ⬝ᵥ b4 = cos (v + t)) (h35 : b3 ⬝ᵥ b5 = cos (v + 2 * t - x))
    (h36 : b3 ⬝ᵥ b6 = cos (v + y)) (h45 : b4 ⬝ᵥ b5 = cos (t + x)) (h46 : b4 ⬝ᵥ b6 = cos (t + y))
    (h56 : b5 ⬝ᵥ b6 = cos (x + y))
    (hv : 0 < v) (hv' : v < π) (ht : 0 < t) (ht' : t < π) (hx : 0 < x) (hx' : x < π)
    (hy : 0 < y) (hy' : y < π) (hp : 0 < sin (x + y))
    (s1 : sin (x + y - t) < 0) (s2 : sin (v + t - x) < 0)
    (s3 : 0 < sin (x + y) * sin (t - x)) (s4 : sin (x + y) * sin (y - t) < 0)
    (s5 : sin (x + y + t) < 0) (s6 : 0 < sin (v + t) * sin (x - t)) (s7 : 0 < sin (v + 2 * t))
    (s8 : sin (v + t + y) < 0) (s9 : 0 < sin (v + x + y) * sin (x + y) * sin (x - t))
    (hq5 : q5 ≠ 0) (hs6 : q6 * (b6 ⬝ᵥ b6 - 1) ≠ 0) (hs6' : q6 * (b6 ⬝ᵥ b6 - 1) ≠ 1) :
    1 < q1 * (b1 ⬝ᵥ b1 - 1) + q2 * (b2 ⬝ᵥ b2 - 1) + q3 * (b3 ⬝ᵥ b3 - 1) + q4 * (b4 ⬝ᵥ b4 - 1)
      + q5 * (b5 ⬝ᵥ b5 - 1) + q6 * (b6 ⬝ᵥ b6 - 1) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ :=
    cell_of_signs hv hv' ht ht' hx hx' hy hy' hp s1 s2 s3 s4 s5 s6 s7 s8 s9
  have hpars' : q1 • atomMatrix b1 + q2 • atomMatrix (-b2) + q3 • atomMatrix b3
      + q4 • atomMatrix (-b4) + q5 • atomMatrix b5 + q6 • atomMatrix b6 = 1 := by
    rw [atomMatrix_neg, atomMatrix_neg]
    exact hpars
  have key := one_lt_of_chart (a := π - t) (x := x) (y := y) (d := v + 2 * t - 2 * π) hpars'
    (by rw [dotProduct_neg, h12]; exact (cos_of_sub_odd 0 (by push_cast; ring)).symm)
    (by rw [h13]; exact (cos_of_sub_even 0 (by push_cast; ring)).symm)
    (by rw [dotProduct_neg, h14]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
    h15 h16
    (by rw [neg_dotProduct, h23]; exact (cos_of_sub_odd (-1) (by push_cast; ring)).symm)
    (by rw [neg_dotProduct, dotProduct_neg, neg_neg, h24])
    (by rw [neg_dotProduct, h25]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
    (by rw [neg_dotProduct, h26]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
    (by rw [dotProduct_neg, h34]; exact (cos_of_sub_odd (-1) (by push_cast; ring)).symm)
    (by rw [h35]; exact (cos_of_add_even 1 (by push_cast; ring)).symm)
    (by rw [h36]; exact (cos_of_sub_even 0 (by push_cast; ring)).symm)
    (by rw [neg_dotProduct, h45]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
    (by rw [neg_dotProduct, h46]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
    h56
    (by linarith) hx hy (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hq5 hs6 hs6'
  rw [neg_dotProduct, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg, neg_neg] at key
  exact key

/-- **THE CHART `(3,-)` IN THE PHASES OF THE HUB 1 (CF19, steps 7 to 11).**  The fifteen dot
products are the cosines of CF19 step 7 in the phases `v, t, x, y` of `(0, π)`, and the nine
sign conditions of step 7 hold (they are the signs of the nine outside determinants and of the
two five-set determinants).  Then the weight total is above one.

The case `sin (x + y) < 0` is the image of the first case under the inversion
`(v, t, x, y) ↦ (π - v, π - t, π - x, π - y)`, the sign change of `b₃, b₄, b₅, b₆`. -/
theorem one_lt_of_phase_chart {b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ} {q1 q2 q3 q4 q5 q6 v t x y : ℝ}
    (hpars : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4
      + q5 • atomMatrix b5 + q6 • atomMatrix b6 = 1)
    (h12 : b1 ⬝ᵥ b2 = cos (2 * x + y - t)) (h13 : b1 ⬝ᵥ b3 = cos v) (h14 : b1 ⬝ᵥ b4 = cos t)
    (h15 : b1 ⬝ᵥ b5 = cos x) (h16 : b1 ⬝ᵥ b6 = cos y) (h23 : b2 ⬝ᵥ b3 = cos (v + t + y))
    (h24 : b2 ⬝ᵥ b4 = cos y) (h25 : b2 ⬝ᵥ b5 = cos (t - x - y)) (h26 : b2 ⬝ᵥ b6 = cos t)
    (h34 : b3 ⬝ᵥ b4 = cos (v + t)) (h35 : b3 ⬝ᵥ b5 = cos (v + 2 * t - x))
    (h36 : b3 ⬝ᵥ b6 = cos (v + y)) (h45 : b4 ⬝ᵥ b5 = cos (t + x)) (h46 : b4 ⬝ᵥ b6 = cos (t + y))
    (h56 : b5 ⬝ᵥ b6 = cos (x + y))
    (hv : 0 < v) (hv' : v < π) (ht : 0 < t) (ht' : t < π) (hx : 0 < x) (hx' : x < π)
    (hy : 0 < y) (hy' : y < π)
    (s1 : sin (x + y - t) < 0) (s2 : sin (v + t - x) < 0)
    (s3 : 0 < sin (x + y) * sin (t - x)) (s4 : sin (x + y) * sin (y - t) < 0)
    (s5 : sin (x + y + t) < 0) (s6 : 0 < sin (v + t) * sin (x - t)) (s7 : 0 < sin (v + 2 * t))
    (s8 : sin (v + t + y) < 0) (s9 : 0 < sin (v + x + y) * sin (x + y) * sin (x - t))
    (hq5 : q5 ≠ 0) (hs6 : q6 * (b6 ⬝ᵥ b6 - 1) ≠ 0) (hs6' : q6 * (b6 ⬝ᵥ b6 - 1) ≠ 1) :
    1 < q1 * (b1 ⬝ᵥ b1 - 1) + q2 * (b2 ⬝ᵥ b2 - 1) + q3 * (b3 ⬝ᵥ b3 - 1) + q4 * (b4 ⬝ᵥ b4 - 1)
      + q5 * (b5 ⬝ᵥ b5 - 1) + q6 * (b6 ⬝ᵥ b6 - 1) := by
  rcases lt_trichotomy (sin (x + y)) 0 with hn | h0 | hp
  · -- the inversion
    have e1 : sin (π - x + (π - y)) = -sin (x + y) := sin_of_add_even 1 (by push_cast; ring)
    have e2 : sin (π - x + (π - y) - (π - t)) = sin (x + y - t) :=
      sin_of_add_odd 0 (by push_cast; ring)
    have e3 : sin (π - v + (π - t) - (π - x)) = sin (v + t - x) :=
      sin_of_add_odd 0 (by push_cast; ring)
    have e4 : sin (π - t - (π - x)) = -sin (t - x) := sin_of_add_even 0 (by push_cast; ring)
    have e5 : sin (π - y - (π - t)) = -sin (y - t) := sin_of_add_even 0 (by push_cast; ring)
    have e6 : sin (π - x + (π - y) + (π - t)) = sin (x + y + t) :=
      sin_of_add_odd 1 (by push_cast; ring)
    have e7 : sin (π - v + (π - t)) = -sin (v + t) := sin_of_add_even 1 (by push_cast; ring)
    have e8 : sin (π - x - (π - t)) = -sin (x - t) := sin_of_add_even 0 (by push_cast; ring)
    have e9 : sin (π - v + 2 * (π - t)) = sin (v + 2 * t) :=
      sin_of_add_odd 1 (by push_cast; ring)
    have e10 : sin (π - v + (π - t) + (π - y)) = sin (v + t + y) :=
      sin_of_add_odd 1 (by push_cast; ring)
    have e11 : sin (π - v + (π - x) + (π - y)) = sin (v + x + y) :=
      sin_of_add_odd 1 (by push_cast; ring)
    have hpars' : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix (-b3)
        + q4 • atomMatrix (-b4) + q5 • atomMatrix (-b5) + q6 • atomMatrix (-b6) = 1 := by
      rw [atomMatrix_neg, atomMatrix_neg, atomMatrix_neg, atomMatrix_neg]
      exact hpars
    have hs6n : q6 * (-b6 ⬝ᵥ -b6 - 1) ≠ 0 := by
      rw [neg_dotProduct, dotProduct_neg, neg_neg]
      exact hs6
    have hs6n' : q6 * (-b6 ⬝ᵥ -b6 - 1) ≠ 1 := by
      rw [neg_dotProduct, dotProduct_neg, neg_neg]
      exact hs6'
    have key := one_lt_of_phase_chart_pos (v := π - v) (t := π - t) (x := π - x) (y := π - y)
      hpars'
      (by rw [h12]; exact (cos_of_add_even 1 (by push_cast; ring)).symm)
      (by rw [dotProduct_neg, h13]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
      (by rw [dotProduct_neg, h14]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
      (by rw [dotProduct_neg, h15]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
      (by rw [dotProduct_neg, h16]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
      (by rw [dotProduct_neg, h23]; exact (cos_of_add_odd 1 (by push_cast; ring)).symm)
      (by rw [dotProduct_neg, h24]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
      (by rw [dotProduct_neg, h25]; exact (cos_of_add_odd (-1) (by push_cast; ring)).symm)
      (by rw [dotProduct_neg, h26]; exact (cos_of_add_odd 0 (by push_cast; ring)).symm)
      (by rw [neg_dotProduct, dotProduct_neg, neg_neg, h34]
          exact (cos_of_add_even 1 (by push_cast; ring)).symm)
      (by rw [neg_dotProduct, dotProduct_neg, neg_neg, h35]
          exact (cos_of_add_even 1 (by push_cast; ring)).symm)
      (by rw [neg_dotProduct, dotProduct_neg, neg_neg, h36]
          exact (cos_of_add_even 1 (by push_cast; ring)).symm)
      (by rw [neg_dotProduct, dotProduct_neg, neg_neg, h45]
          exact (cos_of_add_even 1 (by push_cast; ring)).symm)
      (by rw [neg_dotProduct, dotProduct_neg, neg_neg, h46]
          exact (cos_of_add_even 1 (by push_cast; ring)).symm)
      (by rw [neg_dotProduct, dotProduct_neg, neg_neg, h56]
          exact (cos_of_add_even 1 (by push_cast; ring)).symm)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      (by rw [e1]; linarith)
      (by rw [e2]; exact s1)
      (by rw [e3]; exact s2)
      (by rw [e1, e4, neg_mul_neg]; exact s3)
      (by rw [e1, e5, neg_mul_neg]; exact s4)
      (by rw [e6]; exact s5)
      (by rw [e7, e8, neg_mul_neg]; exact s6)
      (by rw [e9]; exact s7)
      (by rw [e10]; exact s8)
      (by
        rw [e11, e1, e8]
        have e : sin (v + x + y) * -sin (x + y) * -sin (x - t)
            = sin (v + x + y) * sin (x + y) * sin (x - t) := by ring
        rw [e]
        exact s9)
      hq5 hs6n hs6n'
    rw [neg_dotProduct, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      neg_dotProduct, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg, neg_neg] at key
    exact key
  · rw [h0, zero_mul] at s3
    exact absurd s3 (lt_irrefl 0)
  · exact one_lt_of_phase_chart_pos hpars h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45
      h46 h56 hv hv' ht ht' hx hx' hy hy' hp s1 s2 s3 s4 s5 s6 s7 s8 s9 hq5 hs6 hs6'

/-! ## Step 7 with the determinants: the identity `(c)` for the seven triples -/

/-- The determinant of the cosines of the triple `124` in the phases of the hub 1 (the letters `a, x, y, d` are the phases `v, t, x, y`): the identity `(c)` of CF19 step 0. -/
theorem det_124 (_a x y d : ℝ) :
    1 - cos (2 * y + d - x) ^ 2 - cos x ^ 2 - cos d ^ 2 + 2 * cos (2 * y + d - x) * cos x * cos d
      = 4 * (sin (y + d) * sin (x - y)) * sin (y + d - x) * sin y := by
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  have hd := sin_sq_add_cos_sq d
  simp only [cos_add, cos_sub, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (-sin d ^ 2 + 4 * cos y * sin y * cos d * sin d - 4 * cos y * sin y ^ 3 * cos d * sin d
      + 4 * cos y ^ 2 * sin d ^ 2 - 4 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2
      - 4 * cos y ^ 3 * sin y * cos d * sin d - 4 * cos y ^ 4 * sin d ^ 2) * hx
      +
      (-4 * cos y * sin y * cos d * sin d - 4 * cos y ^ 2 * sin d ^ 2
      + 4 * cos x * sin x * cos d * sin d + 4 * cos x * sin x * sin y ^ 2 * cos d * sin d
      + 4 * cos x * sin x * cos y * sin y * sin d ^ 2
      - 8 * cos x * sin x * cos y * sin y * cos d ^ 2
      - 8 * cos x * sin x * cos y ^ 2 * cos d * sin d + 4 * cos x ^ 2 * cos d ^ 2
      + 4 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2 + 12 * cos x ^ 2 * cos y * sin y * cos d * sin d
      + 4 * cos x ^ 2 * cos y ^ 2 * sin d ^ 2 - 4 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2) * hy
      +
      (-1 + cos x ^ 2) * hd

/-- The determinant of the cosines of the triple `245` in the phases of the hub 1 (the letters `a, x, y, d` are the phases `v, t, x, y`): the identity `(c)` of CF19 step 0. -/
theorem det_245 (_a x y d : ℝ) :
    1 - cos d ^ 2 - cos (x - y - d) ^ 2 - cos (x + y) ^ 2 + 2 * cos d * cos (x - y - d) * cos (x
    + y)
      = 4 * sin x * sin y * (sin (y + d) * sin (d - x)) := by
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  have hd := sin_sq_add_cos_sq d
  simp only [cos_add, cos_sub, sin_add, sin_sub]
  linear_combination
      (-sin y ^ 2 + sin y ^ 2 * cos d ^ 2 - cos y ^ 2 * sin d ^ 2) * hx
      +
      (-1 + cos d ^ 2 + cos x ^ 2 - cos x ^ 2 * sin d ^ 2 - cos x ^ 2 * cos d ^ 2) * hy
      +
      (-cos y ^ 2 - 2 * cos x * sin x * cos y * sin y - cos x ^ 2
      + 2 * cos x ^ 2 * cos y ^ 2) * hd

/-- The determinant of the cosines of the triple `456` in the phases of the hub 1 (the letters `a, x, y, d` are the phases `v, t, x, y`): the identity `(c)` of CF19 step 0. -/
theorem det_456 (_a x y d : ℝ) :
    1 - cos (x + y) ^ 2 - cos (x + d) ^ 2 - cos (y + d) ^ 2 + 2 * cos (x + y) * cos (x
    + d) * cos (y + d)
      = 4 * sin y * sin d * sin x * sin (x + y + d) := by
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  have hd := sin_sq_add_cos_sq d
  simp only [cos_add, sin_add]
  linear_combination
      (-sin d ^ 2 - sin y ^ 2 + 2 * sin y ^ 2 * sin d ^ 2
      - 2 * cos y * sin y * cos d * sin d) * hx
      +
      (-1 + sin d ^ 2 - 2 * cos x * sin x * cos d * sin d + cos x ^ 2
      - 2 * cos x ^ 2 * sin d ^ 2) * hy
      +
      (-cos y ^ 2 - 2 * cos x * sin x * cos y * sin y - cos x ^ 2
      + 2 * cos x ^ 2 * cos y ^ 2) * hd

/-- The determinant of the cosines of the triple `135` in the phases of the hub 1 (the letters `a, x, y, d` are the phases `v, t, x, y`): the identity `(c)` of CF19 step 0. -/
theorem det_135 (a x y _d : ℝ) :
    1 - cos a ^ 2 - cos y ^ 2 - cos (a + 2 * x - y) ^ 2 + 2 * cos a * cos y * cos (a + 2 * x - y)
      = 4 * (sin (a + x) * sin (y - x)) * sin (a + x - y) * sin x := by
  have ha := sin_sq_add_cos_sq a
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_sub, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (-sin y ^ 2 - 4 * cos x * sin x * cos y * sin y + 4 * cos x * sin x ^ 3 * cos y * sin y
      + 4 * cos x ^ 2 * sin y ^ 2 - 4 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2
      + 4 * cos x ^ 3 * sin x * cos y * sin y - 4 * cos x ^ 4 * sin y ^ 2) * ha
      +
      (4 * cos x * sin x * cos y * sin y - 4 * cos x ^ 2 * sin y ^ 2
      + 4 * cos a * sin a * cos y * sin y + 4 * cos a * sin a * sin x ^ 2 * cos y * sin y
      - 4 * cos a * sin a * cos x * sin x * sin y ^ 2
      + 8 * cos a * sin a * cos x * sin x * cos y ^ 2
      - 8 * cos a * sin a * cos x ^ 2 * cos y * sin y + 4 * cos a ^ 2 * cos y ^ 2
      + 4 * cos a ^ 2 * sin x ^ 2 * cos y ^ 2 - 12 * cos a ^ 2 * cos x * sin x * cos y * sin y
      + 4 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2 - 4 * cos a ^ 2 * cos x ^ 2 * cos y ^ 2) * hx
      +
      (-1 + cos a ^ 2) * hy

/-- The determinant of the cosines of the triple `345` in the phases of the hub 1 (the letters `a, x, y, d` are the phases `v, t, x, y`): the identity `(c)` of CF19 step 0. -/
theorem det_345 (a x y _d : ℝ) :
    1 - cos (a + x) ^ 2 - cos (a + 2 * x - y) ^ 2 - cos (x + y) ^ 2 + 2 * cos (a + x) * cos (a
    + 2 * x - y) * cos (x + y)
      = 4 * sin x * sin y * (sin (a + x - y) * sin (a + 2 * x)) := by
  have ha := sin_sq_add_cos_sq a
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  simp only [cos_add, cos_sub, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (-sin y ^ 2 - sin x ^ 2 + 2 * sin x ^ 2 * sin y ^ 2 + 2 * cos x * sin x * cos y * sin y
      - 4 * cos x * sin x ^ 3 * cos y * sin y + 4 * cos x ^ 2 * sin y ^ 2
      - 4 * cos x ^ 2 * sin x ^ 2 * sin y ^ 2 - 4 * cos x ^ 3 * sin x * cos y * sin y
      - 4 * cos x ^ 4 * sin y ^ 2) * ha
      +
      (-1 + sin y ^ 2 - 4 * cos x * sin x * cos y * sin y - 4 * cos x ^ 2 * sin y ^ 2
      + 2 * cos a * sin a * cos y * sin y - 4 * cos a * sin a * cos x * sin x * sin y ^ 2
      - 4 * cos a * sin a * cos x ^ 2 * cos y * sin y + cos a ^ 2 - 2 * cos a ^ 2 * sin y ^ 2
      - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y
      + 4 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2) * hx
      +
      (-cos x ^ 2 - 2 * cos a * sin a * cos x * sin x - cos a ^ 2
      + 2 * cos a ^ 2 * cos x ^ 2) * hy

/-- The determinant of the cosines of the triple `346` in the phases of the hub 1 (the letters `a, x, y, d` are the phases `v, t, x, y`): the identity `(c)` of CF19 step 0. -/
theorem det_346 (a x _y d : ℝ) :
    1 - cos (a + x) ^ 2 - cos (a + d) ^ 2 - cos (x + d) ^ 2 + 2 * cos (a + x) * cos (a
    + d) * cos (x + d)
      = 4 * sin d * sin x * sin a * sin (a + x + d) := by
  have ha := sin_sq_add_cos_sq a
  have hx := sin_sq_add_cos_sq x
  have hd := sin_sq_add_cos_sq d
  simp only [cos_add, sin_add]
  linear_combination
      (-sin d ^ 2 - sin x ^ 2 + 2 * sin x ^ 2 * sin d ^ 2
      - 2 * cos x * sin x * cos d * sin d) * ha
      +
      (-1 + sin d ^ 2 - 2 * cos a * sin a * cos d * sin d + cos a ^ 2
      - 2 * cos a ^ 2 * sin d ^ 2) * hx
      +
      (-cos x ^ 2 - 2 * cos a * sin a * cos x * sin x - cos a ^ 2
      + 2 * cos a ^ 2 * cos x ^ 2) * hd

/-- The determinant of the cosines of the triple `123` in the phases of the hub 1 (the letters `a, x, y, d` are the phases `v, t, x, y`): the identity `(c)` of CF19 step 0. -/
theorem det_123 (a x y d : ℝ) :
    1 - cos (2 * y + d - x) ^ 2 - cos a ^ 2 - cos (a + x + d) ^ 2 + 2 * cos (2 * y + d
    - x) * cos a * cos (a + x + d)
      = 4 * (sin (a + y + d) * sin (y + d) * sin (y - x)) * sin (a + x - y) := by
  have ha := sin_sq_add_cos_sq a
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  have hd := sin_sq_add_cos_sq d
  simp only [cos_add, cos_sub, cos_two_mul, sin_add, sin_sub, sin_two_mul]
  linear_combination
      (-sin x ^ 2 * cos d ^ 2 - 4 * sin x ^ 2 * cos y * sin y ^ 3 * cos d * sin d
      - 4 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2
      + 4 * sin x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2
      + 4 * sin x ^ 2 * cos y ^ 3 * sin y * cos d * sin d - 2 * cos x * sin x * cos d * sin d
      + 4 * cos x * sin x * sin y ^ 4 * cos d * sin d
      + 4 * cos x * sin x * cos y * sin y ^ 3 * sin d ^ 2
      - 4 * cos x * sin x * cos y * sin y ^ 3 * cos d ^ 2
      - 8 * cos x * sin x * cos y ^ 2 * sin y ^ 2 * cos d * sin d
      - 4 * cos x * sin x * cos y ^ 3 * sin y * sin d ^ 2
      + 4 * cos x * sin x * cos y ^ 3 * sin y * cos d ^ 2
      + 4 * cos x * sin x * cos y ^ 4 * cos d * sin d - cos x ^ 2 * sin d ^ 2
      + 4 * cos x ^ 2 * cos y * sin y ^ 3 * cos d * sin d
      + 4 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2
      - 4 * cos x ^ 2 * cos y ^ 2 * sin y ^ 2 * cos d ^ 2
      - 4 * cos x ^ 2 * cos y ^ 3 * sin y * cos d * sin d) * ha
      +
      (-sin d ^ 2 - cos d ^ 2 + 4 * cos y * sin y * cos d * sin d
      - 4 * cos y * sin y ^ 3 * cos d * sin d + 4 * cos y ^ 2 * sin d ^ 2
      - 4 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2 - 4 * cos y ^ 3 * sin y * cos d * sin d
      - 4 * cos y ^ 4 * sin d ^ 2 - 4 * cos a * sin a * cos y * sin y * cos d ^ 2
      + 4 * cos a * sin a * cos y * sin y ^ 3 * cos d ^ 2
      - 4 * cos a * sin a * cos y ^ 2 * cos d * sin d
      + 4 * cos a * sin a * cos y ^ 2 * sin y ^ 2 * cos d * sin d
      + 4 * cos a * sin a * cos y ^ 3 * sin y * cos d ^ 2
      + 4 * cos a * sin a * cos y ^ 4 * cos d * sin d + cos a ^ 2 * sin d ^ 2
      + cos a ^ 2 * cos d ^ 2 - 4 * cos a ^ 2 * cos y * sin y * cos d * sin d
      + 4 * cos a ^ 2 * cos y * sin y ^ 3 * cos d * sin d - 4 * cos a ^ 2 * cos y ^ 2 * sin d ^ 2
      + 4 * cos a ^ 2 * cos y ^ 2 * sin y ^ 2 * sin d ^ 2
      + 4 * cos a ^ 2 * cos y ^ 3 * sin y * cos d * sin d
      + 4 * cos a ^ 2 * cos y ^ 4 * sin d ^ 2) * hx
      +
      (-4 * cos y * sin y * cos d * sin d - 4 * cos y ^ 2 * sin d ^ 2
      + 4 * cos x * sin x * cos d * sin d + 4 * cos x * sin x * sin y ^ 2 * cos d * sin d
      + 4 * cos x * sin x * cos y * sin y * sin d ^ 2
      - 4 * cos x * sin x * cos y * sin y * cos d ^ 2
      - 4 * cos x * sin x * cos y ^ 2 * cos d * sin d
      + 8 * cos x ^ 2 * cos y * sin y * cos d * sin d + 4 * cos x ^ 2 * cos y ^ 2 * sin d ^ 2
      - 4 * cos x ^ 2 * cos y ^ 2 * cos d ^ 2 + 4 * cos a * sin a * cos y * sin y * cos d ^ 2
      + 4 * cos a * sin a * cos y ^ 2 * cos d * sin d
      - 4 * cos a * sin a * cos x * sin x * cos d ^ 2
      - 4 * cos a * sin a * cos x * sin x * sin y ^ 2 * cos d ^ 2
      + 4 * cos a * sin a * cos x * sin x * cos y ^ 2 * sin d ^ 2
      - 4 * cos a * sin a * cos x ^ 2 * cos d * sin d
      - 4 * cos a * sin a * cos x ^ 2 * sin y ^ 2 * cos d * sin d
      - 4 * cos a * sin a * cos x ^ 2 * cos y * sin y * sin d ^ 2
      - 4 * cos a * sin a * cos x ^ 2 * cos y * sin y * cos d ^ 2
      - 4 * cos a * sin a * cos x ^ 2 * cos y ^ 2 * cos d * sin d
      + 4 * cos a ^ 2 * cos y * sin y * cos d * sin d + 4 * cos a ^ 2 * cos y ^ 2 * sin d ^ 2
      - 4 * cos a ^ 2 * cos x * sin x * cos d * sin d
      - 4 * cos a ^ 2 * cos x * sin x * sin y ^ 2 * cos d * sin d
      - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y * sin d ^ 2
      - 4 * cos a ^ 2 * cos x * sin x * cos y * sin y * cos d ^ 2
      - 4 * cos a ^ 2 * cos x * sin x * cos y ^ 2 * cos d * sin d
      + 4 * cos a ^ 2 * cos x ^ 2 * cos d ^ 2 + 4 * cos a ^ 2 * cos x ^ 2 * sin y ^ 2 * cos d ^ 2
      - 4 * cos a ^ 2 * cos x ^ 2 * cos y ^ 2 * sin d ^ 2) * hy
      +
      (-1 + cos a ^ 2) * hd


/-- A product `4 P s c` is negative, `c` is positive and `s` is not positive.  Then `s` is
negative and `P` is positive. -/
theorem signs_of_neg {P s c : ℝ} (h : 4 * P * s * c < 0) (hc : 0 < c) (hs : s ≤ 0) :
    s < 0 ∧ 0 < P := by
  have hs' : s < 0 := by
    refine lt_of_le_of_ne hs ?_
    rintro rfl
    simp at h
  refine ⟨hs', ?_⟩
  by_contra hP
  have h1 : 0 ≤ P * s := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hP) hs
  have h2 := mul_nonneg h1 hc.le
  have e : 4 * P * s * c = 4 * (P * s * c) := by ring
  rw [e] at h
  linarith

/-- **THE CHART `(3,-)` IN THE PHASES OF THE HUB 1, WITH THE DETERMINANTS (CF19, steps 7 to 11).**
The fifteen dot products are the cosines of CF19 step 7 in the phases `v, t, x, y` of `(0, π)`.
The determinants of the cosines of the seven triples `123, 124, 135, 245, 345, 346, 456` are
negative (the gaps of these triples are not positive semidefinite).  The two conditions `(R5)`
of the five-sets `13456`, `23456` are in the form `sin (v + t - x) ≤ 0`, `sin (x + y - t) ≤ 0`
(the formula `(F5)` with positive sines of `v, t, x, y`).  Then the weight total is above one.

The triples `126` and `356` are not necessary: their determinants follow. -/
theorem one_lt_of_phase_chart_det {b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ}
    {q1 q2 q3 q4 q5 q6 v t x y : ℝ}
    (hpars : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4
      + q5 • atomMatrix b5 + q6 • atomMatrix b6 = 1)
    (h12 : b1 ⬝ᵥ b2 = cos (2 * x + y - t)) (h13 : b1 ⬝ᵥ b3 = cos v) (h14 : b1 ⬝ᵥ b4 = cos t)
    (h15 : b1 ⬝ᵥ b5 = cos x) (h16 : b1 ⬝ᵥ b6 = cos y) (h23 : b2 ⬝ᵥ b3 = cos (v + t + y))
    (h24 : b2 ⬝ᵥ b4 = cos y) (h25 : b2 ⬝ᵥ b5 = cos (t - x - y)) (h26 : b2 ⬝ᵥ b6 = cos t)
    (h34 : b3 ⬝ᵥ b4 = cos (v + t)) (h35 : b3 ⬝ᵥ b5 = cos (v + 2 * t - x))
    (h36 : b3 ⬝ᵥ b6 = cos (v + y)) (h45 : b4 ⬝ᵥ b5 = cos (t + x)) (h46 : b4 ⬝ᵥ b6 = cos (t + y))
    (h56 : b5 ⬝ᵥ b6 = cos (x + y))
    (hv : 0 < v) (hv' : v < π) (ht : 0 < t) (ht' : t < π) (hx : 0 < x) (hx' : x < π)
    (hy : 0 < y) (hy' : y < π)
    (r1 : sin (v + t - x) ≤ 0) (r2 : sin (x + y - t) ≤ 0)
    (d124 : 1 - cos (2 * x + y - t) ^ 2 - cos t ^ 2 - cos y ^ 2
      + 2 * cos (2 * x + y - t) * cos t * cos y < 0)
    (d245 : 1 - cos y ^ 2 - cos (t - x - y) ^ 2 - cos (t + x) ^ 2
      + 2 * cos y * cos (t - x - y) * cos (t + x) < 0)
    (d456 : 1 - cos (t + x) ^ 2 - cos (t + y) ^ 2 - cos (x + y) ^ 2
      + 2 * cos (t + x) * cos (t + y) * cos (x + y) < 0)
    (d135 : 1 - cos v ^ 2 - cos x ^ 2 - cos (v + 2 * t - x) ^ 2
      + 2 * cos v * cos x * cos (v + 2 * t - x) < 0)
    (d345 : 1 - cos (v + t) ^ 2 - cos (v + 2 * t - x) ^ 2 - cos (t + x) ^ 2
      + 2 * cos (v + t) * cos (v + 2 * t - x) * cos (t + x) < 0)
    (d346 : 1 - cos (v + t) ^ 2 - cos (v + y) ^ 2 - cos (t + y) ^ 2
      + 2 * cos (v + t) * cos (v + y) * cos (t + y) < 0)
    (d123 : 1 - cos (2 * x + y - t) ^ 2 - cos v ^ 2 - cos (v + t + y) ^ 2
      + 2 * cos (2 * x + y - t) * cos v * cos (v + t + y) < 0)
    (hq5 : q5 ≠ 0) (hs6 : q6 * (b6 ⬝ᵥ b6 - 1) ≠ 0) (hs6' : q6 * (b6 ⬝ᵥ b6 - 1) ≠ 1) :
    1 < q1 * (b1 ⬝ᵥ b1 - 1) + q2 * (b2 ⬝ᵥ b2 - 1) + q3 * (b3 ⬝ᵥ b3 - 1) + q4 * (b4 ⬝ᵥ b4 - 1)
      + q5 * (b5 ⬝ᵥ b5 - 1) + q6 * (b6 ⬝ᵥ b6 - 1) := by
  have hsv : 0 < sin v := sin_pos_of_pos_of_lt_pi hv hv'
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht ht'
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx hx'
  have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy hy'
  rw [det_124 v t x y] at d124
  obtain ⟨s1, s3⟩ := signs_of_neg d124 hsx r2
  rw [det_135 v t x y] at d135
  obtain ⟨s2, s6⟩ := signs_of_neg d135 hst r1
  rw [det_245 v t x y] at d245
  have s4 := neg_of_mul_neg_right d245 (by positivity)
  rw [det_456 v t x y] at d456
  have s5 := neg_of_mul_neg_right d456 (by positivity)
  rw [show t + x + y = x + y + t by ring] at s5
  rw [det_345 v t x y] at d345
  have s7 := pos_of_mul_neg_right (neg_of_mul_neg_right d345 (by positivity)) s2.le
  rw [det_346 v t x y] at d346
  have s8 := neg_of_mul_neg_right d346 (by positivity)
  rw [det_123 v t x y] at d123
  have s9' := pos_of_mul_neg_left d123 s2.le
  have s9 : 0 < sin (v + x + y) * sin (x + y) * sin (x - t) := by linarith
  exact one_lt_of_phase_chart hpars h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    hv hv' ht ht' hx hx' hy hy' s1 s2 s3 s4 s5 s6 s7 s8 s9 hq5 hs6 hs6'

end ElevenA

end Gtz
