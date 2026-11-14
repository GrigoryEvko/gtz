/-
# The class 15868: Theorem Q, Lemma H4 and Theorem E11 after the gauge (agent LA20)

## What this module does

The class with the mask 15868 of the campaign reports is the class 12.E without its light
triple.  Agent CF22 (report `cf22_report.txt`, section 2) gives its proof text: Theorem E11.
In the frame of the type C the three matching triples `Tb = h₂ x₁ x₃`, `Td = h₃ x₁ x₃` and
`Te = h₂ x₂ x₃` are tight, and the two matching triples `Ta = h₁ x₂ x₃` and `Tc = h₃ x₁ x₂` are
not above.  This module has the parts of Theorem E11 after the gauge:

1. **Theorem Q** (`GQ_pos`, `quad_identity`, `gap_pos`): on the stratum `A₂ B₂ = m`,
   `A₃ (1 + B₂) = m - 1`, `B₁ (1 + A₂) = m - 1` the gap `16 N₀ - F₀²` of the generator of the
   type C is `256 S² Γ / (al be)²`, and `(m - 1)⁴ Γ` is a polynomial of the degree two in each
   of the two slacks `s, t` with nine coefficients that are positive.
2. **Lemma H4** (`fourth_bracket`): the scalar form.  Three brackets of a pattern of the type H
   are zero.  Then the fourth bracket is zero.
3. **The stratum of a gauge** (`stratum_of_gauge`): the five matching triples give the three
   relations of the stratum and the two slack relations.
4. **Theorem E11 after the gauge** (`one_lt_sum_of_gauge`): a canonical gauge of the type C with
   the five matching triples gives a weight sum above one (the steps E11.5 to E11.7 of CF22).

5. **The readings** (`exists_base`): the first step (P0) of the pivot form.

The module does not have the other steps E11.1 to E11.4 of CF22 (the pivot form and the
exclusion of seven of the eight sign patterns of the cross block).  So it has no theorem on six
vectors with tight triples only, and no crux form.

## Field status

Theorem Q and Lemma H4 are blind to the field.  The two other theorems are real-only.
-/
import Mathlib
import Gtz.Wave.TenK
import Gtz.Wave.TypeCBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace ElevenE

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## Theorem Q: the nine coefficients -/

/-- The polynomial `K00` of Theorem Q of CF22: the coefficient of the constant (CF22 (Q1)). -/
def K00 (p q : ℝ) : ℝ :=
  2*p^3*q^2 + 2*p^3*q + 2*p^2*q^3 + 8*p^2*q^2 + 6*p^2*q + p^2 + 2*p*q^3 + 6*p*q^2 + 2*p*q + q^2

/-- The polynomial `K01` of Theorem Q of CF22: the coefficient of the slack `t` (CF22 (Q1)). -/
def K01 (p q : ℝ) : ℝ :=
  p^3*q^2 + p^3*q + 2*p^2*q^2 + 3*p^2*q + 2*p^2 + 2*p*q^2 + 3*p*q + p + q

/-- The polynomial `K02` of Theorem Q of CF22: the coefficient of the square `t²` (CF22 (Q1)). -/
def K02 (p q : ℝ) : ℝ :=
  2*p^2*q + 3*p^2 + 2*p*q + 1

/-- The polynomial `K11` of Theorem Q of CF22: the coefficient of the product `s t` (CF22 (Q1)). -/
def K11 (p q : ℝ) : ℝ :=
  p^4*q^4 + 3*p^4*q^3 + 2*p^4*q^2 + 3*p^3*q^4 + 12*p^3*q^3 + 11*p^3*q^2 + 4*p^3*q + 2*p^2*q^4
    + 11*p^2*q^3 + 5*p^2*q^2 + p^2*q + 4*p*q^3 + p*q^2 + 2*p*q + p + q

/-- The polynomial `K12` of Theorem Q of CF22: the coefficient of `s t²` (CF22 (Q1)). -/
def K12 (p q : ℝ) : ℝ :=
  p^3*q^3 + 4*p^3*q^2 + 3*p^3*q + p^2*q^3 + 5*p^2*q^2 + p^2*q + 2*p*q^2 - 2*p*q + 1

/-- The polynomial `K22` of Theorem Q of CF22: the coefficient of `s² t²` (CF22 (Q1)). -/
def K22 (p q : ℝ) : ℝ :=
  3*p^4*q^4 + 6*p^4*q^3 + 3*p^4*q^2 + 6*p^3*q^4 + 8*p^3*q^3 + 2*p^3*q^2 + 3*p^2*q^4 + 2*p^2*q^3
    - 2*p*q + 1

/-- The form `M` of Theorem Q of CF22: the number `μ` of the place `h₂` is `4 S M / (al be)`. -/
def MQ (p q x z : ℝ) : ℝ :=
  2*p^2*q^2*x*z - p^2*q^2*x - p^2*q^2*z + p^2*q^2 + 2*p^2*q*x*z - p^2*q*x - p^2*q*z + p^2*q
    - p*q^2*x + p*q^2 - p*q*x*z + p*q + q*x + x*z

/-- The form of `Ω` of the place `h₂` on the stratum: `Ω = 4 S O / (al be²)`. -/
def OQ (p q x z : ℝ) : ℝ :=
  8*p^2*q^3*x^2*z - 4*p^2*q^3*x^2 - 8*p^2*q^3*x*z + 6*p^2*q^3*x + 2*p^2*q^3*z - 2*p^2*q^3
    + 8*p^2*q^2*x^2*z - 4*p^2*q^2*x^2 - 4*p^2*q^2*x*z - 2*p^2*q*x - 2*p^2*q*z + 2*p^2*q
    + 4*p*q^3*x^2*z - 4*p*q^3*x^2 - 4*p*q^3*x*z + 6*p*q^3*x + p*q^3*z - 2*p*q^3 - 4*p*q^2*x^2
    + 2*p*q^2*x*z - 2*p*q^2*x - p*q^2*z - 4*p*q*x^2*z - 2*p*q*x*z - p*q*z + 2*p*q + p*z - 2*q^2*x
    - 2*q*x*z + 2*q*x + 2*x*z

/-- **The form of Theorem Q in the two slacks (CF22 (Q1)).**  The numbers `X = p (1 + q)` and
`Z = q (1 + p)`, the nine coefficients `k`, and the two slacks `s, t`. -/
def quadForm (X Z k00 k01 k10 k02 k20 k11 k12 k21 k22 s t : ℝ) : ℝ :=
  X ^ 2 * Z ^ 2 * k00 + 2 * X ^ 2 * Z ^ 2 * (k01 * t + k10 * s)
    + X ^ 2 * Z ^ 2 * (k02 * t ^ 2 + k20 * s ^ 2) + 2 * X * Z * k11 * s * t
    + 2 * X * Z * (k12 * s * t ^ 2 + k21 * s ^ 2 * t) + k22 * s ^ 2 * t ^ 2

/-- The form of Theorem Q is positive if `X, Z` and the nine coefficients are positive and the
two slacks are not negative. -/
theorem quadForm_pos {X Z k00 k01 k10 k02 k20 k11 k12 k21 k22 s t : ℝ} (hX : 0 < X) (hZ : 0 < Z)
    (h00 : 0 < k00) (h01 : 0 < k01) (h10 : 0 < k10) (h02 : 0 < k02) (h20 : 0 < k20)
    (h11 : 0 < k11) (h12 : 0 < k12) (h21 : 0 < k21) (h22 : 0 < k22) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 < quadForm X Z k00 k01 k10 k02 k20 k11 k12 k21 k22 s t := by
  unfold quadForm
  positivity

/-- **The polynomial `(m - 1)⁴ Γ` of Theorem Q in the two slacks (CF22 (Q1)).**  The coefficients
`K10`, `K20`, `K21` of CF22 are `K01`, `K02`, `K12` with `p` and `q` exchanged. -/
def GQ (p q s t : ℝ) : ℝ :=
  quadForm (p * (1 + q)) (q * (1 + p)) (K00 p q) (K01 p q) (K01 q p) (K02 p q) (K02 q p)
    (K11 p q) (K12 p q) (K12 q p) (K22 p q) s t

/-- **The polynomial `Γ` of Theorem Q (CF22 (Q0)).**  The gap of the generator on the stratum is
`256 S² Γ / (al be)²` with `al = 1 + p`, `be = 1 + q`, `S = 2 p q + p + q`.  Here `Γ` is the
form at the place `h₂` with the diagonal equation: `M² + p z be O - (al be p q x z)²`. -/
def GamQ (p q x z : ℝ) : ℝ :=
  MQ p q x z ^ 2 + p * z * (1 + q) * OQ p q x z - ((1 + p) * (1 + q) * (p * q * x * z)) ^ 2

/-- The polynomial `K00` is positive. -/
theorem K00_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < K00 p q := by
  unfold K00
  positivity

/-- The polynomial `K01` is positive. -/
theorem K01_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < K01 p q := by
  unfold K01
  positivity

/-- The polynomial `K02` is positive. -/
theorem K02_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < K02 p q := by
  unfold K02
  positivity

/-- The polynomial `K11` is positive. -/
theorem K11_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < K11 p q := by
  unfold K11
  positivity

/-- **The polynomial `K12` is positive (CF22 (Q2)).**  The terms `5 p² q² - 2 p q + 1` are
`4 (p q)² + (p q - 1)²`. -/
theorem K12_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < K12 p q := by
  have key : K12 p q = p^3*q^3 + 4*p^3*q^2 + 3*p^3*q + p^2*q^3 + p^2*q + 2*p*q^2
      + (4 * (p * q) ^ 2 + (p * q - 1) ^ 2) := by
    unfold K12
    ring
  rw [key]
  positivity

/-- **The polynomial `K22` is positive for `p q > 1` (CF22 (Q2)).**  The terms
`3 p⁴ q⁴ - 2 p q + 1` are `(p q - 1) (3 (p q)³ + 3 (p q)² + 3 p q + 1) + 2`. -/
theorem K22_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < K22 p q := by
  have key : K22 p q = 6*p^4*q^3 + 3*p^4*q^2 + 6*p^3*q^4 + 8*p^3*q^3 + 2*p^3*q^2 + 3*p^2*q^4
      + 2*p^2*q^3 + (p * q - 1) * (3 * (p * q) ^ 3 + 3 * (p * q) ^ 2 + 3 * (p * q) + 1) + 2 := by
    unfold K22
    ring
  have h1 : 0 ≤ 6*p^4*q^3 + 3*p^4*q^2 + 6*p^3*q^4 + 8*p^3*q^3 + 2*p^3*q^2 + 3*p^2*q^4
      + 2*p^2*q^3 := by
    positivity
  have h2 : 0 < (p * q - 1) * (3 * (p * q) ^ 3 + 3 * (p * q) ^ 2 + 3 * (p * q) + 1) :=
    mul_pos (sub_pos.mpr hm) (by positivity)
  rw [key]
  linarith only [h1, h2]

/-- **THEOREM Q, THE SIGN (CF22 (Q2), (Q3)).**  For `p, q > 0` with `p q > 1` and two slacks
`s, t ≥ 0` the polynomial `(m - 1)⁴ Γ` is positive. -/
theorem GQ_pos {p q s t : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : 0 < GQ p q s t := by
  have hm' : 1 < q * p := by
    rw [mul_comm]
    exact hm
  exact quadForm_pos (mul_pos hp (by linarith only [hq])) (mul_pos hq (by linarith only [hp]))
    (K00_pos hp hq) (K01_pos hp hq) (K01_pos hq hp) (K02_pos hp hq) (K02_pos hq hp)
    (K11_pos hp hq) (K12_pos hp hq) (K12_pos hq hp) (K22_pos hp hq hm) hs ht

/-- **THEOREM Q, THE IDENTITY (CF22 (Q1)).**  With `m = p q`, `x = 1 + A₁`, `z = 1 + B₃` and the
slacks `s = x (m - 1) - p (1 + q)`, `t = z (m - 1) - q (1 + p)`:
`(m - 1)⁴ Γ = Σ kᵢⱼ sⁱ tʲ`.  Blind to the field. -/
theorem quad_identity (p q x z : ℝ) :
    (p * q - 1) ^ 4 * GamQ p q x z
      = GQ p q (x * (p * q - 1) - p * (1 + q)) (z * (p * q - 1) - q * (1 + p)) := by
  unfold GamQ GQ quadForm MQ OQ K00 K01 K02 K11 K12 K22
  ring

/-! ## Theorem Q: the gap of the generator on the stratum -/

/-- The form `μ` of the generator of the type C on the stratum (CF22 (Q-N)). -/
theorem face_mu {p q : ℝ} (hp : 1 + p ≠ 0) (hq : 1 + q ≠ 0) (x z : ℝ) :
    (1 + p) * (1 + q) * TypeC.lineMu (2 * x - 1) (1 + 2 * p) (1 + 2 * (p * q - 1) / (1 + q))
        (1 + 2 * (p * q - 1) / (1 + p)) (1 + 2 * q) (2 * z - 1) (p * q)
      = 4 * (2 * p * q + p + q) * MQ p q x z := by
  simp only [TypeC.lineMu, TypeC.pairSum12, TypeC.pairSum13, TypeC.pairSum23, TypeC.gB, MQ]
  field_simp
  ring

/-- The number `a₂` of the generator of the type C on the stratum (CF22 (Q-G)). -/
theorem face_a {p : ℝ} (hp : 1 + p ≠ 0) (q z : ℝ) :
    (1 + p) * TypeC.gB (1 + 2 * p) (1 + 2 * (p * q - 1) / (1 + p)) (1 + 2 * q) (2 * z - 1)
        (p * q)
      = 4 * (p * z) * (1 + q) * (2 * p * q + p + q) := by
  simp only [TypeC.gB]
  field_simp
  ring

/-- The form `Ω` of the generator of the type C on the stratum. -/
theorem face_om {p q : ℝ} (hp : 1 + p ≠ 0) (hq : 1 + q ≠ 0) (x z : ℝ) :
    (1 + p) * (1 + q) ^ 2 * TypeC.lineOm (2 * x - 1) (1 + 2 * p)
        (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1) / (1 + p)) (1 + 2 * q) (2 * z - 1)
        (p * q)
      = 4 * (2 * p * q + p + q) * OQ p q x z := by
  simp only [TypeC.lineOm, TypeC.gB, OQ]
  field_simp
  ring

/-- **The form `F₀` of the generator of the type C on the stratum is `16 m S x z` (CF22
(Q-F)).** -/
theorem face_f {p q : ℝ} (hp : 1 + p ≠ 0) (hq : 1 + q ≠ 0) (x z : ℝ) :
    TypeC.lineF (2 * x - 1) (1 + 2 * p) (1 + 2 * (p * q - 1) / (1 + q))
        (1 + 2 * (p * q - 1) / (1 + p)) (1 + 2 * q) (2 * z - 1) (p * q)
      = 16 * (p * q * x * z) * (2 * p * q + p + q) := by
  simp only [TypeC.lineF, TypeC.pairSum12, TypeC.pairSum13, TypeC.pairSum23, TypeC.gB]
  field_simp
  ring

/-- The gap `16 (μ² + a₂ Ω) - F₀²` times `(al be)²` is `256 S²` times the form `Γ`. -/
theorem scale_gap {al be S MU A OM F M O u f : ℝ} (eM : al * be * MU = 4 * S * M)
    (eA : al * A = 4 * u * be * S) (eO : al * be ^ 2 * OM = 4 * S * O) (eF : F = 16 * f * S) :
    (al * be) ^ 2 * (16 * (MU ^ 2 + A * OM) - F ^ 2)
      = 256 * S ^ 2 * (M ^ 2 + u * be * O - (al * be * f) ^ 2) := by
  linear_combination (16 * al * be * MU + 64 * S * M) * eM + (16 * al * be ^ 2 * OM) * eA
    + (64 * u * be * S) * eO - ((al * be) ^ 2 * (F + 16 * f * S)) * eF

/-- **THEOREM Q (CF22 2.1), THE QUADRANT OF THE FAMILY `LIGHT8 + Tb Td Te`.**  The entries
`Pₖ = 1 + 2 Aₖ` and `Qₖ = 1 + 2 Bₖ` of the matrix of the type C have `A₂ B₂ = m`,
`A₃ (1 + B₂) = m - 1` and `B₁ (1 + A₂) = m - 1` (the stratum of the three tight matching
triples), with `A₂, B₂ > 0` and `m > 1`.  The two other matching triples are not above:
`A₁ B₁ ≥ 1` and `A₃ B₃ ≥ 1`.  Then the gap `16 N₀ - F₀²` of the generator of the type C is
positive, with `N₀ = μ² + a₂ Ω` at the place `h₂`.  There is no hypothesis on the light triple
and no weight.  Blind to the field. -/
theorem gap_pos {P1 P2 P3 Q1 Q2 Q3 m : ℝ} (hP2 : 1 < P2) (hQ2 : 1 < Q2) (hm : 1 < m)
    (hb : (P2 - 1) * (Q2 - 1) = 4 * m) (hd : (P3 - 1) * (Q2 + 1) = 4 * (m - 1))
    (he : (Q1 - 1) * (P2 + 1) = 4 * (m - 1)) (ha : 4 ≤ (P1 - 1) * (Q1 - 1))
    (hc : 4 ≤ (P3 - 1) * (Q3 - 1)) :
    0 < 16 * (TypeC.lineMu P1 P2 P3 Q1 Q2 Q3 m ^ 2
      + TypeC.gB P2 Q1 Q2 Q3 m * TypeC.lineOm P1 P2 P3 Q1 Q2 Q3 m)
      - TypeC.lineF P1 P2 P3 Q1 Q2 Q3 m ^ 2 := by
  obtain ⟨p, rfl⟩ : ∃ p : ℝ, P2 = 1 + 2 * p := ⟨(P2 - 1) / 2, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℝ, Q2 = 1 + 2 * q := ⟨(Q2 - 1) / 2, by ring⟩
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, P1 = 2 * x - 1 := ⟨(P1 + 1) / 2, by ring⟩
  obtain ⟨z, rfl⟩ : ∃ z : ℝ, Q3 = 2 * z - 1 := ⟨(Q3 + 1) / 2, by ring⟩
  have hp : 0 < p := by linarith only [hP2]
  have hq : 0 < q := by linarith only [hQ2]
  have em : m = p * q := by linear_combination (-1 / 4 : ℝ) * hb
  subst em
  have hal : 0 < 1 + p := by linarith only [hp]
  have hbe : 0 < 1 + q := by linarith only [hq]
  have eP3 : P3 = 1 + 2 * (p * q - 1) / (1 + q) := by
    have h : (P3 - 1) * (1 + q) = 2 * (p * q - 1) := by linear_combination hd / 2
    have h' : P3 - 1 = 2 * (p * q - 1) / (1 + q) := (eq_div_iff hbe.ne').mpr h
    linarith only [h']
  have eQ1 : Q1 = 1 + 2 * (p * q - 1) / (1 + p) := by
    have h : (Q1 - 1) * (1 + p) = 2 * (p * q - 1) := by linear_combination he / 2
    have h' : Q1 - 1 = 2 * (p * q - 1) / (1 + p) := (eq_div_iff hal.ne').mpr h
    linarith only [h']
  -- the two slacks
  have hs : 0 ≤ x * (p * q - 1) - p * (1 + q) := by
    have h0 := mul_le_mul_of_nonneg_right ha (by linarith only [hp] : (0 : ℝ) ≤ 1 + 2 * p + 1)
    have e : (2 * x - 1 - 1) * (Q1 - 1) * (1 + 2 * p + 1)
        = (2 * x - 1 - 1) * (4 * (p * q - 1)) := by
      rw [← he]
      ring
    rw [e] at h0
    linarith only [h0]
  have ht : 0 ≤ z * (p * q - 1) - q * (1 + p) := by
    have h0 := mul_le_mul_of_nonneg_right hc (by linarith only [hq] : (0 : ℝ) ≤ 1 + 2 * q + 1)
    have e : (P3 - 1) * (2 * z - 1 - 1) * (1 + 2 * q + 1)
        = (2 * z - 1 - 1) * (4 * (p * q - 1)) := by
      rw [← hd]
      ring
    rw [e] at h0
    linarith only [h0]
  subst eP3 eQ1
  have hΓ : 0 < GamQ p q x z := by
    refine (mul_pos_iff_of_pos_left (pow_pos (sub_pos.mpr hm) 4)).mp ?_
    rw [quad_identity]
    exact GQ_pos hp hq hm hs ht
  have key := scale_gap (face_mu hal.ne' hbe.ne' x z) (face_a hal.ne' q z)
    (face_om hal.ne' hbe.ne' x z) (face_f hal.ne' hbe.ne' x z)
  refine (mul_pos_iff_of_pos_left
    (show (0 : ℝ) < ((1 + p) * (1 + q)) ^ 2 by positivity)).mp ?_
  rw [key]
  exact mul_pos (by positivity) hΓ

/-! ## Lemma H4 -/

/-- **LEMMA H4, THE SCALAR FORM (CF22 2.2).**  In a pattern of the type H the three tight triples
`h₂ x₁ x₂`, `h₃ x₁ x₂`, `h₂ x₁ x₃` give the three brackets
`(U + 1) (λ - 1) = 2 (cε - 1)`, `(U - 1) (μ - 1) = 2 (cε + 1)` and
`(V + 1) (λ + 1) = 2 (cε + 1)`.  Then the bracket of the fourth triple `h₃ x₁ x₃` is zero:
`(V - 1) (μ + 1) = 2 (cε - 1)`.  The proof uses `U ≠ 1` only.  The first and the third bracket
give `U V - 1 = cε (U - V)`.  Blind to the field. -/
theorem fourth_bracket {U V lam mu ce : ℝ} (hU : U - 1 ≠ 0)
    (h1 : (U + 1) * (lam - 1) = 2 * (ce - 1)) (h2 : (U - 1) * (mu - 1) = 2 * (ce + 1))
    (h3 : (V + 1) * (lam + 1) = 2 * (ce + 1)) : (V - 1) * (mu + 1) = 2 * (ce - 1) := by
  have star : U * V - 1 = ce * (U - V) := by
    linear_combination ((U + 1) * h3 - (V + 1) * h1) / 2
  refine mul_left_cancel₀ hU ?_
  linear_combination (V - 1) * h2 + 2 * star

/-! ## Theorem E11 after the gauge -/

/-- **THE STRATUM OF A GAUGE OF THE TYPE C WITH THE MATCHING TRIPLES OF THE CLASS 12.E (CF22 1.1,
step E11.5).**  The readings of the six atoms are known (the free place is `(h₁, x₃)`), and the
scale factors give the cross block `[[-1, 1, 2 m - 1], [1, -1, 1], [1, 1, -1]]`.  The matching
triples `Tb = h₂ x₁ x₃`, `Td = h₃ x₁ x₃`, `Te = h₂ x₂ x₃` are tight, the gaps of `Ta = h₁ x₂ x₃`
and `Tc = h₃ x₁ x₂` are not positive definite, and the gap of `h₂ h₃ x₁` is positive
semidefinite.  Then the entries `Pₖ, Qₖ` of the two sides have
`(P₂ - 1) (Q₂ - 1) = 4 m`, `(P₃ - 1) (Q₂ + 1) = 4 (m - 1)`, `(Q₁ - 1) (P₂ + 1) = 4 (m - 1)`, and
the two weak relations of `Ta` and `Tc`.

Each relation is the rank-four determinant of the kernel (`Gtz.Pivot.matching_relation`,
`Gtz.TenK.matching_slack`) after sign changes of the scaled atoms. -/
theorem stratum_of_gauge {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {κ1 κ2 κ3 μ1 μ2 μ3 P1 P2 P3 Q1 Q2 Q3 m : ℝ} (b : TwinBase h1 h2 h3 x3 x1 x2 N)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 2 * m - 1) (c21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1)
    (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1) (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1) (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (hP1 : P1 = -(κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)))) (hP2 : P2 = -(κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3))))
    (hP3 : P3 = -(κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)))) (hQ1 : Q1 = -(μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3))))
    (hQ2 : Q2 = -(μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)))) (hQ3 : Q3 = -(μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2))))
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (td : IsTightGap (lightTripleGap h3 x1 x3))
    (te : IsTightGap (lightTripleGap h2 x2 x3)) (t231 : (lightTripleGap h2 h3 x1).PosSemidef)
    (ta : ¬ (lightTripleGap h1 x2 x3).PosDef) (tc : ¬ (lightTripleGap h3 x1 x2).PosDef) :
    (P2 - 1) * (Q2 - 1) = 4 * m ∧ (P3 - 1) * (Q2 + 1) = 4 * (m - 1)
      ∧ (Q1 - 1) * (P2 + 1) = 4 * (m - 1)
      ∧ 0 ≤ (Q1 + 1) * (P1 + 1) * ((P1 - 1) * (Q1 - 1) - 4)
      ∧ 0 ≤ (Q3 + 1) * (P3 + 1) * ((P3 - 1) * (Q3 - 1) - 4) := by
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm b.hsym p q
  have nκ1 : -κ1 * -κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1 := by linear_combination hκ1
  have nκ2 : -κ2 * -κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1 := by linear_combination hκ2
  have nκ3 : -κ3 * -κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1 := by linear_combination hκ3
  have nμ3 : -μ3 * -μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1 := by linear_combination hμ3
  -- the triple `Tb`: the rows `h₃, h₁` and the columns `x₁, x₃`
  have db : (lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
    exact tb.2
  obtain ⟨-, -, gb⟩ := matching_relation b.hFN b.hsym b.hdet.ne nκ3 nκ1 hμ1 hμ3
    (by linear_combination -c31) (by linear_combination -c33) (by linear_combination -c11)
    (by linear_combination -c13 : -κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = -(2 * m - 1)) b.root31
    b.rev21 db
  rw [sw h3 h1] at gb
  -- the triple `Td`: the rows `h₂, h₁` and the columns `x₁, x₃`
  have dd : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3 = lightTripleGap h3 x1 x3 by simp only [lightTripleGap]; abel]
    exact td.2
  obtain ⟨-, -, gd⟩ := matching_relation b.hFN b.hsym b.hdet.ne nκ2 nκ1 hμ1 nμ3
    (by linear_combination -c21) (by linear_combination c23) (by linear_combination -c11)
    (by linear_combination c13 : -κ1 * -μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 2 * m - 1) b.root21
    b.rev21 dd
  rw [sw h2 h1] at gd
  -- the triple `Te`: the rows `h₃, h₁` and the columns `x₂, x₃`
  have de : (lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h2 x2 x3 by simp only [lightTripleGap]; abel]
    exact te.2
  obtain ⟨-, -, ge⟩ := matching_relation b.hFN b.hsym b.hdet.ne nκ3 hκ1 hμ2 hμ3
    (by linear_combination -c32) (by linear_combination -c33) c12 c13 b.root31 b.rev31 de
  rw [sw h3 h1] at ge
  -- the triple `Ta`: the rows `h₂, h₃` and the columns `x₂, x₃`
  have ga := TenK.matching_slack b.hFN b.hsym b.hdet (a := h2) hκ2 hκ3 hμ2 hμ3 c22 c23 c32 c33
    (show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel)
    (gap_transpose h1 x2 x3)
    (by
      have e : lightTripleGap h1 x2 x3 + atomMatrix h2
          = lightTripleGap h2 x2 x3 + atomMatrix h1 := by
        simp only [lightTripleGap]
        abel
      rw [e]
      exact te.1.add (posSemidef_atomMatrix h1))
    ta
  -- the triple `Tc`: the rows `h₁, h₂` and the columns `x₁, x₂`
  have gc := TenK.matching_slack b.hFN b.hsym b.hdet (a := h2) hκ1 hκ2 hμ1 hμ2 c11 c12 c21 c22
    (show lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x1
      + atomMatrix x2 = lightTripleGap h3 x1 x2 by simp only [lightTripleGap]; abel)
    (gap_transpose h3 x1 x2)
    (by
      have e : lightTripleGap h3 x1 x2 + atomMatrix h2
          = lightTripleGap h2 h3 x1 + atomMatrix x2 := by
        simp only [lightTripleGap]
        abel
      rw [e]
      exact t231.add (posSemidef_atomMatrix x2))
    tc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP2, hQ2]
    linear_combination gb
  · rw [hP3, hQ2]
    linear_combination (-1 : ℝ) * gd
  · rw [hQ1, hP2]
    linear_combination (-1 : ℝ) * ge
  · rw [hP1, hQ1]
    convert ga using 1
    ring
  · rw [hP3, hQ3]
    convert gc using 1
    ring

/-- **THEOREM E11 AFTER THE GAUGE (CF22, steps E11.5 to E11.7).**  The six atoms have a Parseval
identity with a weight `s₁ < 1` of `h₁`.  The readings are known (the free place is
`(h₁, x₃)`), and a canonical gauge gives the cross block
`[[-1, 1, e], [1, -1, 1], [1, 1, -1]]`: each scaled reading of a pair of one side is below
`-1`.  The reading at the free place has a square above `β₁ τ₃`.  The matching
triples `Tb, Td, Te` are tight, and the gaps of `Ta` and `Tc` are not positive definite.  Then
the weight sum is above one.  There is no hypothesis on the light triple `x₁ x₂ x₃`.

The proof.  The five matching triples give the stratum and the two slacks
(`stratum_of_gauge`).  The relation of `Tb` gives `m > 0`, and the free place gives `m > 1`.
Then Theorem Q (`gap_pos`) and the line of the weights of the type C
(`Gtz.TypeC.frame_line`, `Gtz.TypeC.IsLine.lt_four`) give `W > 1`.  Real-only. -/
theorem one_lt_sum_of_gauge {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (b : TwinBase h1 h2 h3 x3 x1 x2 N)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1) (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1)
    (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1) (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1)
    (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1) (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (hl1 : κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) < -1) (hl2 : κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) < -1)
    (hl3 : κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) < -1) (hk1 : μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) < -1)
    (hk2 : μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) < -1) (hk3 : μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) < -1)
    (hfree : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) < (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2)
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (td : IsTightGap (lightTripleGap h3 x1 x3))
    (te : IsTightGap (lightTripleGap h2 x2 x3)) (t231 : (lightTripleGap h2 h3 x1).PosSemidef)
    (ta : ¬ (lightTripleGap h1 x2 x3).PosDef) (tc : ¬ (lightTripleGap h3 x1 x2).PosDef) :
    1 < s1 + s2 + s3 + r1 + r2 + r3 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (1 + κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3))) / 2 := ⟨_, rfl⟩
  have c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 2 * m - 1 := by
    rw [hm]
    ring
  obtain ⟨P1, hP1⟩ : ∃ P : ℝ, P = -(κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3))) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : ℝ, P = -(κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3))) := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ P : ℝ, P = -(κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2))) := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q : ℝ, Q = -(μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3))) := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q : ℝ, Q = -(μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3))) := ⟨_, rfl⟩
  obtain ⟨Q3, hQ3⟩ : ∃ Q : ℝ, Q = -(μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2))) := ⟨_, rfl⟩
  have a1 : 1 < P1 := by linarith only [hP1, hl1]
  have a2 : 1 < P2 := by linarith only [hP2, hl2]
  have a3 : 1 < P3 := by linarith only [hP3, hl3]
  have b1 : 1 < Q1 := by linarith only [hQ1, hk1]
  have b2 : 1 < Q2 := by linarith only [hQ2, hk2]
  have b3 : 1 < Q3 := by linarith only [hQ3, hk3]
  obtain ⟨hb, hd, he, ha, hc⟩ := stratum_of_gauge b hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 c11 c12 c13 c21 c22
    c23 c31 c32 c33 hP1 hP2 hP3 hQ1 hQ2 hQ3 tb td te t231 ta tc
  -- the free number `m` is above one
  have hf : 1 < (2 * m - 1) ^ 2 := by
    rw [← c13]
    exact one_lt_sq_scaled hκ1 hμ3 (Frame.ne_zero_of_scale hκ1) (Frame.ne_zero_of_scale hμ3)
      hfree
  have hm0 : 0 < m := by
    linarith only [hb, mul_pos (sub_pos.mpr a2) (sub_pos.mpr b2)]
  have hm1 : 1 < m := by
    by_contra hcon
    rw [not_lt] at hcon
    linarith only [hf, mul_nonneg hm0.le (sub_nonneg.mpr hcon)]
  -- the two slacks
  have ha' : 4 ≤ (P1 - 1) * (Q1 - 1) := by
    have h := (mul_nonneg_iff_of_pos_left
      (mul_pos (by linarith only [b1]) (by linarith only [a1]) :
        (0 : ℝ) < (Q1 + 1) * (P1 + 1))).mp ha
    linarith only [h]
  have hc' : 4 ≤ (P3 - 1) * (Q3 - 1) := by
    have h := (mul_nonneg_iff_of_pos_left
      (mul_pos (by linarith only [b3]) (by linarith only [a3]) :
        (0 : ℝ) < (Q3 + 1) * (P3 + 1))).mp hc
    linarith only [h]
  -- Theorem Q and the line of the weights
  have hgap := gap_pos a2 b2 hm1 hb hd he ha' hc'
  have hL := TypeC.frame_line (P1 := P1) (P2 := P2) (P3 := P3) (Q1 := Q1) (Q2 := Q2) (Q3 := Q3)
    b.hFN b.hsym hpars hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 c11 c12 c13 c21 c22 c23 c31 c32 c33
    (by rw [hP1]; ring) (by rw [hP2]; ring) (by rw [hP3]; ring) (by rw [hQ1]; ring)
    (by rw [hQ2]; ring) (by rw [hQ3]; ring)
  have hθ1 : 0 < 2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs1) (Frame.pos_of_scale hκ1))
  have hg1 : 0 < P1 * Q1 - 1 := by
    linarith only [mul_pos (sub_pos.mpr a1) (sub_pos.mpr b1), a1, b1]
  have hg3 : 0 < P3 * Q3 - 1 := by
    linarith only [mul_pos (sub_pos.mpr a3) (sub_pos.mpr b3), a3, b3]
  have hlt := hL.lt_four hg1 hg3 (by linarith only [b2, b3]) (by linarith only [b1, b2])
    (by linarith only [a1, a2]) (by linarith only [a2, a3]) hm0 hθ1 hgap
  linarith only [hlt]

/-! ## The readings of the family of the class 15868 -/

/-- **THE READINGS OF THE FAMILY OF THE CLASS 15868 EXIST (CF22, step E11.1 (P0)).**  The eight
triples of two pivot atoms and one light atom other than `h₂ h₃ x₃` are tight, the matching
triples `Tb = h₂ x₁ x₃` and `Td = h₃ x₁ x₃` are tight, each pivot atom has a square norm above
one, and the gap of the pivot atoms is not positive semidefinite.  Then the inverse `N` of the
gap of the pivot atoms has the readings of `Gtz.Pivot.TwinBase` with the free place
`(h₁, x₃)`.  The pair gaps of `h₁ h₂` and `h₁ h₃` are positive by `Gtz.Light9.pairGap_pos` with
the completions `x₁, x₃` and the triples `Tb`, `Td`: no weight is necessary.  This is the first
step of the part of Theorem E11 that this module does not have. -/
theorem exists_base {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} (hh1 : 1 < h1 ⬝ᵥ h1)
    (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t131 : IsTightGap (lightTripleGap h1 h3 x1))
    (t132 : IsTightGap (lightTripleGap h1 h3 x2)) (t133 : IsTightGap (lightTripleGap h1 h3 x3))
    (t231 : IsTightGap (lightTripleGap h2 h3 x1)) (t232 : IsTightGap (lightTripleGap h2 h3 x2))
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (td : IsTightGap (lightTripleGap h3 x1 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ, TwinBase h1 h2 h3 x3 x1 x2 N := by
  obtain ⟨N, hFN, hNF, hsym, hdet, -⟩ := exists_inverse_gap t123 t133 t231 hH
  have Δ12 : 0 < (h2 ⬝ᵥ h2 - 1) * (h1 ⬝ᵥ h1 - 1) - (h2 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh2 (by rw [gap_swap]; exact t121) (by rw [gap_swap]; exact t123) tb.1
  have Δ13 : 0 < (h3 ⬝ᵥ h3 - 1) * (h1 ⬝ᵥ h1 - 1) - (h3 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh3 (by rw [gap_swap]; exact t131) (by rw [gap_swap]; exact t133) td.1
  exact ⟨N, hFN, hNF, hsym, hdet,
    beta_pos_of hFN hdet (u := h3) (v := h1) (by simp only [lightTripleGap]; abel) Δ13,
    beta_pos_of hFN hdet (u := h2) (v := h1) (by simp only [lightTripleGap]; abel) Δ12,
    root_of hFN hsym hdet (g := h1) (by simp only [lightTripleGap]; abel) hh1,
    root_of hFN hsym hdet (g := h2) (by simp only [lightTripleGap]; abel) hh2,
    root_of hFN hsym hdet (g := h3) (by simp only [lightTripleGap]; abel) hh3,
    reading_sq_of hFN hsym hdet (by rw [gap_replace_first]; exact t231.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_first]; exact t232.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_second]; exact t133.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_second]; exact t131.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_second]; exact t132.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_third]; exact t123.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_third]; exact t121.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_third]; exact t122.2),
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t121.1 x2),
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t122.1 x3),
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t121.1 x3)⟩

end ElevenE

end Gtz
