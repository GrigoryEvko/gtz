/-
# The angle model of a hub (agent LA19)

## What this module does

This module holds the common part of the angle model of agent CF16 (report `cf16_report.txt`,
section 3, steps 0 to 2 and step 4).  The class theorems of the classes with two hubs on one
four-set (the class 12.G and the classes below it) use it.  No statement names a class.

## The scaled atoms

An atom `a` with `|a| > 1` has the scale factor `σ` with `σ² (|a|² - 1) = 1`.  The scaled atom
is `σ • a`.  The sign of `σ` is free.  The dot products of the scaled atoms are the entries of
the cosine matrix `C` of the report, and `|σ • a|² = 1 + σ²`.

## The contents

1. **The determinant of a triple** (`Gtz.AngleModel.detC`): `1 - x² - y² - z² + 2 x y z`.  For
   two unit pairs it has the factors `cos (α - β) - γ` and `γ - cos (α + β)`
   (`Gtz.AngleModel.detC_factor`).  The two roots are `Gtz.AngleModel.eq_or_eq_of_detC_eq_zero`.
   The link triangle of a hub has the product form `Gtz.AngleModel.detC_link_triangle`.
2. **The gap of three scaled atoms** (`Gtz.AngleModel.detC_smul`): the determinant of the gap
   times the square of the three scale factors is `detC` of the three scaled dot products.  A
   tight triple has `detC = 0`, and a covered triple with a gap that is not positive
   semidefinite has `detC < 0`.
3. **The open pair of a hub** (`Gtz.AngleModel.open_pair_of_isPhase`): a hub with the link `K₄`
   minus the pair `{a₃, a₄}` has `δ₃ δ₄ (a₃ ⬝ a₄ - v₃ v₄ - δ₃ δ₄) > 0`.  In angles this is
   `sin θ₃ sin θ₄ (C₃₄ - cos (θ₃ - θ₄)) > 0`.
4. **The unit phases of a hub** (`Gtz.AngleModel.IsUnitHub`, `Gtz.AngleModel.exists_isUnitHub`):
   the hub lemma with unit pairs `(c_h, s_h) = (cos θ_h, sin θ_h)`.
5. **The types of two phase systems on a triangle** (`Gtz.AngleModel.exists_phase_type`): the
   types `p = 0, 3, 4, 6` of CF16, step 2, in a solved form.
6. **The pair normalization and the balanced hub** (`Gtz.AngleModel.pair_normalization`,
   `Gtz.AngleModel.weight_eq_one_of_balanced`): Lemma N and Lemma B of CF19, sections 2.2 and
   2.3, with the triple products of the kernel.

## Deviation from the hand text

The hand text has the five-set formula `(F5)` and the condition `(R5)` (CF16, step 0 (e) and
step 4 (d)).  Together they say `sin θ₃ sin θ₄ (C₃₄ - cos (θ₃ - θ₄)) ≥ 0` for the open pair of
a hub.  Item 3 gives the strict inequality with no determinant of the size five and with no
positive semidefinite hypothesis: the link form of the hub has only two positive squares, and
it is positive on a space of the dimension three if the inequality fails.

## Field status

Each statement is real-only.  The real field enters through the triangle law of the kernel
and through `Gtz.LinkConfig.exists_comb_linkForm_nonpos`.
-/
import Mathlib
import Gtz.Wave.TwoHubRotation
import Gtz.Wave.DoublePlaneZ
import Gtz.Wave.PairIdentity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace AngleModel

open LinkConfig LightAtom TwoHub Light9 Pivot

/-! ## The determinant of a triple -/

/-- The determinant of the cosine matrix of a triple: the matrix has the diagonal one and the
entries `x, y, z` at the three pairs. -/
def detC (x y z : ℝ) : ℝ :=
  1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z

/-- **The determinant identity of a triple (CF16, step 0 (c)).**  Two of the three entries are
the cosines of the unit pairs `(c₁, s₁)` and `(c₂, s₂)`.  Then the determinant is
`(cos (α - β) - γ) (γ - cos (α + β))`. -/
theorem detC_factor {c₁ s₁ c₂ s₂ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (γ : ℝ) : detC c₁ c₂ γ = (c₁ * c₂ + s₁ * s₂ - γ) * (γ - (c₁ * c₂ - s₁ * s₂)) := by
  unfold detC
  linear_combination (-(s₂ ^ 2)) * h₁ - (1 - c₁ ^ 2) * h₂

/-- The cosine of the sum of the two angles is a root of the determinant. -/
theorem detC_sum {c₁ s₁ c₂ s₂ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) :
    detC c₁ c₂ (c₁ * c₂ - s₁ * s₂) = 0 := by
  rw [detC_factor h₁ h₂]
  ring

/-- The cosine of the difference of the two angles is a root of the determinant. -/
theorem detC_diff {c₁ s₁ c₂ s₂ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) :
    detC c₁ c₂ (c₁ * c₂ + s₁ * s₂) = 0 := by
  rw [detC_factor h₁ h₂]
  ring

/-- **The two roots.**  If the determinant is zero, the third entry is the cosine of the sum
or the cosine of the difference of the two angles. -/
theorem eq_or_eq_of_detC_eq_zero {c₁ s₁ c₂ s₂ γ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h : detC c₁ c₂ γ = 0) :
    γ = c₁ * c₂ - s₁ * s₂ ∨ γ = c₁ * c₂ + s₁ * s₂ := by
  rw [detC_factor h₁ h₂] at h
  rcases mul_eq_zero.mp h with h | h
  · right
    linarith
  · left
    linarith

/-- **The triple of an open pair is below the level.**  The third entry `γ` is on the far side
of the cosine of the difference: `sin α sin β (γ - cos (α - β)) > 0`.  Then the determinant is
negative. -/
theorem detC_neg_of_open {c₁ s₁ c₂ s₂ γ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h : 0 < s₁ * s₂ * (γ - (c₁ * c₂ + s₁ * s₂))) :
    detC c₁ c₂ γ < 0 := by
  rw [detC_factor h₁ h₂]
  have e : (c₁ * c₂ + s₁ * s₂ - γ) * (γ - (c₁ * c₂ - s₁ * s₂))
      = -((γ - (c₁ * c₂ + s₁ * s₂)) ^ 2) - 2 * (s₁ * s₂ * (γ - (c₁ * c₂ + s₁ * s₂))) := by
    ring
  rw [e]
  linarith [sq_nonneg (γ - (c₁ * c₂ + s₁ * s₂))]

/-- The determinant does not change if the first two entries change places. -/
theorem detC_swap (x y z : ℝ) : detC y x z = detC x y z := by
  unfold detC
  ring

/-- The determinant does not change under a cyclic shift of the three entries. -/
theorem detC_rot (x y z : ℝ) : detC z x y = detC x y z := by
  unfold detC
  ring

/-- **The link triangle of a hub (CF16, step 8).**  The three entries are the cosines of the
sums of two of three angles.  Then the determinant is
`4 sin (α + β + γ) sin α sin β sin γ`. -/
theorem detC_link_triangle {c₁ s₁ c₂ s₂ c₃ s₃ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h₃ : c₃ ^ 2 + s₃ ^ 2 = 1) :
    detC (c₁ * c₂ - s₁ * s₂) (c₁ * c₃ - s₁ * s₃) (c₂ * c₃ - s₂ * s₃)
      = 4 * ((c₁ * c₂ - s₁ * s₂) * s₃ + (c₁ * s₂ + s₁ * c₂) * c₃) * s₁ * s₂ * s₃ := by
  unfold detC
  linear_combination
    (2 * c₂ ^ 2 * c₃ ^ 2 - c₂ ^ 2 - 2 * c₂ * c₃ * s₂ * s₃ - c₃ ^ 2) * h₁
      + (-2 * c₁ * c₃ * s₁ * s₃ - 2 * c₃ ^ 2 * s₁ ^ 2 + c₃ ^ 2 + s₁ ^ 2 - 1) * h₂
      + (-2 * c₁ * c₂ * s₁ * s₂ + 2 * s₁ ^ 2 * s₂ ^ 2 - s₁ ^ 2 - s₂ ^ 2) * h₃

/-! ## The scaled atoms -/

/-- The dot product of two scaled vectors. -/
theorem smul_dot_smul (σ τ : ℝ) (a b : Fin 3 → ℝ) :
    (σ • a) ⬝ᵥ (τ • b) = σ * τ * (a ⬝ᵥ b) := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The scale factor of an atom is not zero. -/
theorem scale_ne_zero {σ : ℝ} {a : Fin 3 → ℝ} (h : σ ^ 2 * (a ⬝ᵥ a - 1) = 1) : σ ≠ 0 := by
  intro h0
  rw [h0] at h
  norm_num at h

/-- The square norm of a scaled atom is `1 + σ²`. -/
theorem smul_dot_self {σ : ℝ} {a : Fin 3 → ℝ} (h : σ ^ 2 * (a ⬝ᵥ a - 1) = 1) :
    (σ • a) ⬝ᵥ (σ • a) = 1 + σ ^ 2 := by
  rw [smul_dot_smul]
  linear_combination h

/-- **The gap of three scaled atoms (CF16, step 0 (b)).**  The determinant of the cosine matrix
of the three scaled atoms is the determinant of the gap of the three atoms times the square of
the three scale factors. -/
theorem detC_smul {a b c : Fin 3 → ℝ} {σa σb σc : ℝ} (ha : σa ^ 2 * (a ⬝ᵥ a - 1) = 1)
    (hb : σb ^ 2 * (b ⬝ᵥ b - 1) = 1) (hc : σc ^ 2 * (c ⬝ᵥ c - 1) = 1) :
    detC ((σa • a) ⬝ᵥ (σb • b)) ((σa • a) ⬝ᵥ (σc • c)) ((σb • b) ⬝ᵥ (σc • c))
      = (σa * σb * σc) ^ 2 * (lightTripleGap a b c).det := by
  rw [det_lightTripleGap_eq, smul_dot_smul, smul_dot_smul, smul_dot_smul]
  unfold detC
  linear_combination
    (-(σb ^ 2 * (b ⬝ᵥ b - 1)) * (σc ^ 2 * (c ⬝ᵥ c - 1)) + σb ^ 2 * σc ^ 2 * (b ⬝ᵥ c) ^ 2) * ha
      + (-(σc ^ 2 * (c ⬝ᵥ c - 1)) + σa ^ 2 * σc ^ 2 * (a ⬝ᵥ c) ^ 2) * hb
      + (-1 + σa ^ 2 * σb ^ 2 * (a ⬝ᵥ b) ^ 2) * hc

/-- A tight triple has the determinant zero in the cosine matrix of the scaled atoms. -/
theorem detC_eq_zero_of_isTightGap {a b c : Fin 3 → ℝ} {σa σb σc : ℝ}
    (h : IsTightGap (lightTripleGap a b c)) (ha : σa ^ 2 * (a ⬝ᵥ a - 1) = 1)
    (hb : σb ^ 2 * (b ⬝ᵥ b - 1) = 1) (hc : σc ^ 2 * (c ⬝ᵥ c - 1) = 1) :
    detC ((σa • a) ⬝ᵥ (σb • b)) ((σa • a) ⬝ᵥ (σc • c)) ((σb • b) ⬝ᵥ (σc • c)) = 0 := by
  rw [detC_smul ha hb hc, h.2, mul_zero]

/-- **A triple below the level (CF16, step 0 (b)).**  Each pair of the triple `a, b, c` is in a
tight triple, and the gap of `a, b, c` is not positive semidefinite.  Then the determinant of
the cosine matrix of the scaled atoms is negative. -/
theorem detC_neg_of_not_posSemidef {a b c p q r : Fin 3 → ℝ} {σa σb σc : ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) (hn : ¬ (lightTripleGap a b c).PosSemidef)
    (ha : σa ^ 2 * (a ⬝ᵥ a - 1) = 1) (hb : σb ^ 2 * (b ⬝ᵥ b - 1) = 1)
    (hc : σc ^ 2 * (c ⬝ᵥ c - 1) = 1) :
    detC ((σa • a) ⬝ᵥ (σb • b)) ((σa • a) ⬝ᵥ (σc • c)) ((σb • b) ⬝ᵥ (σc • c)) < 0 := by
  rw [detC_smul ha hb hc]
  have hdet := (not_posSemidef_iff_det_neg_of_covered hab hac hbc).mp hn
  have hne : σa * σb * σc ≠ 0 :=
    mul_ne_zero (mul_ne_zero (scale_ne_zero ha) (scale_ne_zero hb)) (scale_ne_zero hc)
  have hpos : 0 < (σa * σb * σc) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  exact mul_neg_of_pos_of_neg hpos hdet

/-- The Parseval term of a scaled atom: the weight `s / σ²` at the atom `σ • a` is the weight
`s` at the atom `a`. -/
theorem smul_atomMatrix_scaled {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) (a : Fin 3 → ℝ) :
    (s / σ ^ 2) • atomMatrix (σ • a) = s • atomMatrix a := by
  have e : s / σ ^ 2 * (σ * σ) = s := by
    have h : s / σ ^ 2 * (σ * σ) = s * (σ ^ 2 / σ ^ 2) := by ring
    rw [h, div_self (pow_ne_zero 2 hσ), mul_one]
  rw [Light9.atomMatrix_smul, smul_smul, e]

/-! ## The pair normalization -/

/-- Four products `A A'`, `B B'`, `A B'`, `B A'` of four numbers: the product of the first two
is the product of the last two. -/
theorem cross_products {A A' B B' d₁₁ d₂₂ d₁₂ d₂₁ : ℝ} (t₁₁ : A * A' = d₁₁) (t₂₂ : B * B' = d₂₂)
    (t₁₂ : A * B' = d₁₂) (t₂₁ : B * A' = d₂₁) : d₁₁ * d₂₂ = d₁₂ * d₂₁ := by
  rw [← t₁₁, ← t₂₂, ← t₁₂, ← t₂₁]
  ring

/-- **THE PAIR NORMALIZATION (CF19, section 2.2, Lemma N; CF21, section 4.1, the identity (N)).**
Six atoms with the labels `k, l, m, n, c, d` have a Parseval identity `Σ sₑ aₑ aₑᵀ = 1`.  Put
`D = (aₖ ⬝ aₘ) (aₗ ⬝ aₙ) - (aₖ ⬝ aₙ) (aₗ ⬝ aₘ)`, `Δ_c = det (k, l, c | m, n, c)` and the two
cross determinants `Δ_cd = det (k, l, c | m, n, d)`, `Δ_dc = det (k, l, d | m, n, c)`.  Then
`s_c Δ_c (D - s_c Δ_c) = s_c s_d Δ_cd Δ_dc`.  With `S = s_c Δ_c` this is
`D² = (2 S - D)² + 4 s_c s_d Δ_cd Δ_dc`: the scale of the line of the weights.

The proof.  The pair identity is `s_c Δ_c + s_d Δ_d = D`.  The four determinants are the four
products of the triple products of `a_c`, `a_d` with `aₖ × aₗ` and `aₘ × aₙ`
(`Gtz.Pivot.triple_mul_triple`), so `Δ_c Δ_d = Δ_cd Δ_dc`.  No minor of the size four and no
diagonal entry of the matrix equation is necessary.  The hand text takes one minor of the size
four of the Gram matrix of the rank three in the place of the four triple products.  Blind to
the field. -/
theorem pair_normalization {ak al am an ac ad : Fin 3 → ℝ} {sk sl sm sn sc sd : ℝ}
    (hpars : sk • atomMatrix ak + sl • atomMatrix al + sm • atomMatrix am + sn • atomMatrix an
      + sc • atomMatrix ac + sd • atomMatrix ad = 1) :
    sc * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ac ⬝ᵥ am)
          (ac ⬝ᵥ an) (ac ⬝ᵥ ac)
        * ((ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am)
          - sc * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac)
            (ac ⬝ᵥ am) (ac ⬝ᵥ an) (ac ⬝ᵥ ac))
      = sc * sd
        * (det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ad) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ad) (ac ⬝ᵥ am)
            (ac ⬝ᵥ an) (ac ⬝ᵥ ad)
          * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ad ⬝ᵥ am)
            (ad ⬝ᵥ an) (ad ⬝ᵥ ac)) := by
  have e := pair_identity hpars
  have t := cross_products (triple_mul_triple ak al ac am an ac)
    (triple_mul_triple ak al ad am an ad) (triple_mul_triple ak al ac am an ad)
    (triple_mul_triple ak al ad am an ac)
  linear_combination
    (-(sc * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ac ⬝ᵥ am)
      (ac ⬝ᵥ an) (ac ⬝ᵥ ac))) * e + (sc * sd) * t

/-- **THE BALANCED HUB (CF19, section 2.3, Lemma B).**  Six atoms have a Parseval identity.  The
determinant of the dot products of `a₁, a₂, a₆` with `a₄, a₅, a₃` is zero (the rank condition:
no entry is a diagonal entry of the Gram matrix).  The determinant of the dot products of
`a₁, a₂, a₆` with `a₄, a₅, a₆` is the minor `D = (a₁ ⬝ a₄) (a₂ ⬝ a₅) - (a₁ ⬝ a₅) (a₂ ⬝ a₄)`
(the hub `a₆` is balanced: the number `μ₆` of the pair identity is zero), and `D ≠ 0`.  Then
the weight of `a₆` is one.

The proof.  The first determinant is the product of the triple products `det (a₁, a₂, a₆)` and
`det (a₄, a₅, a₃)`.  If the first one is zero, the second determinant is zero, against
`D ≠ 0`.  If the second one is zero, the term of `a₃` in the pair identity `36 | 12 | 45` is
zero, and the identity is `s₆ D = D`.  Blind to the field. -/
theorem weight_eq_one_of_balanced {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {s1 s2 s3 s4 s5 s6 : ℝ}
    (hpars : s1 • atomMatrix a1 + s2 • atomMatrix a2 + s4 • atomMatrix a4 + s5 • atomMatrix a5
      + s6 • atomMatrix a6 + s3 • atomMatrix a3 = 1)
    (hrank : det3 (a1 ⬝ᵥ a4) (a1 ⬝ᵥ a5) (a1 ⬝ᵥ a3) (a2 ⬝ᵥ a4) (a2 ⬝ᵥ a5) (a2 ⬝ᵥ a3) (a6 ⬝ᵥ a4)
      (a6 ⬝ᵥ a5) (a6 ⬝ᵥ a3) = 0)
    (hbal : det3 (a1 ⬝ᵥ a4) (a1 ⬝ᵥ a5) (a1 ⬝ᵥ a6) (a2 ⬝ᵥ a4) (a2 ⬝ᵥ a5) (a2 ⬝ᵥ a6) (a6 ⬝ᵥ a4)
      (a6 ⬝ᵥ a5) (a6 ⬝ᵥ a6) = (a1 ⬝ᵥ a4) * (a2 ⬝ᵥ a5) - (a1 ⬝ᵥ a5) * (a2 ⬝ᵥ a4))
    (hD : (a1 ⬝ᵥ a4) * (a2 ⬝ᵥ a5) - (a1 ⬝ᵥ a5) * (a2 ⬝ᵥ a4) ≠ 0) : s6 = 1 := by
  have T := triple_mul_triple a1 a2 a6 a4 a5 a3
  rw [hrank] at T
  have P := pair_identity hpars
  rw [hbal] at P
  rcases mul_eq_zero.mp T with h | h
  · have T6 := triple_mul_triple a1 a2 a6 a4 a5 a6
    rw [h, zero_mul, hbal] at T6
    exact absurd T6.symm hD
  · have T3 := triple_mul_triple a1 a2 a3 a4 a5 a3
    rw [h, mul_zero] at T3
    rw [← T3, mul_zero, add_zero] at P
    have e : (s6 - 1) * ((a1 ⬝ᵥ a4) * (a2 ⬝ᵥ a5) - (a1 ⬝ᵥ a5) * (a2 ⬝ᵥ a4)) = 0 := by
      linear_combination P
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hD)

/-! ## The open pair of a hub -/

/-- The link form of a combination of `a₁`, `a₂` and `d₄ a₃ - d₃ a₄` with itself. -/
theorem linkForm_open_comb (z a₁ a₂ a₃ a₄ : Fin 3 → ℝ) (c₁ c₂ c₃ d₃ d₄ : ℝ) :
    linkForm z (c₁ • a₁ + c₂ • a₂ + c₃ • (d₄ • a₃ - d₃ • a₄))
        (c₁ • a₁ + c₂ • a₂ + c₃ • (d₄ • a₃ - d₃ • a₄))
      = c₁ ^ 2 * linkForm z a₁ a₁ + c₂ ^ 2 * linkForm z a₂ a₂
        + c₃ ^ 2 * (d₄ ^ 2 * linkForm z a₃ a₃ - 2 * d₃ * d₄ * linkForm z a₃ a₄
          + d₃ ^ 2 * linkForm z a₄ a₄)
        + 2 * c₁ * c₂ * linkForm z a₁ a₂
        + 2 * c₁ * c₃ * (d₄ * linkForm z a₁ a₃ - d₃ * linkForm z a₁ a₄)
        + 2 * c₂ * c₃ * (d₄ * linkForm z a₂ a₃ - d₃ * linkForm z a₂ a₄) := by
  simp only [linkForm, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm a₂ a₁, dotProduct_comm a₃ a₁,
    dotProduct_comm a₄ a₁, dotProduct_comm a₃ a₂, dotProduct_comm a₄ a₂, dotProduct_comm a₄ a₃]
  ring

/-- **THE OPEN PAIR OF A HUB.**  The atom `z` has `|z| > 1` and phase data on `a₁, a₂, a₃, a₄`,
and the pair `12` obeys the product law.  The link of `z` is `K₄` minus the pair `34`.  Then
`δ₃ δ₄ (a₃ ⬝ a₄ - v₃ v₄ - δ₃ δ₄) > 0`.  In angles: `C₃₄` is not `cos (θ₃ - θ₄)`, and it is on
the side of `sin θ₃ sin θ₄`.  This replaces the five-set formula `(F5)` and the condition
`(R5)` of CF16.

The proof.  If the inequality fails, the link form of `z` is positive on each nonzero
combination of `a₁`, `a₂` and `δ₄ a₃ - δ₃ a₄`: it is
`r² (c₁² + c₂² + (c₁ δ₁ - c₂ δ₂)² + c₃² (δ₃² + δ₄² - 2 Q))` with `Q ≤ 0` the left side.  This
is against `Gtz.LinkConfig.exists_comb_linkForm_nonpos`.  Real-only. -/
theorem open_pair_of_isPhase {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ}
    (hP : IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄) (hz : 1 < z ⬝ᵥ z)
    (h₁₂ : v₁ * v₂ - δ₁ * δ₂ = a₁ ⬝ᵥ a₂) :
    0 < δ₃ * δ₄ * (a₃ ⬝ᵥ a₄ - v₃ * v₄ - δ₃ * δ₄) := by
  by_contra hcon
  have hQ : δ₃ * δ₄ * (a₃ ⬝ᵥ a₄ - v₃ * v₄ - δ₃ * δ₄) ≤ 0 := not_lt.mp hcon
  obtain ⟨c₁, c₂, c₃, hc, hneg⟩ := exists_comb_linkForm_nonpos hz a₁ a₂ (δ₄ • a₃ - δ₃ • a₄)
  have key : linkForm z (c₁ • a₁ + c₂ • a₂ + c₃ • (δ₄ • a₃ - δ₃ • a₄))
      (c₁ • a₁ + c₂ • a₂ + c₃ • (δ₄ • a₃ - δ₃ • a₄))
      = r ^ 2 * (c₁ ^ 2 + c₂ ^ 2 + (c₁ * δ₁ - c₂ * δ₂) ^ 2
        + c₃ ^ 2 * (δ₃ ^ 2 + δ₄ ^ 2
          - 2 * (δ₃ * δ₄ * (a₃ ⬝ᵥ a₄ - v₃ * v₄ - δ₃ * δ₄)))) := by
    rw [linkForm_open_comb, linkForm_of_scaled hP.r_sq hP.dot₁ hP.dot₁,
      linkForm_of_scaled hP.r_sq hP.dot₂ hP.dot₂, linkForm_of_scaled hP.r_sq hP.dot₃ hP.dot₃,
      linkForm_of_scaled hP.r_sq hP.dot₃ hP.dot₄, linkForm_of_scaled hP.r_sq hP.dot₄ hP.dot₄,
      linkForm_of_scaled hP.r_sq hP.dot₁ hP.dot₂, linkForm_of_scaled hP.r_sq hP.dot₁ hP.dot₃,
      linkForm_of_scaled hP.r_sq hP.dot₁ hP.dot₄, linkForm_of_scaled hP.r_sq hP.dot₂ hP.dot₃,
      linkForm_of_scaled hP.r_sq hP.dot₂ hP.dot₄]
    linear_combination (-(r ^ 2 * c₁ ^ 2)) * hP.norm₁ - (r ^ 2 * c₂ ^ 2) * hP.norm₂
      - (r ^ 2 * c₃ ^ 2 * δ₄ ^ 2) * hP.norm₃ - (r ^ 2 * c₃ ^ 2 * δ₃ ^ 2) * hP.norm₄
      - (2 * r ^ 2 * c₁ * c₂) * h₁₂ - (2 * r ^ 2 * c₁ * c₃ * δ₄) * hP.re₁₃
      + (2 * r ^ 2 * c₁ * c₃ * δ₃) * hP.re₁₄ - (2 * r ^ 2 * c₂ * c₃ * δ₄) * hP.re₂₃
      + (2 * r ^ 2 * c₂ * c₃ * δ₃) * hP.re₂₄
  rw [key] at hneg
  have hr2 : 0 < r ^ 2 := pow_pos hP.r_pos 2
  have hδ₃ : 0 < δ₃ ^ 2 := lt_of_le_of_ne (sq_nonneg δ₃) (Ne.symm (pow_ne_zero 2 hP.ne₃))
  have hbr : 0 < δ₃ ^ 2 + δ₄ ^ 2 - 2 * (δ₃ * δ₄ * (a₃ ⬝ᵥ a₄ - v₃ * v₄ - δ₃ * δ₄)) := by
    linarith [sq_nonneg δ₄]
  have h3 : 0 ≤ c₃ ^ 2 * (δ₃ ^ 2 + δ₄ ^ 2
      - 2 * (δ₃ * δ₄ * (a₃ ⬝ᵥ a₄ - v₃ * v₄ - δ₃ * δ₄))) :=
    mul_nonneg (sq_nonneg c₃) hbr.le
  have hinner : 0 < c₁ ^ 2 + c₂ ^ 2 + (c₁ * δ₁ - c₂ * δ₂) ^ 2
      + c₃ ^ 2 * (δ₃ ^ 2 + δ₄ ^ 2
        - 2 * (δ₃ * δ₄ * (a₃ ⬝ᵥ a₄ - v₃ * v₄ - δ₃ * δ₄))) := by
    rcases hc with h | h | h
    · have hp := lt_of_le_of_ne (sq_nonneg c₁) (Ne.symm (pow_ne_zero 2 h))
      linarith [sq_nonneg c₂, sq_nonneg (c₁ * δ₁ - c₂ * δ₂)]
    · have hp := lt_of_le_of_ne (sq_nonneg c₂) (Ne.symm (pow_ne_zero 2 h))
      linarith [sq_nonneg c₁, sq_nonneg (c₁ * δ₁ - c₂ * δ₂)]
    · have hp := lt_of_le_of_ne (sq_nonneg c₃) (Ne.symm (pow_ne_zero 2 h))
      have hp' := mul_pos hp hbr
      linarith [sq_nonneg c₁, sq_nonneg c₂, sq_nonneg (c₁ * δ₁ - c₂ * δ₂)]
  linarith [mul_pos hr2 hinner]

/-! ## The unit phases of a hub -/

/-- **The unit phases of the hub `z` on the atoms `a₁, a₂, a₃, a₄`.**  The numbers `ρ`, `ρ_h`
are the square roots of `|z|² - 1` and `|a_h|² - 1`.  The pairs `(c_h, s_h)` are the cosine and
the sine of the phase `θ_h` of the atom `a_h`, and no sine is zero.  The link of `z` is `K₄`
minus the pair `34`: the dot product of `z` with `a_h` is `ρ ρ_h cos θ_h`, and the dot product
of `a_h` with `a_k` is `ρ_h ρ_k cos (θ_h + θ_k)` on the five pairs.  The pair `34` is open
(`Gtz.AngleModel.open_pair_of_isPhase`). -/
structure IsUnitHub (z a₁ a₂ a₃ a₄ : Fin 3 → ℝ)
    (ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ : ℝ) : Prop where
  /-- The pair of `a₁` is a unit pair. -/
  unit₁ : c₁ ^ 2 + s₁ ^ 2 = 1
  /-- The pair of `a₂` is a unit pair. -/
  unit₂ : c₂ ^ 2 + s₂ ^ 2 = 1
  /-- The pair of `a₃` is a unit pair. -/
  unit₃ : c₃ ^ 2 + s₃ ^ 2 = 1
  /-- The pair of `a₄` is a unit pair. -/
  unit₄ : c₄ ^ 2 + s₄ ^ 2 = 1
  /-- The sine of `a₁` is not zero. -/
  ne₁ : s₁ ≠ 0
  /-- The sine of `a₂` is not zero. -/
  ne₂ : s₂ ≠ 0
  /-- The sine of `a₃` is not zero. -/
  ne₃ : s₃ ≠ 0
  /-- The sine of `a₄` is not zero. -/
  ne₄ : s₄ ≠ 0
  /-- The dot product of the hub with `a₁`. -/
  dot₁ : z ⬝ᵥ a₁ = ρ * ρ₁ * c₁
  /-- The dot product of the hub with `a₂`. -/
  dot₂ : z ⬝ᵥ a₂ = ρ * ρ₂ * c₂
  /-- The dot product of the hub with `a₃`. -/
  dot₃ : z ⬝ᵥ a₃ = ρ * ρ₃ * c₃
  /-- The dot product of the hub with `a₄`. -/
  dot₄ : z ⬝ᵥ a₄ = ρ * ρ₄ * c₄
  /-- The product law of the link pair `12`. -/
  re₁₂ : a₁ ⬝ᵥ a₂ = ρ₁ * ρ₂ * (c₁ * c₂ - s₁ * s₂)
  /-- The product law of the link pair `13`. -/
  re₁₃ : a₁ ⬝ᵥ a₃ = ρ₁ * ρ₃ * (c₁ * c₃ - s₁ * s₃)
  /-- The product law of the link pair `14`. -/
  re₁₄ : a₁ ⬝ᵥ a₄ = ρ₁ * ρ₄ * (c₁ * c₄ - s₁ * s₄)
  /-- The product law of the link pair `23`. -/
  re₂₃ : a₂ ⬝ᵥ a₃ = ρ₂ * ρ₃ * (c₂ * c₃ - s₂ * s₃)
  /-- The product law of the link pair `24`. -/
  re₂₄ : a₂ ⬝ᵥ a₄ = ρ₂ * ρ₄ * (c₂ * c₄ - s₂ * s₄)
  /-- The open pair `34`: the dot product is on the far side of `cos (θ₃ - θ₄)`. -/
  open₃₄ : 0 < s₃ * s₄ * (a₃ ⬝ᵥ a₄ - ρ₃ * ρ₄ * (c₃ * c₄ + s₃ * s₄))

/-- The unit phases of a hub with each sine replaced by its opposite number.  The two phase
systems of a hub have one common sign of the sines. -/
theorem IsUnitHub.neg {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ : ℝ}
    (h : IsUnitHub z a₁ a₂ a₃ a₄ ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄) :
    IsUnitHub z a₁ a₂ a₃ a₄ ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ (-s₁) (-s₂) (-s₃) (-s₄) where
  unit₁ := by linear_combination h.unit₁
  unit₂ := by linear_combination h.unit₂
  unit₃ := by linear_combination h.unit₃
  unit₄ := by linear_combination h.unit₄
  ne₁ := neg_ne_zero.mpr h.ne₁
  ne₂ := neg_ne_zero.mpr h.ne₂
  ne₃ := neg_ne_zero.mpr h.ne₃
  ne₄ := neg_ne_zero.mpr h.ne₄
  dot₁ := h.dot₁
  dot₂ := h.dot₂
  dot₃ := h.dot₃
  dot₄ := h.dot₄
  re₁₂ := by linear_combination h.re₁₂
  re₁₃ := by linear_combination h.re₁₃
  re₁₄ := by linear_combination h.re₁₄
  re₂₃ := by linear_combination h.re₂₃
  re₂₄ := by linear_combination h.re₂₄
  open₃₄ := lt_of_lt_of_eq h.open₃₄ (by ring)

/-- The unit phases of a hub with each sine times a sign `η`. -/
theorem IsUnitHub.gauge {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ}
    {ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ η : ℝ}
    (h : IsUnitHub z a₁ a₂ a₃ a₄ ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄)
    (hη : η = 1 ∨ η = -1) :
    IsUnitHub z a₁ a₂ a₃ a₄ ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ (η * s₁) (η * s₂) (η * s₃) (η * s₄) := by
  rcases hη with rfl | rfl
  · simpa only [one_mul] using h
  · simpa only [neg_one_mul] using h.neg

/-- **THE HUB LEMMA WITH UNIT PHASES (CF16, step 0 (d) and step 1).**  The atom `z` has
`|z| > 1`, and it makes the five triples `z + {a₁, a₂}`, `z + {a₁, a₃}`, `z + {a₁, a₄}`,
`z + {a₂, a₃}` and `z + {a₂, a₄}` tight.  The numbers `ρ`, `ρ_h` are the positive square roots
of `|z|² - 1` and `|a_h|² - 1`.  Then the hub has unit phases.  The proof takes the phase data
of `Gtz.TwoHub.exists_isPhase_of_hub` and divides by the numbers `ρ_h`.  Real-only. -/
theorem exists_isUnitHub {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z)
    (h₁₂ : IsTightGap (lightTripleGap z a₁ a₂)) (h₁₃ : IsTightGap (lightTripleGap z a₁ a₃))
    (h₁₄ : IsTightGap (lightTripleGap z a₁ a₄)) (h₂₃ : IsTightGap (lightTripleGap z a₂ a₃))
    (h₂₄ : IsTightGap (lightTripleGap z a₂ a₄)) {ρ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (hρ : 0 < ρ)
    (eρ : ρ ^ 2 = z ⬝ᵥ z - 1) (hρ₁ : 0 < ρ₁) (eρ₁ : ρ₁ ^ 2 = a₁ ⬝ᵥ a₁ - 1) (hρ₂ : 0 < ρ₂)
    (eρ₂ : ρ₂ ^ 2 = a₂ ⬝ᵥ a₂ - 1) (hρ₃ : 0 < ρ₃) (eρ₃ : ρ₃ ^ 2 = a₃ ⬝ᵥ a₃ - 1) (hρ₄ : 0 < ρ₄)
    (eρ₄ : ρ₄ ^ 2 = a₄ ⬝ᵥ a₄ - 1) :
    ∃ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ : ℝ,
      IsUnitHub z a₁ a₂ a₃ a₄ ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ := by
  obtain ⟨r, v₁, v₂, v₃, v₄, δ₁, δ₂, δ₃, δ₄, hP, h12⟩ :=
    exists_isPhase_of_hub hz h₁₂ h₁₃ h₁₄ h₂₃ h₂₄
  have hopen := open_pair_of_isPhase hP hz h12
  have hr : r = ρ := by
    have h : (r - ρ) * (r + ρ) = 0 := by linear_combination hP.r_sq - eρ
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith [hP.r_pos]
  obtain ⟨u₁, hu₁, p₁⟩ : ∃ u : ℝ, ρ₁ * u = 1 ∧ 0 < u :=
    ⟨ρ₁⁻¹, mul_inv_cancel₀ hρ₁.ne', inv_pos.mpr hρ₁⟩
  obtain ⟨u₂, hu₂, p₂⟩ : ∃ u : ℝ, ρ₂ * u = 1 ∧ 0 < u :=
    ⟨ρ₂⁻¹, mul_inv_cancel₀ hρ₂.ne', inv_pos.mpr hρ₂⟩
  obtain ⟨u₃, hu₃, p₃⟩ : ∃ u : ℝ, ρ₃ * u = 1 ∧ 0 < u :=
    ⟨ρ₃⁻¹, mul_inv_cancel₀ hρ₃.ne', inv_pos.mpr hρ₃⟩
  obtain ⟨u₄, hu₄, p₄⟩ : ∃ u : ℝ, ρ₄ * u = 1 ∧ 0 < u :=
    ⟨ρ₄⁻¹, mul_inv_cancel₀ hρ₄.ne', inv_pos.mpr hρ₄⟩
  have d₁ := hP.dot₁
  have d₂ := hP.dot₂
  have d₃ := hP.dot₃
  have d₄ := hP.dot₄
  rw [hr] at d₁ d₂ d₃ d₄
  refine ⟨v₁ * u₁, v₂ * u₂, v₃ * u₃, v₄ * u₄, δ₁ * u₁, δ₂ * u₂, δ₃ * u₃, δ₄ * u₄, ?_⟩
  exact
    { unit₁ := by linear_combination u₁ ^ 2 * hP.norm₁ - u₁ ^ 2 * eρ₁ + (ρ₁ * u₁ + 1) * hu₁
      unit₂ := by linear_combination u₂ ^ 2 * hP.norm₂ - u₂ ^ 2 * eρ₂ + (ρ₂ * u₂ + 1) * hu₂
      unit₃ := by linear_combination u₃ ^ 2 * hP.norm₃ - u₃ ^ 2 * eρ₃ + (ρ₃ * u₃ + 1) * hu₃
      unit₄ := by linear_combination u₄ ^ 2 * hP.norm₄ - u₄ ^ 2 * eρ₄ + (ρ₄ * u₄ + 1) * hu₄
      ne₁ := mul_ne_zero hP.ne₁ p₁.ne'
      ne₂ := mul_ne_zero hP.ne₂ p₂.ne'
      ne₃ := mul_ne_zero hP.ne₃ p₃.ne'
      ne₄ := mul_ne_zero hP.ne₄ p₄.ne'
      dot₁ := by linear_combination (-1 : ℝ) * d₁ - (ρ * v₁) * hu₁
      dot₂ := by linear_combination (-1 : ℝ) * d₂ - (ρ * v₂) * hu₂
      dot₃ := by linear_combination (-1 : ℝ) * d₃ - (ρ * v₃) * hu₃
      dot₄ := by linear_combination (-1 : ℝ) * d₄ - (ρ * v₄) * hu₄
      re₁₂ := by
        linear_combination (-1 : ℝ) * h12 - ((v₁ * v₂ - δ₁ * δ₂) * (ρ₂ * u₂)) * hu₁
          - (v₁ * v₂ - δ₁ * δ₂) * hu₂
      re₁₃ := by
        linear_combination (-1 : ℝ) * hP.re₁₃ - ((v₁ * v₃ - δ₁ * δ₃) * (ρ₃ * u₃)) * hu₁
          - (v₁ * v₃ - δ₁ * δ₃) * hu₃
      re₁₄ := by
        linear_combination (-1 : ℝ) * hP.re₁₄ - ((v₁ * v₄ - δ₁ * δ₄) * (ρ₄ * u₄)) * hu₁
          - (v₁ * v₄ - δ₁ * δ₄) * hu₄
      re₂₃ := by
        linear_combination (-1 : ℝ) * hP.re₂₃ - ((v₂ * v₃ - δ₂ * δ₃) * (ρ₃ * u₃)) * hu₂
          - (v₂ * v₃ - δ₂ * δ₃) * hu₃
      re₂₄ := by
        linear_combination (-1 : ℝ) * hP.re₂₄ - ((v₂ * v₄ - δ₂ * δ₄) * (ρ₄ * u₄)) * hu₂
          - (v₂ * v₄ - δ₂ * δ₄) * hu₄
      open₃₄ :=
        lt_of_lt_of_eq (mul_pos (mul_pos p₃ p₄) hopen) (by
          linear_combination
            (u₃ * u₄ * δ₃ * δ₄ * (v₃ * v₄ + δ₃ * δ₄) * (ρ₄ * u₄)) * hu₃
              + (u₃ * u₄ * δ₃ * δ₄ * (v₃ * v₄ + δ₃ * δ₄)) * hu₄) }

/-! ## The types of two phase systems on a triangle -/

/-- **The type zero.**  The second phase system `(d_h, t_h)` is the first phase system
`(c_h, s_h)` times one sign `κ`. -/
def IsTypeZero (c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ κ : ℝ) : Prop :=
  d₁ = κ * c₁ ∧ t₁ = κ * s₁ ∧ d₂ = κ * c₂ ∧ t₂ = κ * s₂ ∧ d₃ = κ * c₃ ∧ t₃ = κ * s₃

/-- **The type of the label `1` (CF16, step 2).**  With the unit numbers `U_h = c_h + i s_h` and
`V_h = d_h + i t_h`: `V₁ = κ U₁ U₂ U₃`, `V₂ = κ conj U₃` and `V₃ = κ conj U₂`.  In angles:
`φ₁ = θ₁ + θ₂ + θ₃`, `φ₂ = -θ₃` and `φ₃ = -θ₂`, after a sign change with `κ`. -/
def IsPhaseType (c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ κ : ℝ) : Prop :=
  IsTypeZero ((c₁ * c₂ - s₁ * s₂) * c₃ - (c₁ * s₂ + s₁ * c₂) * s₃)
    ((c₁ * c₂ - s₁ * s₂) * s₃ + (c₁ * s₂ + s₁ * c₂) * c₃) c₃ (-s₃) c₂ (-s₂)
    d₁ t₁ d₂ t₂ d₃ t₃ κ

/-- Three complex numbers with the three pair products of three nonzero numbers are these
numbers or their opposite numbers. -/
theorem eq_or_neg_of_products {U₁ U₂ U₃ V₁ V₂ V₃ : ℂ} (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0)
    (hU₃ : U₃ ≠ 0) (e₁₂ : V₁ * V₂ = U₁ * U₂) (e₁₃ : V₁ * V₃ = U₁ * U₃)
    (e₂₃ : V₂ * V₃ = U₂ * U₃) :
    (V₁ = U₁ ∧ V₂ = U₂ ∧ V₃ = U₃) ∨ (V₁ = -U₁ ∧ V₂ = -U₂ ∧ V₃ = -U₃) := by
  have k : (V₁ - U₁) * (V₁ + U₁) * (U₂ * U₃) = 0 := by
    linear_combination (V₁ * V₃) * e₁₂ + (U₁ * U₂) * e₁₃ - V₁ ^ 2 * e₂₃
  rcases mul_eq_zero.mp k with k | k
  · rcases mul_eq_zero.mp k with k | k
    · left
      have h₁ : V₁ = U₁ := sub_eq_zero.mp k
      refine ⟨h₁, ?_, ?_⟩
      · have h : U₁ * (V₂ - U₂) = 0 := by linear_combination e₁₂ - V₂ * h₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hU₁)
      · have h : U₁ * (V₃ - U₃) = 0 := by linear_combination e₁₃ - V₃ * h₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hU₁)
    · right
      have h₁ : V₁ = -U₁ := eq_neg_of_add_eq_zero_left k
      refine ⟨h₁, ?_, ?_⟩
      · have h : U₁ * (V₂ + U₂) = 0 := by linear_combination (-1 : ℂ) * e₁₂ + V₂ * h₁
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hU₁)
      · have h : U₁ * (V₃ + U₃) = 0 := by linear_combination (-1 : ℂ) * e₁₃ + V₃ * h₁
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hU₁)
  · exact absurd k (mul_ne_zero hU₂ hU₃)

/-- **The type zero from the products.**  The three pair products of the second phase system
are the three pair products of the first phase system, in the real parts and in the imaginary
parts.  Then the second system is the first system times one sign. -/
theorem isTypeZero_of_products {c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (r₁₂ : d₁ * d₂ - t₁ * t₂ = c₁ * c₂ - s₁ * s₂) (i₁₂ : d₁ * t₂ + t₁ * d₂ = c₁ * s₂ + s₁ * c₂)
    (r₁₃ : d₁ * d₃ - t₁ * t₃ = c₁ * c₃ - s₁ * s₃) (i₁₃ : d₁ * t₃ + t₁ * d₃ = c₁ * s₃ + s₁ * c₃)
    (r₂₃ : d₂ * d₃ - t₂ * t₃ = c₂ * c₃ - s₂ * s₃)
    (i₂₃ : d₂ * t₃ + t₂ * d₃ = c₂ * s₃ + s₂ * c₃) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ IsTypeZero c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ κ := by
  have hne : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → (⟨c, s⟩ : ℂ) ≠ 0 := by
    intro c s h h0
    have hc : c = 0 := congrArg Complex.re h0
    have hs : s = 0 := congrArg Complex.im h0
    rw [hc, hs] at h
    norm_num at h
  have e₁₂ : (⟨d₁, t₁⟩ : ℂ) * ⟨d₂, t₂⟩ = ⟨c₁, s₁⟩ * ⟨c₂, s₂⟩ := Complex.ext r₁₂ i₁₂
  have e₁₃ : (⟨d₁, t₁⟩ : ℂ) * ⟨d₃, t₃⟩ = ⟨c₁, s₁⟩ * ⟨c₃, s₃⟩ := Complex.ext r₁₃ i₁₃
  have e₂₃ : (⟨d₂, t₂⟩ : ℂ) * ⟨d₃, t₃⟩ = ⟨c₂, s₂⟩ * ⟨c₃, s₃⟩ := Complex.ext r₂₃ i₂₃
  rcases eq_or_neg_of_products (hne c₁ s₁ h₁) (hne c₂ s₂ h₂) (hne c₃ s₃ h₃) e₁₂ e₁₃ e₂₃ with
    ⟨k₁, k₂, k₃⟩ | ⟨k₁, k₂, k₃⟩
  · have a₁ : d₁ = c₁ := congrArg Complex.re k₁
    have b₁ : t₁ = s₁ := congrArg Complex.im k₁
    have a₂ : d₂ = c₂ := congrArg Complex.re k₂
    have b₂ : t₂ = s₂ := congrArg Complex.im k₂
    have a₃ : d₃ = c₃ := congrArg Complex.re k₃
    have b₃ : t₃ = s₃ := congrArg Complex.im k₃
    exact ⟨1, Or.inl rfl, by rw [a₁, one_mul], by rw [b₁, one_mul], by rw [a₂, one_mul],
      by rw [b₂, one_mul], by rw [a₃, one_mul], by rw [b₃, one_mul]⟩
  · have a₁ : d₁ = -c₁ := congrArg Complex.re k₁
    have b₁ : t₁ = -s₁ := congrArg Complex.im k₁
    have a₂ : d₂ = -c₂ := congrArg Complex.re k₂
    have b₂ : t₂ = -s₂ := congrArg Complex.im k₂
    have a₃ : d₃ = -c₃ := congrArg Complex.re k₃
    have b₃ : t₃ = -s₃ := congrArg Complex.im k₃
    exact ⟨-1, Or.inr rfl, by rw [a₁, neg_one_mul], by rw [b₁, neg_one_mul],
      by rw [a₂, neg_one_mul], by rw [b₂, neg_one_mul], by rw [a₃, neg_one_mul],
      by rw [b₃, neg_one_mul]⟩

/-- **The type of the label `1` from the products.**  The pair products `12` and `13` of the
second phase system are the pair products of the first system.  The pair product `23` is the
conjugate number.  Then the two systems have the type of the label `1`. -/
theorem isPhaseType_of_products {c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (r₁₂ : d₁ * d₂ - t₁ * t₂ = c₁ * c₂ - s₁ * s₂) (i₁₂ : d₁ * t₂ + t₁ * d₂ = c₁ * s₂ + s₁ * c₂)
    (r₁₃ : d₁ * d₃ - t₁ * t₃ = c₁ * c₃ - s₁ * s₃) (i₁₃ : d₁ * t₃ + t₁ * d₃ = c₁ * s₃ + s₁ * c₃)
    (r₂₃ : d₂ * d₃ - t₂ * t₃ = c₂ * c₃ - s₂ * s₃)
    (i₂₃ : d₂ * t₃ + t₂ * d₃ = -(c₂ * s₃ + s₂ * c₃)) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ IsPhaseType c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ κ := by
  unfold IsPhaseType
  refine isTypeZero_of_products ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination ((c₂ ^ 2 + s₂ ^ 2) * (c₃ ^ 2 + s₃ ^ 2)) * h₁ + (c₃ ^ 2 + s₃ ^ 2) * h₂ + h₃
  · linear_combination h₃
  · linear_combination h₂
  · linear_combination r₁₂ - (c₁ * c₂ - s₁ * s₂) * h₃
  · linear_combination i₁₂ - (c₁ * s₂ + s₁ * c₂) * h₃
  · linear_combination r₁₃ - (c₁ * c₃ - s₁ * s₃) * h₂
  · linear_combination i₁₃ - (c₁ * s₃ + s₁ * c₃) * h₂
  · linear_combination r₂₃
  · linear_combination i₂₃

/-- **The type of a label is symmetric.**  If the second phase system has the type of the label
`1` over the first system, the first system has the type of the label `1` over the second
system, with the same sign.  In the class 12.G this is the automorphism `(1 2)(3 4)`: it
changes the two hubs, and the type `p = 4` becomes the type `p = 3`. -/
theorem IsPhaseType.symm {c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ κ : ℝ}
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h₃ : c₃ ^ 2 + s₃ ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (h : IsPhaseType c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ κ) :
    IsPhaseType d₁ t₁ d₂ t₂ d₃ t₃ c₁ s₁ c₂ s₂ c₃ s₃ κ := by
  unfold IsPhaseType IsTypeZero at h ⊢
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-c₁ * κ ^ 4 * (c₃ ^ 2 + s₃ ^ 2)) * h₂ + (-c₁ * κ ^ 4) * h₃
      + (-c₁ * (κ ^ 2 + 1)) * hκ
  · linear_combination (-s₁ * κ ^ 4 * (c₃ ^ 2 + s₃ ^ 2)) * h₂ + (-s₁ * κ ^ 4) * h₃
      + (-s₁ * (κ ^ 2 + 1)) * hκ
  · linear_combination (-c₂) * hκ
  · linear_combination (-s₂) * hκ
  · linear_combination (-c₃) * hκ
  · linear_combination (-s₃) * hκ

/-- **The imaginary part of a pair product.**  Two pairs of unit numbers have pair products
with the same real part.  Then the imaginary parts are equal or opposite. -/
theorem im_eq_or_eq_neg {dh th dk tk ch sh ck sk : ℝ} (kh : dh ^ 2 + th ^ 2 = 1)
    (kk : dk ^ 2 + tk ^ 2 = 1) (hh : ch ^ 2 + sh ^ 2 = 1) (hk : ck ^ 2 + sk ^ 2 = 1)
    (r : dh * dk - th * tk = ch * ck - sh * sk) :
    dh * tk + th * dk = ch * sk + sh * ck ∨ dh * tk + th * dk = -(ch * sk + sh * ck) := by
  have h : (dh * tk + th * dk - (ch * sk + sh * ck))
      * (dh * tk + th * dk + (ch * sk + sh * ck)) = 0 := by
    linear_combination (dk ^ 2 + tk ^ 2) * kh + kk - (ck ^ 2 + sk ^ 2) * hh - hk
      - (dh * dk - th * tk + (ch * ck - sh * sk)) * r
  rcases mul_eq_zero.mp h with h | h
  · left
    linarith
  · right
    linarith

/-- **THE TYPES OF TWO PHASE SYSTEMS ON A TRIANGLE (CF16, step 2).**  The unit pairs
`(c_h, s_h)` and `(d_h, t_h)`, `h = 1, 2, 3`, have the same cosines of the sums on the three
pairs: `d_h d_k - t_h t_k = c_h c_k - s_h s_k`.  Then, after one common sign `η` of the sines
of the second system, the two systems have the type zero, or the type of one of the three
labels.  In the class 12.G the labels `1, 2, 3` are the atoms `3, 4, 6`, and the four cases are
the types `p = 0, 3, 4, 6`. -/
theorem exists_phase_type {c₁ s₁ c₂ s₂ c₃ s₃ d₁ t₁ d₂ t₂ d₃ t₃ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (k₁ : d₁ ^ 2 + t₁ ^ 2 = 1) (k₂ : d₂ ^ 2 + t₂ ^ 2 = 1) (k₃ : d₃ ^ 2 + t₃ ^ 2 = 1)
    (r₁₂ : d₁ * d₂ - t₁ * t₂ = c₁ * c₂ - s₁ * s₂) (r₁₃ : d₁ * d₃ - t₁ * t₃ = c₁ * c₃ - s₁ * s₃)
    (r₂₃ : d₂ * d₃ - t₂ * t₃ = c₂ * c₃ - s₂ * s₃) :
    ∃ η κ : ℝ, (η = 1 ∨ η = -1) ∧ (κ = 1 ∨ κ = -1) ∧
      (IsTypeZero c₁ s₁ c₂ s₂ c₃ s₃ d₁ (η * t₁) d₂ (η * t₂) d₃ (η * t₃) κ ∨
        IsPhaseType c₁ s₁ c₂ s₂ c₃ s₃ d₁ (η * t₁) d₂ (η * t₂) d₃ (η * t₃) κ ∨
        IsPhaseType c₂ s₂ c₁ s₁ c₃ s₃ d₂ (η * t₂) d₁ (η * t₁) d₃ (η * t₃) κ ∨
        IsPhaseType c₃ s₃ c₂ s₂ c₁ s₁ d₃ (η * t₃) d₂ (η * t₂) d₁ (η * t₁) κ) := by
  rcases im_eq_or_eq_neg k₁ k₂ h₁ h₂ r₁₂ with i₁₂ | i₁₂
  · rcases im_eq_or_eq_neg k₁ k₃ h₁ h₃ r₁₃ with i₁₃ | i₁₃
    · rcases im_eq_or_eq_neg k₂ k₃ h₂ h₃ r₂₃ with i₂₃ | i₂₃
      · obtain ⟨κ, hκ, hT⟩ := isTypeZero_of_products h₁ h₂ h₃ r₁₂ i₁₂ r₁₃ i₁₃ r₂₃ i₂₃
        exact ⟨1, κ, Or.inl rfl, hκ, Or.inl (by simpa only [one_mul] using hT)⟩
      · obtain ⟨κ, hκ, hT⟩ := isPhaseType_of_products h₁ h₂ h₃ r₁₂ i₁₂ r₁₃ i₁₃ r₂₃ i₂₃
        exact ⟨1, κ, Or.inl rfl, hκ, Or.inr (Or.inl (by simpa only [one_mul] using hT))⟩
    · rcases im_eq_or_eq_neg k₂ k₃ h₂ h₃ r₂₃ with i₂₃ | i₂₃
      · obtain ⟨κ, hκ, hT⟩ := isPhaseType_of_products (d₁ := d₂) (t₁ := t₂) (d₂ := d₁)
          (t₂ := t₁) (d₃ := d₃) (t₃ := t₃) h₂ h₁ h₃
          (by linear_combination r₁₂) (by linear_combination i₁₂) r₂₃ i₂₃ r₁₃ i₁₃
        exact ⟨1, κ, Or.inl rfl, hκ,
          Or.inr (Or.inr (Or.inl (by simpa only [one_mul] using hT)))⟩
      · obtain ⟨κ, hκ, hT⟩ := isPhaseType_of_products (d₁ := d₃) (t₁ := -1 * t₃) (d₂ := d₂)
          (t₂ := -1 * t₂) (d₃ := d₁) (t₃ := -1 * t₁) h₃ h₂ h₁
          (by linear_combination r₂₃) (by linear_combination (-1 : ℝ) * i₂₃)
          (by linear_combination r₁₃) (by linear_combination (-1 : ℝ) * i₁₃)
          (by linear_combination r₁₂) (by linear_combination (-1 : ℝ) * i₁₂)
        exact ⟨-1, κ, Or.inr rfl, hκ, Or.inr (Or.inr (Or.inr hT))⟩
  · rcases im_eq_or_eq_neg k₁ k₃ h₁ h₃ r₁₃ with i₁₃ | i₁₃
    · rcases im_eq_or_eq_neg k₂ k₃ h₂ h₃ r₂₃ with i₂₃ | i₂₃
      · obtain ⟨κ, hκ, hT⟩ := isPhaseType_of_products (d₁ := d₃) (t₁ := t₃) (d₂ := d₂)
          (t₂ := t₂) (d₃ := d₁) (t₃ := t₁) h₃ h₂ h₁
          (by linear_combination r₂₃) (by linear_combination i₂₃)
          (by linear_combination r₁₃) (by linear_combination i₁₃)
          (by linear_combination r₁₂) (by linear_combination i₁₂)
        exact ⟨1, κ, Or.inl rfl, hκ,
          Or.inr (Or.inr (Or.inr (by simpa only [one_mul] using hT)))⟩
      · obtain ⟨κ, hκ, hT⟩ := isPhaseType_of_products (d₁ := d₂) (t₁ := -1 * t₂) (d₂ := d₁)
          (t₂ := -1 * t₁) (d₃ := d₃) (t₃ := -1 * t₃) h₂ h₁ h₃
          (by linear_combination r₁₂) (by linear_combination (-1 : ℝ) * i₁₂)
          (by linear_combination r₂₃) (by linear_combination (-1 : ℝ) * i₂₃)
          (by linear_combination r₁₃) (by linear_combination (-1 : ℝ) * i₁₃)
        exact ⟨-1, κ, Or.inr rfl, hκ, Or.inr (Or.inr (Or.inl hT))⟩
    · rcases im_eq_or_eq_neg k₂ k₃ h₂ h₃ r₂₃ with i₂₃ | i₂₃
      · obtain ⟨κ, hκ, hT⟩ := isPhaseType_of_products (d₁ := d₁) (t₁ := -1 * t₁) (d₂ := d₂)
          (t₂ := -1 * t₂) (d₃ := d₃) (t₃ := -1 * t₃) h₁ h₂ h₃
          (by linear_combination r₁₂) (by linear_combination (-1 : ℝ) * i₁₂)
          (by linear_combination r₁₃) (by linear_combination (-1 : ℝ) * i₁₃)
          (by linear_combination r₂₃) (by linear_combination (-1 : ℝ) * i₂₃)
        exact ⟨-1, κ, Or.inr rfl, hκ, Or.inr (Or.inl hT)⟩
      · obtain ⟨κ, hκ, hT⟩ := isTypeZero_of_products (d₁ := d₁) (t₁ := -1 * t₁) (d₂ := d₂)
          (t₂ := -1 * t₂) (d₃ := d₃) (t₃ := -1 * t₃) h₁ h₂ h₃
          (by linear_combination r₁₂) (by linear_combination (-1 : ℝ) * i₁₂)
          (by linear_combination r₁₃) (by linear_combination (-1 : ℝ) * i₁₃)
          (by linear_combination r₂₃) (by linear_combination (-1 : ℝ) * i₂₃)
        exact ⟨-1, κ, Or.inr rfl, hκ, Or.inl hT⟩

end AngleModel

end Gtz
