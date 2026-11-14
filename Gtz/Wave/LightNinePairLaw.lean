/-
# LIGHT9: the pair law and the nine sheets that are not canonical (agent LA15)

## What this module does

Six vectors of `ℝ³` are three heavy atoms `h₁, h₂, h₃` and three light atoms.  The nine
triples of two heavy atoms and one light atom are tight (LIGHT9), and the gap of the heavy
atoms is not positive semidefinite.  The module gives a kernel proof of the pair law of agent
CF17: on each sheet that is not the canonical sheet, two atoms have a weight sum above one.
Then a Parseval solution with weights in `(0, 1)` and a weight sum of one at most is on the
canonical sheet.

## The contents

1. **The pivot data** (`Gtz.Light9.IsPivot`): two completions of the pivot form that differ by
   positive numbers on the diagonals.  The data have the symmetry of the three places.
2. **The partner pair law** (`Gtz.Light9.IsPivot.partner`): an identity of the two diagonal
   completion equations of one place.
3. **The cross pair** (`Gtz.Light9.IsPivot.one_lt_cross`): on a sheet of the type II the chain
   quadratic of the kernel gives the weights of two places, and the form (II.2) of CF17 gives
   the sign.
4. **The sheets** (`Gtz.Light9.IsPivot.canonical_or_one_lt`): the relations of the diagonal
   equations leave ten sheets, and nine of them have a pair with a weight sum above one.

## Field status

The statements are real-only: the signs of the readings and the sheets use the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.LightNineMatching

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace Light9

open LightAtom LinkConfig TightFour SpectralChain

/-! ## The weights of the two completions -/

/-- The weight of a heavy atom: the first completion has the diagonal entry `x`, and the
second completion has the diagonal entry `x - p`. -/
noncomputable def heavyWeight (x p : ℝ) : ℝ := 1 - (x + 1) / p

/-- The weight of a light atom: the first completion has the diagonal entry `z`, and the
second completion has the diagonal entry `z + q`. -/
noncomputable def lightWeight (z q : ℝ) : ℝ := -(z + 1) / q

/-- The weight of a heavy atom times the difference of the two completions. -/
theorem heavyWeight_mul {x p : ℝ} (hp : p ≠ 0) : heavyWeight x p * p = p - x - 1 := by
  rw [heavyWeight, sub_mul, one_mul, div_mul_cancel₀ _ hp]
  ring

/-- The weight of a light atom times the difference of the two completions. -/
theorem lightWeight_mul {z q : ℝ} (hq : q ≠ 0) : lightWeight z q * q = -z - 1 := by
  rw [lightWeight, div_mul_cancel₀ _ hq]
  ring

/-- The weight of a heavy atom in the form of the kernel theorem
`Gtz.Light9.one_lt_weight_sum`. -/
theorem heavyWeight_eq {x p : ℝ} (hp : p ≠ 0) :
    heavyWeight x p = (-(x - p) - 1) / (x - (x - p)) := by
  rw [heavyWeight, show x - (x - p) = p by ring, eq_div_iff hp, sub_mul, one_mul,
    div_mul_cancel₀ _ hp]
  ring

/-- The weight of a light atom in the form of the kernel theorem
`Gtz.Light9.one_lt_weight_sum`. -/
theorem lightWeight_eq (z q : ℝ) : lightWeight z q = (-z - 1) / (z + q - z) := by
  rw [lightWeight, show z + q - z = q by ring, show -(z + 1) = -z - 1 by ring]

/-! ## The pivot data -/

/-- **THE PIVOT DATA.**  Two completions of the pivot form with the coordinates `Aₖ, Bₖ`: the
first one has the diagonals `x` and `z`, the second one has the diagonals `x - p` and
`z + q`, and each `pᵢ`, `qᵢ` is positive.  The fields `mirror` and `mirror'` are the completion
equations after the exchange of the places one and two: the six equations of
`Gtz.Light9.IsCompletion` hold three entries of `X E Z = 2 D` off the diagonal, and the mirror
holds the three other entries. -/
structure IsPivot (A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ) : Prop where
  /-- The first completion. -/
  comp : IsCompletion A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3
  /-- The second completion. -/
  comp' : IsCompletion A1 A2 A3 B1 B2 B3 (x1 - p1) (x2 - p2) (x3 - p3) (z1 + q1) (z2 + q2)
    (z3 + q3)
  /-- The first completion after the exchange of the places one and two. -/
  mirror : IsCompletion A2 A1 A3 B2 B1 B3 x2 x1 x3 z2 z1 z3
  /-- The second completion after the exchange of the places one and two. -/
  mirror' : IsCompletion A2 A1 A3 B2 B1 B3 (x2 - p2) (x1 - p1) (x3 - p3) (z2 + q2) (z1 + q1)
    (z3 + q3)
  /-- The difference of the two completions at the heavy place one is positive. -/
  hp1 : 0 < p1
  /-- The difference of the two completions at the heavy place two is positive. -/
  hp2 : 0 < p2
  /-- The difference of the two completions at the heavy place three is positive. -/
  hp3 : 0 < p3
  /-- The difference of the two completions at the light place one is positive. -/
  hq1 : 0 < q1
  /-- The difference of the two completions at the light place two is positive. -/
  hq2 : 0 < q2
  /-- The difference of the two completions at the light place three is positive. -/
  hq3 : 0 < q3

/-- The pivot data after the cyclic shift of the three places. -/
theorem IsPivot.rotate {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ}
    (h : IsPivot A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3) :
    IsPivot A2 A3 A1 B2 B3 B1 x2 x3 x1 z2 z3 z1 p2 p3 p1 q2 q3 q1 :=
  ⟨h.comp.rotate, h.comp'.rotate, h.mirror.rotate.rotate, h.mirror'.rotate.rotate, h.hp2, h.hp3,
    h.hp1, h.hq2, h.hq3, h.hq1⟩

/-- The pivot data after the exchange of the places one and two. -/
theorem IsPivot.swap {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ}
    (h : IsPivot A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3) :
    IsPivot A2 A1 A3 B2 B1 B3 x2 x1 x3 z2 z1 z3 p2 p1 p3 q2 q1 q3 :=
  ⟨h.mirror, h.mirror', h.comp, h.comp', h.hp2, h.hp1, h.hp3, h.hq2, h.hq1, h.hq3⟩

/-- **THE RELATION `(R₁)`.**  The two diagonal equations of the place one give
`(1 + A₂ + A₃) q₁ = (1 + B₂ + B₃) p₁`.  The two sums have one sign. -/
theorem IsPivot.link {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ}
    (h : IsPivot A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3) :
    (1 + A2 + A3) * q1 = (1 + B2 + B3) * p1 := by
  have E := h.comp.1
  have E' := h.comp'.1
  linear_combination (1 / 2 : ℝ) * E - (1 / 2 : ℝ) * E'

/-- **THE PARTNER PAIR LAW (CF17, the identity (P) with the pair law (1.1)).**  The two weights
of the place one have
`(1 + B₂ + B₃) p₁ (s₁ + r₁ - 1) = -2 ((1 + A₂)(1 + B₃) + (1 + A₃)(1 + B₂))`.  The proof uses the
two diagonal equations of the place one only. -/
theorem IsPivot.partner {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ}
    (h : IsPivot A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3) :
    (1 + B2 + B3) * p1 * (heavyWeight x1 p1 + lightWeight z1 q1 - 1)
      = -2 * ((1 + A2) * (1 + B3) + (1 + A3) * (1 + B2)) := by
  have hs := heavyWeight_mul h.hp1.ne' (x := x1)
  have hr := lightWeight_mul h.hq1.ne' (z := z1)
  have hl := h.link
  have E := h.comp.1
  linear_combination (1 + B2 + B3) * hs + (1 + A2 + A3) * hr - lightWeight z1 q1 * hl
    + (1 / 2 : ℝ) * E

/-- **THEOREM I (CF17, section 2.1).**  If the coordinates `A₂, A₃, B₂, B₃` are less than `-1`,
the two weights of the place one have a sum above one.  No sign of `A₁`, `B₁` is necessary. -/
theorem IsPivot.one_lt_partner {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ}
    (h : IsPivot A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3) (hA2 : A2 < -1)
    (hA3 : A3 < -1) (hB2 : B2 < -1) (hB3 : B3 < -1) :
    1 < heavyWeight x1 p1 + lightWeight z1 q1 := by
  have e := h.partner
  have hK : 0 < (1 + A2) * (1 + B3) + (1 + A3) * (1 + B2) := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(1 + A2)) (by linarith : (0 : ℝ) < -(1 + B3)),
      mul_pos (by linarith : (0 : ℝ) < -(1 + A3)) (by linarith : (0 : ℝ) < -(1 + B2))]
  have hneg : (1 + B2 + B3) * p1 < 0 := mul_neg_of_neg_of_pos (by linarith) h.hp1
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (neg_nonneg.mpr hneg.le) (sub_nonneg.mpr hc)]

/-! ## The chain quadratic with no sign hypothesis -/

/-- The link sum does not change under the cyclic shift of the three places. -/
theorem linkSum_rotate (A1 A2 A3 B1 B2 B3 : ℝ) :
    linkSum A2 A3 A1 B2 B3 B1 = linkSum A1 A2 A3 B1 B2 B3 := by
  unfold linkSum
  ring

/-- **THE TWO ROOTS OF THE CHAIN QUADRATIC.**  Two completions with different entries at the
place one, and a link sum that is not zero.  Then the two entries have the sum `2 b₁ / a₀`,
and `σ = a₀ (x₁ - x₁') / 2` has `σ² = DD`.  This is the first part of
`Gtz.Light9.pair_weight` with no sign hypothesis on the coordinates. -/
theorem root_pair {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 x1' x2' x3' z1' z2' z3' : ℝ}
    (hL : linkSum A1 A2 A3 B1 B2 B3 ≠ 0)
    (h : IsCompletion A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3)
    (h' : IsCompletion A1 A2 A3 B1 B2 B3 x1' x2' x3' z1' z2' z3') (hδ : x1 - x1' ≠ 0) :
    lead A1 B1 B2 B3 * (x1 + x1') = 2 * mid A1 A2 A3 B1 B2 B3 ∧
      (lead A1 B1 B2 B3 * (x1 - x1') / 2) ^ 2 = disc A1 A2 A3 B1 B2 B3 := by
  have Q := (mul_eq_zero.mp h.quadratic).resolve_left hL
  have Q' := (mul_eq_zero.mp h'.quadratic).resolve_left hL
  have hsum : lead A1 B1 B2 B3 * (x1 + x1') = 2 * mid A1 A2 A3 B1 B2 B3 := by
    have e : (x1 - x1') * (lead A1 B1 B2 B3 * (x1 + x1') - 2 * mid A1 A2 A3 B1 B2 B3) = 0 := by
      linear_combination Q - Q'
    have e' := (mul_eq_zero.mp e).resolve_left hδ
    linarith
  refine ⟨hsum, ?_⟩
  unfold disc
  linear_combination lead A1 B1 B2 B3 * Q
    + (lead A1 B1 B2 B3 * (x1' - x1) / 2
      - (lead A1 B1 B2 B3 * (x1 + x1') - 2 * mid A1 A2 A3 B1 B2 B3) / 4) * hsum

/-! ## The cross pair of a sheet of the type II -/

/-- **THE WEIGHTS OF A CROSS PAIR, THE IDENTITY.**  The heavy weight `S` of the place two and
the light weight `R` of the place one, from the diagonal equation of the place one, the
relation `(R₁)`, the root sums of the places one and two, and one common `σ`.  The letters
`M₁, M₂, L₂` are the middle coefficients and the first coefficient of the two chain
quadratics, and `g = 2 A₁ B₁ + A₁ + B₁`. -/
theorem cross_identity {A2 A3 B2 B3 g x1 z1 p1 q1 x2 p2 S R M1 M2 L2 : ℝ}
    (hs : S * p2 = p2 - x2 - 1) (hr : R * q1 = -z1 - 1)
    (l1 : (1 + A2 + A3) * q1 = (1 + B2 + B3) * p1)
    (E1 : -2 * (1 + B2 + B3) * x1 - 2 * (1 + A2 + A3) * z1
      + (4 * A2 * B3 + 4 * A3 * B2 + 2 * A2 + 2 * A3 + 2 * B2 + 2 * B3 + 4) = 0)
    (sum1 : (1 + B2 + B3) * g * (x1 + (x1 - p1)) = 2 * M1)
    (sum2 : L2 * (x2 + (x2 - p2)) = 2 * M2) (hσ : L2 * p2 = (1 + B2 + B3) * g * p1) :
    (1 + B2 + B3) * g * p1 * (S + R - 1)
      = M1 + (1 + B2 + B3) * g - 2 * (((1 + A2) * (1 + B3) + (1 + A3) * (1 + B2)) * g) - M2
        - L2 := by
  linear_combination (-S + 1 / 2) * hσ + L2 * hs - (1 / 2 : ℝ) * sum2 + (1 / 2 : ℝ) * sum1
    + (g / 2) * E1 + g * (1 + A2 + A3) * hr - g * R * l1

/-- **THE FORM (II.2) OF CF17 IS POSITIVE.**  For `X, x > 0`, `A > B > 1` and `b > a > 1` each
of the three brackets is a sum of positive numbers. -/
theorem crossForm_pos {A B a b X x : ℝ} (hX : 0 < X) (hx : 0 < x) (hB : 1 < B) (hAB : B < A)
    (ha : 1 < a) (hab : a < b) :
    0 < X * x * (A * b - B * a) + X * ((a - 1) + A * (b - a) + B * a * (b - 1))
      + x * ((B - 1) + b * (A - B) + B * a * (A - 1)) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : 0 < a - 1 := by linarith
  have h2 : 0 < b - a := by linarith
  have h3 : 0 < b - 1 := by linarith
  have h4 : 0 < B - 1 := by linarith
  have h5 : 0 < A - B := by linarith
  have h6 : 0 < A - 1 := by linarith
  have h7 : 0 < A * b - B * a := by nlinarith [mul_pos hA0 h2, mul_pos ha0 h5]
  positivity

/-- **THE NUMERATOR OF THE CROSS PAIR IS THE FORM (II.2).**  The numerator of the pair of the
heavy place two and the light place one is one quarter of the form (II.2) of CF17 at
`A = P₁`, `B = -P₂`, `X = -P₃ - 1`, `a = -Q₁`, `b = Q₂`, `x = -Q₃ - 1`. -/
theorem crossNum_eq (A1 A2 A3 B1 B2 B3 : ℝ) :
    mid A1 A2 A3 B1 B2 B3 + lead A1 B1 B2 B3 - 2 * pairNum A1 A2 A3 B1 B2 B3
        - mid A2 A3 A1 B2 B3 B1 - lead A2 B2 B3 B1
      = (1 / 4 : ℝ) * ((-2 - 2 * A3) * (-2 - 2 * B3)
            * ((1 + 2 * A1) * (1 + 2 * B2) - (-1 - 2 * A2) * (-1 - 2 * B1))
          + (-2 - 2 * A3) * ((-1 - 2 * B1 - 1) + (1 + 2 * A1) * (1 + 2 * B2 - (-1 - 2 * B1))
            + (-1 - 2 * A2) * (-1 - 2 * B1) * (1 + 2 * B2 - 1))
          + (-2 - 2 * B3) * ((-1 - 2 * A2 - 1) + (1 + 2 * B2) * (1 + 2 * A1 - (-1 - 2 * A2))
            + (-1 - 2 * A2) * (-1 - 2 * B1) * (1 + 2 * A1 - 1))) := by
  unfold mid lead pairNum
  ring

/-- The link sum in the coordinates of a sheet of the type II. -/
theorem linkSum_eq (A1 A2 A3 B1 B2 B3 : ℝ) :
    linkSum A1 A2 A3 B1 B2 B3
      = (1 / 4 : ℝ) * ((1 + 2 * A1) * (2 * (1 + B1 + B2))
          + (-1 - 2 * A2) * (-2 * (1 + B2 + B3))
          + (-1 - 2 * A3) * (-2 - 2 * B3 - 2 * B1) - 2) := by
  unfold linkSum
  ring

/-- **THE CROSS PAIR OF A SHEET OF THE TYPE II (CF17, Theorem II).**  On the sheet
`(+,-,-)/(-,+,-)` with the order `Q₁ + Q₂ > 0` the heavy weight of the place two and the light
weight of the place one have a sum above one.  The link sum is positive there, the chain
quadratic gives the two weights with one common `σ > 0`, and the numerator is the form (II.2)
of CF17. -/
theorem IsPivot.one_lt_cross {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ}
    (h : IsPivot A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3) (hA1 : 0 < A1)
    (hA2 : A2 < -1) (hA3 : A3 < -1) (hB1 : B1 < -1) (hB2 : 0 < B2)
    (hord : 0 < 1 + B1 + B2) : 1 < heavyWeight x2 p2 + lightWeight z1 q1 := by
  have l1 := h.link
  have l3 := h.rotate.rotate.link
  have hB23 : 1 + B2 + B3 < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hc h.hp1.le, mul_pos (by linarith : (0 : ℝ) < -(1 + A2 + A3)) h.hq1]
  have hA12 : 0 < 1 + A1 + A2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) h.hq3.le, mul_pos hord h.hp3]
  -- the link sum is positive
  have hL : 0 < linkSum A1 A2 A3 B1 B2 B3 := by
    rw [linkSum_eq]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 + 2 * A1) hord,
      mul_pos (by linarith : (0 : ℝ) < -1 - 2 * A2) (by linarith : (0 : ℝ) < -(1 + B2 + B3)),
      mul_pos (by linarith : (0 : ℝ) < -1 - 2 * A3 - 1)
        (by linarith : (0 : ℝ) < -2 - 2 * B3 - 2 * B1 - 2)]
  -- the two first coefficients are positive
  have hg1 : 2 * A1 * B1 + A1 + B1 < 0 := by
    nlinarith [mul_pos hA1 (by linarith : (0 : ℝ) < -(2 * B1 + 1))]
  have hg2 : 2 * A2 * B2 + A2 + B2 < 0 := by
    nlinarith [mul_pos hB2 (by linarith : (0 : ℝ) < -(2 * A2 + 1))]
  have hlead1 : 0 < lead A1 B1 B2 B3 := mul_pos_of_neg_of_neg hB23 hg1
  have hlead2 : 0 < lead A2 B2 B3 B1 := mul_pos_of_neg_of_neg (by linarith) hg2
  -- the two roots at the places one and two
  obtain ⟨sum1, sq1⟩ := root_pair hL.ne' h.comp h.comp'
    (by rw [show x1 - (x1 - p1) = p1 by ring]; exact h.hp1.ne')
  obtain ⟨sum2, sq2⟩ := root_pair (by rw [linkSum_rotate]; exact hL.ne') h.comp.rotate
    h.comp'.rotate (by rw [show x2 - (x2 - p2) = p2 by ring]; exact h.hp2.ne')
  rw [disc_rotate] at sq2
  rw [show x1 - (x1 - p1) = p1 by ring] at sq1
  rw [show x2 - (x2 - p2) = p2 by ring] at sq2
  have hσ1 : 0 < lead A1 B1 B2 B3 * p1 / 2 := by
    have := mul_pos hlead1 h.hp1
    linarith
  have hσ2 : 0 < lead A2 B2 B3 B1 * p2 / 2 := by
    have := mul_pos hlead2 h.hp2
    linarith
  have hσ : lead A2 B2 B3 B1 * p2 = lead A1 B1 B2 B3 * p1 := by
    have e : (lead A2 B2 B3 B1 * p2 / 2 - lead A1 B1 B2 B3 * p1 / 2)
        * (lead A2 B2 B3 B1 * p2 / 2 + lead A1 B1 B2 B3 * p1 / 2) = 0 := by
      linear_combination sq2 - sq1
    have e' := (mul_eq_zero.mp e).resolve_right (by positivity)
    linarith
  -- the identity of the two weights
  have key := cross_identity (A2 := A2) (A3 := A3) (B2 := B2) (B3 := B3)
    (g := 2 * A1 * B1 + A1 + B1) (M1 := mid A1 A2 A3 B1 B2 B3) (M2 := mid A2 A3 A1 B2 B3 B1)
    (L2 := lead A2 B2 B3 B1) (heavyWeight_mul h.hp2.ne' (x := x2))
    (lightWeight_mul h.hq1.ne' (z := z1)) l1 h.comp.1 sum1 sum2 hσ
  have hnum : 0 < mid A1 A2 A3 B1 B2 B3 + lead A1 B1 B2 B3 - 2 * pairNum A1 A2 A3 B1 B2 B3
      - mid A2 A3 A1 B2 B3 B1 - lead A2 B2 B3 B1 := by
    rw [crossNum_eq]
    have hpos := crossForm_pos (A := 1 + 2 * A1) (B := -1 - 2 * A2) (a := -1 - 2 * B1)
      (b := 1 + 2 * B2) (X := -2 - 2 * A3) (x := -2 - 2 * B3) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hkey : lead A1 B1 B2 B3 * p1 * (heavyWeight x2 p2 + lightWeight z1 q1 - 1)
      = mid A1 A2 A3 B1 B2 B3 + lead A1 B1 B2 B3 - 2 * pairNum A1 A2 A3 B1 B2 B3
        - mid A2 A3 A1 B2 B3 B1 - lead A2 B2 B3 B1 := key
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (mul_pos hlead1 h.hp1).le (sub_nonneg.mpr hc)]

/-- **THEOREM II (CF17, section 2.2), THE TWO ORDERS.**  On the sheet `(+,-,-)/(-,+,-)` the six
weights are not negative.  Then the weight sum is above one.  If `Q₁ + Q₂ > 0`, the cross pair
of the heavy place two and the light place one has a weight sum above one.  If not, the
partner pair of the place three has a weight sum above one. -/
theorem IsPivot.one_lt_typeTwo {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ}
    (h : IsPivot A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3) (hA1 : 0 < A1)
    (hA2 : A2 < -1) (hA3 : A3 < -1) (hB1 : B1 < -1) (hB2 : 0 < B2)
    (hs1 : 0 ≤ heavyWeight x1 p1) (hs2 : 0 ≤ heavyWeight x2 p2) (hs3 : 0 ≤ heavyWeight x3 p3)
    (hr1 : 0 ≤ lightWeight z1 q1) (hr2 : 0 ≤ lightWeight z2 q2) (hr3 : 0 ≤ lightWeight z3 q3) :
    1 < heavyWeight x1 p1 + heavyWeight x2 p2 + heavyWeight x3 p3 + lightWeight z1 q1
      + lightWeight z2 q2 + lightWeight z3 q3 := by
  rcases lt_or_ge 0 (1 + B1 + B2) with hord | hord
  · have hcross := h.one_lt_cross hA1 hA2 hA3 hB1 hB2 hord
    linarith
  · have e := h.rotate.rotate.partner
    have hK : 0 < (1 + A1) * (1 + B2) + (1 + A2) * (1 + B1) := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 + A1) (by linarith : (0 : ℝ) < 1 + B2),
        mul_pos (by linarith : (0 : ℝ) < -(1 + A2)) (by linarith : (0 : ℝ) < -(1 + B1))]
    have hpair : 1 < heavyWeight x3 p3 + lightWeight z3 q3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hord) h.hp3.le) (sub_nonneg.mpr hc)]
    linarith

/-! ## The ten sheets -/

/-- **The sign patterns of a side.**  Three coordinates are outside the interval `[-1, 0]`,
and the product of the three numbers `1 + 2 a` is positive.  Then no coordinate or two
coordinates are less than `-1`. -/
theorem sheet_cases {a b c : ℝ} (ha : a < -1 ∨ 0 < a) (hb : b < -1 ∨ 0 < b)
    (hc : c < -1 ∨ 0 < c) (hprod : 0 < (1 + 2 * a) * (1 + 2 * b) * (1 + 2 * c)) :
    (0 < a ∧ 0 < b ∧ 0 < c) ∨ (0 < a ∧ b < -1 ∧ c < -1) ∨ (a < -1 ∧ 0 < b ∧ c < -1)
      ∨ (a < -1 ∧ b < -1 ∧ 0 < c) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exfalso
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < -(1 + 2 * a))
      (by linarith : (0 : ℝ) < -(1 + 2 * b))) (by linarith : (0 : ℝ) < -(1 + 2 * c))]
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hc⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))
  · exfalso
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < -(1 + 2 * a))
      (by linarith : (0 : ℝ) < 1 + 2 * b)) (by linarith : (0 : ℝ) < 1 + 2 * c)]
  · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)
  · exfalso
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 + 2 * a)
      (by linarith : (0 : ℝ) < -(1 + 2 * b))) (by linarith : (0 : ℝ) < 1 + 2 * c)]
  · exfalso
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 + 2 * a)
      (by linarith : (0 : ℝ) < 1 + 2 * b)) (by linarith : (0 : ℝ) < -(1 + 2 * c))]
  · exact Or.inl ⟨ha, hb, hc⟩

/-- Two numbers `a` and `b` with `a q = b p` for positive `p, q` have one sign. -/
theorem same_sign {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q) (e : a * q = b * p) :
    (0 < a → 0 < b) ∧ (a < 0 → b < 0) := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos ha hq, mul_nonneg (neg_nonneg.mpr hc) hp.le]
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos (neg_pos.mpr ha) hq, mul_nonneg hc hp.le]

/-- **THE TEN SHEETS AND THE PAIR LAW (CF11 4.1 (a), CF17 sections 2.3 and 4).**  The
coordinates of the pivot data are outside `[-1, 0]`, each side has no negative reading or two
negative readings (the two cone steps), and the six weights are not negative.  Then the
configuration is on the canonical sheet, or the weight sum is above one.  The relations
`(Rᵢ)` remove the six mixed patterns.  A sheet of the type I has the partner pair of its
positive place, and a sheet of the type II has `Gtz.Light9.IsPivot.one_lt_typeTwo` after a
permutation of the three places. -/
theorem IsPivot.canonical_or_one_lt
    {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3 : ℝ}
    (h : IsPivot A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 p1 p2 p3 q1 q2 q3)
    (hA1 : A1 < -1 ∨ 0 < A1) (hA2 : A2 < -1 ∨ 0 < A2) (hA3 : A3 < -1 ∨ 0 < A3)
    (hB1 : B1 < -1 ∨ 0 < B1) (hB2 : B2 < -1 ∨ 0 < B2) (hB3 : B3 < -1 ∨ 0 < B3)
    (hA : 0 < (1 + 2 * A1) * (1 + 2 * A2) * (1 + 2 * A3))
    (hB : 0 < (1 + 2 * B1) * (1 + 2 * B2) * (1 + 2 * B3))
    (hs1 : 0 ≤ heavyWeight x1 p1) (hs2 : 0 ≤ heavyWeight x2 p2) (hs3 : 0 ≤ heavyWeight x3 p3)
    (hr1 : 0 ≤ lightWeight z1 q1) (hr2 : 0 ≤ lightWeight z2 q2) (hr3 : 0 ≤ lightWeight z3 q3) :
    (0 < A1 ∧ 0 < A2 ∧ 0 < A3 ∧ 0 < B1 ∧ 0 < B2 ∧ 0 < B3) ∨
      1 < heavyWeight x1 p1 + heavyWeight x2 p2 + heavyWeight x3 p3 + lightWeight z1 q1
        + lightWeight z2 q2 + lightWeight z3 q3 := by
  obtain ⟨k1p, k1n⟩ := same_sign h.hp1 h.hq1 h.link
  obtain ⟨k2p, k2n⟩ := same_sign h.hp2 h.hq2 h.rotate.link
  obtain ⟨k3p, k3n⟩ := same_sign h.hp3 h.hq3 h.rotate.rotate.link
  rcases sheet_cases hA1 hA2 hA3 hA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ |
    ⟨a1, a2, a3⟩ <;>
  rcases sheet_cases hB1 hB2 hB3 hB with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ |
    ⟨b1, b2, b3⟩
  -- the heavy side has no negative reading
  · exact Or.inl ⟨a1, a2, a3, b1, b2, b3⟩
  · exfalso
    have := k1p (by linarith)
    linarith
  · exfalso
    have := k2p (by linarith)
    linarith
  · exfalso
    have := k3p (by linarith)
    linarith
  -- the heavy side has the positive place one
  · exfalso
    have := k1n (by linarith)
    linarith
  · right
    have hpair := h.one_lt_partner a2 a3 b2 b3
    linarith
  · right
    exact h.one_lt_typeTwo a1 a2 a3 b1 b2 hs1 hs2 hs3 hr1 hr2 hr3
  · right
    have hsum := h.swap.rotate.one_lt_typeTwo a1 a3 a2 b1 b3 hs1 hs3 hs2 hr1 hr3 hr2
    linarith
  -- the heavy side has the positive place two
  · exfalso
    have := k2n (by linarith)
    linarith
  · right
    have hsum := h.swap.one_lt_typeTwo a2 a1 a3 b2 b1 hs2 hs1 hs3 hr2 hr1 hr3
    linarith
  · right
    have hpair := h.rotate.one_lt_partner a3 a1 b3 b1
    linarith
  · right
    have hsum := h.rotate.one_lt_typeTwo a2 a3 a1 b2 b3 hs2 hs3 hs1 hr2 hr3 hr1
    linarith
  -- the heavy side has the positive place three
  · exfalso
    have := k3n (by linarith)
    linarith
  · right
    have hsum := h.rotate.rotate.one_lt_typeTwo a3 a1 a2 b3 b1 hs3 hs1 hs2 hr3 hr1 hr2
    linarith
  · right
    have hsum := h.swap.rotate.rotate.one_lt_typeTwo a3 a2 a1 b3 b2 hs3 hs2 hs1 hr3 hr2 hr1
    linarith
  · right
    have hpair := h.rotate.rotate.one_lt_partner a1 a2 b1 b2
    linarith

/-! ## Lemma P: the pair gaps of the heavy atoms for LIGHT9 alone -/

/-- The form of an atom at two vectors. -/
theorem dot_atomMatrix_mulVec (g t z : Fin 3 → ℝ) :
    t ⬝ᵥ (atomMatrix g *ᵥ z) = (g ⬝ᵥ t) * (g ⬝ᵥ z) := by
  rw [atomMatrix, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm t g]
  ring

/-- The Parseval identity of six atoms at two vectors `t` and `z`. -/
theorem parseval_dot {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) (t z : Fin 3 → ℝ) :
    s1 * ((h1 ⬝ᵥ t) * (h1 ⬝ᵥ z)) + s2 * ((h2 ⬝ᵥ t) * (h2 ⬝ᵥ z))
      + s3 * ((h3 ⬝ᵥ t) * (h3 ⬝ᵥ z)) + r1 * ((x1 ⬝ᵥ t) * (x1 ⬝ᵥ z))
      + r2 * ((x2 ⬝ᵥ t) * (x2 ⬝ᵥ z)) + r3 * ((x3 ⬝ᵥ t) * (x3 ⬝ᵥ z)) = t ⬝ᵥ z := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => t ⬝ᵥ (M *ᵥ z)) hpars
  simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    one_mulVec, dot_atomMatrix_mulVec] at h
  exact h

/-- The pair `u, v` has a completion `x`, and the Gram minor of the pair is zero.  Then the
vector `ζ = (u ⬝ v) u - (|u|² - 1) v` is orthogonal to `x`. -/
theorem zeta_orthogonal {u v x : Fin 3 → ℝ} (hx : IsTightGap (lightTripleGap u v x))
    (heq : (u ⬝ᵥ v) ^ 2 = (u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1)) :
    (u ⬝ᵥ v) * (u ⬝ᵥ x) - (u ⬝ᵥ u - 1) * (v ⬝ᵥ x) = 0 :=
  eq_zero_of_forall_nonneg (C := x ⬝ᵥ x - 1) fun s => by
    have k := (gram_of_isTightGap hx).1 (u ⬝ᵥ v) (-(u ⬝ᵥ u - 1)) s
    have h0 : (u ⬝ᵥ u - 1) * (u ⬝ᵥ v) ^ 2
        = (u ⬝ᵥ u - 1) * ((u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1)) := by rw [heq]
    nlinarith

/-- **LEMMA P (CF17, section 3): THE PAIR GAP OF TWO HEAVY ATOMS FOR LIGHT9 ALONE.**  The pair
`u, v` has three completions `x₁, x₂, x₃` to tight triples, `|u| > 1`, the six atoms have a
Parseval identity with a weight below one at `v`, and no nonzero quadric is zero at the six
atoms.  Then the Gram minor `(|u|² - 1) (|v|² - 1) - (u ⬝ v)²` is positive.  No tight matching
triple is necessary.

The proof.  If the minor is zero, the vector `ζ = (u ⬝ v) u - (|u|² - 1) v` is orthogonal to
the three completions.  The Parseval identity at `ζ` puts the third heavy atom `g` in the
plane of `u` and `v`.  Then the quadric `n ζᵀ + ζ nᵀ` with the normal `n = u × v` is zero at
the six atoms. -/
theorem pairGap_pos_of_parseval {u v g x1 x2 x3 : Fin 3 → ℝ} {su sv sg r1 r2 r3 : ℝ}
    (hu : 1 < u ⬝ᵥ u) (ha : IsTightGap (lightTripleGap u v x1))
    (hb : IsTightGap (lightTripleGap u v x2)) (hc : IsTightGap (lightTripleGap u v x3))
    (hpars : su • atomMatrix u + sv • atomMatrix v + sg • atomMatrix g + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hsv : sv < 1)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → u ⬝ᵥ (S *ᵥ u) = 0 →
      v ⬝ᵥ (S *ᵥ v) = 0 → g ⬝ᵥ (S *ᵥ g) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0) :
    0 < (u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1) - (u ⬝ᵥ v) ^ 2 := by
  have gx := (gram_of_isTightGap ha).1
  have hle : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1) :=
    sq_le_mul_of_forall_nonneg (A := u ⬝ᵥ u - 1) (B := u ⬝ᵥ v) (C := v ⬝ᵥ v - 1)
      fun s t => by
        have k := gx s t 0
        linarith
  rcases hle.lt_or_eq with hlt | heq
  · linarith
  · exfalso
    have z1 := zeta_orthogonal ha heq
    have z2 := zeta_orthogonal hb heq
    have z3 := zeta_orthogonal hc heq
    obtain ⟨ζ, hζdef⟩ : ∃ ζ : Fin 3 → ℝ, ζ = (u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v := ⟨_, rfl⟩
    have hζ : ∀ w : Fin 3 → ℝ, w ⬝ᵥ ζ = (u ⬝ᵥ v) * (w ⬝ᵥ u) - (u ⬝ᵥ u - 1) * (w ⬝ᵥ v) :=
      fun w => by
        rw [hζdef]
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hζu : u ⬝ᵥ ζ = u ⬝ᵥ v := by
      rw [hζ]
      ring
    have hζv : v ⬝ᵥ ζ = -(u ⬝ᵥ u - 1) := by
      rw [hζ, dotProduct_comm v u]
      linear_combination heq
    have hζ1 : x1 ⬝ᵥ ζ = 0 := by
      rw [hζ, dotProduct_comm x1 u, dotProduct_comm x1 v]
      exact z1
    have hζ2 : x2 ⬝ᵥ ζ = 0 := by
      rw [hζ, dotProduct_comm x2 u, dotProduct_comm x2 v]
      exact z2
    have hζ3 : x3 ⬝ᵥ ζ = 0 := by
      rw [hζ, dotProduct_comm x3 u, dotProduct_comm x3 v]
      exact z3
    have hζζ : ζ ⬝ᵥ ζ = (u ⬝ᵥ v) ^ 2 + (u ⬝ᵥ u - 1) ^ 2 := by
      rw [hζ ζ, dotProduct_comm ζ u, dotProduct_comm ζ v, hζu, hζv]
      ring
    have hζζpos : 0 < ζ ⬝ᵥ ζ := by
      rw [hζζ]
      nlinarith [sq_nonneg (u ⬝ᵥ v), mul_pos (sub_pos.mpr hu) (sub_pos.mpr hu)]
    -- the normal of the plane of the pair
    obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = u ⨯₃ v := ⟨_, rfl⟩
    have hun : u ⬝ᵥ n = 0 := by
      rw [hn]
      exact dot_self_cross u v
    have hvn : v ⬝ᵥ n = 0 := by
      rw [hn]
      exact dot_cross_self u v
    have hnn : n ⬝ᵥ n = u ⬝ᵥ u * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
      rw [hn, cross_dot_cross, dotProduct_comm v u]
      ring
    have hnnpos : 0 < n ⬝ᵥ n := by
      rw [hnn]
      nlinarith [dot_self_nonneg' v]
    have hnζ : n ⬝ᵥ ζ = 0 := by
      rw [hζ, dotProduct_comm n u, dotProduct_comm n v, hun, hvn]
      ring
    -- a vector of the plane that is orthogonal to `u`
    obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℝ, m = u ⨯₃ n := ⟨_, rfl⟩
    have hum : u ⬝ᵥ m = 0 := by
      rw [hm]
      exact dot_self_cross u n
    have hvm : v ⬝ᵥ m = -(n ⬝ᵥ n) := by
      rw [hm, hn]
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
        head_cons, cons_val_two, tail_cons]
      ring
    have hmζ : m ⬝ᵥ ζ = (u ⬝ᵥ u - 1) * (n ⬝ᵥ n) := by
      rw [hζ, dotProduct_comm m u, dotProduct_comm m v, hum, hvm]
      ring
    -- the Parseval identity at `ζ`
    have P1 := parseval_dot hpars n ζ
    have P2 := parseval_dot hpars m ζ
    rw [hun, hvn, hζ1, hζ2, hζ3, hnζ] at P1
    rw [hum, hvm, hζv, hζ1, hζ2, hζ3, hmζ] at P2
    have hgn0 : sg * ((g ⬝ᵥ n) * (g ⬝ᵥ ζ)) = 0 := by linear_combination P1
    have hgm : sg * ((g ⬝ᵥ m) * (g ⬝ᵥ ζ)) = (1 - sv) * ((u ⬝ᵥ u - 1) * (n ⬝ᵥ n)) := by
      linear_combination P2
    have hpos : 0 < (1 - sv) * ((u ⬝ᵥ u - 1) * (n ⬝ᵥ n)) :=
      mul_pos (by linarith) (mul_pos (by linarith) hnnpos)
    have hgζ : sg * (g ⬝ᵥ ζ) ≠ 0 := by
      intro h0
      have e : sg * ((g ⬝ᵥ m) * (g ⬝ᵥ ζ)) = 0 := by linear_combination (g ⬝ᵥ m) * h0
      linarith
    have hgn : g ⬝ᵥ n = 0 := by
      have e : sg * (g ⬝ᵥ ζ) * (g ⬝ᵥ n) = 0 := by linear_combination hgn0
      exact (mul_eq_zero.mp e).resolve_left hgζ
    -- the common quadric
    have hS := hquad (vecMulVec n ζ + vecMulVec ζ n)
      (by rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm])
      (by rw [quad_rank_two, dotProduct_comm n u, hun]; ring)
      (by rw [quad_rank_two, dotProduct_comm n v, hvn]; ring)
      (by rw [quad_rank_two, dotProduct_comm n g, hgn]; ring)
      (by rw [quad_rank_two, dotProduct_comm ζ x1, hζ1]; ring)
      (by rw [quad_rank_two, dotProduct_comm ζ x2, hζ2]; ring)
      (by rw [quad_rank_two, dotProduct_comm ζ x3, hζ3]; ring)
    have q := quad_rank_two n ζ (n + ζ)
    simp only [hS, zero_mulVec, dotProduct_zero, dotProduct_add, hnζ, dotProduct_comm ζ n,
      add_zero, zero_add] at q
    nlinarith [mul_pos hnnpos hζζpos]

/-! ## The form of the heavy atoms: readings with no gauge -/

/-- **The inverse of the gap of the heavy atoms.**  Each pair of heavy atoms is in a tight
triple, and the gap of the heavy atoms is not positive semidefinite.  Then the gap has a
negative determinant and a symmetric inverse `N` with a negative determinant. -/
theorem exists_inverse_gap {h1 h2 h3 xa xb xc : Fin 3 → ℝ}
    (t12 : IsTightGap (lightTripleGap h1 h2 xa)) (t13 : IsTightGap (lightTripleGap h1 h3 xb))
    (t23 : IsTightGap (lightTripleGap h2 h3 xc))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ, lightTripleGap h1 h2 h3 * N = 1 ∧
      N * lightTripleGap h1 h2 h3 = 1 ∧ Nᵀ = N ∧ (lightTripleGap h1 h2 h3).det < 0 ∧
      N.det < 0 := by
  have hdet : (lightTripleGap h1 h2 h3).det < 0 :=
    (not_posSemidef_iff_det_neg_of_covered t12 t13 t23).mp hH
  have hunit : IsUnit (lightTripleGap h1 h2 h3).det := isUnit_iff_ne_zero.mpr hdet.ne
  refine ⟨(lightTripleGap h1 h2 h3)⁻¹, Matrix.mul_nonsing_inv _ hunit,
    Matrix.nonsing_inv_mul _ hunit, ?_, hdet, ?_⟩
  · rw [Matrix.transpose_nonsing_inv, gap_transpose]
  · have h := congrArg Matrix.det (Matrix.mul_nonsing_inv (lightTripleGap h1 h2 h3) hunit)
    rw [det_mul, det_one] at h
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (neg_nonneg.mpr hdet.le) hc]

/-- The number `β = 1 - pᵀ N p` of a heavy atom `p` is positive: the complement of `p` in the
heavy triple is a pair with a positive Gram minor. -/
theorem beta_pos_of {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hdet : F.det < 0)
    {p u v : Fin 3 → ℝ} (hF : F - atomMatrix p = atomMatrix u + atomMatrix v - 1)
    (hΔ : 0 < (u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1) - (u ⬝ᵥ v) ^ 2) : 0 < 1 - p ⬝ᵥ (N *ᵥ p) := by
  have e := N1037.det_sub_atom_of_mul hFN p
  rw [hF, det_pair_atoms] at e
  exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)

/-- **The root step of two heavy atoms.**  The complement of the pair `p, q` in the heavy
triple is one atom `g` with `|g| > 1`.  Then `β_p β_q < (pᵀ N q)²`. -/
theorem root_of {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {p q g : Fin 3 → ℝ}
    (hF : F - atomMatrix p - atomMatrix q = atomMatrix g - 1) (hg : 1 < g ⬝ᵥ g) :
    (1 - p ⬝ᵥ (N *ᵥ p)) * (1 - q ⬝ᵥ (N *ᵥ q)) < (p ⬝ᵥ (N *ᵥ q)) ^ 2 := by
  have e := N1037.det_sub_two_atoms hFN hsym p q
  rw [hF, N1037.det_atom_sub_one] at e
  have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
  linarith

/-- **The square of a cross reading.**  The triple of the heavy atoms with `p` replaced by `x`
has a gap with the determinant zero.  Then `(pᵀ N x)² = β_p τ_x`. -/
theorem reading_sq_of {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {p x : Fin 3 → ℝ} (h0 : (F - atomMatrix p + atomMatrix x).det = 0) :
    (p ⬝ᵥ (N *ᵥ x)) ^ 2 = (1 - p ⬝ᵥ (N *ᵥ p)) * (-1 - x ⬝ᵥ (N *ᵥ x)) := by
  have e := N1037.det_sub_add_atom hFN hsym p x
  rw [h0] at e
  have e' := (mul_eq_zero.mp e.symm).resolve_left hdet.ne
  linear_combination e'

/-- The number `τ = -1 - xᵀ N x` of a light atom `x ≠ 0` is positive, if the heavy atoms are a
basis. -/
theorem tau_pos_of {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) {h1 h2 h3 x : Fin 3 → ℝ}
    (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0) (hx : x ≠ 0) {β1 β2 β3 τ : ℝ} (hβ1 : 0 < β1)
    (e1 : (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ) (e2 : (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ)
    (e3 : (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ) : 0 < τ := by
  have hnn : 0 ≤ τ := by
    by_contra hc
    push Not at hc
    linarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ x)), mul_pos hβ1 (neg_pos.mpr hc)]
  rcases hnn.lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    subst hzero
    rw [mul_zero] at e1 e2 e3
    have z1 := pow_eq_zero_iff two_ne_zero |>.mp e1
    have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
    have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
    have hNx : N *ᵥ x = 0 := eq_zero_of_orthogonal_frame hbasis
      (by rw [dotProduct_comm]; exact z1) (by rw [dotProduct_comm]; exact z2)
      (by rw [dotProduct_comm]; exact z3)
    apply hx
    have h := congrArg (fun v => F *ᵥ v) hNx
    simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h
    exact h

/-! ## The two cone steps -/

/-- **THE CONE STEP OF THE LIGHT SIDE (CF6, section 2.10).**  The form `N` has a negative
determinant, three vectors have negative readings, and each pair has the reverse
Cauchy-Schwarz inequality.  Then the product of the three readings of the pairs is negative:
no reading or two readings are positive. -/
theorem light_cone {N : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Nᵀ = N) (hdetN : N.det < 0)
    {y1 y2 y3 : Fin 3 → ℝ} (hX1 : y1 ⬝ᵥ (N *ᵥ y1) < 0) (hX2 : y2 ⬝ᵥ (N *ᵥ y2) < 0)
    (hX3 : y3 ⬝ᵥ (N *ᵥ y3) < 0)
    (rev12 : y1 ⬝ᵥ (N *ᵥ y1) * (y2 ⬝ᵥ (N *ᵥ y2)) ≤ (y1 ⬝ᵥ (N *ᵥ y2)) ^ 2)
    (rev13 : y1 ⬝ᵥ (N *ᵥ y1) * (y3 ⬝ᵥ (N *ᵥ y3)) ≤ (y1 ⬝ᵥ (N *ᵥ y3)) ^ 2)
    (rev23 : y2 ⬝ᵥ (N *ᵥ y2) * (y3 ⬝ᵥ (N *ᵥ y3)) ≤ (y2 ⬝ᵥ (N *ᵥ y3)) ^ 2) :
    y1 ⬝ᵥ (N *ᵥ y2) * (y1 ⬝ᵥ (N *ᵥ y3)) * (y2 ⬝ᵥ (N *ᵥ y3)) < 0 := by
  have hdetK := det_reading_gram hsym y1 y2 y3
  have hK0 : y1 ⬝ᵥ (N *ᵥ y1) * (y2 ⬝ᵥ (N *ᵥ y2)) * (y3 ⬝ᵥ (N *ᵥ y3))
      - y1 ⬝ᵥ (N *ᵥ y1) * (y2 ⬝ᵥ (N *ᵥ y3)) ^ 2
      - (y1 ⬝ᵥ (N *ᵥ y2)) ^ 2 * (y3 ⬝ᵥ (N *ᵥ y3))
      + 2 * (y1 ⬝ᵥ (N *ᵥ y2)) * (y1 ⬝ᵥ (N *ᵥ y3)) * (y2 ⬝ᵥ (N *ᵥ y3))
      - (y1 ⬝ᵥ (N *ᵥ y3)) ^ 2 * (y2 ⬝ᵥ (N *ᵥ y2)) ≤ 0 := by
    rw [hdetK]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdetN.le
  exact triangle_neg_of_lorentz hX1 hX2 hX3 rev12 rev13 rev23 hK0

/-- **A principal minor of the second completion of the heavy side.**  The form `F` is the gap
of `g₁, g₂, g₃` with the symmetric inverse `N` and a negative determinant.  The weights
`s₁, s₂` are not negative, `s₃ < 1`, `|g₃| > 1`, and `1 - Σ sᵢ gᵢ gᵢᵀ` is positive
semidefinite.  Then `(1 - σ₁ X₁) (1 - σ₂ X₂) ≤ σ₁ σ₂ (g₁ᵀ N g₂)²` with `σᵢ = 1 - sᵢ` and
`Xᵢ = gᵢᵀ N gᵢ`. -/
theorem heavy_minor {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {g1 g2 g3 : Fin 3 → ℝ}
    (hF : F = atomMatrix g1 + atomMatrix g2 + atomMatrix g3 - 1) {s1 s2 s3 : ℝ}
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hs3 : s3 < 1) (hg3 : 1 < g3 ⬝ᵥ g3)
    (hpsd : (1 - s1 • atomMatrix g1 - s2 • atomMatrix g2 - s3 • atomMatrix g3).PosSemidef) :
    (1 - (1 - s1) * (g1 ⬝ᵥ (N *ᵥ g1))) * (1 - (1 - s2) * (g2 ⬝ᵥ (N *ᵥ g2)))
      ≤ (1 - s1) * (1 - s2) * (g1 ⬝ᵥ (N *ᵥ g2)) ^ 2 := by
  have hB : (1 - atomMatrix g3 - s1 • atomMatrix g1 - s2 • atomMatrix g2).det ≤ 0 :=
    det_complement_nonpos hg3 hs1 hs2 hs3 hpsd
  have d := det_three_readings hFN hsym g1 g2 g3 (-(1 - s1)) (-(1 - s2)) 0
  have e : F + (-(1 - s1)) • atomMatrix g1 + (-(1 - s2)) • atomMatrix g2
      + (0 : ℝ) • atomMatrix g3
      = -(1 - atomMatrix g3 - s1 • atomMatrix g1 - s2 • atomMatrix g2) := by
    rw [hF]
    module
  have hcard : (-1 : ℝ) ^ Fintype.card (Fin 3) = -1 := by
    rw [Fintype.card_fin]
    norm_num
  rw [e, Matrix.det_neg, hcard] at d
  have h0 : 0 ≤ -1 * (1 - atomMatrix g3 - s1 • atomMatrix g1 - s2 • atomMatrix g2).det := by
    linarith
  rw [d] at h0
  have h := nonpos_of_neg_mul_nonneg hdet h0
  nlinarith [h]

/-- **The determinant of the second completion of the heavy side.**  With the notation of
`Gtz.Light9.heavy_minor`, the determinant polynomial of the three numbers `1 - σᵢ Xᵢ` and the
three readings of the pairs is not negative. -/
theorem heavy_det {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {g1 g2 g3 : Fin 3 → ℝ}
    (hF : F = atomMatrix g1 + atomMatrix g2 + atomMatrix g3 - 1) {s1 s2 s3 : ℝ}
    (hpsd : (1 - s1 • atomMatrix g1 - s2 • atomMatrix g2 - s3 • atomMatrix g3).PosSemidef) :
    0 ≤ (1 - (1 - s1) * (g1 ⬝ᵥ (N *ᵥ g1))) * (1 - (1 - s2) * (g2 ⬝ᵥ (N *ᵥ g2)))
          * (1 - (1 - s3) * (g3 ⬝ᵥ (N *ᵥ g3)))
        - (1 - (1 - s1) * (g1 ⬝ᵥ (N *ᵥ g1))) * (1 - s2) * (1 - s3) * (g2 ⬝ᵥ (N *ᵥ g3)) ^ 2
        - (1 - (1 - s2) * (g2 ⬝ᵥ (N *ᵥ g2))) * (1 - s1) * (1 - s3) * (g1 ⬝ᵥ (N *ᵥ g3)) ^ 2
        - (1 - (1 - s3) * (g3 ⬝ᵥ (N *ᵥ g3))) * (1 - s1) * (1 - s2) * (g1 ⬝ᵥ (N *ᵥ g2)) ^ 2
        - 2 * (1 - s1) * (1 - s2) * (1 - s3) * (g1 ⬝ᵥ (N *ᵥ g2)) * (g1 ⬝ᵥ (N *ᵥ g3))
          * (g2 ⬝ᵥ (N *ᵥ g3)) := by
  have d := det_three_readings hFN hsym g1 g2 g3 (-(1 - s1)) (-(1 - s2)) (-(1 - s3))
  have e : F + (-(1 - s1)) • atomMatrix g1 + (-(1 - s2)) • atomMatrix g2
      + (-(1 - s3)) • atomMatrix g3
      = -(1 - s1 • atomMatrix g1 - s2 • atomMatrix g2 - s3 • atomMatrix g3) := by
    rw [hF]
    module
  have hcard : (-1 : ℝ) ^ Fintype.card (Fin 3) = -1 := by
    rw [Fintype.card_fin]
    norm_num
  rw [e, Matrix.det_neg, hcard] at d
  have h0 : -1 * (1 - s1 • atomMatrix g1 - s2 • atomMatrix g2 - s3 • atomMatrix g3).det ≤ 0 := by
    linarith [hpsd.det_nonneg]
  rw [d] at h0
  have h := nonneg_of_neg_mul_nonpos hdet h0
  nlinarith [h]

/-- **The triangle rule with weights.**  Three positive numbers `Pᵢ`, three positive numbers
`σᵢ`, the three minors `Pᵢ Pⱼ ≤ σᵢ σⱼ n²` and a determinant polynomial that is not negative.
Then the product of the three readings is negative. -/
theorem triangle_neg_weighted {P1 P2 P3 σ1 σ2 σ3 b c e : ℝ} (hσ1 : 0 < σ1) (hσ2 : 0 < σ2)
    (hσ3 : 0 < σ3) (hP1 : 0 < P1) (hP2 : 0 < P2) (hP3 : 0 < P3)
    (h12 : P1 * P2 ≤ σ1 * σ2 * b ^ 2) (h13 : P1 * P3 ≤ σ1 * σ3 * c ^ 2)
    (h23 : P2 * P3 ≤ σ2 * σ3 * e ^ 2)
    (hdet : 0 ≤ P1 * P2 * P3 - P1 * σ2 * σ3 * e ^ 2 - P2 * σ1 * σ3 * c ^ 2
      - P3 * σ1 * σ2 * b ^ 2 - 2 * σ1 * σ2 * σ3 * b * c * e) : b * c * e < 0 := by
  have h1 := mul_nonneg hP1.le (sub_nonneg.mpr h23)
  have h2 := mul_nonneg hP2.le (sub_nonneg.mpr h13)
  have h3 := mul_nonneg hP3.le (sub_nonneg.mpr h12)
  have h4 := mul_pos (mul_pos hP1 hP2) hP3
  have hσ := mul_pos (mul_pos hσ1 hσ2) hσ3
  have hprod : σ1 * σ2 * σ3 * (b * c * e) < 0 := by nlinarith
  by_contra hc
  push Not at hc
  linarith [mul_nonneg hσ.le hc]

/-- **THE CONE STEP OF THE HEAVY SIDE.**  The form `F` is the gap of the heavy atoms
`g₁, g₂, g₃`, with the symmetric inverse `N` and a negative determinant.  Each heavy atom has
`|gᵢ| > 1`, a positive number `βᵢ = 1 - gᵢᵀ N gᵢ` and a weight `0 ≤ sᵢ < 1`, and
`1 - Σ sᵢ gᵢ gᵢᵀ` is positive semidefinite.  Then the product of the three readings of the
pairs of heavy atoms is negative.  The proof has no inertia theorem: it uses the three
principal minors and the determinant of the second completion. -/
theorem heavy_cone {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {g1 g2 g3 : Fin 3 → ℝ}
    (hF : F = atomMatrix g1 + atomMatrix g2 + atomMatrix g3 - 1) {s1 s2 s3 : ℝ}
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3) (hs1' : s1 < 1) (hs2' : s2 < 1)
    (hs3' : s3 < 1) (hg1 : 1 < g1 ⬝ᵥ g1) (hg2 : 1 < g2 ⬝ᵥ g2) (hg3 : 1 < g3 ⬝ᵥ g3)
    (hβ1 : 0 < 1 - g1 ⬝ᵥ (N *ᵥ g1)) (hβ2 : 0 < 1 - g2 ⬝ᵥ (N *ᵥ g2))
    (hβ3 : 0 < 1 - g3 ⬝ᵥ (N *ᵥ g3))
    (hpsd : (1 - s1 • atomMatrix g1 - s2 • atomMatrix g2 - s3 • atomMatrix g3).PosSemidef) :
    g1 ⬝ᵥ (N *ᵥ g2) * (g1 ⬝ᵥ (N *ᵥ g3)) * (g2 ⬝ᵥ (N *ᵥ g3)) < 0 := by
  have m12 := heavy_minor hFN hsym hdet hF hs1 hs2 hs3' hg3 hpsd
  have m13 := heavy_minor hFN hsym hdet (g1 := g1) (g2 := g3) (g3 := g2)
    (by rw [hF]; abel) hs1 hs3 hs2' hg2 (by
      have e : 1 - s1 • atomMatrix g1 - s3 • atomMatrix g3 - s2 • atomMatrix g2
          = 1 - s1 • atomMatrix g1 - s2 • atomMatrix g2 - s3 • atomMatrix g3 := by abel
      rw [e]
      exact hpsd)
  have m23 := heavy_minor hFN hsym hdet (g1 := g2) (g2 := g3) (g3 := g1)
    (by rw [hF]; abel) hs2 hs3 hs1' hg1 (by
      have e : 1 - s2 • atomMatrix g2 - s3 • atomMatrix g3 - s1 • atomMatrix g1
          = 1 - s1 • atomMatrix g1 - s2 • atomMatrix g2 - s3 • atomMatrix g3 := by abel
      rw [e]
      exact hpsd)
  have hd := heavy_det hFN hsym hdet hF hpsd
  have hP1 : 0 < 1 - (1 - s1) * (g1 ⬝ᵥ (N *ᵥ g1)) := by
    nlinarith [mul_pos hβ1 (by linarith : (0 : ℝ) < 1 - s1)]
  have hP2 : 0 < 1 - (1 - s2) * (g2 ⬝ᵥ (N *ᵥ g2)) := by
    nlinarith [mul_pos hβ2 (by linarith : (0 : ℝ) < 1 - s2)]
  have hP3 : 0 < 1 - (1 - s3) * (g3 ⬝ᵥ (N *ᵥ g3)) := by
    nlinarith [mul_pos hβ3 (by linarith : (0 : ℝ) < 1 - s3)]
  exact triangle_neg_weighted (by linarith : (0 : ℝ) < 1 - s1) (by linarith : (0 : ℝ) < 1 - s2)
    (by linarith : (0 : ℝ) < 1 - s3) hP1 hP2 hP3 m12 m13 m23 (by linarith [hd])

/-! ## The partners of the light atoms: the sign classes -/

/-- **The matching of the light atoms with the heavy atoms.**  The nine cross readings
`nᵢⱼ` of the heavy atom `i` and the light atom `j` have the sign pattern of the matrix
`D = J - 2` after sign changes of the atoms: the light atom `j` is the partner of the heavy
atom `j`.  The four conditions are products of four readings, and they do not change under
a sign change of an atom. -/
def IsMatched (n11 n12 n13 n21 n22 n23 n31 n32 n33 : ℝ) : Prop :=
  0 < n11 * n12 * (n21 * n22) ∧ 0 < n11 * n13 * (n31 * n33) ∧ n11 * n13 * (n21 * n23) < 0 ∧
    n11 * n12 * (n31 * n32) < 0

/-- A number `x` with `t² x = y` and `y > 0` is positive. -/
theorem pos_of_sq_mul {t x y : ℝ} (ht : t ≠ 0) (e : t ^ 2 * x = y) (hy : 0 < y) : 0 < x := by
  have ht2 : 0 < t ^ 2 := by positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg ht2.le (neg_nonneg.mpr hc)]

/-- A number `x` with `t² x = y` and `y < 0` is negative. -/
theorem neg_of_sq_mul {t x y : ℝ} (ht : t ≠ 0) (e : t ^ 2 * x = y) (hy : y < 0) : x < 0 := by
  have ht2 : 0 < t ^ 2 := by positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg ht2.le hc]

/-- Three nonzero numbers do not have one sign.  Then one number has the sign that the two
other numbers do not have. -/
theorem odd_one {x0 x1 x2 : ℝ} (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0)
    (hnot : ¬ (0 < x0 * x1 ∧ 0 < x0 * x2)) :
    (0 < x0 * x1 ∧ x0 * x2 < 0) ∨ (x0 * x1 < 0 ∧ 0 < x0 * x2)
      ∨ (x0 * x1 < 0 ∧ x0 * x2 < 0) := by
  rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with a | a <;>
    rcases lt_or_gt_of_ne (mul_ne_zero h0 h2) with b | b
  · exact Or.inr (Or.inr ⟨a, b⟩)
  · exact Or.inr (Or.inl ⟨a, b⟩)
  · exact Or.inl ⟨a, b⟩
  · exact absurd ⟨a, b⟩ hnot

/-- **THE PARTNERS EXIST (CF9, step 2b).**  Three rows `u, v, w` of nonzero cross readings
(the three heavy atoms), and no two columns have one sign class.  Then a permutation of the
columns gives the pattern of `Gtz.Light9.IsMatched`.  The three pairs of columns have three
different odd rows, because the signs of the third pair are the products of the signs of the
two other pairs. -/
theorem exists_matching (u v w : Fin 3 → ℝ) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hw : ∀ j, w j ≠ 0)
    (hnp : ∀ j k, j ≠ k → ¬ (0 < u j * u k * (v j * v k) ∧ 0 < u j * u k * (w j * w k))) :
    ∃ σ : Equiv.Perm (Fin 3), IsMatched (u (σ 0)) (u (σ 1)) (u (σ 2)) (v (σ 0)) (v (σ 1))
      (v (σ 2)) (w (σ 0)) (w (σ 1)) (w (σ 2)) := by
  have e01 : (u 0 * v 0) ^ 2 * (u 1 * u 2 * (v 1 * v 2))
      = u 0 * u 1 * (v 0 * v 1) * (u 0 * u 2 * (v 0 * v 2)) := by ring
  have e02 : (u 0 * w 0) ^ 2 * (u 1 * u 2 * (w 1 * w 2))
      = u 0 * u 1 * (w 0 * w 1) * (u 0 * u 2 * (w 0 * w 2)) := by ring
  have t01 : u 0 * v 0 ≠ 0 := mul_ne_zero (hu 0) (hv 0)
  have t02 : u 0 * w 0 ≠ 0 := mul_ne_zero (hu 0) (hw 0)
  have hc := hnp 1 2 (by decide)
  rcases odd_one (mul_ne_zero (hu 0) (hu 1)) (mul_ne_zero (hv 0) (hv 1))
    (mul_ne_zero (hw 0) (hw 1)) (hnp 0 1 (by decide)) with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
  rcases odd_one (mul_ne_zero (hu 0) (hu 2)) (mul_ne_zero (hv 0) (hv 2))
    (mul_ne_zero (hw 0) (hw 2)) (hnp 0 2 (by decide)) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  -- the odd row of the pair (0, 1) is the row three
  · exact absurd ⟨pos_of_sq_mul t01 e01 (mul_pos ha1 hb1),
      pos_of_sq_mul t02 e02 (mul_pos_of_neg_of_neg ha2 hb2)⟩ hc
  · exact ⟨Equiv.refl _, ha1, hb2, hb1, ha2⟩
  · refine ⟨⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, ?_⟩
    show IsMatched (u 1) (u 0) (u 2) (v 1) (v 0) (v 2) (w 1) (w 0) (w 2)
    exact ⟨by linarith, pos_of_sq_mul t02 e02 (mul_pos_of_neg_of_neg ha2 hb2),
      neg_of_sq_mul t01 e01 (mul_neg_of_pos_of_neg ha1 hb1), by linarith⟩
  -- the odd row of the pair (0, 1) is the row two
  · refine ⟨⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, ?_⟩
    show IsMatched (u 0) (u 2) (u 1) (v 0) (v 2) (v 1) (w 0) (w 2) (w 1)
    exact ⟨hb1, ha2, ha1, hb2⟩
  · exact absurd ⟨pos_of_sq_mul t01 e01 (mul_pos_of_neg_of_neg ha1 hb1),
      pos_of_sq_mul t02 e02 (mul_pos ha2 hb2)⟩ hc
  · refine ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, ?_⟩
    show IsMatched (u 1) (u 2) (u 0) (v 1) (v 2) (v 0) (w 1) (w 2) (w 0)
    exact ⟨pos_of_sq_mul t01 e01 (mul_pos_of_neg_of_neg ha1 hb1), by linarith, by linarith,
      neg_of_sq_mul t02 e02 (mul_neg_of_pos_of_neg ha2 hb2)⟩
  -- the odd row of the pair (0, 1) is the row one
  · refine ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, ?_⟩
    show IsMatched (u 2) (u 0) (u 1) (v 2) (v 0) (v 1) (w 2) (w 0) (w 1)
    exact ⟨by linarith, by
        have h := pos_of_sq_mul t02 e02 (mul_pos_of_neg_of_neg ha2 hb2)
        linarith, by
        have h := neg_of_sq_mul t01 e01 (mul_neg_of_neg_of_pos ha1 hb1)
        linarith, by linarith⟩
  · refine ⟨⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩, ?_⟩
    show IsMatched (u 2) (u 1) (u 0) (v 2) (v 1) (v 0) (w 2) (w 1) (w 0)
    exact ⟨by
        have h := pos_of_sq_mul t01 e01 (mul_pos_of_neg_of_neg ha1 hb1)
        linarith, by linarith, by linarith, by
        have h := neg_of_sq_mul t02 e02 (mul_neg_of_neg_of_pos ha2 hb2)
        linarith⟩
  · exact absurd ⟨pos_of_sq_mul t01 e01 (mul_pos_of_neg_of_neg ha1 hb1),
      pos_of_sq_mul t02 e02 (mul_pos_of_neg_of_neg ha2 hb2)⟩ hc

/-- **TWO LIGHT ATOMS WITH ONE SIGN CLASS ARE PARALLEL.**  The heavy atoms are a basis, and the
cross readings of two light atoms `x, y` have the squares `βᵢ τ` and `βᵢ τ'` and one sign
class.  Then `y` is a multiple of `x`. -/
theorem parallel_of_same_class {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    {h1 h2 h3 x y : Fin 3 → ℝ} (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0) {β1 β2 β3 τ τ' : ℝ}
    (hβ1 : 0 < β1) (hτ : 0 < τ)
    (a1 : (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ) (a2 : (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ)
    (a3 : (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ) (b1 : (h1 ⬝ᵥ (N *ᵥ y)) ^ 2 = β1 * τ')
    (b2 : (h2 ⬝ᵥ (N *ᵥ y)) ^ 2 = β2 * τ') (b3 : (h3 ⬝ᵥ (N *ᵥ y)) ^ 2 = β3 * τ')
    (c2 : 0 < h1 ⬝ᵥ (N *ᵥ x) * (h1 ⬝ᵥ (N *ᵥ y)) * (h2 ⬝ᵥ (N *ᵥ x) * (h2 ⬝ᵥ (N *ᵥ y))))
    (c3 : 0 < h1 ⬝ᵥ (N *ᵥ x) * (h1 ⬝ᵥ (N *ᵥ y)) * (h3 ⬝ᵥ (N *ᵥ x) * (h3 ⬝ᵥ (N *ᵥ y)))) :
    ∃ ρ : ℝ, y = ρ • x := by
  have na1 : h1 ⬝ᵥ (N *ᵥ x) ≠ 0 := by
    intro h0
    rw [h0] at a1
    nlinarith [mul_pos hβ1 hτ]
  have e2 : (h2 ⬝ᵥ (N *ᵥ y) * (h1 ⬝ᵥ (N *ᵥ x)) - h1 ⬝ᵥ (N *ᵥ y) * (h2 ⬝ᵥ (N *ᵥ x)))
      * (h2 ⬝ᵥ (N *ᵥ y) * (h1 ⬝ᵥ (N *ᵥ x)) + h1 ⬝ᵥ (N *ᵥ y) * (h2 ⬝ᵥ (N *ᵥ x))) = 0 := by
    linear_combination (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 * b2 + β2 * τ' * a1
      - (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 * b1 - β1 * τ' * a2
  have e3 : (h3 ⬝ᵥ (N *ᵥ y) * (h1 ⬝ᵥ (N *ᵥ x)) - h1 ⬝ᵥ (N *ᵥ y) * (h3 ⬝ᵥ (N *ᵥ x)))
      * (h3 ⬝ᵥ (N *ᵥ y) * (h1 ⬝ᵥ (N *ᵥ x)) + h1 ⬝ᵥ (N *ᵥ y) * (h3 ⬝ᵥ (N *ᵥ x))) = 0 := by
    linear_combination (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 * b3 + β3 * τ' * a1
      - (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 * b1 - β1 * τ' * a3
  have d2 : h2 ⬝ᵥ (N *ᵥ y) * (h1 ⬝ᵥ (N *ᵥ x)) = h1 ⬝ᵥ (N *ᵥ y) * (h2 ⬝ᵥ (N *ᵥ x)) := by
    rcases mul_eq_zero.mp e2 with h | h
    · linarith
    · exfalso
      nlinarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ y) * (h2 ⬝ᵥ (N *ᵥ x)))]
  have d3 : h3 ⬝ᵥ (N *ᵥ y) * (h1 ⬝ᵥ (N *ᵥ x)) = h1 ⬝ᵥ (N *ᵥ y) * (h3 ⬝ᵥ (N *ᵥ x)) := by
    rcases mul_eq_zero.mp e3 with h | h
    · linarith
    · exfalso
      nlinarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ y) * (h3 ⬝ᵥ (N *ᵥ x)))]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = h1 ⬝ᵥ (N *ᵥ y) / (h1 ⬝ᵥ (N *ᵥ x)) := ⟨_, rfl⟩
  have hρ1 : ρ * (h1 ⬝ᵥ (N *ᵥ x)) = h1 ⬝ᵥ (N *ᵥ y) := by
    rw [hρ]
    field_simp
  have r1 : h1 ⬝ᵥ (N *ᵥ (y - ρ • x)) = 0 := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have r2 : h2 ⬝ᵥ (N *ᵥ (y - ρ • x)) = 0 := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e : (h2 ⬝ᵥ (N *ᵥ y) - ρ * (h2 ⬝ᵥ (N *ᵥ x))) * (h1 ⬝ᵥ (N *ᵥ x)) = 0 := by
      linear_combination d2 - (h2 ⬝ᵥ (N *ᵥ x)) * hρ1
    exact (mul_eq_zero.mp e).resolve_right na1
  have r3 : h3 ⬝ᵥ (N *ᵥ (y - ρ • x)) = 0 := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e : (h3 ⬝ᵥ (N *ᵥ y) - ρ * (h3 ⬝ᵥ (N *ᵥ x))) * (h1 ⬝ᵥ (N *ᵥ x)) = 0 := by
      linear_combination d3 - (h3 ⬝ᵥ (N *ᵥ x)) * hρ1
    exact (mul_eq_zero.mp e).resolve_right na1
  have hNv : N *ᵥ (y - ρ • x) = 0 := eq_zero_of_orthogonal_frame hbasis
    (by rw [dotProduct_comm]; exact r1) (by rw [dotProduct_comm]; exact r2)
    (by rw [dotProduct_comm]; exact r3)
  have hv : y - ρ • x = 0 := by
    have h := congrArg (fun v => F *ᵥ v) hNv
    simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h
    exact h
  exact ⟨ρ, sub_eq_zero.mp hv⟩

/-- A number with the square one that is negative is `-1`. -/
theorem eq_neg_one_of_sq {ε : ℝ} (h : ε ^ 2 = 1) (hneg : ε < 0) : ε = -1 := by
  have e : (ε - 1) * (ε + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h1 | h1 <;> linarith

/-- A number with the square one that is positive is `1`. -/
theorem eq_one_of_sq {ε : ℝ} (h : ε ^ 2 = 1) (hpos : 0 < ε) : ε = 1 := by
  have e : (ε - 1) * (ε + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h1 | h1 <;> linarith

/-- **The four other cross readings of the gauge.**  The gauge of
`Gtz.Light9.exists_gauge` fixes the first row and the first column of the scaled cross
readings.  The four other scaled readings have the square one, and the pattern of
`Gtz.Light9.IsMatched` gives their signs. -/
theorem gauge_signs {κ1 κ2 κ3 μ1 μ2 μ3 n11 n12 n13 n21 n22 n23 n31 n32 n33 : ℝ}
    (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0) (hκ3 : κ3 ≠ 0) (hμ1 : μ1 ≠ 0) (hμ2 : μ2 ≠ 0) (hμ3 : μ3 ≠ 0)
    (c11 : κ1 * μ1 * n11 = -1) (c12 : κ1 * μ2 * n12 = 1) (c13 : κ1 * μ3 * n13 = 1)
    (c21 : κ2 * μ1 * n21 = 1) (c31 : κ3 * μ1 * n31 = 1) (q22 : (κ2 * μ2 * n22) ^ 2 = 1)
    (q23 : (κ2 * μ3 * n23) ^ 2 = 1) (q32 : (κ3 * μ2 * n32) ^ 2 = 1)
    (q33 : (κ3 * μ3 * n33) ^ 2 = 1) (hm : IsMatched n11 n12 n13 n21 n22 n23 n31 n32 n33) :
    κ2 * μ2 * n22 = -1 ∧ κ2 * μ3 * n23 = 1 ∧ κ3 * μ2 * n32 = 1 ∧ κ3 * μ3 * n33 = -1 := by
  obtain ⟨m1, m2, m3, m4⟩ := hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp : 0 < (κ1 * κ2 * μ1 * μ2) ^ 2 * (n11 * n12 * (n21 * n22)) :=
      mul_pos (by positivity) m1
    have e : (κ1 * κ2 * μ1 * μ2) ^ 2 * (n11 * n12 * (n21 * n22))
        = κ1 * μ1 * n11 * (κ1 * μ2 * n12) * (κ2 * μ1 * n21) * (κ2 * μ2 * n22) := by ring
    rw [e, c11, c12, c21] at hp
    exact eq_neg_one_of_sq q22 (by linarith)
  · have hp : (κ1 * κ2 * μ1 * μ3) ^ 2 * (n11 * n13 * (n21 * n23)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) m3
    have e : (κ1 * κ2 * μ1 * μ3) ^ 2 * (n11 * n13 * (n21 * n23))
        = κ1 * μ1 * n11 * (κ1 * μ3 * n13) * (κ2 * μ1 * n21) * (κ2 * μ3 * n23) := by ring
    rw [e, c11, c13, c21] at hp
    exact eq_one_of_sq q23 (by linarith)
  · have hp : (κ1 * κ3 * μ1 * μ2) ^ 2 * (n11 * n12 * (n31 * n32)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) m4
    have e : (κ1 * κ3 * μ1 * μ2) ^ 2 * (n11 * n12 * (n31 * n32))
        = κ1 * μ1 * n11 * (κ1 * μ2 * n12) * (κ3 * μ1 * n31) * (κ3 * μ2 * n32) := by ring
    rw [e, c11, c12, c31] at hp
    exact eq_one_of_sq q32 (by linarith)
  · have hp : 0 < (κ1 * κ3 * μ1 * μ3) ^ 2 * (n11 * n13 * (n31 * n33)) :=
      mul_pos (by positivity) m2
    have e : (κ1 * κ3 * μ1 * μ3) ^ 2 * (n11 * n13 * (n31 * n33))
        = κ1 * μ1 * n11 * (κ1 * μ3 * n13) * (κ3 * μ1 * n31) * (κ3 * μ3 * n33) := by ring
    rw [e, c11, c13, c31] at hp
    exact eq_neg_one_of_sq q33 (by linarith)

/-! ## The frame: the gauge of a LIGHT9 configuration -/

/-- **THE FRAME OF A LIGHT9 CONFIGURATION.**  The symmetric inverse `N` of the gap of the heavy
atoms `h₁, h₂, h₃`, and scale factors `κᵢ`, `μⱼ` with `κᵢ² βᵢ = 1`, `μⱼ² τⱼ = 1`
(`βᵢ = 1 - hᵢᵀ N hᵢ`, `τⱼ = -1 - yⱼᵀ N yⱼ`).  The scaled cross readings are the entries of
`D = J - 2`: the light atom `yⱼ` is the partner of `hⱼ`.  The frame holds the root step of
the heavy atoms and the reverse Cauchy-Schwarz inequality of the light atoms. -/
structure Frame (h1 h2 h3 y1 y2 y3 : Fin 3 → ℝ) where
  /-- The inverse of the gap of the heavy atoms. -/
  N : Matrix (Fin 3) (Fin 3) ℝ
  /-- The scale factor of the heavy atom one. -/
  κ1 : ℝ
  /-- The scale factor of the heavy atom two. -/
  κ2 : ℝ
  /-- The scale factor of the heavy atom three. -/
  κ3 : ℝ
  /-- The scale factor of the light atom one. -/
  μ1 : ℝ
  /-- The scale factor of the light atom two. -/
  μ2 : ℝ
  /-- The scale factor of the light atom three. -/
  μ3 : ℝ
  hFN : lightTripleGap h1 h2 h3 * N = 1
  hNF : N * lightTripleGap h1 h2 h3 = 1
  hsym : Nᵀ = N
  hdet : (lightTripleGap h1 h2 h3).det < 0
  hdetN : N.det < 0
  hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0
  hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1
  hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1
  hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1
  hμ1 : μ1 * μ1 * (-1 - y1 ⬝ᵥ (N *ᵥ y1)) = 1
  hμ2 : μ2 * μ2 * (-1 - y2 ⬝ᵥ (N *ᵥ y2)) = 1
  hμ3 : μ3 * μ3 * (-1 - y3 ⬝ᵥ (N *ᵥ y3)) = 1
  e11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ y1)) = -1
  e12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ y2)) = 1
  e13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ y3)) = 1
  e21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ y1)) = 1
  e22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ y2)) = -1
  e23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ y3)) = 1
  e31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ y1)) = 1
  e32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ y2)) = 1
  e33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ y3)) = -1
  root12 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2
  root13 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2
  root23 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2
  rev12 : y1 ⬝ᵥ (N *ᵥ y1) * (y2 ⬝ᵥ (N *ᵥ y2)) ≤ (y1 ⬝ᵥ (N *ᵥ y2)) ^ 2
  rev13 : y1 ⬝ᵥ (N *ᵥ y1) * (y3 ⬝ᵥ (N *ᵥ y3)) ≤ (y1 ⬝ᵥ (N *ᵥ y3)) ^ 2
  rev23 : y2 ⬝ᵥ (N *ᵥ y2) * (y3 ⬝ᵥ (N *ᵥ y3)) ≤ (y2 ⬝ᵥ (N *ᵥ y3)) ^ 2

/-- **A FRAME FROM THE MATCHED READINGS.**  The inverse `N` of the gap of the heavy atoms, the
squares `βᵢ τⱼ` of the nine cross readings, and the pattern of `Gtz.Light9.IsMatched`.  Then
the configuration has a frame: `Gtz.Light9.exists_gauge` fixes the first row and the first
column, and `Gtz.Light9.gauge_signs` gives the four other scaled readings. -/
theorem frame_of_matched {h1 h2 h3 y1 y2 y3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hFN : lightTripleGap h1 h2 h3 * N = 1) (hNF : N * lightTripleGap h1 h2 h3 = 1)
    (hsym : Nᵀ = N) (hdet : (lightTripleGap h1 h2 h3).det < 0) (hdetN : N.det < 0)
    (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0) (hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1))
    (hβ2 : 0 < 1 - h2 ⬝ᵥ (N *ᵥ h2)) (hβ3 : 0 < 1 - h3 ⬝ᵥ (N *ᵥ h3))
    (hτ1 : 0 < -1 - y1 ⬝ᵥ (N *ᵥ y1)) (hτ2 : 0 < -1 - y2 ⬝ᵥ (N *ᵥ y2))
    (hτ3 : 0 < -1 - y3 ⬝ᵥ (N *ᵥ y3))
    (n11 : (h1 ⬝ᵥ (N *ᵥ y1)) ^ 2 = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - y1 ⬝ᵥ (N *ᵥ y1)))
    (n12 : (h1 ⬝ᵥ (N *ᵥ y2)) ^ 2 = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - y2 ⬝ᵥ (N *ᵥ y2)))
    (n13 : (h1 ⬝ᵥ (N *ᵥ y3)) ^ 2 = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - y3 ⬝ᵥ (N *ᵥ y3)))
    (n21 : (h2 ⬝ᵥ (N *ᵥ y1)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - y1 ⬝ᵥ (N *ᵥ y1)))
    (n22 : (h2 ⬝ᵥ (N *ᵥ y2)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - y2 ⬝ᵥ (N *ᵥ y2)))
    (n23 : (h2 ⬝ᵥ (N *ᵥ y3)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - y3 ⬝ᵥ (N *ᵥ y3)))
    (n31 : (h3 ⬝ᵥ (N *ᵥ y1)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - y1 ⬝ᵥ (N *ᵥ y1)))
    (n32 : (h3 ⬝ᵥ (N *ᵥ y2)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - y2 ⬝ᵥ (N *ᵥ y2)))
    (n33 : (h3 ⬝ᵥ (N *ᵥ y3)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - y3 ⬝ᵥ (N *ᵥ y3)))
    (root12 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2)
    (root13 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2)
    (root23 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2)
    (rev12 : y1 ⬝ᵥ (N *ᵥ y1) * (y2 ⬝ᵥ (N *ᵥ y2)) ≤ (y1 ⬝ᵥ (N *ᵥ y2)) ^ 2)
    (rev13 : y1 ⬝ᵥ (N *ᵥ y1) * (y3 ⬝ᵥ (N *ᵥ y3)) ≤ (y1 ⬝ᵥ (N *ᵥ y3)) ^ 2)
    (rev23 : y2 ⬝ᵥ (N *ᵥ y2) * (y3 ⬝ᵥ (N *ᵥ y3)) ≤ (y2 ⬝ᵥ (N *ᵥ y3)) ^ 2)
    (hm : IsMatched (h1 ⬝ᵥ (N *ᵥ y1)) (h1 ⬝ᵥ (N *ᵥ y2)) (h1 ⬝ᵥ (N *ᵥ y3))
      (h2 ⬝ᵥ (N *ᵥ y1)) (h2 ⬝ᵥ (N *ᵥ y2)) (h2 ⬝ᵥ (N *ᵥ y3)) (h3 ⬝ᵥ (N *ᵥ y1))
      (h3 ⬝ᵥ (N *ᵥ y2)) (h3 ⬝ᵥ (N *ᵥ y3))) :
    Nonempty (Frame h1 h2 h3 y1 y2 y3) := by
  obtain ⟨κ1, κ2, κ3, μ1, μ2, μ3, hκ1, hκ2, hκ3, hμ1, hμ2, hμ3, c11, c12, c13, c21, c31⟩ :=
    exists_gauge hβ1 hβ2 hβ3 hτ1 hτ2 hτ3 n11 n12 n13 n21 n31
  have hκ1ne : κ1 ≠ 0 := by
    rintro rfl
    simp at hκ1
  have hκ2ne : κ2 ≠ 0 := by
    rintro rfl
    simp at hκ2
  have hκ3ne : κ3 ≠ 0 := by
    rintro rfl
    simp at hκ3
  have hμ1ne : μ1 ≠ 0 := by
    rintro rfl
    simp at hμ1
  have hμ2ne : μ2 ≠ 0 := by
    rintro rfl
    simp at hμ2
  have hμ3ne : μ3 ≠ 0 := by
    rintro rfl
    simp at hμ3
  obtain ⟨e22, e23, e32, e33⟩ := gauge_signs hκ1ne hκ2ne hκ3ne hμ1ne hμ2ne hμ3ne c11 c12 c13
    c21 c31 (sq_cross_eq_one hκ2 hμ2 n22) (sq_cross_eq_one hκ2 hμ3 n23)
    (sq_cross_eq_one hκ3 hμ2 n32) (sq_cross_eq_one hκ3 hμ3 n33) hm
  exact ⟨⟨N, κ1, κ2, κ3, μ1, μ2, μ3, hFN, hNF, hsym, hdet, hdetN, hbasis, hκ1, hκ2, hκ3, hμ1,
    hμ2, hμ3, c11, c12, c13, c21, e22, e23, c31, e32, e33, root12, root13, root23, rev12,
    rev13, rev23⟩⟩

namespace Frame

variable {h1 h2 h3 y1 y2 y3 : Fin 3 → ℝ}

/-- The scaled reading `Λ₁₁` of the heavy atom one. -/
noncomputable def lam1 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.κ1 * fr.κ1 * (h1 ⬝ᵥ (fr.N *ᵥ h1))

/-- The scaled reading `Λ₂₂` of the heavy atom two. -/
noncomputable def lam2 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.κ2 * fr.κ2 * (h2 ⬝ᵥ (fr.N *ᵥ h2))

/-- The scaled reading `Λ₃₃` of the heavy atom three. -/
noncomputable def lam3 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.κ3 * fr.κ3 * (h3 ⬝ᵥ (fr.N *ᵥ h3))

/-- The scaled reading `Λ₂₃ = -P₁` of the heavy atoms two and three. -/
noncomputable def l1 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.κ2 * fr.κ3 * (h2 ⬝ᵥ (fr.N *ᵥ h3))

/-- The scaled reading `Λ₁₃ = -P₂` of the heavy atoms one and three. -/
noncomputable def l2 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.κ1 * fr.κ3 * (h1 ⬝ᵥ (fr.N *ᵥ h3))

/-- The scaled reading `Λ₁₂ = -P₃` of the heavy atoms one and two. -/
noncomputable def l3 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.κ1 * fr.κ2 * (h1 ⬝ᵥ (fr.N *ᵥ h2))

/-- The scaled reading `K₁₁` of the light atom one. -/
noncomputable def nu1 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.μ1 * fr.μ1 * (y1 ⬝ᵥ (fr.N *ᵥ y1))

/-- The scaled reading `K₂₂` of the light atom two. -/
noncomputable def nu2 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.μ2 * fr.μ2 * (y2 ⬝ᵥ (fr.N *ᵥ y2))

/-- The scaled reading `K₃₃` of the light atom three. -/
noncomputable def nu3 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.μ3 * fr.μ3 * (y3 ⬝ᵥ (fr.N *ᵥ y3))

/-- The scaled reading `K₂₃ = -Q₁` of the light atoms two and three. -/
noncomputable def m1 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.μ2 * fr.μ3 * (y2 ⬝ᵥ (fr.N *ᵥ y3))

/-- The scaled reading `K₁₃ = -Q₂` of the light atoms one and three. -/
noncomputable def m2 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.μ1 * fr.μ3 * (y1 ⬝ᵥ (fr.N *ᵥ y3))

/-- The scaled reading `K₁₂ = -Q₃` of the light atoms one and two. -/
noncomputable def m3 (fr : Frame h1 h2 h3 y1 y2 y3) : ℝ :=
  fr.μ1 * fr.μ2 * (y1 ⬝ᵥ (fr.N *ᵥ y2))

/-- A scale factor with `κ² β = 1` is not zero. -/
theorem ne_zero_of_scale {κ β : ℝ} (h : κ * κ * β = 1) : κ ≠ 0 := by
  rintro rfl
  simp at h

/-- A number `β` with `κ² β = 1` is positive. -/
theorem pos_of_scale {κ β : ℝ} (h : κ * κ * β = 1) : 0 < β := by
  by_contra hc
  push Not at hc
  linarith [mul_nonneg (mul_self_nonneg κ) (neg_nonneg.mpr hc)]

/-- The first diagonal relation: `β (κ² X) = 1 - β` for `β = 1 - X`. -/
theorem beta_lam {κ X : ℝ} (h : κ * κ * (1 - X) = 1) : (1 - X) * (κ * κ * X) = 1 - (1 - X) := by
  linear_combination X * h

/-- The second diagonal relation: `τ (μ² X) = -(1 + τ)` for `τ = -1 - X`. -/
theorem tau_nu {μ X : ℝ} (h : μ * μ * (-1 - X) = 1) :
    (-1 - X) * (μ * μ * X) = -(1 + (-1 - X)) := by
  linear_combination X * h

/-- **The root step of the heavy side:** `P₁² > 1`. -/
theorem one_lt_l1_sq (fr : Frame h1 h2 h3 y1 y2 y3) : 1 < fr.l1 ^ 2 :=
  one_lt_sq_scaled fr.hκ2 fr.hκ3 (ne_zero_of_scale fr.hκ2) (ne_zero_of_scale fr.hκ3) fr.root23

/-- **The root step of the heavy side:** `P₂² > 1`. -/
theorem one_lt_l2_sq (fr : Frame h1 h2 h3 y1 y2 y3) : 1 < fr.l2 ^ 2 :=
  one_lt_sq_scaled fr.hκ1 fr.hκ3 (ne_zero_of_scale fr.hκ1) (ne_zero_of_scale fr.hκ3) fr.root13

/-- **The root step of the heavy side:** `P₃² > 1`. -/
theorem one_lt_l3_sq (fr : Frame h1 h2 h3 y1 y2 y3) : 1 < fr.l3 ^ 2 :=
  one_lt_sq_scaled fr.hκ1 fr.hκ2 (ne_zero_of_scale fr.hκ1) (ne_zero_of_scale fr.hκ2) fr.root12

/-- **The root step of the light side:** `Q₁² > 1`. -/
theorem one_lt_m1_sq (fr : Frame h1 h2 h3 y1 y2 y3) : 1 < fr.m1 ^ 2 :=
  one_lt_sq_scaled fr.hμ2 fr.hμ3 (ne_zero_of_scale fr.hμ2) (ne_zero_of_scale fr.hμ3)
    (prod_lt_of_rev rfl rfl (pos_of_scale fr.hμ2) (pos_of_scale fr.hμ3) fr.rev23)

/-- **The root step of the light side:** `Q₂² > 1`. -/
theorem one_lt_m2_sq (fr : Frame h1 h2 h3 y1 y2 y3) : 1 < fr.m2 ^ 2 :=
  one_lt_sq_scaled fr.hμ1 fr.hμ3 (ne_zero_of_scale fr.hμ1) (ne_zero_of_scale fr.hμ3)
    (prod_lt_of_rev rfl rfl (pos_of_scale fr.hμ1) (pos_of_scale fr.hμ3) fr.rev13)

/-- **The root step of the light side:** `Q₃² > 1`. -/
theorem one_lt_m3_sq (fr : Frame h1 h2 h3 y1 y2 y3) : 1 < fr.m3 ^ 2 :=
  one_lt_sq_scaled fr.hμ1 fr.hμ2 (ne_zero_of_scale fr.hμ1) (ne_zero_of_scale fr.hμ2)
    (prod_lt_of_rev rfl rfl (pos_of_scale fr.hμ1) (pos_of_scale fr.hμ2) fr.rev12)

/-- **The cone step of the light side in the frame:** `Q₁ Q₂ Q₃ > 0`. -/
theorem m_prod_neg (fr : Frame h1 h2 h3 y1 y2 y3) : fr.m1 * fr.m2 * fr.m3 < 0 := by
  have hτ1 := pos_of_scale fr.hμ1
  have hτ2 := pos_of_scale fr.hμ2
  have hτ3 := pos_of_scale fr.hμ3
  have hcone := light_cone fr.hsym fr.hdetN (y1 := y1) (y2 := y2) (y3 := y3) (by linarith)
    (by linarith) (by linarith) fr.rev12 fr.rev13 fr.rev23
  have e : fr.m1 * fr.m2 * fr.m3 = (fr.μ1 * fr.μ2 * fr.μ3) ^ 2
      * (y1 ⬝ᵥ (fr.N *ᵥ y2) * (y1 ⬝ᵥ (fr.N *ᵥ y3)) * (y2 ⬝ᵥ (fr.N *ᵥ y3))) := by
    unfold m1 m2 m3
    ring
  rw [e]
  have hμ : fr.μ1 * fr.μ2 * fr.μ3 ≠ 0 := mul_ne_zero (mul_ne_zero (ne_zero_of_scale fr.hμ1)
    (ne_zero_of_scale fr.hμ2)) (ne_zero_of_scale fr.hμ3)
  exact mul_neg_of_pos_of_neg (by positivity) hcone

/-- **The cone step of the heavy side in the frame:** `P₁ P₂ P₃ > 0`, from the product of the
three readings of the heavy pairs. -/
theorem l_prod_neg (fr : Frame h1 h2 h3 y1 y2 y3)
    (hcone : h1 ⬝ᵥ (fr.N *ᵥ h2) * (h1 ⬝ᵥ (fr.N *ᵥ h3)) * (h2 ⬝ᵥ (fr.N *ᵥ h3)) < 0) :
    fr.l1 * fr.l2 * fr.l3 < 0 := by
  have e : fr.l1 * fr.l2 * fr.l3 = (fr.κ1 * fr.κ2 * fr.κ3) ^ 2
      * (h1 ⬝ᵥ (fr.N *ᵥ h2) * (h1 ⬝ᵥ (fr.N *ᵥ h3)) * (h2 ⬝ᵥ (fr.N *ᵥ h3))) := by
    unfold l1 l2 l3
    ring
  rw [e]
  have hκ : fr.κ1 * fr.κ2 * fr.κ3 ≠ 0 := mul_ne_zero (mul_ne_zero (ne_zero_of_scale fr.hκ1)
    (ne_zero_of_scale fr.hκ2)) (ne_zero_of_scale fr.hκ3)
  exact mul_neg_of_pos_of_neg (by positivity) hcone

end Frame

/-! ## The two completions of a frame -/

/-- **The scalar form of a completion after the exchange of the places one and two.**  The
matrix identity `X E Z = 2 D` gives the three diagonal entries and the three entries
`(2,1)`, `(1,3)`, `(3,2)`: the completion equations of the exchanged places. -/
theorem isCompletion_of_matrix_mirror {l1 l2 l3 m1 m2 m3 x1 x2 x3 z1 z2 z3 : ℝ}
    (h : !![x1, l3, l2; l3, x2, l1; l2, l1, x3] * crossE
        * !![z1, m3, m2; m3, z2, m1; m2, m1, z3] = (2 : ℝ) • crossD) :
    IsCompletion (-(1 + l2) / 2) (-(1 + l1) / 2) (-(1 + l3) / 2) (-(1 + m2) / 2)
      (-(1 + m1) / 2) (-(1 + m3) / 2) x2 x1 x3 z2 z1 z3 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h22 := congrFun (congrFun h 2) 2
  have h10 := congrFun (congrFun h 1) 0
  have h02 := congrFun (congrFun h 0) 2
  have h21 := congrFun (congrFun h 2) 1
  simp [crossE, crossD, Matrix.mul_apply, Fin.sum_univ_three] at h00 h11 h22 h10 h02 h21
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h11
  · linear_combination h00
  · linear_combination h22
  · linear_combination h10
  · linear_combination h02
  · linear_combination h21

/-- A symmetric matrix minus a diagonal matrix of inverses. -/
theorem sub_diagonal (a b c l1 l2 l3 d1 d2 d3 : ℝ) :
    !![a, l3, l2; l3, b, l1; l2, l1, c]
        - Matrix.diagonal (fun i => ((![d1, d2, d3] : Fin 3 → ℝ) i)⁻¹)
      = !![a - d1⁻¹, l3, l2; l3, b - d2⁻¹, l1; l2, l1, c - d3⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A symmetric matrix plus a diagonal matrix of inverses. -/
theorem add_diagonal (a b c l1 l2 l3 d1 d2 d3 : ℝ) :
    !![a, l3, l2; l3, b, l1; l2, l1, c]
        + Matrix.diagonal (fun i => ((![d1, d2, d3] : Fin 3 → ℝ) i)⁻¹)
      = !![a + d1⁻¹, l3, l2; l3, b + d2⁻¹, l1; l2, l1, c + d3⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

namespace Frame

variable {h1 h2 h3 y1 y2 y3 : Fin 3 → ℝ}

/-- **THE TWO COMPLETIONS OF A FRAME AS MATRIX IDENTITIES.**  The gap of the heavy atoms is
`Σ πᵢ cᵢ cᵢᵀ - Σ uⱼ wⱼ wⱼᵀ` for the scaled atoms `cᵢ = κᵢ hᵢ`, `wⱼ = μⱼ yⱼ` and nonzero numbers
`πᵢ`, `uⱼ`.  Then the readings of the frame have `Λ E K = 2 D` and
`(Λ - π⁻¹) E (K + u⁻¹) = 2 D` (`Gtz.Light9.completions`). -/
theorem completion_matrices (fr : Frame h1 h2 h3 y1 y2 y3) {π1 π2 π3 u1 u2 u3 : ℝ}
    (hπ1 : π1 ≠ 0) (hπ2 : π2 ≠ 0) (hπ3 : π3 ≠ 0) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0)
    (hsplit : lightTripleGap h1 h2 h3
      = π1 • atomMatrix (fr.κ1 • h1) + π2 • atomMatrix (fr.κ2 • h2)
        + π3 • atomMatrix (fr.κ3 • h3)
        - (u1 • atomMatrix (fr.μ1 • y1) + u2 • atomMatrix (fr.μ2 • y2)
          + u3 • atomMatrix (fr.μ3 • y3))) :
    !![fr.lam1, fr.l3, fr.l2; fr.l3, fr.lam2, fr.l1; fr.l2, fr.l1, fr.lam3] * crossE
        * !![fr.nu1, fr.m3, fr.m2; fr.m3, fr.nu2, fr.m1; fr.m2, fr.m1, fr.nu3]
        = (2 : ℝ) • crossD ∧
      !![fr.lam1 - π1⁻¹, fr.l3, fr.l2; fr.l3, fr.lam2 - π2⁻¹, fr.l1;
          fr.l2, fr.l1, fr.lam3 - π3⁻¹] * crossE
        * !![fr.nu1 + u1⁻¹, fr.m3, fr.m2; fr.m3, fr.nu2 + u2⁻¹, fr.m1;
          fr.m2, fr.m1, fr.nu3 + u3⁻¹] = (2 : ℝ) • crossD := by
  obtain ⟨c1, hc1⟩ : ∃ c : Fin 3 → ℝ, c = fr.κ1 • h1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : Fin 3 → ℝ, c = fr.κ2 • h2 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : Fin 3 → ℝ, c = fr.κ3 • h3 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w : Fin 3 → ℝ, w = fr.μ1 • y1 := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : Fin 3 → ℝ, w = fr.μ2 • y2 := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w : Fin 3 → ℝ, w = fr.μ3 • y3 := ⟨_, rfl⟩
  rw [← hc1, ← hc2, ← hc3, ← hw1, ← hw2, ← hw3] at hsplit
  have hC : (Matrix.of ![c1, c2, c3]).det ≠ 0 := by
    have e : (Matrix.of ![c1, c2, c3]).det = c1 ⬝ᵥ (c2 ⨯₃ c3) :=
      (triple_product_eq_det c1 c2 c3).symm
    rw [e, hc1, hc2, hc3, triple_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_scale fr.hκ1)
      (ne_zero_of_scale fr.hκ2)) (ne_zero_of_scale fr.hκ3)) fr.hbasis
  have E11 : c1 ⬝ᵥ (fr.N *ᵥ w1) = -1 := by
    rw [hc1, hw1, smul_reading]
    exact fr.e11
  have E12 : c1 ⬝ᵥ (fr.N *ᵥ w2) = 1 := by
    rw [hc1, hw2, smul_reading]
    exact fr.e12
  have E13 : c1 ⬝ᵥ (fr.N *ᵥ w3) = 1 := by
    rw [hc1, hw3, smul_reading]
    exact fr.e13
  have E21 : c2 ⬝ᵥ (fr.N *ᵥ w1) = 1 := by
    rw [hc2, hw1, smul_reading]
    exact fr.e21
  have E22 : c2 ⬝ᵥ (fr.N *ᵥ w2) = -1 := by
    rw [hc2, hw2, smul_reading]
    exact fr.e22
  have E23 : c2 ⬝ᵥ (fr.N *ᵥ w3) = 1 := by
    rw [hc2, hw3, smul_reading]
    exact fr.e23
  have E31 : c3 ⬝ᵥ (fr.N *ᵥ w1) = 1 := by
    rw [hc3, hw1, smul_reading]
    exact fr.e31
  have E32 : c3 ⬝ᵥ (fr.N *ᵥ w2) = 1 := by
    rw [hc3, hw2, smul_reading]
    exact fr.e32
  have E33 : c3 ⬝ᵥ (fr.N *ᵥ w3) = -1 := by
    rw [hc3, hw3, smul_reading]
    exact fr.e33
  have hcrossM : Matrix.of ![c1, c2, c3] * (fr.N * (Matrix.of ![w1, w2, w3])ᵀ) = crossD := by
    ext r s
    rw [of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;> simp [crossD, E11, E12, E13, E21, E22, E23, E31, E32, E33]
  have hFM : lightTripleGap h1 h2 h3
      = (Matrix.of ![c1, c2, c3])ᵀ * Matrix.diagonal ![π1, π2, π3] * Matrix.of ![c1, c2, c3]
        - (Matrix.of ![w1, w2, w3])ᵀ * Matrix.diagonal ![u1, u2, u3]
          * Matrix.of ![w1, w2, w3] := by
    rw [transpose_mul_diagonal_mul, transpose_mul_diagonal_mul]
    exact hsplit
  have hπne : ∀ i, (![π1, π2, π3] : Fin 3 → ℝ) i ≠ 0 := fun i => by
    fin_cases i <;> simp [hπ1, hπ2, hπ3]
  have hune : ∀ j, (![u1, u2, u3] : Fin 3 → ℝ) j ≠ 0 := fun j => by
    fin_cases j <;> simp [hu1, hu2, hu3]
  obtain ⟨hcomp1, hcomp2⟩ := completions fr.hNF fr.hsym hC hcrossM hFM hπne hune
  have r11 : c1 ⬝ᵥ (fr.N *ᵥ c1) = fr.lam1 := by
    rw [hc1, smul_reading]
    rfl
  have r22 : c2 ⬝ᵥ (fr.N *ᵥ c2) = fr.lam2 := by
    rw [hc2, smul_reading]
    rfl
  have r33 : c3 ⬝ᵥ (fr.N *ᵥ c3) = fr.lam3 := by
    rw [hc3, smul_reading]
    rfl
  have r12 : c1 ⬝ᵥ (fr.N *ᵥ c2) = fr.l3 := by
    rw [hc1, hc2, smul_reading]
    rfl
  have r13 : c1 ⬝ᵥ (fr.N *ᵥ c3) = fr.l2 := by
    rw [hc1, hc3, smul_reading]
    rfl
  have r23 : c2 ⬝ᵥ (fr.N *ᵥ c3) = fr.l1 := by
    rw [hc2, hc3, smul_reading]
    rfl
  have k11 : w1 ⬝ᵥ (fr.N *ᵥ w1) = fr.nu1 := by
    rw [hw1, smul_reading]
    rfl
  have k22 : w2 ⬝ᵥ (fr.N *ᵥ w2) = fr.nu2 := by
    rw [hw2, smul_reading]
    rfl
  have k33 : w3 ⬝ᵥ (fr.N *ᵥ w3) = fr.nu3 := by
    rw [hw3, smul_reading]
    rfl
  have k12 : w1 ⬝ᵥ (fr.N *ᵥ w2) = fr.m3 := by
    rw [hw1, hw2, smul_reading]
    rfl
  have k13 : w1 ⬝ᵥ (fr.N *ᵥ w3) = fr.m2 := by
    rw [hw1, hw3, smul_reading]
    rfl
  have k23 : w2 ⬝ᵥ (fr.N *ᵥ w3) = fr.m1 := by
    rw [hw2, hw3, smul_reading]
    rfl
  rw [reading_matrix fr.hsym c1 c2 c3, reading_matrix fr.hsym w1 w2 w3, r11, r22, r33, r12,
    r13, r23, k11, k22, k33, k12, k13, k23] at hcomp1 hcomp2
  rw [sub_diagonal, add_diagonal] at hcomp2
  exact ⟨hcomp1, hcomp2⟩

/-- **THE PIVOT DATA OF A FRAME.**  The six atoms of a frame have a Parseval identity with
weights `sᵢ < 1` on the heavy atoms and `rⱼ > 0` on the light atoms.  Then the readings of
the frame are pivot data: the coordinates are `Aₖ = -(1 + lₖ) / 2`, `Bₖ = -(1 + mₖ) / 2`, the
first completion has the diagonals `Λᵢᵢ`, `Kⱼⱼ`, and the two completions differ by
`1 / ((1 - sᵢ) βᵢ)` and `1 / (rⱼ τⱼ)`. -/
theorem isPivot (fr : Frame h1 h2 h3 y1 y2 y3) {s1 s2 s3 r1 r2 r3 : ℝ} (hs1 : s1 < 1)
    (hs2 : s2 < 1) (hs3 : s3 < 1) (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix y1
      + r2 • atomMatrix y2 + r3 • atomMatrix y3 = 1) :
    IsPivot (-(1 + fr.l1) / 2) (-(1 + fr.l2) / 2) (-(1 + fr.l3) / 2) (-(1 + fr.m1) / 2)
      (-(1 + fr.m2) / 2) (-(1 + fr.m3) / 2) fr.lam1 fr.lam2 fr.lam3 fr.nu1 fr.nu2 fr.nu3
      ((1 - s1) * (1 - h1 ⬝ᵥ (fr.N *ᵥ h1)))⁻¹ ((1 - s2) * (1 - h2 ⬝ᵥ (fr.N *ᵥ h2)))⁻¹
      ((1 - s3) * (1 - h3 ⬝ᵥ (fr.N *ᵥ h3)))⁻¹ (r1 * (-1 - y1 ⬝ᵥ (fr.N *ᵥ y1)))⁻¹
      (r2 * (-1 - y2 ⬝ᵥ (fr.N *ᵥ y2)))⁻¹ (r3 * (-1 - y3 ⬝ᵥ (fr.N *ᵥ y3)))⁻¹ := by
  have hπ1 : 0 < (1 - s1) * (1 - h1 ⬝ᵥ (fr.N *ᵥ h1)) :=
    mul_pos (by linarith) (pos_of_scale fr.hκ1)
  have hπ2 : 0 < (1 - s2) * (1 - h2 ⬝ᵥ (fr.N *ᵥ h2)) :=
    mul_pos (by linarith) (pos_of_scale fr.hκ2)
  have hπ3 : 0 < (1 - s3) * (1 - h3 ⬝ᵥ (fr.N *ᵥ h3)) :=
    mul_pos (by linarith) (pos_of_scale fr.hκ3)
  have hu1 : 0 < r1 * (-1 - y1 ⬝ᵥ (fr.N *ᵥ y1)) := mul_pos hr1 (pos_of_scale fr.hμ1)
  have hu2 : 0 < r2 * (-1 - y2 ⬝ᵥ (fr.N *ᵥ y2)) := mul_pos hr2 (pos_of_scale fr.hμ2)
  have hu3 : 0 < r3 * (-1 - y3 ⬝ᵥ (fr.N *ᵥ y3)) := mul_pos hr3 (pos_of_scale fr.hμ3)
  have hp1 : ((1 - s1) * (1 - h1 ⬝ᵥ (fr.N *ᵥ h1))) • atomMatrix (fr.κ1 • h1)
      = (1 - s1) • atomMatrix h1 := by
    rw [atomMatrix_smul, smul_smul]
    congr 1
    linear_combination (1 - s1) * fr.hκ1
  have hp2 : ((1 - s2) * (1 - h2 ⬝ᵥ (fr.N *ᵥ h2))) • atomMatrix (fr.κ2 • h2)
      = (1 - s2) • atomMatrix h2 := by
    rw [atomMatrix_smul, smul_smul]
    congr 1
    linear_combination (1 - s2) * fr.hκ2
  have hp3 : ((1 - s3) * (1 - h3 ⬝ᵥ (fr.N *ᵥ h3))) • atomMatrix (fr.κ3 • h3)
      = (1 - s3) • atomMatrix h3 := by
    rw [atomMatrix_smul, smul_smul]
    congr 1
    linear_combination (1 - s3) * fr.hκ3
  have hq1 : (r1 * (-1 - y1 ⬝ᵥ (fr.N *ᵥ y1))) • atomMatrix (fr.μ1 • y1)
      = r1 • atomMatrix y1 := by
    rw [atomMatrix_smul, smul_smul]
    congr 1
    linear_combination r1 * fr.hμ1
  have hq2 : (r2 * (-1 - y2 ⬝ᵥ (fr.N *ᵥ y2))) • atomMatrix (fr.μ2 • y2)
      = r2 • atomMatrix y2 := by
    rw [atomMatrix_smul, smul_smul]
    congr 1
    linear_combination r2 * fr.hμ2
  have hq3 : (r3 * (-1 - y3 ⬝ᵥ (fr.N *ᵥ y3))) • atomMatrix (fr.μ3 • y3)
      = r3 • atomMatrix y3 := by
    rw [atomMatrix_smul, smul_smul]
    congr 1
    linear_combination r3 * fr.hμ3
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) = s1 • atomMatrix h1 + s2 • atomMatrix h2
      + s3 • atomMatrix h3 + r1 • atomMatrix y1 + r2 • atomMatrix y2 + r3 • atomMatrix y3 :=
    hpars.symm
  have hsplit : lightTripleGap h1 h2 h3
      = ((1 - s1) * (1 - h1 ⬝ᵥ (fr.N *ᵥ h1))) • atomMatrix (fr.κ1 • h1)
        + ((1 - s2) * (1 - h2 ⬝ᵥ (fr.N *ᵥ h2))) • atomMatrix (fr.κ2 • h2)
        + ((1 - s3) * (1 - h3 ⬝ᵥ (fr.N *ᵥ h3))) • atomMatrix (fr.κ3 • h3)
        - ((r1 * (-1 - y1 ⬝ᵥ (fr.N *ᵥ y1))) • atomMatrix (fr.μ1 • y1)
          + (r2 * (-1 - y2 ⬝ᵥ (fr.N *ᵥ y2))) • atomMatrix (fr.μ2 • y2)
          + (r3 * (-1 - y3 ⬝ᵥ (fr.N *ᵥ y3))) • atomMatrix (fr.μ3 • y3)) := by
    rw [hp1, hp2, hp3, hq1, hq2, hq3, lightTripleGap, hone]
    module
  obtain ⟨hcomp1, hcomp2⟩ := fr.completion_matrices hπ1.ne' hπ2.ne' hπ3.ne' hu1.ne' hu2.ne'
    hu3.ne' hsplit
  exact ⟨isCompletion_of_matrix hcomp1, isCompletion_of_matrix hcomp2,
    isCompletion_of_matrix_mirror hcomp1, isCompletion_of_matrix_mirror hcomp2,
    inv_pos.mpr hπ1, inv_pos.mpr hπ2, inv_pos.mpr hπ3, inv_pos.mpr hu1, inv_pos.mpr hu2,
    inv_pos.mpr hu3⟩

/-- The weight of a heavy atom from the two completions of a frame. -/
theorem heavyWeight_frame {κ X s : ℝ} (h : κ * κ * (1 - X) = 1) :
    heavyWeight (κ * κ * X) ((1 - s) * (1 - X))⁻¹ = s := by
  rw [heavyWeight, div_inv_eq_mul]
  linear_combination (-(1 - s)) * beta_lam h

/-- The weight of a light atom from the two completions of a frame. -/
theorem lightWeight_frame {μ X r : ℝ} (h : μ * μ * (-1 - X) = 1) :
    lightWeight (μ * μ * X) (r * (-1 - X))⁻¹ = r := by
  rw [lightWeight, div_inv_eq_mul]
  linear_combination (-r) * tau_nu h

end Frame

/-- A coordinate `A = -(1 + l) / 2` of a reading with `l² > 1` is outside `[-1, 0]`. -/
theorem coord_cases {l : ℝ} (h : 1 < l ^ 2) : -(1 + l) / 2 < -1 ∨ 0 < -(1 + l) / 2 := by
  rcases lt_or_ge l 0 with hneg | hpos
  · right
    have h1 := lt_neg_one_of_sq h hneg
    linarith
  · left
    have h1 : 1 < l := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg hpos (sub_nonneg.mpr hc)]
    linarith

/-- **THE CANONICAL SHEET.**  The configuration has a frame with each scaled reading of a
pair less than `-1`: in the notation of CF9, `Pₖ > 1` and `Qₖ > 1` for `k = 1, 2, 3`. -/
def IsCanonicalSheet (h1 h2 h3 y1 y2 y3 : Fin 3 → ℝ) : Prop :=
  ∃ fr : Frame h1 h2 h3 y1 y2 y3, fr.l1 < -1 ∧ fr.l2 < -1 ∧ fr.l3 < -1 ∧ fr.m1 < -1 ∧
    fr.m2 < -1 ∧ fr.m3 < -1

/-- **THE NINE SHEETS OF A FRAME (CF17, Theorem L9 without the canonical sheet).**  The six
atoms of a frame have a Parseval identity with weights `0 < sᵢ < 1` on the heavy atoms and
`rⱼ > 0` on the light atoms, and `|hᵢ| > 1`.  Then the frame is on the canonical sheet, or
the weight sum is above one. -/
theorem Frame.canonical_or_one_lt {h1 h2 h3 y1 y2 y3 : Fin 3 → ℝ}
    (fr : Frame h1 h2 h3 y1 y2 y3) {s1 s2 s3 r1 r2 r3 : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hs3 : 0 < s3) (hs1' : s1 < 1) (hs2' : s2 < 1) (hs3' : s3 < 1) (hr1 : 0 < r1)
    (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix y1
      + r2 • atomMatrix y2 + r3 • atomMatrix y3 = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3) :
    (fr.l1 < -1 ∧ fr.l2 < -1 ∧ fr.l3 < -1 ∧ fr.m1 < -1 ∧ fr.m2 < -1 ∧ fr.m3 < -1) ∨
      1 < s1 + s2 + s3 + r1 + r2 + r3 := by
  have hpiv := fr.isPivot hs1' hs2' hs3' hr1 hr2 hr3 hpars
  have hpsd : (1 - s1 • atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3).PosSemidef := by
    have e : 1 - s1 • atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3
        = r1 • atomMatrix y1 + r2 • atomMatrix y2 + r3 • atomMatrix y3 := by
      rw [← hpars]
      abel
    rw [e]
    exact (((posSemidef_atomMatrix y1).smul hr1.le).add
      ((posSemidef_atomMatrix y2).smul hr2.le)).add ((posSemidef_atomMatrix y3).smul hr3.le)
  have hcone := heavy_cone fr.hFN fr.hsym fr.hdet rfl hs1.le hs2.le hs3.le hs1' hs2' hs3' hh1
    hh2 hh3 (Frame.pos_of_scale fr.hκ1) (Frame.pos_of_scale fr.hκ2)
    (Frame.pos_of_scale fr.hκ3) hpsd
  have hl := fr.l_prod_neg hcone
  have hm := fr.m_prod_neg
  have hA : 0 < (1 + 2 * (-(1 + fr.l1) / 2)) * (1 + 2 * (-(1 + fr.l2) / 2))
      * (1 + 2 * (-(1 + fr.l3) / 2)) := by
    have e : (1 + 2 * (-(1 + fr.l1) / 2)) * (1 + 2 * (-(1 + fr.l2) / 2))
        * (1 + 2 * (-(1 + fr.l3) / 2)) = -(fr.l1 * fr.l2 * fr.l3) := by ring
    rw [e]
    linarith
  have hB : 0 < (1 + 2 * (-(1 + fr.m1) / 2)) * (1 + 2 * (-(1 + fr.m2) / 2))
      * (1 + 2 * (-(1 + fr.m3) / 2)) := by
    have e : (1 + 2 * (-(1 + fr.m1) / 2)) * (1 + 2 * (-(1 + fr.m2) / 2))
        * (1 + 2 * (-(1 + fr.m3) / 2)) = -(fr.m1 * fr.m2 * fr.m3) := by ring
    rw [e]
    linarith
  have w1 : heavyWeight fr.lam1 ((1 - s1) * (1 - h1 ⬝ᵥ (fr.N *ᵥ h1)))⁻¹ = s1 :=
    Frame.heavyWeight_frame fr.hκ1
  have w2 : heavyWeight fr.lam2 ((1 - s2) * (1 - h2 ⬝ᵥ (fr.N *ᵥ h2)))⁻¹ = s2 :=
    Frame.heavyWeight_frame fr.hκ2
  have w3 : heavyWeight fr.lam3 ((1 - s3) * (1 - h3 ⬝ᵥ (fr.N *ᵥ h3)))⁻¹ = s3 :=
    Frame.heavyWeight_frame fr.hκ3
  have v1 : lightWeight fr.nu1 (r1 * (-1 - y1 ⬝ᵥ (fr.N *ᵥ y1)))⁻¹ = r1 :=
    Frame.lightWeight_frame fr.hμ1
  have v2 : lightWeight fr.nu2 (r2 * (-1 - y2 ⬝ᵥ (fr.N *ᵥ y2)))⁻¹ = r2 :=
    Frame.lightWeight_frame fr.hμ2
  have v3 : lightWeight fr.nu3 (r3 * (-1 - y3 ⬝ᵥ (fr.N *ᵥ y3)))⁻¹ = r3 :=
    Frame.lightWeight_frame fr.hμ3
  rcases hpiv.canonical_or_one_lt (coord_cases fr.one_lt_l1_sq) (coord_cases fr.one_lt_l2_sq)
    (coord_cases fr.one_lt_l3_sq) (coord_cases fr.one_lt_m1_sq) (coord_cases fr.one_lt_m2_sq)
    (coord_cases fr.one_lt_m3_sq) hA hB (by rw [w1]; exact hs1.le) (by rw [w2]; exact hs2.le)
    (by rw [w3]; exact hs3.le) (by rw [v1]; exact hr1.le) (by rw [v2]; exact hr2.le)
    (by rw [v3]; exact hr3.le) with ⟨a1, a2, a3, b1, b2, b3⟩ | hW
  · left
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · right
    rw [w1, w2, w3, v1, v2, v3] at hW
    exact hW

/-! ## The readings of a family of light atoms -/

/-- **THE READINGS OF A LIGHT9 CONFIGURATION WITH NO GAUGE.**  The symmetric inverse `N` of the
gap of the heavy atoms, the positive numbers `βᵢ`, the root step of the heavy pairs, and for
each light atom `xs j` the squares `βᵢ τⱼ` of the cross readings, `τⱼ > 0`, and the reverse
Cauchy-Schwarz inequality.  Each statement on the light atoms holds for each index: a
permutation of the light atoms keeps the structure. -/
structure IsBase (h1 h2 h3 : Fin 3 → ℝ) (xs : Fin 3 → Fin 3 → ℝ)
    (N : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  hFN : lightTripleGap h1 h2 h3 * N = 1
  hNF : N * lightTripleGap h1 h2 h3 = 1
  hsym : Nᵀ = N
  hdet : (lightTripleGap h1 h2 h3).det < 0
  hdetN : N.det < 0
  hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0
  hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1)
  hβ2 : 0 < 1 - h2 ⬝ᵥ (N *ᵥ h2)
  hβ3 : 0 < 1 - h3 ⬝ᵥ (N *ᵥ h3)
  root12 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2
  root13 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2
  root23 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2
  sq1 : ∀ j, (h1 ⬝ᵥ (N *ᵥ xs j)) ^ 2
    = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j))
  sq2 : ∀ j, (h2 ⬝ᵥ (N *ᵥ xs j)) ^ 2
    = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j))
  sq3 : ∀ j, (h3 ⬝ᵥ (N *ᵥ xs j)) ^ 2
    = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j))
  hτ : ∀ j, 0 < -1 - xs j ⬝ᵥ (N *ᵥ xs j)
  rev : ∀ j k, xs j ⬝ᵥ (N *ᵥ xs j) * (xs k ⬝ᵥ (N *ᵥ xs k)) ≤ (xs j ⬝ᵥ (N *ᵥ xs k)) ^ 2

/-- **The readings exist.**  The heavy atoms are a basis with `|hᵢ| > 1` and positive pair
gaps, the nine triples of two heavy atoms and one light atom are tight, and the gap of the
heavy atoms is not positive semidefinite. -/
theorem exists_base {h1 h2 h3 : Fin 3 → ℝ} {xs : Fin 3 → Fin 3 → ℝ} (hh1 : 1 < h1 ⬝ᵥ h1)
    (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3) (hx : ∀ j, xs j ≠ 0)
    (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0)
    (t12 : ∀ j, IsTightGap (lightTripleGap h1 h2 (xs j)))
    (t13 : ∀ j, IsTightGap (lightTripleGap h1 h3 (xs j)))
    (t23 : ∀ j, IsTightGap (lightTripleGap h2 h3 (xs j)))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (Δ12 : 0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2)
    (Δ13 : 0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2)
    (Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ, IsBase h1 h2 h3 xs N := by
  obtain ⟨N, hFN, hNF, hsym, hdet, hdetN⟩ := exists_inverse_gap (t12 0) (t13 0) (t23 0) hH
  have hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) :=
    beta_pos_of hFN hdet (u := h2) (v := h3) (by simp only [lightTripleGap]; abel) Δ23
  have hβ2 : 0 < 1 - h2 ⬝ᵥ (N *ᵥ h2) :=
    beta_pos_of hFN hdet (u := h1) (v := h3) (by simp only [lightTripleGap]; abel) Δ13
  have hβ3 : 0 < 1 - h3 ⬝ᵥ (N *ᵥ h3) :=
    beta_pos_of hFN hdet (u := h1) (v := h2) (by simp only [lightTripleGap]; abel) Δ12
  have root12 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2 :=
    root_of hFN hsym hdet (g := h3) (by simp only [lightTripleGap]; abel) hh3
  have root13 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2 :=
    root_of hFN hsym hdet (g := h2) (by simp only [lightTripleGap]; abel) hh2
  have root23 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2 :=
    root_of hFN hsym hdet (g := h1) (by simp only [lightTripleGap]; abel) hh1
  have sq1 : ∀ j, (h1 ⬝ᵥ (N *ᵥ xs j)) ^ 2
      = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j)) := fun j =>
    reading_sq_of hFN hsym hdet (by rw [gap_replace_first]; exact (t23 j).2)
  have sq2 : ∀ j, (h2 ⬝ᵥ (N *ᵥ xs j)) ^ 2
      = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j)) := fun j =>
    reading_sq_of hFN hsym hdet (by rw [gap_replace_second]; exact (t13 j).2)
  have sq3 : ∀ j, (h3 ⬝ᵥ (N *ᵥ xs j)) ^ 2
      = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j)) := fun j =>
    reading_sq_of hFN hsym hdet (by rw [gap_replace_third]; exact (t12 j).2)
  exact ⟨N, hFN, hNF, hsym, hdet, hdetN, hbasis, hβ1, hβ2, hβ3, root12, root13, root23, sq1,
    sq2, sq3, fun j => tau_pos_of hFN hbasis (hx j) hβ1 (sq1 j) (sq2 j) (sq3 j),
    fun j k => reading_sq_ge hFN hsym hdet (cross_form_nonneg (t12 j).1 (xs k))⟩

/-- **THE FRAME OF A FAMILY OF LIGHT ATOMS (CF9, step 2b).**  No two light atoms are parallel.
Then a permutation of the light atoms has a frame: each light atom is the partner of one
heavy atom. -/
theorem IsBase.exists_frame {h1 h2 h3 : Fin 3 → ℝ} {xs : Fin 3 → Fin 3 → ℝ}
    {N : Matrix (Fin 3) (Fin 3) ℝ} (b : IsBase h1 h2 h3 xs N)
    (hpar : ∀ j k, j ≠ k → ∀ ρ : ℝ, xs k ≠ ρ • xs j) :
    ∃ σ : Equiv.Perm (Fin 3), Nonempty (Frame h1 h2 h3 (xs (σ 0)) (xs (σ 1)) (xs (σ 2))) := by
  have hne : ∀ {p : Fin 3 → ℝ} {β : ℝ}, 0 < β → ∀ j,
      (p ⬝ᵥ (N *ᵥ xs j)) ^ 2 = β * (-1 - xs j ⬝ᵥ (N *ᵥ xs j)) → p ⬝ᵥ (N *ᵥ xs j) ≠ 0 := by
    intro p β hβ j e h0
    rw [h0] at e
    nlinarith [mul_pos hβ (b.hτ j)]
  obtain ⟨σ, hm⟩ := exists_matching (fun j => h1 ⬝ᵥ (N *ᵥ xs j))
    (fun j => h2 ⬝ᵥ (N *ᵥ xs j)) (fun j => h3 ⬝ᵥ (N *ᵥ xs j))
    (fun j => hne b.hβ1 j (b.sq1 j)) (fun j => hne b.hβ2 j (b.sq2 j))
    (fun j => hne b.hβ3 j (b.sq3 j)) (fun j k hjk hc => by
      obtain ⟨ρ, hρ⟩ := parallel_of_same_class b.hFN b.hbasis b.hβ1 (b.hτ j) (b.sq1 j)
        (b.sq2 j) (b.sq3 j) (b.sq1 k) (b.sq2 k) (b.sq3 k) hc.1 hc.2
      exact hpar j k hjk ρ hρ)
  exact ⟨σ, frame_of_matched b.hFN b.hNF b.hsym b.hdet b.hdetN b.hbasis b.hβ1 b.hβ2 b.hβ3
    (b.hτ _) (b.hτ _) (b.hτ _) (b.sq1 _) (b.sq1 _) (b.sq1 _) (b.sq2 _) (b.sq2 _) (b.sq2 _)
    (b.sq3 _) (b.sq3 _) (b.sq3 _) b.root12 b.root13 b.root23 (b.rev _ _) (b.rev _ _)
    (b.rev _ _) hm⟩

/-! ## The theorem of the nine sheets: explicit heavy atoms and a family of light atoms -/

/-- **LEMMA P FOR THE THREE PAIRS OF HEAVY ATOMS.**  The nine triples of two heavy atoms and
one light atom are tight, the six atoms have a Parseval identity with `s₂ < 1` and `s₃ < 1`,
`|h₁| > 1` and `|h₂| > 1`, and no nonzero quadric is zero at the six atoms.  Then the three
pair gaps of the heavy atoms are positive (`Gtz.Light9.pairGap_pos_of_parseval`). -/
theorem pairGaps_of_family {h1 h2 h3 : Fin 3 → ℝ} {xs : Fin 3 → Fin 3 → ℝ} {s1 s2 s3 : ℝ}
    {rs : Fin 3 → ℝ} (hs2' : s2 < 1) (hs3' : s3 < 1)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3
      + ∑ j, rs j • atomMatrix (xs j) = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2)
    (t12 : ∀ j, IsTightGap (lightTripleGap h1 h2 (xs j)))
    (t13 : ∀ j, IsTightGap (lightTripleGap h1 h3 (xs j)))
    (t23 : ∀ j, IsTightGap (lightTripleGap h2 h3 (xs j)))
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → (∀ j, xs j ⬝ᵥ (S *ᵥ xs j) = 0) → S = 0) :
    0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2 ∧
      0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2 ∧
      0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2 := by
  have hpars3 : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3
      + rs 0 • atomMatrix (xs 0) + rs 1 • atomMatrix (xs 1) + rs 2 • atomMatrix (xs 2) = 1 := by
    rw [← hpars, Fin.sum_univ_three]
    abel
  have hpars13 : s1 • atomMatrix h1 + s3 • atomMatrix h3 + s2 • atomMatrix h2
      + rs 0 • atomMatrix (xs 0) + rs 1 • atomMatrix (xs 1) + rs 2 • atomMatrix (xs 2) = 1 := by
    rw [← hpars3]
    abel
  have hpars23 : s2 • atomMatrix h2 + s3 • atomMatrix h3 + s1 • atomMatrix h1
      + rs 0 • atomMatrix (xs 0) + rs 1 • atomMatrix (xs 1) + rs 2 • atomMatrix (xs 2) = 1 := by
    rw [← hpars3]
    abel
  refine ⟨?_, ?_, ?_⟩
  · exact pairGap_pos_of_parseval hh1 (t12 0) (t12 1) (t12 2) hpars3 hs2'
      (fun S hS q1 q2 q3 p0 p1 p2 => hquad S hS q1 q2 q3 (fun j => by
        fin_cases j
        exacts [p0, p1, p2]))
  · exact pairGap_pos_of_parseval hh1 (t13 0) (t13 1) (t13 2) hpars13 hs3'
      (fun S hS q1 q3 q2 p0 p1 p2 => hquad S hS q1 q2 q3 (fun j => by
        fin_cases j
        exacts [p0, p1, p2]))
  · exact pairGap_pos_of_parseval hh2 (t23 0) (t23 1) (t23 2) hpars23 hs3'
      (fun S hS q2 q3 q1 p0 p1 p2 => hquad S hS q1 q2 q3 (fun j => by
        fin_cases j
        exacts [p0, p1, p2]))

/-- **THE PAIR LAW ON THE NINE SHEETS, THE FORM WITH A BASIS.**  The heavy atoms `h₁, h₂, h₃`
are a basis with `|hᵢ| > 1`, the light atoms `xs j` are not zero, and no two of them are
parallel.  The nine triples of two heavy atoms and one light atom are tight, the gap of the
heavy atoms is not positive semidefinite, and no nonzero quadric is zero at the six atoms.
The six atoms have a Parseval identity with weights `0 < sᵢ < 1` and `rs j > 0`.  Then a
permutation of the light atoms puts the configuration on the canonical sheet, or the weight
sum is above one.  No hypothesis on a matching triple or on the light triple is necessary.
Real-only. -/
theorem canonical_or_one_lt_of_basis {h1 h2 h3 : Fin 3 → ℝ} {xs : Fin 3 → Fin 3 → ℝ}
    {s1 s2 s3 : ℝ} {rs : Fin 3 → ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3)
    (hs1' : s1 < 1) (hs2' : s2 < 1) (hs3' : s3 < 1) (hr : ∀ j, 0 < rs j)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3
      + ∑ j, rs j • atomMatrix (xs j) = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3) (hx : ∀ j, xs j ≠ 0)
    (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0)
    (t12 : ∀ j, IsTightGap (lightTripleGap h1 h2 (xs j)))
    (t13 : ∀ j, IsTightGap (lightTripleGap h1 h3 (xs j)))
    (t23 : ∀ j, IsTightGap (lightTripleGap h2 h3 (xs j)))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → (∀ j, xs j ⬝ᵥ (S *ᵥ xs j) = 0) → S = 0)
    (hpar : ∀ j k, j ≠ k → ∀ ρ : ℝ, xs k ≠ ρ • xs j) :
    (∃ σ : Equiv.Perm (Fin 3), IsCanonicalSheet h1 h2 h3 (xs (σ 0)) (xs (σ 1)) (xs (σ 2))) ∨
      1 < s1 + s2 + s3 + ∑ j, rs j := by
  -- Lemma P: the three pair gaps of the heavy atoms
  obtain ⟨Δ12, Δ13, Δ23⟩ := pairGaps_of_family hs2' hs3' hpars hh1 hh2 t12 t13 t23 hquad
  -- the readings, the partners and the frame
  obtain ⟨N, b⟩ := exists_base hh1 hh2 hh3 hx hbasis t12 t13 t23 hH Δ12 Δ13 Δ23
  obtain ⟨σ, ⟨fr⟩⟩ := b.exists_frame hpar
  have hsum : ∑ j, rs (σ j) = ∑ j, rs j := Equiv.sum_comp σ rs
  have hsumA : ∑ j, rs (σ j) • atomMatrix (xs (σ j)) = ∑ j, rs j • atomMatrix (xs j) :=
    Equiv.sum_comp σ (fun j => rs j • atomMatrix (xs j))
  rw [Fin.sum_univ_three] at hsum hsumA
  have hparsσ : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3
      + rs (σ 0) • atomMatrix (xs (σ 0)) + rs (σ 1) • atomMatrix (xs (σ 1))
      + rs (σ 2) • atomMatrix (xs (σ 2)) = 1 := by
    rw [← hpars, ← hsumA]
    abel
  rcases fr.canonical_or_one_lt hs1 hs2 hs3 hs1' hs2' hs3' (hr _) (hr _) (hr _) hparsσ hh1 hh2
    hh3 with hcan | hW
  · exact Or.inl ⟨σ, fr, hcan⟩
  · right
    linarith

/-! ## Lemma A with the pair gaps of Lemma P: the heavy atoms are a basis -/

/-- The normal `h₂ × h₃` of a coplanar heavy triple is an eigenvector of the gap `F` of the
heavy atoms and of its inverse `N`, with the eigenvalue `-1`. -/
theorem coplanar_normal {h1 h2 h3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hNF : N * lightTripleGap h1 h2 h3 = 1) (hdep : h1 ⬝ᵥ (h2 ⨯₃ h3) = 0) :
    lightTripleGap h1 h2 h3 *ᵥ (h2 ⨯₃ h3) = -(h2 ⨯₃ h3) ∧
      N *ᵥ (h2 ⨯₃ h3) = -(h2 ⨯₃ h3) := by
  have hn2 : h2 ⬝ᵥ (h2 ⨯₃ h3) = 0 := dot_self_cross h2 h3
  have hn3 : h3 ⬝ᵥ (h2 ⨯₃ h3) = 0 := dot_cross_self h2 h3
  have hFn : lightTripleGap h1 h2 h3 *ᵥ (h2 ⨯₃ h3) = -(h2 ⨯₃ h3) := by
    rw [lightTripleGap, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, atomMatrix, atomMatrix,
      atomMatrix, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, hdep, hn2, hn3]
    simp
  refine ⟨hFn, ?_⟩
  have h := congrArg (fun v => N *ᵥ v) hFn
  simp only [mulVec_mulVec, hNF, one_mulVec, mulVec_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- A vector with zero readings at `h₂` and `h₃` is a multiple of the normal `h₂ × h₃` of a
coplanar heavy triple. -/
theorem coplanar_span {h1 h2 h3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hFN : lightTripleGap h1 h2 h3 * N = 1)
    (hFn : lightTripleGap h1 h2 h3 *ᵥ (h2 ⨯₃ h3) = -(h2 ⨯₃ h3)) (c23 : h2 ⨯₃ h3 ≠ 0)
    (d : Fin 3 → ℝ) (e2 : h2 ⬝ᵥ (N *ᵥ d) = 0) (e3 : h3 ⬝ᵥ (N *ᵥ d) = 0) :
    ∃ c : ℝ, d = c • (h2 ⨯₃ h3) := by
  have hNd := eq_smul_cross_of_orthogonal c23 (m := N *ᵥ d)
    (by rw [dotProduct_comm]; exact e2) (by rw [dotProduct_comm]; exact e3)
  refine ⟨-((N *ᵥ d) ⬝ᵥ (h2 ⨯₃ h3) / ((h2 ⨯₃ h3) ⬝ᵥ (h2 ⨯₃ h3))), ?_⟩
  have h := congrArg (fun v => lightTripleGap h1 h2 h3 *ᵥ v) hNd
  simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_smul, hFn] at h
  rw [neg_smul, ← smul_neg]
  exact h

/-- The number `τ = -1 - xᵀ N x` of a light atom with `|x| > 1` is positive, if the heavy
atoms are in one plane with the normal `n`. -/
theorem coplanar_tau_pos {h2 h3 n x : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hNn : N *ᵥ n = -n)
    (hspan : ∀ d : Fin 3 → ℝ, h2 ⬝ᵥ (N *ᵥ d) = 0 → h3 ⬝ᵥ (N *ᵥ d) = 0 → ∃ c : ℝ, d = c • n)
    {β1 β2 β3 a1 : ℝ} (hx : 1 < x ⬝ᵥ x) (hβ1 : 0 < β1)
    (e1 : a1 ^ 2 = β1 * (-1 - x ⬝ᵥ (N *ᵥ x)))
    (e2 : (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * (-1 - x ⬝ᵥ (N *ᵥ x)))
    (e3 : (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * (-1 - x ⬝ᵥ (N *ᵥ x))) :
    0 < -1 - x ⬝ᵥ (N *ᵥ x) := by
  have hnn : 0 ≤ -1 - x ⬝ᵥ (N *ᵥ x) := by
    by_contra hc
    push Not at hc
    linarith [sq_nonneg a1, mul_pos hβ1 (neg_pos.mpr hc)]
  rcases hnn.lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    rw [← hzero, mul_zero] at e2 e3
    have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
    have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
    obtain ⟨c, hc⟩ := hspan x z2 z3
    have hNx : N *ᵥ x = -x := by
      have e : N *ᵥ (c • n) = -(c • n) := by
        rw [mulVec_smul, hNn, smul_neg]
      rw [← hc] at e
      exact e
    have hxN : x ⬝ᵥ (N *ᵥ x) = -(x ⬝ᵥ x) := by
      rw [hNx, dotProduct_neg]
    linarith

/-- A coplanar heavy triple with three nonzero cross products has a null combination with
three nonzero coefficients. -/
theorem null_comb_ne {h1 h2 h3 : Fin 3 → ℝ} (hdep : h1 ⬝ᵥ (h2 ⨯₃ h3) = 0)
    (c12 : h1 ⨯₃ h2 ≠ 0) (c13 : h1 ⨯₃ h3 ≠ 0) (c23 : h2 ⨯₃ h3 ≠ 0) :
    ∃ v1 v2 v3 : ℝ, v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v1 • h1 + v2 • h2 + v3 • h3 = 0 := by
  obtain ⟨v1, v2, v3, hv, hcomb⟩ := exists_null_comb hdep
  have hv1 : v1 ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hcomb
    obtain ⟨e2, e3⟩ := comb_eq_zero_of_cross_ne c23 hcomb
    rcases hv with h | h | h
    · exact h rfl
    · exact h e2
    · exact h e3
  have hv2 : v2 ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hcomb
    obtain ⟨e1, e3⟩ := comb_eq_zero_of_cross_ne c13 hcomb
    rcases hv with h | h | h
    · exact h e1
    · exact h rfl
    · exact h e3
  have hv3 : v3 ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hcomb
    obtain ⟨e1, e2⟩ := comb_eq_zero_of_cross_ne c12 hcomb
    rcases hv with h | h | h
    · exact h e1
    · exact h e2
    · exact h rfl
  exact ⟨v1, v2, v3, hv1, hv2, hv3, hcomb⟩

/-- A light atom `x` of a configuration with a coplanar heavy triple is a combination of the
light atom `x₁` and the normal `n`: the reading triples of `x` and `x₁` are parallel
(`Gtz.Light9.parallel_of_sign_classes`). -/
theorem coplanar_light {h1 h2 h3 n x1 x : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hspan : ∀ d : Fin 3 → ℝ, h2 ⬝ᵥ (N *ᵥ d) = 0 → h3 ⬝ᵥ (N *ᵥ d) = 0 → ∃ c : ℝ, d = c • n)
    {v1 v2 v3 : ℝ} (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hv3 : v3 ≠ 0)
    (hvx : ∀ z : Fin 3 → ℝ, v1 * (h1 ⬝ᵥ (N *ᵥ z)) + v2 * (h2 ⬝ᵥ (N *ᵥ z))
      + v3 * (h3 ⬝ᵥ (N *ᵥ z)) = 0)
    {β1 β2 β3 τ1 τ : ℝ} (hβ1 : 0 < β1) (hβ2 : 0 < β2) (hβ3 : 0 < β3) (hτ1 : 0 < τ1)
    (hτ : 0 < τ) (n11 : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β1 * τ1)
    (n21 : (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β2 * τ1) (n31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β3 * τ1)
    (e1 : (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ) (e2 : (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ)
    (e3 : (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ) : ∃ ρ c : ℝ, x = ρ • x1 + c • n := by
  have hna1 : h1 ⬝ᵥ (N *ᵥ x1) ≠ 0 := by
    intro h0
    rw [h0] at n11
    nlinarith [mul_pos hβ1 hτ1]
  obtain ⟨p2, p3⟩ := parallel_of_sign_classes hv1 hv2 hv3 hβ1 hβ2 hβ3 hτ1 hτ n11 n21 n31 e1
    e2 e3 (hvx x1) (hvx x)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = h1 ⬝ᵥ (N *ᵥ x) / (h1 ⬝ᵥ (N *ᵥ x1)) := ⟨_, rfl⟩
  have hρ1 : ρ * (h1 ⬝ᵥ (N *ᵥ x1)) = h1 ⬝ᵥ (N *ᵥ x) := by
    rw [hρ]
    field_simp
  have r2 : h2 ⬝ᵥ (N *ᵥ (x - ρ • x1)) = 0 := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e : (h2 ⬝ᵥ (N *ᵥ x) - ρ * (h2 ⬝ᵥ (N *ᵥ x1))) * (h1 ⬝ᵥ (N *ᵥ x1)) = 0 := by
      linear_combination p2 - (h2 ⬝ᵥ (N *ᵥ x1)) * hρ1
    exact (mul_eq_zero.mp e).resolve_right hna1
  have r3 : h3 ⬝ᵥ (N *ᵥ (x - ρ • x1)) = 0 := by
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e : (h3 ⬝ᵥ (N *ᵥ x) - ρ * (h3 ⬝ᵥ (N *ᵥ x1))) * (h1 ⬝ᵥ (N *ᵥ x1)) = 0 := by
      linear_combination p3 - (h3 ⬝ᵥ (N *ᵥ x1)) * hρ1
    exact (mul_eq_zero.mp e).resolve_right hna1
  obtain ⟨c, hc⟩ := hspan _ r2 r3
  exact ⟨ρ, c, by rw [← hc]; abel⟩

/-- **LEMMA A FOR LIGHT9 ALONE (VF1, section 4.4, with the pair gaps of Lemma P).**  The nine
triples of two heavy atoms and one light atom are tight, the gap of the heavy atoms is not
positive semidefinite, the three pair gaps of the heavy atoms are positive, each atom has a
square norm above one, and no nonzero quadric is zero at the six atoms.  Then the heavy
atoms are a basis.

The proof is the proof of `Gtz.Light9.exists_common_quadric_of_coplanar`: if the heavy atoms
are in one plane with the normal `n`, the three light atoms are combinations of one light
atom and `n`, they are in one plane with a normal `l`, and the quadric `n lᵀ + l nᵀ` is
zero at the six atoms.  The kernel lemma takes its pair gaps from two matching triples, and
this form takes them as hypotheses. -/
theorem basis_of_light9 {h1 h2 h3 : Fin 3 → ℝ} {xs : Fin 3 → Fin 3 → ℝ} (hh1 : 1 < h1 ⬝ᵥ h1)
    (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3) (hxx : ∀ j, 1 < xs j ⬝ᵥ xs j)
    (t12 : ∀ j, IsTightGap (lightTripleGap h1 h2 (xs j)))
    (t13 : ∀ j, IsTightGap (lightTripleGap h1 h3 (xs j)))
    (t23 : ∀ j, IsTightGap (lightTripleGap h2 h3 (xs j)))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (Δ12 : 0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2)
    (Δ13 : 0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2)
    (Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → (∀ j, xs j ⬝ᵥ (S *ᵥ xs j) = 0) → S = 0) :
    h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0 := by
  intro hdep
  obtain ⟨N, hFN, hNF, hsym, hdet, -⟩ := exists_inverse_gap (t12 0) (t13 0) (t23 0) hH
  have c23 := cross_ne_zero_of_pairGap hh2 hh3 Δ23
  have c12 := cross_ne_zero_of_pairGap hh1 hh2 Δ12
  have c13 := cross_ne_zero_of_pairGap hh1 hh3 Δ13
  obtain ⟨hFn, hNn⟩ := coplanar_normal hNF hdep
  have hspan := coplanar_span hFN hFn c23
  have hn2 : h2 ⬝ᵥ (h2 ⨯₃ h3) = 0 := dot_self_cross h2 h3
  have hn3 : h3 ⬝ᵥ (h2 ⨯₃ h3) = 0 := dot_cross_self h2 h3
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = h2 ⨯₃ h3 := ⟨_, rfl⟩
  rw [← hn] at hNn hspan hdep hn2 hn3 c23
  -- the readings
  have hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) :=
    beta_pos_of hFN hdet (u := h2) (v := h3) (by simp only [lightTripleGap]; abel) Δ23
  have hβ2 : 0 < 1 - h2 ⬝ᵥ (N *ᵥ h2) :=
    beta_pos_of hFN hdet (u := h1) (v := h3) (by simp only [lightTripleGap]; abel) Δ13
  have hβ3 : 0 < 1 - h3 ⬝ᵥ (N *ᵥ h3) :=
    beta_pos_of hFN hdet (u := h1) (v := h2) (by simp only [lightTripleGap]; abel) Δ12
  have sq1 : ∀ j, (h1 ⬝ᵥ (N *ᵥ xs j)) ^ 2
      = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j)) := fun j =>
    reading_sq_of hFN hsym hdet (by rw [gap_replace_first]; exact (t23 j).2)
  have sq2 : ∀ j, (h2 ⬝ᵥ (N *ᵥ xs j)) ^ 2
      = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j)) := fun j =>
    reading_sq_of hFN hsym hdet (by rw [gap_replace_second]; exact (t13 j).2)
  have sq3 : ∀ j, (h3 ⬝ᵥ (N *ᵥ xs j)) ^ 2
      = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - xs j ⬝ᵥ (N *ᵥ xs j)) := fun j =>
    reading_sq_of hFN hsym hdet (by rw [gap_replace_third]; exact (t12 j).2)
  have hτ : ∀ j, 0 < -1 - xs j ⬝ᵥ (N *ᵥ xs j) := fun j =>
    coplanar_tau_pos hNn hspan (hxx j) hβ1 (sq1 j) (sq2 j) (sq3 j)
  -- a null combination of the heavy atoms
  obtain ⟨v1, v2, v3, hv1, hv2, hv3, hcomb⟩ := null_comb_ne (by rw [← hn]; exact hdep)
    c12 c13 (by rw [← hn]; exact c23)
  have hvx : ∀ z : Fin 3 → ℝ, v1 * (h1 ⬝ᵥ (N *ᵥ z)) + v2 * (h2 ⬝ᵥ (N *ᵥ z))
      + v3 * (h3 ⬝ᵥ (N *ᵥ z)) = 0 := by
    intro z
    have h := congrArg (fun w => w ⬝ᵥ (N *ᵥ z)) hcomb
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
    exact h
  -- the light atoms are in one plane
  obtain ⟨ρ2, γ2, hx2⟩ := coplanar_light hspan hv1 hv2 hv3 hvx hβ1 hβ2 hβ3 (hτ 0) (hτ 1)
    (sq1 0) (sq2 0) (sq3 0) (sq1 1) (sq2 1) (sq3 1)
  obtain ⟨ρ3, γ3, hx3⟩ := coplanar_light hspan hv1 hv2 hv3 hvx hβ1 hβ2 hβ3 (hτ 0) (hτ 2)
    (sq1 0) (sq2 0) (sq3 0) (sq1 2) (sq2 2) (sq3 2)
  have htriple : xs 0 ⬝ᵥ (xs 1 ⨯₃ xs 2) = 0 := by
    rw [hx2, hx3]
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
    ring
  rw [triple_product_eq_det] at htriple
  obtain ⟨l, hl0, hl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htriple
  have hl1 : xs 0 ⬝ᵥ l = 0 := by
    have h := congrFun hl 0
    simpa [mulVec] using h
  have hl2 : xs 1 ⬝ᵥ l = 0 := by
    have h := congrFun hl 1
    simpa [mulVec] using h
  have hl3 : xs 2 ⬝ᵥ l = 0 := by
    have h := congrFun hl 2
    simpa [mulVec] using h
  -- the common quadric
  have hS := hquad (vecMulVec n l + vecMulVec l n)
    (by rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm])
    (by rw [quad_rank_two, dotProduct_comm n h1, hdep]; ring)
    (by rw [quad_rank_two, dotProduct_comm n h2, hn2]; ring)
    (by rw [quad_rank_two, dotProduct_comm n h3, hn3]; ring)
    (fun j => by
      fin_cases j
      · show xs 0 ⬝ᵥ ((vecMulVec n l + vecMulVec l n) *ᵥ xs 0) = 0
        rw [quad_rank_two, dotProduct_comm l (xs 0), hl1]
        ring
      · show xs 1 ⬝ᵥ ((vecMulVec n l + vecMulVec l n) *ᵥ xs 1) = 0
        rw [quad_rank_two, dotProduct_comm l (xs 1), hl2]
        ring
      · show xs 2 ⬝ᵥ ((vecMulVec n l + vecMulVec l n) *ᵥ xs 2) = 0
        rw [quad_rank_two, dotProduct_comm l (xs 2), hl3]
        ring)
  have q1 := quad_rank_two n l n
  have q2 := quad_rank_two n l (n + l)
  rw [hS, zero_mulVec, dotProduct_zero] at q1 q2
  have hnn := dot_self_pos c23
  have hll := dot_self_pos hl0
  have hnl : l ⬝ᵥ n = 0 := by
    rcases mul_eq_zero.mp q1.symm with h | h
    · linarith
    · exact h
  rw [dotProduct_add, dotProduct_add, dotProduct_comm n l, hnl] at q2
  nlinarith [mul_pos hnn hll]

/-- **THE PAIR LAW ON THE NINE SHEETS (STAGE 1, the form with a family of light atoms).**  The
heavy atoms `h₁, h₂, h₃` and the light atoms `xs j` have square norms above one.  The nine
triples of two heavy atoms and one light atom are tight, the gap of the heavy atoms is not
positive semidefinite, no nonzero quadric is zero at the six atoms, and no two light atoms
are parallel.  The six atoms have a Parseval identity with weights `0 < sᵢ < 1` and
`rs j > 0`.  Then a permutation of the light atoms puts the configuration on the canonical
sheet, or the weight sum is above one.  The heavy atoms are a basis by Lemma A
(`Gtz.Light9.basis_of_light9`) with the pair gaps of Lemma P.  Real-only. -/
theorem canonical_or_one_lt_of_family {h1 h2 h3 : Fin 3 → ℝ} {xs : Fin 3 → Fin 3 → ℝ}
    {s1 s2 s3 : ℝ} {rs : Fin 3 → ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3)
    (hs1' : s1 < 1) (hs2' : s2 < 1) (hs3' : s3 < 1) (hr : ∀ j, 0 < rs j)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3
      + ∑ j, rs j • atomMatrix (xs j) = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hxx : ∀ j, 1 < xs j ⬝ᵥ xs j)
    (t12 : ∀ j, IsTightGap (lightTripleGap h1 h2 (xs j)))
    (t13 : ∀ j, IsTightGap (lightTripleGap h1 h3 (xs j)))
    (t23 : ∀ j, IsTightGap (lightTripleGap h2 h3 (xs j)))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → (∀ j, xs j ⬝ᵥ (S *ᵥ xs j) = 0) → S = 0)
    (hpar : ∀ j k, j ≠ k → ∀ ρ : ℝ, xs k ≠ ρ • xs j) :
    (∃ σ : Equiv.Perm (Fin 3), IsCanonicalSheet h1 h2 h3 (xs (σ 0)) (xs (σ 1)) (xs (σ 2))) ∨
      1 < s1 + s2 + s3 + ∑ j, rs j := by
  obtain ⟨Δ12, Δ13, Δ23⟩ := pairGaps_of_family hs2' hs3' hpars hh1 hh2 t12 t13 t23 hquad
  have hbasis := basis_of_light9 hh1 hh2 hh3 hxx t12 t13 t23 hH Δ12 Δ13 Δ23 hquad
  have hx : ∀ j, xs j ≠ 0 := fun j h0 => by
    have h := hxx j
    rw [h0, dotProduct_zero] at h
    linarith
  exact canonical_or_one_lt_of_basis hs1 hs2 hs3 hs1' hs2' hs3' hr hpars hh1 hh2 hh3 hx hbasis
    t12 t13 t23 hH hquad hpar

/-- Six atoms with linearly independent atom matrices have no common quadric. -/
theorem no_common_quadric_of_linearIndependent {a : Fin 6 → Fin 3 → ℝ}
    (hindep : LinearIndependent ℝ fun c => atomMatrix (a c)) {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : Sᵀ = S) (hq : ∀ c, a c ⬝ᵥ (S *ᵥ a c) = 0) : S = 0 := by
  by_contra hne
  obtain ⟨stress, hstress0, hstress⟩ := exists_stress_of_commonQuadric a hS hne hq
  exact hstress0 (funext (Fintype.linearIndependent_iff.mp hindep stress hstress))

/-- Six atoms with linearly independent atom matrices have no parallel pair. -/
theorem not_parallel_of_linearIndependent {a : Fin 6 → Fin 3 → ℝ}
    (hindep : LinearIndependent ℝ fun c => atomMatrix (a c)) {c d : Fin 6} (hcd : c ≠ d)
    (ρ : ℝ) : a d ≠ ρ • a c := by
  intro h
  have hsum : ∑ e, (if e = d then (1 : ℝ) else if e = c then -(ρ * ρ) else 0)
      • atomMatrix (a e) = 0 := by
    rw [Fintype.sum_eq_add c d hcd (fun e he => by simp [he.1, he.2])]
    have e1 : (if c = d then (1 : ℝ) else if c = c then -(ρ * ρ) else 0) = -(ρ * ρ) := by
      simp [hcd]
    have e2 : (if d = d then (1 : ℝ) else if d = c then -(ρ * ρ) else 0) = 1 := by simp
    rw [e1, e2, one_smul, h, atomMatrix_smul]
    module
  have hz := Fintype.linearIndependent_iff.mp hindep _ hsum d
  simp at hz

end Light9

open Light9 LightAtom TightFour in
/-- **THE PAIR LAW ON THE NINE SHEETS OF LIGHT9 (STAGE 1, the form with six labels).**  Six
vectors `a 0, …, a 5` of `ℝ³` have the weights `0 < s c < 1` of a Parseval identity
`Σ s c (a c) (a c)ᵀ = 1`, each vector has a square norm above one, and the six atom matrices
are linearly independent.  The heavy atoms are `a 0, a 2, a 3` and the light atoms are
`a 1, a 4, a 5`.  The nine triples of two heavy atoms and one light atom are tight, and the
gap of the three heavy atoms is not positive semidefinite.  Then a permutation of the light
atoms puts the configuration on the canonical sheet (each `Pₖ > 1` and each `Qₖ > 1`), or
the weight sum is above one.

No hypothesis on a matching triple, on the light triple or on a basis is necessary: Lemma P
gives the pair gaps of the heavy atoms, and Lemma A gives the basis.  Real-only. -/
theorem canonical_or_one_lt_of_light9 {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hs1 : ∀ c, s c < 1) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (h123 : IsTightGap (lightTripleGap (a 0) (a 1) (a 2)))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h234 : IsTightGap (lightTripleGap (a 1) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h145 : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h346 : IsTightGap (lightTripleGap (a 2) (a 3) (a 5)))
    (hH : ¬ (lightTripleGap (a 0) (a 2) (a 3)).PosSemidef) :
    (∃ σ : Equiv.Perm (Fin 3), IsCanonicalSheet (a 0) (a 2) (a 3) (![a 1, a 4, a 5] (σ 0))
      (![a 1, a 4, a 5] (σ 1)) (![a 1, a 4, a 5] (σ 2))) ∨ 1 < ∑ c, s c := by
  have hpars' : s 0 • atomMatrix (a 0) + s 2 • atomMatrix (a 2) + s 3 • atomMatrix (a 3)
      + ∑ j, (![s 1, s 4, s 5] : Fin 3 → ℝ) j
        • atomMatrix ((![a 1, a 4, a 5] : Fin 3 → Fin 3 → ℝ) j) = 1 := by
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_six] at hpars
    show s 0 • atomMatrix (a 0) + s 2 • atomMatrix (a 2) + s 3 • atomMatrix (a 3)
      + (s 1 • atomMatrix (a 1) + s 4 • atomMatrix (a 4) + s 5 • atomMatrix (a 5)) = 1
    rw [← hpars]
    abel
  have h := canonical_or_one_lt_of_family (h1 := a 0) (h2 := a 2) (h3 := a 3)
    (xs := ![a 1, a 4, a 5]) (rs := ![s 1, s 4, s 5]) (hs 0) (hs 2) (hs 3) (hs1 0) (hs1 2)
    (hs1 3)
    (fun j => by
      fin_cases j
      exacts [hs 1, hs 4, hs 5])
    hpars' (hheavy 0) (hheavy 2) (hheavy 3)
    (fun j => by
      fin_cases j
      exacts [hheavy 1, hheavy 4, hheavy 5])
    (fun j => by
      fin_cases j
      exacts [isTightGap_of_eq h123 (show lightTripleGap (a 0) (a 1) (a 2)
        = lightTripleGap (a 0) (a 2) (a 1) by simp only [lightTripleGap]; abel), h135, h136])
    (fun j => by
      fin_cases j
      exacts [isTightGap_of_eq h124 (show lightTripleGap (a 0) (a 1) (a 3)
        = lightTripleGap (a 0) (a 3) (a 1) by simp only [lightTripleGap]; abel), h145, h146])
    (fun j => by
      fin_cases j
      exacts [isTightGap_of_eq h234 (show lightTripleGap (a 1) (a 2) (a 3)
        = lightTripleGap (a 2) (a 3) (a 1) by simp only [lightTripleGap]; abel), h345, h346])
    hH
    (fun S hS q0 q2 q3 q => no_common_quadric_of_linearIndependent hindep hS (fun c => by
      fin_cases c
      exacts [q0, q 0, q2, q3, q 1, q 2]))
    (fun j k hjk ρ => by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact not_parallel_of_linearIndependent hindep (c := 1) (d := 4) (by decide) ρ
      · exact not_parallel_of_linearIndependent hindep (c := 1) (d := 5) (by decide) ρ
      · exact not_parallel_of_linearIndependent hindep (c := 4) (d := 1) (by decide) ρ
      · exact absurd rfl hjk
      · exact not_parallel_of_linearIndependent hindep (c := 4) (d := 5) (by decide) ρ
      · exact not_parallel_of_linearIndependent hindep (c := 5) (d := 1) (by decide) ρ
      · exact not_parallel_of_linearIndependent hindep (c := 5) (d := 4) (by decide) ρ
      · exact absurd rfl hjk)
  rcases h with hcan | hW
  · exact Or.inl hcan
  · right
    rw [Fin.sum_univ_three] at hW
    rw [Fin.sum_univ_six]
    have e : (![s 1, s 4, s 5] : Fin 3 → ℝ) 0 + (![s 1, s 4, s 5] : Fin 3 → ℝ) 1
        + (![s 1, s 4, s 5] : Fin 3 → ℝ) 2 = s 1 + s 4 + s 5 := rfl
    rw [e] at hW
    linarith

open Light9 LightAtom TightFour in
/-- **STAGE 1: A LIGHT9 CONFIGURATION WITH A WEIGHT SUM OF ONE AT MOST IS ON THE CANONICAL
SHEET.**  The hypotheses of `Gtz.canonical_or_one_lt_of_light9`, and a weight sum that is not
above one.  Then a permutation of the light atoms puts the configuration on the canonical
sheet.  This is the pair law of CF17 on the nine sheets that are not canonical. -/
theorem isCanonicalSheet_of_light9_of_sum_le_one {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hs1 : ∀ c, s c < 1) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (h123 : IsTightGap (lightTripleGap (a 0) (a 1) (a 2)))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h234 : IsTightGap (lightTripleGap (a 1) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h145 : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h346 : IsTightGap (lightTripleGap (a 2) (a 3) (a 5)))
    (hH : ¬ (lightTripleGap (a 0) (a 2) (a 3)).PosSemidef) (hW : ∑ c, s c ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 3), IsCanonicalSheet (a 0) (a 2) (a 3) (![a 1, a 4, a 5] (σ 0))
      (![a 1, a 4, a 5] (σ 1)) (![a 1, a 4, a 5] (σ 2)) := by
  rcases canonical_or_one_lt_of_light9 hs hs1 hpars hheavy hindep h123 h124 h234 h135 h145
    h345 h136 h146 h346 hH with hcan | hlt
  · exact hcan
  · exact absurd hlt (not_lt.mpr hW)

/-! ## The crux form -/

/-- The atom matrix of a scaled atom of a crux is a multiple of the atom matrix of the
design atom. -/
theorem SixThreeCrux.atomMatrix_cruxScaledAtom (crux : SixThreeCrux) (c : Fin 6) :
    atomMatrix (cruxScaledAtom crux c)
      = (Real.sqrt (crux.design.weight c)
            / Real.sqrt (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
          * (Real.sqrt (crux.design.weight c)
            / Real.sqrt (crux.design.weight c
              + chartObjective (chartPointOfDesign crux.design))))
        • atomMatrix (crux.design.atom c) := by
  rw [cruxScaledAtom, Light9.atomMatrix_smul]

/-- **The six atom matrices of the scaled atoms of a crux are linearly independent,** in each
sequence of six distinct labels.  A crux has no stress
(`Gtz.SixThreeCrux.stress_eq_zero`), and each scaled atom is a positive multiple of its
design atom. -/
theorem SixThreeCrux.linearIndependent_atomMatrix_cruxScaledAtom (crux : SixThreeCrux)
    {b : Fin 6 → Fin 6} (hb : Function.Injective b) :
    LinearIndependent ℝ fun i => atomMatrix (cruxScaledAtom crux (b i)) := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  obtain ⟨K, hK⟩ : ∃ K : Fin 6 → ℝ, ∀ c, K c = Real.sqrt (crux.design.weight c)
      / Real.sqrt (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      * (Real.sqrt (crux.design.weight c)
        / Real.sqrt (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))) :=
    ⟨_, fun _ => rfl⟩
  have hKne : ∀ c, K c ≠ 0 := fun c => by
    have h := div_pos (Real.sqrt_pos.mpr (crux.design.weight_pos c))
      (Real.sqrt_pos.mpr (crux.weight_add_value_pos hdata c))
    rw [hK]
    exact (mul_pos h h).ne'
  obtain ⟨e, he⟩ : ∃ e : Fin 6 ≃ Fin 6, ∀ i, e i = b i :=
    ⟨Equiv.ofBijective b ⟨hb, Finite.injective_iff_surjective.mp hb⟩, fun _ => rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hterm : ∀ i, (g (e.symm (e i)) * K (e i)) • atomMatrix (crux.design.atom (e i))
      = g i • atomMatrix (cruxScaledAtom crux (b i)) := by
    intro i
    rw [Equiv.symm_apply_apply, he i, crux.atomMatrix_cruxScaledAtom, smul_smul, hK]
  have hsum : ∑ c, (g (e.symm c) * K c) • atomMatrix (crux.design.atom c) = 0 := by
    rw [← Equiv.sum_comp e (fun c => (g (e.symm c) * K c) • atomMatrix (crux.design.atom c))]
    exact (Finset.sum_congr rfl fun i _ => hterm i).trans hg
  have hstress := crux.stress_eq_zero (stress := fun c => g (e.symm c) * K c) hsum
  intro i
  have h := congrFun hstress (e i)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_right (hKne _)

/-- A LIGHT9 configuration in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the nine triples `123 124 234 135 145 345 136 146 346` of the labels in the
family.  The heavy labels are `b₁, b₃, b₄`, and the light labels are `b₂, b₅, b₆`. -/
def IsLight9Configuration (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) :
    Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₃} ∈ family ∧ {b₁, b₂, b₄} ∈ family ∧ {b₂, b₃, b₄} ∈ family ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧ {b₃, b₄, b₅} ∈ family ∧
    {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧ {b₃, b₄, b₆} ∈ family

open Light9 LightAtom TightFour in
/-- **STAGE 1, THE CRUX FORM: A CRUX WITH THE NINE TRIPLES OF LIGHT9 IN ITS ARGMAX FAMILY IS ON
THE CANONICAL SHEET.**  If the triple `b₁ b₃ b₄` is in the family, the labels
`b₁, b₂, b₃, b₄` are a tight four-set, against `Gtz.SixThreeCrux.false_of_isTightFourSet`.  If
not, the scaled atoms of the crux have each hypothesis of
`Gtz.isCanonicalSheet_of_light9_of_sum_le_one`, and the weight sum is `1 + 6 v < 1`.  Then
the nine sheets that are not canonical are not possible for a crux.  Real-only. -/
theorem SixThreeCrux.isCanonicalSheet_of_light9_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsLight9Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) :
    ∃ σ : Equiv.Perm (Fin 3), IsCanonicalSheet (cruxScaledAtom crux b₁)
      (cruxScaledAtom crux b₃) (cruxScaledAtom crux b₄)
      (![cruxScaledAtom crux b₂, cruxScaledAtom crux b₅, cruxScaledAtom crux b₆] (σ 0))
      (![cruxScaledAtom crux b₂, cruxScaledAtom crux b₅, cruxScaledAtom crux b₆] (σ 1))
      (![cruxScaledAtom crux b₂, cruxScaledAtom crux b₅, cruxScaledAtom crux b₆] (σ 2)) := by
  obtain ⟨hinj, m123, m124, m234, m135, m145, m345, m136, m146, m346⟩ := hconfig
  have d : ∀ i j : Fin 6, i ≠ j →
      (![b₁, b₂, b₃, b₄, b₅, b₆] : Fin 6 → Fin 6) i ≠ ![b₁, b₂, b₃, b₄, b₅, b₆] j :=
    fun i j h => hinj.ne h
  have d12 : b₁ ≠ b₂ := d 0 1 (by decide)
  have d13 : b₁ ≠ b₃ := d 0 2 (by decide)
  have d14 : b₁ ≠ b₄ := d 0 3 (by decide)
  have d15 : b₁ ≠ b₅ := d 0 4 (by decide)
  have d16 : b₁ ≠ b₆ := d 0 5 (by decide)
  have d23 : b₂ ≠ b₃ := d 1 2 (by decide)
  have d24 : b₂ ≠ b₄ := d 1 3 (by decide)
  have d34 : b₃ ≠ b₄ := d 2 3 (by decide)
  have d35 : b₃ ≠ b₅ := d 2 4 (by decide)
  have d36 : b₃ ≠ b₆ := d 2 5 (by decide)
  have d45 : b₄ ≠ b₅ := d 3 4 (by decide)
  have d46 : b₄ ≠ b₆ := d 3 5 (by decide)
  by_cases hH : ({b₁, b₃, b₄} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact (crux.false_of_isTightFourSet
      ⟨d12, d13, d14, d23, d24, d34, m123, m124, hH, m234⟩).elim
  · obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
    have hvneg := crux.hasNegativeChartValue
    have hpos : ∀ c, 0 < crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) :=
      fun c => crux.weight_add_value_pos hdata c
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
    have hWsum : ∑ i : Fin 6,
        (fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
          + chartObjective (chartPointOfDesign crux.design)) i ≤ 1 := by
      rw [Fin.sum_univ_six]
      exact hW.le.trans (by linarith)
    exact isCanonicalSheet_of_light9_of_sum_le_one
      (a := fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i))
      (s := fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
        + chartObjective (chartPointOfDesign crux.design))
      (fun i => hpos _) (fun i => hlt _) hpars (fun i => crux.one_lt_cruxScaledAtom_dot _)
      (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj)
      (crux.isTightGap_cruxScaledAtom d12 d13 d23 m123)
      (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
      (crux.isTightGap_cruxScaledAtom d23 d24 d34 m234)
      (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
      (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145)
      (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)
      (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136)
      (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146)
      (crux.isTightGap_cruxScaledAtom d34 d36 d46 m346)
      (crux.not_posSemidef_cruxScaledGap_of_notMem d13 d14 d34 hH) hWsum

end Gtz
