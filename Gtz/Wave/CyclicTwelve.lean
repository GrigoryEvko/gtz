/-
# Theorem I: the cyclic class 12.I (agent LA13)

This file gives a kernel proof of Theorem I of agent CI1 (report ci1, sections 1 to 5).

Six vectors of `ℝ³` are at the positions `0, …, 5`, with the indices modulo six.  The twelve
triples `A i = {i, i+1, i+2}` and `B i = {i, i+2, i+3}` are tight: the sum of the three atoms
minus the identity is positive semidefinite and singular
(`Gtz.IsTightGap (Gtz.lightTripleGap ..)`).  The eight missing triples are
`C j = {j, j+1, j+3}` and the two alternating triples `{0, 2, 4}` and `{1, 3, 5}`.

## The theorems

* `Gtz.exists_posSemidef_of_cyclic` (Theorem I): the twelve tight triples give a missing
  triple with a positive semidefinite gap.  There is no other hypothesis.
* `Gtz.SixThreeCrux.false_of_cyclicTwelve_mem_chartArgmaxFamily` (the crux form): no crux
  has the twelve triples of the cyclic class (`Gtz.IsCyclicTwelveConfiguration`) in its argmax
  family, for each injective labelling of the six positions.
* `Gtz.Cyclic12.missingDet`: Theorem I on the determinants, for six explicit vectors.
* `Gtz.Cyclic12.sector_pp`: the sector `(+,+)` has no configuration.

## The proof

The layer of the private lemmas is the namespace `Gtz.Cyclic12`.

1. Angles (`eq_zero_of_int_mul_pi`, `cos_eq_cases`, `delta_eq`): the three range facts of
   the report, and the determinant of three cosines as a product of four sines.
2. The case analysis on six angles of `(0, π)` (`mm_false`, `pp_false`, `pm_false`): the
   twelve orbit cases of the report (`mm_case2` to `mm_case4`, `pp_case67`, `pp_case8`,
   `pm_case9` to `pm_case12`, `no_point`).  The other types are the same lemmas with the
   variables moved by a cyclic shift.
3. One hub (`hub_first`, `hub_third`): the center `z = a i` has the link triangle
   `a (i-2), a (i-1), a (i+1)`.  The reading `Gtz.LinkConfig.link_reading` gives the cosine of
   the pair `i-1, i+1` up to a sign.  The sign rule `Gtz.LinkConfig.hub_sign` gives the cosine
   of the pair `i-2, i+1`.  The phases of the report (step R3 (c)) are not necessary.
4. The condition (R5) (`linkQuad_neg`, `hub_quad`): the proof uses
   `Gtz.LinkConfig.exists_comb_linkForm_nonpos` on three combinations of four link vectors.
   The proof uses no determinant of size four or five, and the inequality is strict.
5. The base data (`Tight12`, `Base`, `Tight12.exists_base`): the radii `r i = √(|a i|² - 1)`
   and the angles `p i = arccos (a i ⬝ a (i+1) / (r i r (i+1)))`.
6. The sectors (`sector_pp`, `sector_mm`, `sector_pm`): the signs of the six link forms
   `β (a i; a (i-1), a (i+1))` are constant on each parity.  The normal form
   (`sign_choice`, `Tight12.smul`, `missingDet`) comes from sign changes of four atoms.  The
   sector `(-,+)` is the sector `(+,-)` after the shift by one position.
7. The level of a missing triple (`Tight12.psdC`, `Tight12.psdAlt`): a determinant that is
   not negative gives a positive semidefinite gap, by
   `Gtz.LinkConfig.posSemidef_of_covered`.

## The field

Each statement is real-only.  The real field enters in the triangle law
(`Gtz.LinkConfig.link_triangle`), in the sign rule (`Gtz.LinkConfig.hub_sign`) and in
`Gtz.LinkConfig.exists_comb_linkForm_nonpos`.  Theorem I is false over the complex field
(report ci1, section 6.4, prior art of CL1).  The theorem uses no weights.

## Reused names

`Gtz.lightTripleGap`, `Gtz.IsTightGap`, `Gtz.atomMatrix`, `Gtz.cruxScaledAtom`,
`Gtz.LinkConfig.linkForm`, `Gtz.LinkConfig.linkExcess`, `Gtz.LinkConfig.link_reading`,
`Gtz.LinkConfig.link_triangle`, `Gtz.LinkConfig.hub_sign`,
`Gtz.LinkConfig.ne_zero_of_mul_neg`, `Gtz.LinkConfig.excess_pos_of_ne`,
`Gtz.LinkConfig.exists_comb_linkForm_nonpos`, `Gtz.LinkConfig.det_lightTripleGap_eq`,
`Gtz.LinkConfig.posSemidef_of_covered`, `Gtz.TightFour.one_lt_dot_self`,
`Gtz.TightFour.isTightGap_of_eq`, `Gtz.IsTightFourSet`,
`Gtz.SixThreeCrux.false_of_isTightFourSet`, `Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`,
`Gtz.SixThreeCrux.not_posSemidef_cruxScaledGap_of_notMem` and
`Gtz.SixThreeCrux.card_chartArgmaxFamily_le_twelve` come from the tree.
-/
import Mathlib
import Gtz.Wave.DoublePlaneZ
import Gtz.Wave.LightNineMatching

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace Cyclic12

open Real LinkConfig

/-! ## Integers and multiples of `π` -/

/-- An inequality between two integer multiples of `π` gives the inequality of the integers. -/
theorem int_lt_of_mul_pi_lt {m n : ℤ} (h : (m : ℝ) * π < (n : ℝ) * π) : m < n := by
  have h' : (m : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_right h Real.pi_pos.le
  exact_mod_cast h'

/-- An integer multiple of `π` in the open interval `(-π, π)` is zero. -/
theorem eq_zero_of_int_mul_pi {x : ℝ} (h : ∃ k : ℤ, x = k * π) (h1 : -π < x) (h2 : x < π) :
    x = 0 := by
  obtain ⟨k, hk⟩ := h
  have a : k < 1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have b : -1 < k := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have c : k = 0 := by omega
  rw [hk, c]
  simp

/-- An integer multiple of `π` in the open interval `(0, 2 π)` is `π`. -/
theorem eq_pi_of_int_mul_pi {x : ℝ} (h : ∃ k : ℤ, x = k * π) (h1 : 0 < x) (h2 : x < 2 * π) :
    x = π := by
  obtain ⟨k, hk⟩ := h
  have a : k < 2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have b : 0 < k := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have c : k = 1 := by omega
  rw [hk, c]
  simp

/-- An integer multiple of `2 π` in the open interval `(-2 π, 2 π)` is zero. -/
theorem eq_zero_of_two_int_mul_pi {x : ℝ} (h : ∃ k : ℤ, x = 2 * k * π) (h1 : -(2 * π) < x)
    (h2 : x < 2 * π) : x = 0 := by
  obtain ⟨k, hk⟩ := h
  have a : k < 1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have b : -1 < k := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have c : k = 0 := by omega
  rw [hk, c]
  simp

/-- A number that is equal to a multiple of `2 π` is a multiple of `2 π`. -/
theorem zmul_congr {x y : ℝ} (h : ∃ k : ℤ, x = 2 * k * π) (e : y = x) :
    ∃ k : ℤ, y = 2 * k * π := e ▸ h

/-- The opposite of a multiple of `2 π` is a multiple of `2 π`. -/
theorem zmul_neg {x y : ℝ} (h : ∃ k : ℤ, x = 2 * k * π) (e : y = -x) :
    ∃ k : ℤ, y = 2 * k * π := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by rw [e, hk]; push_cast; ring⟩

/-- One half of a multiple of `2 π` is a multiple of `π`. -/
theorem half_congr {x y : ℝ} (h : ∃ k : ℤ, x = 2 * k * π) (e : 2 * y = x) :
    ∃ n : ℤ, y = n * π := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by linarith⟩

/-- The opposite of one half of a multiple of `2 π` is a multiple of `π`. -/
theorem half_neg {x y : ℝ} (h : ∃ k : ℤ, x = 2 * k * π) (e : 2 * y = -x) :
    ∃ n : ℤ, y = n * π := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by push_cast; linarith⟩

/-- Two angles with the same cosine have a difference or a sum in `2 π ℤ`. -/
theorem cos_eq_cases {x y : ℝ} (h : cos x = cos y) :
    (∃ k : ℤ, y - x = 2 * k * π) ∨ (∃ k : ℤ, y + x = 2 * k * π) := by
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h
  · exact Or.inl ⟨k, by linarith⟩
  · exact Or.inr ⟨k, by linarith⟩

/-- **No model point of the type `---`.**  The three sums `X, Y, Z` are in `(0, 2 π)`.  The
three numbers `X - Y - Z`, `Y - X - Z` and `Z - X - Y` are not all in `2 π ℤ`.  If they are,
each sum is `π`, and `-3 π` is an even multiple of `π`. -/
theorem no_point {X Y Z : ℝ} (hX : 0 < X) (hX' : X < 2 * π) (hY : 0 < Y) (hY' : Y < 2 * π)
    (hZ : 0 < Z) (hZ' : Z < 2 * π) (h0 : ∃ k : ℤ, X - Y - Z = 2 * k * π)
    (h1 : ∃ k : ℤ, Y - X - Z = 2 * k * π) (h2 : ∃ k : ℤ, Z - X - Y = 2 * k * π) : False := by
  obtain ⟨k0, e0⟩ := h0
  obtain ⟨k1, e1⟩ := h1
  obtain ⟨k2, e2⟩ := h2
  have a1 : 0 < -(k1 + k2) := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have a2 : -(k1 + k2) < 2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have b1 : 0 < -(k0 + k2) := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have b2 : -(k0 + k2) < 2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have c1 : 0 < -(k0 + k1) := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have c2 : -(k0 + k1) < 2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  omega

/-! ## Signs of sines and of products -/

/-- A negative product with a positive first factor has a negative second factor. -/
theorem neg_of_mul_neg_of_pos {a b : ℝ} (h : a * b < 0) (ha : 0 < a) : b < 0 := by
  by_contra hb
  push Not at hb
  nlinarith [mul_nonneg ha.le hb]

/-- A negative product with a negative first factor has a positive second factor. -/
theorem pos_of_mul_neg_of_neg {a b : ℝ} (h : a * b < 0) (ha : a < 0) : 0 < b := by
  by_contra hb
  push Not at hb
  nlinarith [mul_nonneg (neg_nonneg.mpr ha.le) (neg_nonneg.mpr hb)]

/-- A negative product of four factors, the last two positive, has a negative product of the
first two factors. -/
theorem mul_neg_of_four {a b c d : ℝ} (h : a * b * c * d < 0) (hc : 0 < c) (hd : 0 < d) :
    a * b < 0 := by
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (mul_nonneg hn hc.le) hd.le]

/-- Two angles of `(-π, π)` with a positive product of the sines have the same sign. -/
theorem sin_mul_pos_cases {x y : ℝ} (hx1 : -π < x) (hx2 : x < π) (hy1 : -π < y) (hy2 : y < π)
    (h : 0 < sin x * sin y) : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · right
    refine ⟨hx, ?_⟩
    by_contra hy
    push Not at hy
    have s1 := sin_neg_of_neg_of_neg_pi_lt hx hx1
    have s2 := sin_nonneg_of_nonneg_of_le_pi hy hy2.le
    nlinarith [mul_nonneg (neg_nonneg.mpr s1.le) s2]
  · rw [hx, sin_zero, zero_mul] at h
    exact absurd h (lt_irrefl 0)
  · left
    refine ⟨hx, ?_⟩
    by_contra hy
    push Not at hy
    have s1 := sin_pos_of_pos_of_lt_pi hx hx2
    have s2 := sin_nonpos_of_nonpos_of_neg_pi_le hy hy1.le
    nlinarith [mul_nonneg s1.le (neg_nonneg.mpr s2)]

/-- An angle below `2 π` with a positive sine is below `π`. -/
theorem lt_pi_of_sin_pos {x : ℝ} (h2 : x < 2 * π) (hs : 0 < sin x) : x < π := by
  by_contra h
  push Not at h
  have e := sin_sub_pi x
  have s := sin_nonneg_of_nonneg_of_le_pi (x := x - π) (by linarith) (by linarith)
  linarith

/-- A positive angle with a negative sine is above `π`. -/
theorem pi_lt_of_sin_neg {x : ℝ} (h0 : 0 < x) (hs : sin x < 0) : π < x := by
  by_contra h
  push Not at h
  have s := sin_nonneg_of_nonneg_of_le_pi h0.le h
  linarith

/-- The sines of two angles moved by the same integer multiple of `π` have the product of
the sines of the two angles. -/
theorem sin_add_int_pi_pair (n : ℤ) (x y : ℝ) :
    sin (x + n * π) * sin (y + n * π) = sin x * sin y := by
  rw [sin_add_int_mul_pi, sin_add_int_mul_pi]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow]
    ring
  · rw [h.neg_one_zpow]
    ring

/-- The sines of `N π - x` and `N π - y` are the opposite sines for an even `N`, and the
same sines for an odd `N`. -/
theorem sin_int_pi_sub_cases (N : ℤ) (x y : ℝ) :
    (sin (N * π - x) = -sin x ∧ sin (N * π - y) = -sin y) ∨
      (sin (N * π - x) = sin x ∧ sin (N * π - y) = sin y) := by
  rw [sin_int_mul_pi_sub, sin_int_mul_pi_sub]
  rcases Int.even_or_odd N with h | h
  · left
    rw [h.neg_one_zpow]
    constructor <;> ring
  · right
    rw [h.neg_one_zpow]
    constructor <;> ring

/-! ## The determinant of three cosines -/

/-- **The determinant identity (the report, step R5).**  The determinant of the cosine
matrix of three angles is four times a product of four sines. -/
theorem delta_eq (α β γ : ℝ) :
    1 - cos α ^ 2 - cos β ^ 2 - cos γ ^ 2 + 2 * cos α * cos β * cos γ
      = 4 * sin ((α + β + γ) / 2) * sin ((β + γ - α) / 2) * sin ((α + γ - β) / 2)
        * sin ((α + β - γ) / 2) := by
  have h1 : cos α - cos (β + γ) = 2 * sin ((α + β + γ) / 2) * sin ((β + γ - α) / 2) := by
    rw [cos_sub_cos, show (α - (β + γ)) / 2 = -((β + γ - α) / 2) by ring, sin_neg,
      show (α + (β + γ)) / 2 = (α + β + γ) / 2 by ring]
    ring
  have h2 : cos (β - γ) - cos α = 2 * sin ((α + γ - β) / 2) * sin ((α + β - γ) / 2) := by
    rw [cos_sub_cos, show (β - γ - α) / 2 = -((α + γ - β) / 2) by ring, sin_neg,
      show (β - γ + α) / 2 = (α + β - γ) / 2 by ring]
    ring
  have h3 : (cos α - cos (β + γ)) * (cos (β - γ) - cos α)
      = 1 - cos α ^ 2 - cos β ^ 2 - cos γ ^ 2 + 2 * cos α * cos β * cos γ := by
    rw [cos_add, cos_sub]
    linear_combination (sin γ) ^ 2 * sin_sq_add_cos_sq β + (1 - cos β ^ 2) * sin_sq_add_cos_sq γ
  rw [← h3, h1, h2]
  ring

/-! ## The box of the six angles -/

/-- The six angles are in the open interval `(0, π)`. -/
def InBox (p0 p1 p2 p3 p4 p5 : ℝ) : Prop :=
  (0 < p0 ∧ p0 < π) ∧ (0 < p1 ∧ p1 < π) ∧ (0 < p2 ∧ p2 < π) ∧ (0 < p3 ∧ p3 < π) ∧
    (0 < p4 ∧ p4 < π) ∧ (0 < p5 ∧ p5 < π)

/-- The box does not change under the cyclic shift. -/
theorem InBox.rot {p0 p1 p2 p3 p4 p5 : ℝ} (h : InBox p0 p1 p2 p3 p4 p5) :
    InBox p1 p2 p3 p4 p5 p0 :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.1⟩

/-! ## The sector `(-,-)` -/

/-- **A link triangle below the level in the sector `(-,-)`.**  The cosine determinant of
the angles `a`, `a - b - c` and `b - c` is negative.  Then `a` is strictly the least or
strictly the largest of `a, b, c`. -/
theorem mm_tri {a b c : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hb' : b < π) (hc : 0 < c)
    (hc' : c < π)
    (h : 1 - cos a ^ 2 - cos (a - b - c) ^ 2 - cos (b - c) ^ 2
      + 2 * cos a * cos (a - b - c) * cos (b - c) < 0) :
    (a < b ∧ a < c) ∨ (b < a ∧ c < a) := by
  rw [delta_eq, show (a + (a - b - c) + (b - c)) / 2 = a - c by ring,
    show (a - b - c + (b - c) - a) / 2 = -c by ring,
    show (a + (b - c) - (a - b - c)) / 2 = b by ring,
    show (a + (a - b - c) - (b - c)) / 2 = a - b by ring, sin_neg] at h
  have sb := sin_pos_of_pos_of_lt_pi hb hb'
  have sc := sin_pos_of_pos_of_lt_pi hc hc'
  have hpos : 0 < sin (a - c) * sin (a - b) := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (mul_pos sb sc).le (neg_nonneg.mpr hn)]
  rcases sin_mul_pos_cases (by linarith) (by linarith) (by linarith) (by linarith) hpos with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

/-- **The sector `(-,-)`, the type `+++` (the report, case 2).** -/
theorem mm_case2 {p0 p1 p2 p3 p4 p5 : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (d0 : ∃ k : ℤ, p0 + p1 - p2 - p3 - p4 + p5 = 2 * k * π)
    (d1 : ∃ k : ℤ, p0 + p1 + p2 - p3 - p4 - p5 = 2 * k * π)
    (d2 : ∃ k : ℤ, -p0 + p1 + p2 + p3 - p4 - p5 = 2 * k * π)
    (c0 : (p0 < p1 ∧ p0 < p2) ∨ (p1 < p0 ∧ p2 < p0))
    (c1 : (p1 < p2 ∧ p1 < p3) ∨ (p2 < p1 ∧ p3 < p1))
    (c2 : (p2 < p3 ∧ p2 < p4) ∨ (p3 < p2 ∧ p4 < p2)) : False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  have h30 : p3 - p0 = 0 := by
    obtain ⟨k1, e1⟩ := d1
    obtain ⟨k2, e2⟩ := d2
    exact eq_zero_of_int_mul_pi ⟨k2 - k1, by push_cast; linarith⟩ (by linarith) (by linarith)
  have h25 : p2 - p5 = 0 := by
    obtain ⟨k0, e0⟩ := d0
    obtain ⟨k1, e1⟩ := d1
    exact eq_zero_of_int_mul_pi ⟨k1 - k0, by push_cast; linarith⟩ (by linarith) (by linarith)
  have h14 : p1 - p4 = 0 :=
    eq_zero_of_two_int_mul_pi (zmul_congr d0 (by linarith)) (by linarith) (by linarith)
  rcases c0 with ⟨u0, v0⟩ | ⟨u0, v0⟩ <;> rcases c1 with ⟨u1, v1⟩ | ⟨u1, v1⟩ <;>
    rcases c2 with ⟨u2, v2⟩ | ⟨u2, v2⟩ <;> linarith

/-- **The sector `(-,-)`, the type `++-` (the report, case 3).** -/
theorem mm_case3 {p0 p1 p2 p3 p4 p5 : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (d0 : ∃ k : ℤ, p0 + p1 - p2 - p3 - p4 + p5 = 2 * k * π)
    (d1 : ∃ k : ℤ, p0 + p1 + p2 - p3 - p4 - p5 = 2 * k * π)
    (d2 : ∃ k : ℤ, p0 - p1 - p2 + p3 - p4 - p5 = 2 * k * π)
    (c2 : (p2 < p3 ∧ p2 < p4) ∨ (p3 < p2 ∧ p4 < p2))
    (c4 : (p4 < p5 ∧ p4 < p0) ∨ (p5 < p4 ∧ p0 < p4)) : False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  have hπ := Real.pi_pos
  have h25 : p2 - p5 = 0 := by
    obtain ⟨k0, e0⟩ := d0
    obtain ⟨k1, e1⟩ := d1
    exact eq_zero_of_int_mul_pi ⟨k1 - k0, by push_cast; linarith⟩ (by linarith) (by linarith)
  have hsum : p0 + p1 - p3 - p4 = 0 :=
    eq_zero_of_two_int_mul_pi (zmul_congr d0 (by linarith)) (by linarith) (by linarith)
  obtain ⟨k2, e2⟩ := d2
  have i1 : k2 < 1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i2 : -2 < k2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  rcases (show k2 = -1 ∨ k2 = 0 by omega) with rfl | rfl <;> push_cast at e2 <;>
    rcases c2 with ⟨u2, v2⟩ | ⟨u2, v2⟩ <;> rcases c4 with ⟨u4, v4⟩ | ⟨u4, v4⟩ <;> linarith

/-- **The sector `(-,-)`, the type `+--` (the report, case 4).** -/
theorem mm_case4 {p0 p1 p2 p3 p4 p5 : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (d0 : ∃ k : ℤ, p0 + p1 - p2 - p3 - p4 + p5 = 2 * k * π)
    (d1 : ∃ k : ℤ, -p0 - p1 + p2 - p3 - p4 + p5 = 2 * k * π)
    (d2 : ∃ k : ℤ, p0 - p1 - p2 + p3 - p4 - p5 = 2 * k * π)
    (c1 : (p1 < p2 ∧ p1 < p3) ∨ (p2 < p1 ∧ p3 < p1)) : False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  have hπ := Real.pi_pos
  obtain ⟨k0, e0⟩ := d0
  obtain ⟨k1, e1⟩ := d1
  obtain ⟨k2, e2⟩ := d2
  have i1 : -1 < k0 - k1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i2 : k0 - k1 < 2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i3 : -2 < k0 + k1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i4 : k0 + k1 < 1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i5 : 0 < -(k1 + k2) := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i6 : -(k1 + k2) < 2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  obtain rfl : k0 = 0 := by omega
  obtain rfl : k2 = -1 - k1 := by omega
  rcases (show k1 = -1 ∨ k1 = 0 by omega) with rfl | rfl <;> push_cast at e0 e1 e2 <;>
    rcases c1 with ⟨u1, v1⟩ | ⟨u1, v1⟩ <;> linarith

/-- **THE SECTOR `(-,-)` HAS NO POINT WITH THE SIX TRIANGLES BELOW THE LEVEL.**  The three
relations give eight types.  Four types are the cases 1 to 4 of the report, and the four
other types are their images under a cyclic shift. -/
theorem mm_false {p0 p1 p2 p3 p4 p5 : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (r0 : cos (p4 - p5 - p0) = cos (p1 - p2 - p3))
    (r1 : cos (p5 - p0 - p1) = cos (p2 - p3 - p4))
    (r2 : cos (p0 - p1 - p2) = cos (p3 - p4 - p5))
    (c0 : (p0 < p1 ∧ p0 < p2) ∨ (p1 < p0 ∧ p2 < p0))
    (c1 : (p1 < p2 ∧ p1 < p3) ∨ (p2 < p1 ∧ p3 < p1))
    (c2 : (p2 < p3 ∧ p2 < p4) ∨ (p3 < p2 ∧ p4 < p2))
    (c3 : (p3 < p4 ∧ p3 < p5) ∨ (p4 < p3 ∧ p5 < p3))
    (c4 : (p4 < p5 ∧ p4 < p0) ∨ (p5 < p4 ∧ p0 < p4))
    (c5 : (p5 < p0 ∧ p5 < p1) ∨ (p0 < p5 ∧ p1 < p5)) : False := by
  have hb' := hb
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb'
  rcases cos_eq_cases r0 with t0 | t0 <;> rcases cos_eq_cases r1 with t1 | t1 <;>
    rcases cos_eq_cases r2 with t2 | t2
  · exact mm_case2 hb (zmul_congr t0 (by ring)) (zmul_congr t1 (by ring))
      (zmul_congr t2 (by ring)) c0 c1 c2
  · exact mm_case3 hb (zmul_congr t0 (by ring)) (zmul_congr t1 (by ring))
      (zmul_congr t2 (by ring)) c2 c4
  · exact mm_case3 hb.rot.rot (zmul_congr t2 (by ring)) (zmul_neg t0 (by ring))
      (zmul_congr t1 (by ring)) c4 c0
  · exact mm_case4 hb (zmul_congr t0 (by ring)) (zmul_congr t1 (by ring))
      (zmul_congr t2 (by ring)) c1
  · exact mm_case3 hb.rot (zmul_congr t1 (by ring)) (zmul_congr t2 (by ring))
      (zmul_congr t0 (by ring)) c3 c5
  · exact mm_case4 hb.rot (zmul_congr t1 (by ring)) (zmul_congr t2 (by ring))
      (zmul_congr t0 (by ring)) c2
  · exact mm_case4 hb.rot.rot (zmul_congr t2 (by ring)) (zmul_congr t0 (by ring))
      (zmul_congr t1 (by ring)) c3
  · exact no_point (X := p0 + p3) (Y := p1 + p4) (Z := p2 + p5) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (zmul_congr t2 (by ring))
      (zmul_congr t0 (by ring)) (zmul_congr t1 (by ring))

/-! ## The sector `(+,+)` -/

/-- **The condition (R5) in the sector `(+,+)` as a product of four sines.**  The six angles
`a, b, c, d, e, f` are consecutive, and `h` is one half of their sum.  The raw form comes
from `Gtz.Cyclic12.linkQuad_neg`. -/
theorem pp_R {a b c d e f h : ℝ} (hb : 0 < b) (hb' : b < π) (hd : 0 < d) (hd' : d < π)
    (hh : 2 * h = a + b + c + d + e + f)
    (raw : (cos (c + d - (a + b)) - cos (e + f)) * (cos (b + c + d) - cos (d - c - b))
      * sin (-(a + b)) * sin b < 0) :
    sin (a + b) * sin (b + c) * sin (h - (a + b)) * sin (h - (c + d)) < 0 := by
  rw [cos_sub_cos, cos_sub_cos, sin_neg,
    show (c + d - (a + b) + (e + f)) / 2 = h - (a + b) by linarith,
    show (c + d - (a + b) - (e + f)) / 2 = -(h - (c + d)) by linarith,
    show (b + c + d + (d - c - b)) / 2 = d by ring,
    show (b + c + d - (d - c - b)) / 2 = b + c by ring, sin_neg] at raw
  have sb := sin_pos_of_pos_of_lt_pi hb hb'
  have sd := sin_pos_of_pos_of_lt_pi hd hd'
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (mul_pos sb sd).le hn]

/-- **Lemma S of the report.**  The sines of the six sums of two consecutive angles do not
alternate in sign.  If they do, three sums are above `π` and three are below `π`, and the
two groups have the same total. -/
theorem pp_alt {p0 p1 p2 p3 p4 p5 : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (s01 : sin (p0 + p1) * sin (p1 + p2) < 0) (s12 : sin (p1 + p2) * sin (p2 + p3) < 0)
    (s23 : sin (p2 + p3) * sin (p3 + p4) < 0) (s34 : sin (p3 + p4) * sin (p4 + p5) < 0)
    (s45 : sin (p4 + p5) * sin (p5 + p0) < 0) : False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  rcases lt_trichotomy (sin (p0 + p1)) 0 with h | h | h
  · have h1 := pos_of_mul_neg_of_neg s01 h
    have h2 := neg_of_mul_neg_of_pos s12 h1
    have h3 := pos_of_mul_neg_of_neg s23 h2
    have h4 := neg_of_mul_neg_of_pos s34 h3
    have h5 := pos_of_mul_neg_of_neg s45 h4
    have q0 := pi_lt_of_sin_neg (by linarith) h
    have q2 := pi_lt_of_sin_neg (by linarith) h2
    have q4 := pi_lt_of_sin_neg (by linarith) h4
    have q1 := lt_pi_of_sin_pos (by linarith) h1
    have q3 := lt_pi_of_sin_pos (by linarith) h3
    have q5 := lt_pi_of_sin_pos (by linarith) h5
    linarith
  · rw [h, zero_mul] at s01
    exact absurd s01 (lt_irrefl 0)
  · have h1 := neg_of_mul_neg_of_pos s01 h
    have h2 := pos_of_mul_neg_of_neg s12 h1
    have h3 := neg_of_mul_neg_of_pos s23 h2
    have h4 := pos_of_mul_neg_of_neg s34 h3
    have h5 := neg_of_mul_neg_of_pos s45 h4
    have q0 := lt_pi_of_sin_pos (by linarith) h
    have q2 := lt_pi_of_sin_pos (by linarith) h2
    have q4 := lt_pi_of_sin_pos (by linarith) h4
    have q1 := pi_lt_of_sin_neg (by linarith) h1
    have q3 := pi_lt_of_sin_neg (by linarith) h3
    have q5 := pi_lt_of_sin_neg (by linarith) h5
    linarith

/-- **The sector `(+,+)`, the types `+++` and `++-` (the report, cases 6 and 7).**  The
proof uses only the first two relations. -/
theorem pp_case67 {p0 p1 p2 p3 p4 p5 h : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (hh : 2 * h = p0 + p1 + p2 + p3 + p4 + p5)
    (e0 : ∃ k : ℤ, -p0 - p1 - p2 + p3 + p4 + p5 = 2 * k * π)
    (e1 : ∃ k : ℤ, p0 - p1 - p2 - p3 + p4 + p5 = 2 * k * π)
    (R0 : sin (p4 + p5) * sin (p5 + p0) * sin (h - (p4 + p5)) * sin (h - (p0 + p1)) < 0)
    (R2 : sin (p0 + p1) * sin (p1 + p2) * sin (h - (p0 + p1)) * sin (h - (p2 + p3)) < 0)
    (R3 : sin (p1 + p2) * sin (p2 + p3) * sin (h - (p1 + p2)) * sin (h - (p3 + p4)) < 0)
    (R4 : sin (p2 + p3) * sin (p3 + p4) * sin (h - (p2 + p3)) * sin (h - (p4 + p5)) < 0)
    (R5 : sin (p3 + p4) * sin (p4 + p5) * sin (h - (p3 + p4)) * sin (h - (p5 + p0)) < 0) :
    False := by
  have hb' := hb
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb'
  have h03 : p0 - p3 = 0 := by
    obtain ⟨k0, f0⟩ := e0
    obtain ⟨k1, f1⟩ := e1
    exact eq_zero_of_int_mul_pi ⟨k1 - k0, by push_cast; linarith⟩ (by linarith) (by linarith)
  have hsum : -p1 - p2 + p4 + p5 = 0 :=
    eq_zero_of_two_int_mul_pi (zmul_congr e0 (by linarith)) (by linarith) (by linarith)
  have t0 : 0 < sin (h - (p0 + p1)) := by
    rw [show h - (p0 + p1) = p2 by linarith]
    exact sin_pos_of_pos_of_lt_pi a2 b2
  have t1 : 0 < sin (h - (p1 + p2)) := by
    rw [show h - (p1 + p2) = p0 by linarith]
    exact sin_pos_of_pos_of_lt_pi a0 b0
  have t2 : 0 < sin (h - (p2 + p3)) := by
    rw [show h - (p2 + p3) = p1 by linarith]
    exact sin_pos_of_pos_of_lt_pi a1 b1
  have t3 : 0 < sin (h - (p3 + p4)) := by
    rw [show h - (p3 + p4) = p5 by linarith]
    exact sin_pos_of_pos_of_lt_pi a5 b5
  have t4 : 0 < sin (h - (p4 + p5)) := by
    rw [show h - (p4 + p5) = p0 by linarith]
    exact sin_pos_of_pos_of_lt_pi a0 b0
  have t5 : 0 < sin (h - (p5 + p0)) := by
    rw [show h - (p5 + p0) = p4 by linarith]
    exact sin_pos_of_pos_of_lt_pi a4 b4
  exact pp_alt hb (mul_neg_of_four R2 t0 t2) (mul_neg_of_four R3 t1 t3)
    (mul_neg_of_four R4 t2 t4) (mul_neg_of_four R5 t3 t5) (mul_neg_of_four R0 t4 t0)

/-- **The sector `(+,+)`, the type `+--` (the report, case 8).** -/
theorem pp_case8 {p0 p1 p2 p3 p4 p5 h : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (hh : 2 * h = p0 + p1 + p2 + p3 + p4 + p5)
    (e0 : ∃ k : ℤ, -p0 - p1 - p2 + p3 + p4 + p5 = 2 * k * π)
    (e1 : ∃ k : ℤ, -p0 + p1 - p2 - p3 + p4 - p5 = 2 * k * π)
    (e2 : ∃ k : ℤ, -p0 - p1 + p2 - p3 - p4 + p5 = 2 * k * π)
    (R1 : sin (p5 + p0) * sin (p0 + p1) * sin (h - (p5 + p0)) * sin (h - (p1 + p2)) < 0)
    (R2 : sin (p0 + p1) * sin (p1 + p2) * sin (h - (p0 + p1)) * sin (h - (p2 + p3)) < 0)
    (R3 : sin (p1 + p2) * sin (p2 + p3) * sin (h - (p1 + p2)) * sin (h - (p3 + p4)) < 0) :
    False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  have hπ := Real.pi_pos
  obtain ⟨k0, f0⟩ := e0
  obtain ⟨k1, f1⟩ := e1
  obtain ⟨k2, f2⟩ := e2
  have i1 : 0 < -(k1 + k2) := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i2 : -(k1 + k2) < 2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i3 : -2 < k0 + k1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i4 : k0 + k1 < 1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i5 : -1 < k0 - k1 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  have i6 : k0 - k1 < 2 := int_lt_of_mul_pi_lt (by push_cast; linarith)
  obtain rfl : k0 = 0 := by omega
  obtain rfl : k2 = -1 - k1 := by omega
  have s0 := sin_pos_of_pos_of_lt_pi a0 b0
  have s2 := sin_pos_of_pos_of_lt_pi a2 b2
  have s5 := sin_pos_of_pos_of_lt_pi a5 b5
  have key : ∀ A B C : ℝ, 0 < A * B → 0 < C * A → C * B < 0 → False := by
    intro A B C g1 g2 g3
    nlinarith [mul_pos g1 g2, mul_nonneg (sq_nonneg A) (neg_nonneg.mpr g3.le)]
  rcases (show k1 = -1 ∨ k1 = 0 by omega) with rfl | rfl <;> push_cast at f0 f1 f2
  · rw [show h - (p5 + p0) = p2 + p3 - π by linarith, sin_sub_pi,
      show h - (p1 + p2) = p0 by linarith, show p0 + p1 = p5 by linarith] at R1
    rw [show h - (p0 + p1) = p2 by linarith, show h - (p2 + p3) = p5 + p0 - π by linarith,
      sin_sub_pi, show p0 + p1 = p5 by linarith] at R2
    rw [show h - (p1 + p2) = p0 by linarith, show h - (p3 + p4) = p5 by linarith] at R3
    have g25 : 0 < sin (p5 + p0) * sin (p2 + p3) := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (mul_pos s5 s0).le (neg_nonneg.mpr hn)]
    have g15 : 0 < sin (p1 + p2) * sin (p5 + p0) := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (mul_pos s5 s2).le (neg_nonneg.mpr hn)]
    exact key _ _ _ g25 g15 (mul_neg_of_four R3 s0 s5)
  · rw [show h - (p5 + p0) = p2 + p3 by linarith, show h - (p1 + p2) = p0 by linarith,
      show p0 + p1 = p5 + π by linarith, sin_add_pi] at R1
    rw [show h - (p0 + p1) = p2 by linarith, show h - (p2 + p3) = p5 + p0 by linarith,
      show p0 + p1 = p5 + π by linarith, sin_add_pi] at R2
    rw [show h - (p1 + p2) = p0 by linarith, show h - (p3 + p4) = p5 by linarith] at R3
    have g25 : 0 < sin (p5 + p0) * sin (p2 + p3) := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (mul_pos s5 s0).le (neg_nonneg.mpr hn)]
    have g15 : 0 < sin (p1 + p2) * sin (p5 + p0) := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (mul_pos s5 s2).le (neg_nonneg.mpr hn)]
    exact key _ _ _ g25 g15 (mul_neg_of_four R3 s0 s5)

/-- **THE SECTOR `(+,+)` HAS NO POINT.**  The six conditions (R5) and the three relations
have no common point in the box.  Four types are the cases 5 to 8 of the report, and the
four other types are their images under a cyclic shift. -/
theorem pp_false {p0 p1 p2 p3 p4 p5 h : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (hh : 2 * h = p0 + p1 + p2 + p3 + p4 + p5)
    (r0 : cos (p0 - p5 - p4) = cos (p3 - p2 - p1))
    (r1 : cos (p1 - p0 - p5) = cos (p4 - p3 - p2))
    (r2 : cos (p2 - p1 - p0) = cos (p5 - p4 - p3))
    (R0 : sin (p4 + p5) * sin (p5 + p0) * sin (h - (p4 + p5)) * sin (h - (p0 + p1)) < 0)
    (R1 : sin (p5 + p0) * sin (p0 + p1) * sin (h - (p5 + p0)) * sin (h - (p1 + p2)) < 0)
    (R2 : sin (p0 + p1) * sin (p1 + p2) * sin (h - (p0 + p1)) * sin (h - (p2 + p3)) < 0)
    (R3 : sin (p1 + p2) * sin (p2 + p3) * sin (h - (p1 + p2)) * sin (h - (p3 + p4)) < 0)
    (R4 : sin (p2 + p3) * sin (p3 + p4) * sin (h - (p2 + p3)) * sin (h - (p4 + p5)) < 0)
    (R5 : sin (p3 + p4) * sin (p4 + p5) * sin (h - (p3 + p4)) * sin (h - (p5 + p0)) < 0) :
    False := by
  have hb' := hb
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb'
  rcases cos_eq_cases r0 with t0 | t0 <;> rcases cos_eq_cases r1 with t1 | t1 <;>
    rcases cos_eq_cases r2 with t2 | t2
  · exact pp_case67 hb hh (zmul_congr t0 (by ring)) (zmul_congr t1 (by ring)) R0 R2 R3 R4 R5
  · exact pp_case67 hb hh (zmul_congr t0 (by ring)) (zmul_congr t1 (by ring)) R0 R2 R3 R4 R5
  · exact pp_case67 hb.rot.rot (by linarith) (zmul_congr t2 (by ring)) (zmul_neg t0 (by ring))
      R2 R4 R5 R0 R1
  · exact pp_case8 hb hh (zmul_congr t0 (by ring)) (zmul_congr t1 (by ring))
      (zmul_congr t2 (by ring)) R1 R2 R3
  · exact pp_case67 hb.rot (by linarith) (zmul_congr t1 (by ring)) (zmul_congr t2 (by ring))
      R1 R3 R4 R5 R0
  · exact pp_case8 hb.rot (by linarith) (zmul_congr t1 (by ring)) (zmul_congr t2 (by ring))
      (zmul_congr t0 (by ring)) R2 R3 R4
  · exact pp_case8 hb.rot.rot (by linarith) (zmul_congr t2 (by ring)) (zmul_congr t0 (by ring))
      (zmul_congr t1 (by ring)) R3 R4 R5
  · exact no_point (X := p0 + p3) (Y := p1 + p4) (Z := p2 + p5) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (zmul_congr t0 (by ring))
      (zmul_congr t1 (by ring)) (zmul_congr t2 (by ring))

/-! ## The sector `(+,-)` -/

/-- **A link triangle below the level at an odd hub of the sector `(+,-)`.**  The cosine
determinant of the angles `a`, `a + b + c` and `b - c` is negative.  Then the sines of
`a + b` and `a + c` have the same sign. -/
theorem pm_tri {a b c : ℝ} (hb : 0 < b) (hb' : b < π) (hc : 0 < c) (hc' : c < π)
    (h : 1 - cos a ^ 2 - cos (a + b + c) ^ 2 - cos (b - c) ^ 2
      + 2 * cos a * cos (a + b + c) * cos (b - c) < 0) :
    0 < sin (a + b) * sin (a + c) := by
  rw [delta_eq, show (a + (a + b + c) + (b - c)) / 2 = a + b by ring,
    show (a + b + c + (b - c) - a) / 2 = b by ring,
    show (a + (b - c) - (a + b + c)) / 2 = -c by ring,
    show (a + (a + b + c) - (b - c)) / 2 = a + c by ring, sin_neg] at h
  have sb := sin_pos_of_pos_of_lt_pi hb hb'
  have sc := sin_pos_of_pos_of_lt_pi hc hc'
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (mul_pos sb sc).le (neg_nonneg.mpr hn)]

/-- **The alternating triple below the level.**  The cosine determinant of three angles
`x, y, z` is negative, and `K` is one half of their sum.  Then the product of the sines of
`K`, `K - x`, `K - y` and `K - z` is negative. -/
theorem alt_form {x y z K : ℝ} (hK : 2 * K = x + y + z)
    (h : 1 - cos x ^ 2 - cos y ^ 2 - cos z ^ 2 + 2 * cos x * cos y * cos z < 0) :
    sin K * sin (K - x) * sin (K - y) * sin (K - z) < 0 := by
  rw [delta_eq, show (x + y + z) / 2 = K by linarith, show (y + z - x) / 2 = K - x by linarith,
    show (x + z - y) / 2 = K - y by linarith, show (x + y - z) / 2 = K - z by linarith] at h
  linarith

/-- **The fact (L-) of the report.**  If `K - a` is in `π ℤ`, the sines of `K` and of
`K - (a - b)` have the same sign. -/
theorem pm_link {K a b : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hb' : b < π)
    (h : ∃ n : ℤ, K - a = n * π) : 0 < sin K * sin (K - (a - b)) := by
  obtain ⟨n, hn⟩ := h
  rw [show K - (a - b) = b + n * π by linarith, show K = a + n * π by linarith,
    sin_add_int_pi_pair]
  exact mul_pos (sin_pos_of_pos_of_lt_pi ha ha') (sin_pos_of_pos_of_lt_pi hb hb')

/-- **The sector `(+,-)`, the type `---` (the report, case 9).** -/
theorem pm_case9 {p0 p1 p2 p3 p4 p5 K : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (f0 : ∃ n : ℤ, K - p0 = n * π) (f2 : ∃ n : ℤ, K - p2 = n * π)
    (f4 : ∃ n : ℤ, K - p4 = n * π)
    (alt : sin K * sin (K - (p0 - p1)) * sin (K - (p4 - p5)) * sin (K - (p2 - p3)) < 0) :
    False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  have l0 := pm_link a0 b0 a1 b1 f0
  have l4 := pm_link a4 b4 a5 b5 f4
  have l2 := pm_link a2 b2 a3 b3 f2
  nlinarith [mul_pos (mul_pos l0 l4) l2, mul_nonneg (sq_nonneg (sin K)) (neg_nonneg.mpr alt.le)]

/-- **The sector `(+,-)`, the type `+++` (the report, case 10).** -/
theorem pm_case10 {p0 p1 p2 p3 p4 p5 K H : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (hK : 2 * K = p0 + p2 + p4 - (p1 + p3 + p5)) (hH : 2 * H = p0 + p1 + p2 + p3 + p4 + p5)
    (g5 : ∃ n : ℤ, H - p5 = n * π) (g3 : ∃ n : ℤ, H - p3 = n * π)
    (g1 : ∃ n : ℤ, H - p1 = n * π)
    (alt : sin K * sin (K - (p0 - p1)) * sin (K - (p4 - p5)) * sin (K - (p2 - p3)) < 0)
    (o1 : 0 < sin (p1 + p2) * sin (p1 + p3)) (o3 : 0 < sin (p3 + p4) * sin (p3 + p5))
    (o5 : 0 < sin (p5 + p0) * sin (p5 + p1)) : False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  have h31 : p3 - p1 = 0 := by
    obtain ⟨n1, e1⟩ := g1
    obtain ⟨n3, e3⟩ := g3
    exact eq_zero_of_int_mul_pi ⟨n1 - n3, by push_cast; linarith⟩ (by linarith) (by linarith)
  have h51 : p5 - p1 = 0 := by
    obtain ⟨n1, e1⟩ := g1
    obtain ⟨n5, e5⟩ := g5
    exact eq_zero_of_int_mul_pi ⟨n1 - n5, by push_cast; linarith⟩ (by linarith) (by linarith)
  obtain rfl : p1 = p3 := by linarith
  obtain rfl : p1 = p5 := by linarith
  have hHp : H - p1 = π := eq_pi_of_int_mul_pi g1 (by linarith) (by linarith)
  rw [show K - (p0 - p1) = π - (p1 + p0) by linarith,
    show K - (p4 - p1) = π - (p1 + p4) by linarith,
    show K - (p2 - p1) = π - (p1 + p2) by linarith, show K = π - (p1 + p1) by linarith,
    sin_pi_sub, sin_pi_sub, sin_pi_sub, sin_pi_sub] at alt
  nlinarith [mul_pos (mul_pos o1 o3) o5,
    mul_nonneg (sq_nonneg (sin (p1 + p1))) (neg_nonneg.mpr alt.le)]

/-- **The sector `(+,-)`, the type `++-` (the report, case 11).** -/
theorem pm_case11 {p0 p1 p2 p3 p4 p5 K H : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (hK : 2 * K = p0 + p2 + p4 - (p1 + p3 + p5)) (hH : 2 * H = p0 + p1 + p2 + p3 + p4 + p5)
    (g5 : ∃ n : ℤ, H - p5 = n * π) (g3 : ∃ n : ℤ, H - p3 = n * π)
    (f4 : ∃ n : ℤ, K - p4 = n * π)
    (alt : sin K * sin (K - (p0 - p1)) * sin (K - (p4 - p5)) * sin (K - (p2 - p3)) < 0)
    (o1 : 0 < sin (p1 + p2) * sin (p1 + p3)) (o5 : 0 < sin (p5 + p0) * sin (p5 + p1)) :
    False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  have h53 : p5 - p3 = 0 := by
    obtain ⟨n3, e3⟩ := g3
    obtain ⟨n5, e5⟩ := g5
    exact eq_zero_of_int_mul_pi ⟨n3 - n5, by push_cast; linarith⟩ (by linarith) (by linarith)
  obtain rfl : p3 = p5 := by linarith
  have hHp : H - p3 = π := eq_pi_of_int_mul_pi g3 (by linarith) (by linarith)
  have l4 := pm_link a4 b4 a3 b3 f4
  rw [show K - (p0 - p1) = π - (p3 + p0) by linarith,
    show K - (p2 - p3) = π - (p1 + p2) by linarith, sin_pi_sub, sin_pi_sub] at alt
  rw [add_comm p3 p1] at o5
  have hUV : sin (p3 + p0) * sin (p1 + p2) < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg l4.le hc]
  nlinarith [mul_pos o5 o1, mul_nonneg (sq_nonneg (sin (p1 + p3))) (neg_nonneg.mpr hUV.le)]

/-- **The sector `(+,-)`, the type `+--` (the report, case 12).** -/
theorem pm_case12 {p0 p1 p2 p3 p4 p5 K H : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (hK : 2 * K = p0 + p2 + p4 - (p1 + p3 + p5)) (hH : 2 * H = p0 + p1 + p2 + p3 + p4 + p5)
    (g5 : ∃ n : ℤ, H - p5 = n * π) (f0 : ∃ n : ℤ, K - p0 = n * π)
    (f4 : ∃ n : ℤ, K - p4 = n * π)
    (alt : sin K * sin (K - (p0 - p1)) * sin (K - (p4 - p5)) * sin (K - (p2 - p3)) < 0)
    (o1 : 0 < sin (p1 + p2) * sin (p1 + p3)) : False := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := hb
  have h40 : p4 - p0 = 0 := by
    obtain ⟨n0, e0⟩ := f0
    obtain ⟨n4, e4⟩ := f4
    exact eq_zero_of_int_mul_pi ⟨n0 - n4, by push_cast; linarith⟩ (by linarith) (by linarith)
  obtain rfl : p0 = p4 := by linarith
  obtain ⟨n, hn⟩ := f0
  obtain ⟨m, hm⟩ := g5
  have s0 := sin_pos_of_pos_of_lt_pi a0 b0
  have s1 := sin_pos_of_pos_of_lt_pi a1 b1
  have s5 := sin_pos_of_pos_of_lt_pi a5 b5
  rw [show K - (p0 - p1) = p1 + n * π by linarith, show K - (p0 - p5) = p5 + n * π by linarith,
    show K - (p2 - p3) = p0 - p2 + p3 + n * π by linarith, show K = p0 + n * π by linarith,
    show sin (p0 + n * π) * sin (p1 + n * π) * sin (p5 + n * π) * sin (p0 - p2 + p3 + n * π)
      = sin (p0 + n * π) * sin (p1 + n * π) * (sin (p5 + n * π) * sin (p0 - p2 + p3 + n * π))
      by ring, sin_add_int_pi_pair, sin_add_int_pi_pair] at alt
  have hneg : sin (p0 - p2 + p3) < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (mul_pos (mul_pos s0 s1) s5).le hc]
  have e1 : p0 - p2 + p3 = ((m - n : ℤ) : ℝ) * π - (p1 + p2) := by
    push_cast
    linarith
  have e2 : p1 + p3 = ((m - n : ℤ) : ℝ) * π - p0 := by
    push_cast
    linarith
  rw [e1] at hneg
  rw [e2] at o1
  rcases sin_int_pi_sub_cases (m - n) (p1 + p2) p0 with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · rw [c1] at hneg
    rw [c2] at o1
    nlinarith [mul_pos (neg_pos.mpr hneg) s0]
  · rw [c1] at hneg
    rw [c2] at o1
    nlinarith [mul_pos (neg_pos.mpr hneg) s0]

/-- **THE SECTOR `(+,-)` HAS NO POINT WITH THE FOUR TRIPLES BELOW THE LEVEL.**  The triples
are the alternating triple of the even positions and the three link triangles of the odd
hubs.  Four types are the cases 9 to 12 of the report, and the four other types are their
images under the shift by two or four positions. -/
theorem pm_false {p0 p1 p2 p3 p4 p5 : ℝ} (hb : InBox p0 p1 p2 p3 p4 p5)
    (r0 : cos (p4 - p5 + p0) = cos (p1 + p2 + p3))
    (r1 : cos (p5 + p0 + p1) = cos (p2 - p3 + p4))
    (r2 : cos (p0 - p1 + p2) = cos (p3 + p4 + p5))
    (alt : 1 - cos (p0 - p1) ^ 2 - cos (p4 - p5) ^ 2 - cos (p2 - p3) ^ 2
      + 2 * cos (p0 - p1) * cos (p4 - p5) * cos (p2 - p3) < 0)
    (o1 : 0 < sin (p1 + p2) * sin (p1 + p3)) (o3 : 0 < sin (p3 + p4) * sin (p3 + p5))
    (o5 : 0 < sin (p5 + p0) * sin (p5 + p1)) : False := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 2 * K = p0 + p2 + p4 - (p1 + p3 + p5) :=
    ⟨(p0 + p2 + p4 - (p1 + p3 + p5)) / 2, by ring⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, 2 * H = p0 + p1 + p2 + p3 + p4 + p5 :=
    ⟨(p0 + p1 + p2 + p3 + p4 + p5) / 2, by ring⟩
  have alt' : sin K * sin (K - (p0 - p1)) * sin (K - (p4 - p5)) * sin (K - (p2 - p3)) < 0 :=
    alt_form (by linarith) alt
  rcases cos_eq_cases r0 with t0 | t0 <;> rcases cos_eq_cases r1 with t1 | t1 <;>
    rcases cos_eq_cases r2 with t2 | t2
  · exact pm_case9 hb (half_congr t1 (by linarith)) (half_neg t0 (by linarith))
      (half_neg t2 (by linarith)) alt'
  · exact pm_case12 (K := K) (H := H) hb.rot.rot (by linarith) (by linarith)
      (half_congr t2 (by linarith)) (half_neg t0 (by linarith)) (half_congr t1 (by linarith))
      (lt_of_eq_of_lt (by ring) alt') o3
  · exact pm_case12 (K := K) (H := H) hb.rot.rot.rot.rot (by linarith) (by linarith)
      (half_congr t1 (by linarith)) (half_neg t2 (by linarith)) (half_neg t0 (by linarith))
      (lt_of_eq_of_lt (by ring) alt') o5
  · exact pm_case11 (K := K) (H := H) hb.rot.rot.rot.rot (by linarith) (by linarith)
      (half_congr t1 (by linarith)) (half_congr t2 (by linarith)) (half_neg t0 (by linarith))
      (lt_of_eq_of_lt (by ring) alt') o5 o3
  · exact pm_case12 hb hK hH (half_congr t0 (by linarith)) (half_congr t1 (by linarith))
      (half_neg t2 (by linarith)) alt' o1
  · exact pm_case11 (K := K) (H := H) hb.rot.rot (by linarith) (by linarith)
      (half_congr t2 (by linarith)) (half_congr t0 (by linarith)) (half_congr t1 (by linarith))
      (lt_of_eq_of_lt (by ring) alt') o3 o1
  · exact pm_case11 hb hK hH (half_congr t0 (by linarith)) (half_congr t1 (by linarith))
      (half_neg t2 (by linarith)) alt' o1 o5
  · exact pm_case10 hb hK hH (half_congr t0 (by linarith)) (half_congr t1 (by linarith))
      (half_congr t2 (by linarith)) alt' o1 o3 o5

/-! ## The algebra of one hub -/

/-- **The first phase rule, in numbers.**  The reading of a tight triple through the center
gives the link form of the two other vectors up to the sign.  The sign selects the cosine of
the sum or of the difference of the two angles. -/
theorem alg_first {gyw rz ry rw cP sP cQ sQ : ℝ} (hrz : 0 < rz) (hry : 0 < ry) (hrw : 0 < rw)
    (hP : sP ^ 2 + cP ^ 2 = 1) (hQ : sQ ^ 2 + cQ ^ 2 = 1) (hsP : 0 < sP) (hsQ : 0 < sQ)
    (hread : (rz ^ 2 * ry ^ 2 - (rz * ry * cP) ^ 2) * (rz ^ 2 * rw ^ 2 - (rz * rw * cQ) ^ 2)
      = (rz ^ 2 * gyw - rz * ry * cP * (rz * rw * cQ)) ^ 2) :
    (rz ^ 2 * gyw - rz * ry * cP * (rz * rw * cQ) < 0 →
        gyw = ry * rw * (cP * cQ - sP * sQ)) ∧
      (0 < rz ^ 2 * gyw - rz * ry * cP * (rz * rw * cQ) →
        gyw = ry * rw * (cP * cQ + sP * sQ)) := by
  have hX : 0 < rz ^ 2 * ry * rw * sP * sQ := by positivity
  have hfac : (rz ^ 2 * gyw - rz * ry * cP * (rz * rw * cQ) - rz ^ 2 * ry * rw * sP * sQ)
      * (rz ^ 2 * gyw - rz * ry * cP * (rz * rw * cQ) + rz ^ 2 * ry * rw * sP * sQ) = 0 := by
    linear_combination (-1 : ℝ) * hread - rz ^ 4 * ry ^ 2 * rw ^ 2 * sQ ^ 2 * hP
      - rz ^ 4 * ry ^ 2 * rw ^ 2 * (1 - cP ^ 2) * hQ
  have hrz2 : rz ^ 2 ≠ 0 := by positivity
  constructor
  · intro hneg
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · have h' : rz ^ 2 * (gyw - ry * rw * (cP * cQ - sP * sQ)) = 0 := by linear_combination h
      have h'' := (mul_eq_zero.mp h').resolve_left hrz2
      linarith
  · intro hpos
    rcases mul_eq_zero.mp hfac with h | h
    · have h' : rz ^ 2 * (gyw - ry * rw * (cP * cQ + sP * sQ)) = 0 := by linear_combination h
      have h'' := (mul_eq_zero.mp h').resolve_left hrz2
      linarith
    · linarith

/-- **The third phase rule, in numbers.**  The sign rule of a hub gives the dot product of
the third pair of a link triangle from the two other pairs. -/
theorem alg_third {gxw rz rx ry rw cx sx cy sy cw sw : ℝ} (hrz : 0 < rz) (hry : 0 < ry)
    (hy : sy ^ 2 + cy ^ 2 = 1) (hsy : sy ≠ 0)
    (hsign : (rz ^ 2 * ry ^ 2 - (rz * ry * cy) ^ 2)
        * (rz ^ 2 * gxw - rz * rx * cx * (rz * rw * cw))
      = -((rz ^ 2 * (rx * ry * (cx * cy - sx * sy)) - rz * rx * cx * (rz * ry * cy))
          * (rz ^ 2 * (ry * rw * (cy * cw - sy * sw)) - rz * ry * cy * (rz * rw * cw)))) :
    gxw = rx * rw * (cx * cw - sx * sw) := by
  have h : rz ^ 4 * ry ^ 2 * sy ^ 2 * (gxw - rx * rw * (cx * cw - sx * sw)) = 0 := by
    linear_combination hsign + rz ^ 4 * ry ^ 2 * (gxw - rx * rw * cx * cw) * hy
  have hne : rz ^ 4 * ry ^ 2 * sy ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hrz.ne') (pow_ne_zero 2 hry.ne')) (pow_ne_zero 2 hsy)
  have h' := (mul_eq_zero.mp h).resolve_left hne
  linarith

/-! ## The phases of one hub -/

/-- **The first phase rule of a hub (the report, step R4, the model (M2)).**  The center `z`
and the vectors `y, w` make a tight triple.  The angles `P, Q` give the cosines of the pairs
`z y` and `z w`, and their sines are positive.  Then the cosine of the pair `y w` is the
cosine of `P + Q` if the link form is negative, and the cosine of `P - Q` if the link form is
positive.  The numbers `rz, ry, rw` are the square roots of the square norms minus one. -/
theorem hub_first {z y w : Fin 3 → ℝ} {rz ry rw P Q : ℝ} (hrz : 0 < rz) (hry : 0 < ry)
    (hrw : 0 < rw) (ez : rz ^ 2 = z ⬝ᵥ z - 1) (ey : ry ^ 2 = y ⬝ᵥ y - 1)
    (ew : rw ^ 2 = w ⬝ᵥ w - 1) (hP : 0 < sin P) (hQ : 0 < sin Q)
    (hzy : y ⬝ᵥ z = ry * rz * cos P) (hzw : z ⬝ᵥ w = rz * rw * cos Q)
    (ht : IsTightGap (lightTripleGap z y w)) :
    (linkForm z y w < 0 → y ⬝ᵥ w = ry * rw * cos (P + Q)) ∧
      (0 < linkForm z y w → y ⬝ᵥ w = ry * rw * cos (P - Q)) := by
  have hz : 1 < z ⬝ᵥ z := by
    have := pow_pos hrz 2
    linarith
  obtain ⟨-, -, hread⟩ := link_reading hz ht
  have hzz : z ⬝ᵥ z = rz ^ 2 + 1 := by linarith
  have hyy : y ⬝ᵥ y = ry ^ 2 + 1 := by linarith
  have hww : w ⬝ᵥ w = rw ^ 2 + 1 := by linarith
  have hzy' : z ⬝ᵥ y = rz * ry * cos P := by
    rw [dotProduct_comm, hzy]
    ring
  simp only [linkExcess, linkForm] at hread ⊢
  rw [hzz, hyy, hww, hzy', hzw] at hread
  rw [hzz, hzy', hzw, cos_add, cos_sub]
  have key := alg_first (gyw := y ⬝ᵥ w) hrz hry hrw (sin_sq_add_cos_sq P)
    (sin_sq_add_cos_sq Q) hP hQ (by linear_combination hread)
  constructor
  · intro hl
    exact key.1 (by linarith)
  · intro hl
    exact key.2 (by linarith)

/-- **The third phase rule of a hub (the report, step R4, the model (M3)).**  The center `z`
has the link triangle `x, y, w`.  The cosines of the pairs `z x`, `z y`, `z w` are the cosines
of `θx, θy, θw`, and the cosines of the pairs `x y` and `y w` are the cosines of the sums.
Then the cosine of the pair `x w` is the cosine of `θx + θw`.  The proof uses the sign rule
`Gtz.LinkConfig.hub_sign` at the vertex `y`.  Real-only. -/
theorem hub_third {z x y w : Fin 3 → ℝ} {rz rx ry rw θx θy θw : ℝ} (hrz : 0 < rz)
    (hry : 0 < ry) (ez : rz ^ 2 = z ⬝ᵥ z - 1) (ey : ry ^ 2 = y ⬝ᵥ y - 1)
    (hxz : x ⬝ᵥ z = rx * rz * cos θx) (hyz : y ⬝ᵥ z = ry * rz * cos θy)
    (hzw : z ⬝ᵥ w = rz * rw * cos θw)
    (hxy : x ⬝ᵥ y = rx * ry * cos (θx + θy)) (hyw : y ⬝ᵥ w = ry * rw * cos (θy + θw))
    (txy : IsTightGap (lightTripleGap z x y)) (tyw : IsTightGap (lightTripleGap z y w))
    (txw : IsTightGap (lightTripleGap z x w)) :
    x ⬝ᵥ w = rx * rw * cos (θx + θw) := by
  have hz : 1 < z ⬝ᵥ z := by
    have := pow_pos hrz 2
    linarith
  obtain ⟨hax, hay, rxy⟩ := link_reading hz txy
  obtain ⟨-, haw, ryw⟩ := link_reading hz tyw
  obtain ⟨-, -, rxw⟩ := link_reading hz txw
  have htri := link_triangle hz txy txw tyw
  obtain ⟨nxy, -, -⟩ := ne_zero_of_mul_neg htri
  obtain ⟨-, pay⟩ := excess_pos_of_ne hax hay rxy nxy
  have hs := hub_sign (au := linkExcess z y) (av := linkExcess z x) (aw := linkExcess z w)
    (buv := linkForm z x y) (buw := linkForm z y w) (bvw := linkForm z x w) pay
    (by rw [mul_comm]; exact rxy) ryw rxw (by rw [mul_right_comm]; exact htri)
  have hzz : z ⬝ᵥ z = rz ^ 2 + 1 := by linarith
  have hyy : y ⬝ᵥ y = ry ^ 2 + 1 := by linarith
  have hzx : z ⬝ᵥ x = rz * rx * cos θx := by
    rw [dotProduct_comm, hxz]
    ring
  have hzy : z ⬝ᵥ y = rz * ry * cos θy := by
    rw [dotProduct_comm, hyz]
    ring
  have hE : linkExcess z y = rz ^ 2 * ry ^ 2 * sin θy ^ 2 := by
    simp only [linkExcess, linkForm]
    rw [hzz, hyy, hzy]
    linear_combination (-(rz ^ 2 * ry ^ 2)) * sin_sq_add_cos_sq θy
  have hsy : sin θy ≠ 0 := by
    intro h0
    rw [hE, h0] at pay
    simp at pay
  rw [cos_add] at hxy hyw ⊢
  simp only [linkExcess, linkForm] at hs
  rw [hzz, hyy, hzx, hzy, hzw, hxy, hyw] at hs
  exact alg_third hrz hry (sin_sq_add_cos_sq θy) hsy (by linear_combination hs)

/-- The link form of a vector with itself, from the cosine of its pair with the center. -/
theorem link_self_eq {z x : Fin 3 → ℝ} {rz rx θ : ℝ} (ez : rz ^ 2 = z ⬝ᵥ z - 1)
    (ex : rx ^ 2 = x ⬝ᵥ x - 1) (hzx : z ⬝ᵥ x = rz * rx * cos θ) :
    linkForm z x x = (rz * rx * sin θ) ^ 2 + (z ⬝ᵥ z - 1) := by
  simp only [linkForm]
  rw [hzx, show x ⬝ᵥ x = rx ^ 2 + 1 by linarith, show z ⬝ᵥ z = rz ^ 2 + 1 by linarith]
  linear_combination (-(rz ^ 2 * rx ^ 2)) * sin_sq_add_cos_sq θ

/-- The link form of two vectors, from the three cosines. -/
theorem link_pair_eq {z x y : Fin 3 → ℝ} {rz rx ry c θx θy : ℝ} (ez : rz ^ 2 = z ⬝ᵥ z - 1)
    (hzx : z ⬝ᵥ x = rz * rx * cos θx) (hzy : z ⬝ᵥ y = rz * ry * cos θy)
    (hxy : x ⬝ᵥ y = rx * ry * c) :
    linkForm z x y = rz ^ 2 * rx * ry * (c - cos θx * cos θy) := by
  simp only [linkForm]
  rw [hzx, hzy, hxy, ← ez]
  ring

/-! ## The condition (R5) -/

/-- The link form of two combinations of four vectors. -/
theorem linkForm_comb4 (z u v w y : Fin 3 → ℝ) (a b c d a' b' c' d' : ℝ) :
    linkForm z (a • u + b • v + c • w + d • y) (a' • u + b' • v + c' • w + d' • y)
      = a * a' * linkForm z u u + b * b' * linkForm z v v + c * c' * linkForm z w w
        + d * d' * linkForm z y y + (a * b' + b * a') * linkForm z u v
        + (a * c' + c * a') * linkForm z u w + (a * d' + d * a') * linkForm z u y
        + (b * c' + c * b') * linkForm z v w + (b * d' + d * b') * linkForm z v y
        + (c * d' + d * c') * linkForm z w y := by
  simp only [linkForm, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm v u, dotProduct_comm w u, dotProduct_comm y u,
    dotProduct_comm w v, dotProduct_comm y v, dotProduct_comm y w]
  ring

/-- **THE CONDITION (R5) IN THE STRICT FORM (the report, step R6).**  The center `z` has
`|z| > 1`.  The numbers `du, dv, dw, dy` give the link forms of the four vectors `u, v, w, y`:
the link form of a vector with itself is `d² + |z|² - 1`, and the link form of each of the
pairs `u v`, `u w`, `v w`, `w y` is the opposite of the product of the two numbers.  Then
`(du dy - β_uy) (dv dy - β_vy) du dv < 0`.

The proof uses no determinant.  If the product is not negative, the quadratic form
`c ↦ β(Σ c_x x) - (|z|² - 1) |c|²` is not negative on the span of three coefficient vectors.
Their three combinations in `ℝ³` have a nontrivial combination with a link form of zero or
less (`Gtz.LinkConfig.exists_comb_linkForm_nonpos`).  Real-only. -/
theorem linkQuad_neg {z u v w y : Fin 3 → ℝ} {du dv dw dy : ℝ} (hz : 1 < z ⬝ᵥ z)
    (huu : linkForm z u u = du ^ 2 + (z ⬝ᵥ z - 1)) (hvv : linkForm z v v = dv ^ 2 + (z ⬝ᵥ z - 1))
    (hww : linkForm z w w = dw ^ 2 + (z ⬝ᵥ z - 1)) (hyy : linkForm z y y = dy ^ 2 + (z ⬝ᵥ z - 1))
    (huv : linkForm z u v = -(du * dv)) (huw : linkForm z u w = -(du * dw))
    (hvw : linkForm z v w = -(dv * dw)) (hwy : linkForm z w y = -(dw * dy))
    (hd : du * dv * dw ≠ 0) :
    (du * dy - linkForm z u y) * (dv * dy - linkForm z v y) * (du * dv) < 0 := by
  by_contra hn
  push Not at hn
  have hσ : 0 < z ⬝ᵥ z - 1 := by linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = du * dy - linkForm z u y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = dv * dy - linkForm z v y := ⟨_, rfl⟩
  rw [← hP, ← hR] at hn
  have hLuy : linkForm z u y = du * dy - P := by
    rw [hP]
    ring
  have hLvy : linkForm z v y = dv * dy - R := by
    rw [hR]
    ring
  obtain ⟨l1, l2, l3, hl, hneg⟩ := exists_comb_linkForm_nonpos hz v w
    ((-(R * dw)) • u + (-(P * dw)) • v + (-(P * dv + R * du - 2 * du * dv * dy)) • w
      + (2 * du * dv * dw) • y)
  have hvec : ∀ xu xv xw xy : ℝ, l1 • v + l2 • w + l3 • (xu • u + xv • v + xw • w + xy • y)
      = (l3 * xu) • u + (l1 + l3 * xv) • v + (l2 + l3 * xw) • w + (l3 * xy) • y := by
    intro xu xv xw xy
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvec, linkForm_comb4, huu, hvv, hww, hyy, huv, huw, hvw, hwy, hLuy, hLvy] at hneg
  obtain ⟨cu, hcu⟩ : ∃ cu : ℝ, cu = l3 * -(R * dw) := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : ℝ, cv = l1 + l3 * -(P * dw) := ⟨_, rfl⟩
  obtain ⟨cw, hcw⟩ : ∃ cw : ℝ, cw = l2 + l3 * -(P * dv + R * du - 2 * du * dv * dy) := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ cy : ℝ, cy = l3 * (2 * du * dv * dw) := ⟨_, rfl⟩
  have key : (z ⬝ᵥ z - 1) * (cu ^ 2 + cv ^ 2 + cw ^ 2 + cy ^ 2) + (dv * l1 - dw * l2) ^ 2
      + 4 * (l3 * dw) ^ 2 * (P * R * (du * dv)) ≤ 0 :=
    le_of_eq_of_le (by rw [hcu, hcv, hcw, hcy]; ring) hneg
  clear hneg
  have h1 : 0 ≤ 4 * (l3 * dw) ^ 2 * (P * R * (du * dv)) := mul_nonneg (by positivity) hn
  have h2 := sq_nonneg (dv * l1 - dw * l2)
  have hsum : cu ^ 2 + cv ^ 2 + cw ^ 2 + cy ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have h3 := mul_pos hσ hc
    linarith
  clear key
  have qu := sq_nonneg cu
  have qv := sq_nonneg cv
  have qw := sq_nonneg cw
  have qy := sq_nonneg cy
  have hcy0 : cy = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) qy)
  have hcv0 : cv = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) qv)
  have hcw0 : cw = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) qw)
  have hl3 : l3 = 0 := by
    rw [hcy] at hcy0
    rcases mul_eq_zero.mp hcy0 with h | h
    · exact h
    · exact absurd (by linear_combination (1 / 2 : ℝ) * h) hd
  rw [hl3] at hcv hcw
  have hl1 : l1 = 0 := by
    rw [hcv0] at hcv
    linarith
  have hl2 : l2 = 0 := by
    rw [hcw0] at hcw
    linarith
  rcases hl with h | h | h
  · exact h hl1
  · exact h hl2
  · exact h hl3

/-- **The condition (R5) of a hub in angles.**  The center `z` has the link triangle
`u, v, w`, and the triple `z, w, y` is tight.  The angles `θu, θv, θw, θy` are the phases of the
four vectors: the cosines of the pairs with the center and of the pairs `u v`, `u w`, `v w`,
`w y` come from them.  The numbers `cuy` and `cvy` are the cosines of the pairs `u y` and
`v y`.  Then `(cos (θu - θy) - cuy) (cos (θv - θy) - cvy) sin θu sin θv < 0`.  Real-only. -/
theorem hub_quad {z u v w y : Fin 3 → ℝ} {rz ru rv rw ry θu θv θw θy cuy cvy : ℝ}
    (hrz : 0 < rz) (hru : 0 < ru) (hrv : 0 < rv) (hrw : 0 < rw) (hry : 0 < ry)
    (ez : rz ^ 2 = z ⬝ᵥ z - 1) (eu : ru ^ 2 = u ⬝ᵥ u - 1) (ev : rv ^ 2 = v ⬝ᵥ v - 1)
    (ew : rw ^ 2 = w ⬝ᵥ w - 1) (ey : ry ^ 2 = y ⬝ᵥ y - 1)
    (hzu : z ⬝ᵥ u = rz * ru * cos θu) (hzv : z ⬝ᵥ v = rz * rv * cos θv)
    (hzw : z ⬝ᵥ w = rz * rw * cos θw) (hzy : z ⬝ᵥ y = rz * ry * cos θy)
    (huv : u ⬝ᵥ v = ru * rv * cos (θu + θv)) (huw : u ⬝ᵥ w = ru * rw * cos (θu + θw))
    (hvw : v ⬝ᵥ w = rv * rw * cos (θv + θw)) (hwy : w ⬝ᵥ y = rw * ry * cos (θw + θy))
    (huy : u ⬝ᵥ y = ru * ry * cuy) (hvy : v ⬝ᵥ y = rv * ry * cvy)
    (tuv : IsTightGap (lightTripleGap z u v)) (tuw : IsTightGap (lightTripleGap z u w))
    (tvw : IsTightGap (lightTripleGap z v w)) :
    (cos (θu - θy) - cuy) * (cos (θv - θy) - cvy) * sin θu * sin θv < 0 := by
  have hz : 1 < z ⬝ᵥ z := by
    have := pow_pos hrz 2
    linarith
  have Luv := link_pair_eq ez hzu hzv huv
  have Luw := link_pair_eq ez hzu hzw huw
  have Lvw := link_pair_eq ez hzv hzw hvw
  have Lwy := link_pair_eq ez hzw hzy hwy
  have Luy := link_pair_eq ez hzu hzy huy
  have Lvy := link_pair_eq ez hzv hzy hvy
  rw [cos_add] at Luv Luw Lvw Lwy
  obtain ⟨nuv, nuw, -⟩ := ne_zero_of_mul_neg (link_triangle hz tuv tuw tvw)
  have su : sin θu ≠ 0 := by
    intro h0
    apply nuv
    rw [Luv, h0]
    ring
  have sv : sin θv ≠ 0 := by
    intro h0
    apply nuv
    rw [Luv, h0]
    ring
  have sw : sin θw ≠ 0 := by
    intro h0
    apply nuw
    rw [Luw, h0]
    ring
  have hd : rz * ru * sin θu * (rz * rv * sin θv) * (rz * rw * sin θw) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hrz.ne' hru.ne') su)
      (mul_ne_zero (mul_ne_zero hrz.ne' hrv.ne') sv)) (mul_ne_zero (mul_ne_zero hrz.ne' hrw.ne') sw)
  have key := linkQuad_neg (du := rz * ru * sin θu) (dv := rz * rv * sin θv)
    (dw := rz * rw * sin θw) (dy := rz * ry * sin θy) hz (link_self_eq ez eu hzu)
    (link_self_eq ez ev hzv) (link_self_eq ez ew hzw) (link_self_eq ez ey hzy)
    (by rw [Luv]; ring) (by rw [Luw]; ring) (by rw [Lvw]; ring) (by rw [Lwy]; ring) hd
  rw [Luy, Lvy] at key
  have hpos : 0 < rz ^ 6 * ru ^ 2 * rv ^ 2 * ry ^ 2 := by positivity
  have key2 : rz ^ 6 * ru ^ 2 * rv ^ 2 * ry ^ 2
      * ((cos (θu - θy) - cuy) * (cos (θv - θy) - cvy) * sin θu * sin θv) < 0 :=
    lt_of_eq_of_lt (by rw [cos_sub, cos_sub]; ring) key
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hpos.le hn]

/-! ## Angles and determinants -/

/-- A number with a square below `ra² rb²` is `ra rb` times the cosine of an angle of
`(0, π)`. -/
theorem exists_angle {g ra rb : ℝ} (hra : 0 < ra) (hrb : 0 < rb) (h : g ^ 2 < ra ^ 2 * rb ^ 2) :
    ∃ p : ℝ, 0 < p ∧ p < π ∧ g = ra * rb * cos p := by
  have hpos : 0 < ra * rb := mul_pos hra hrb
  have habs : |g| < ra * rb := by
    have h' : g ^ 2 < (ra * rb) ^ 2 := by
      rw [mul_pow]
      exact h
    have h'' := sq_lt_sq.mp h'
    rwa [abs_of_pos hpos] at h''
  obtain ⟨h1, h2⟩ := abs_lt.mp habs
  refine ⟨arccos (g / (ra * rb)), arccos_pos.mpr ?_, arccos_lt_pi.mpr ?_, ?_⟩
  · rw [div_lt_one hpos]
    exact h2
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [cos_arccos (by rw [le_div_iff₀ hpos]; linarith) (by rw [div_le_one hpos]; linarith)]
    field_simp

/-- **The determinant of a triple gap from the cosines of its three pairs.** -/
theorem det_gap_eq {a b c : Fin 3 → ℝ} {ra rb rc A B C : ℝ} (ea : ra ^ 2 = a ⬝ᵥ a - 1)
    (eb : rb ^ 2 = b ⬝ᵥ b - 1) (ec : rc ^ 2 = c ⬝ᵥ c - 1) (hab : a ⬝ᵥ b = ra * rb * A)
    (hac : a ⬝ᵥ c = ra * rc * B) (hbc : b ⬝ᵥ c = rb * rc * C) :
    (lightTripleGap a b c).det
      = ra ^ 2 * rb ^ 2 * rc ^ 2 * (1 - A ^ 2 - B ^ 2 - C ^ 2 + 2 * A * B * C) := by
  rw [det_lightTripleGap_eq, ← ea, ← eb, ← ec, hab, hac, hbc]
  ring

/-- A triple gap with a negative determinant has a negative cosine determinant. -/
theorem delta_neg_of_det_neg {a b c : Fin 3 → ℝ} {ra rb rc A B C : ℝ} (hra : 0 < ra)
    (hrb : 0 < rb) (hrc : 0 < rc) (ea : ra ^ 2 = a ⬝ᵥ a - 1) (eb : rb ^ 2 = b ⬝ᵥ b - 1)
    (ec : rc ^ 2 = c ⬝ᵥ c - 1) (hab : a ⬝ᵥ b = ra * rb * A) (hac : a ⬝ᵥ c = ra * rc * B)
    (hbc : b ⬝ᵥ c = rb * rc * C) (hdet : (lightTripleGap a b c).det < 0) :
    1 - A ^ 2 - B ^ 2 - C ^ 2 + 2 * A * B * C < 0 := by
  rw [det_gap_eq ea eb ec hab hac hbc] at hdet
  have hpos : 0 < ra ^ 2 * rb ^ 2 * rc ^ 2 := by positivity
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hpos.le hn]

/-- Two cosines of the same pair of vectors are equal. -/
theorem cos_eq_of_dot {x w : Fin 3 → ℝ} {rx rw c c' : ℝ} (hx : 0 < rx) (hw : 0 < rw)
    (h1 : x ⬝ᵥ w = rx * rw * c) (h2 : w ⬝ᵥ x = rw * rx * c') : c = c' := by
  rw [dotProduct_comm, h1] at h2
  have h : rx * rw * (c - c') = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' (mul_pos hx hw).ne'
  · linarith

/-! ## The twelve tight triples -/

/-- The triple gap does not change when the first two vectors change places. -/
theorem gap_swap12 (a b c : Fin 3 → ℝ) : lightTripleGap a b c = lightTripleGap b a c := by
  simp only [lightTripleGap]
  abel

/-- The triple gap does not change when the last two vectors change places. -/
theorem gap_swap23 (a b c : Fin 3 → ℝ) : lightTripleGap a b c = lightTripleGap a c b := by
  simp only [lightTripleGap]
  abel

/-- The triple gap does not change under a cyclic shift of the three vectors. -/
theorem gap_rot (a b c : Fin 3 → ℝ) : lightTripleGap a b c = lightTripleGap c a b := by
  simp only [lightTripleGap]
  abel

/-- **The twelve tight triples of the cyclic class.**  The six vectors are at the positions
`0, …, 5`.  The triples `A i = {i, i+1, i+2}` and `B i = {i, i+2, i+3}` are tight. -/
structure Tight12 (a0 a1 a2 a3 a4 a5 : Fin 3 → ℝ) : Prop where
  /-- The triple `{0, 1, 2}` is tight. -/
  A0 : IsTightGap (lightTripleGap a0 a1 a2)
  /-- The triple `{1, 2, 3}` is tight. -/
  A1 : IsTightGap (lightTripleGap a1 a2 a3)
  /-- The triple `{2, 3, 4}` is tight. -/
  A2 : IsTightGap (lightTripleGap a2 a3 a4)
  /-- The triple `{3, 4, 5}` is tight. -/
  A3 : IsTightGap (lightTripleGap a3 a4 a5)
  /-- The triple `{4, 5, 0}` is tight. -/
  A4 : IsTightGap (lightTripleGap a4 a5 a0)
  /-- The triple `{5, 0, 1}` is tight. -/
  A5 : IsTightGap (lightTripleGap a5 a0 a1)
  /-- The triple `{0, 2, 3}` is tight. -/
  B0 : IsTightGap (lightTripleGap a0 a2 a3)
  /-- The triple `{1, 3, 4}` is tight. -/
  B1 : IsTightGap (lightTripleGap a1 a3 a4)
  /-- The triple `{2, 4, 5}` is tight. -/
  B2 : IsTightGap (lightTripleGap a2 a4 a5)
  /-- The triple `{3, 5, 0}` is tight. -/
  B3 : IsTightGap (lightTripleGap a3 a5 a0)
  /-- The triple `{4, 0, 1}` is tight. -/
  B4 : IsTightGap (lightTripleGap a4 a0 a1)
  /-- The triple `{5, 1, 2}` is tight. -/
  B5 : IsTightGap (lightTripleGap a5 a1 a2)

/-- A cyclic shift of six statements. -/
theorem rot6 {P0 P1 P2 P3 P4 P5 : Prop} (h : P0 ∧ P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P0 :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.1⟩

section Vectors

variable {a0 a1 a2 a3 a4 a5 : Fin 3 → ℝ}

/-- The cyclic class does not change under the shift by one position. -/
theorem Tight12.rot (h : Tight12 a0 a1 a2 a3 a4 a5) : Tight12 a1 a2 a3 a4 a5 a0 :=
  ⟨h.A1, h.A2, h.A3, h.A4, h.A5, h.A0, h.B1, h.B2, h.B3, h.B4, h.B5, h.B0⟩

/-- The hub `0` and the first pair of its link triangle `4, 5, 1`. -/
theorem Tight12.hub_xy (h : Tight12 a0 a1 a2 a3 a4 a5) :
    IsTightGap (lightTripleGap a0 a4 a5) :=
  TightFour.isTightGap_of_eq h.A4 (gap_rot a4 a5 a0)

/-- The hub `0` and the second pair of its link triangle `4, 5, 1`. -/
theorem Tight12.hub_yw (h : Tight12 a0 a1 a2 a3 a4 a5) :
    IsTightGap (lightTripleGap a0 a5 a1) :=
  TightFour.isTightGap_of_eq h.A5 (gap_swap12 a5 a0 a1)

/-- The hub `0` and the third pair of its link triangle `4, 5, 1`. -/
theorem Tight12.hub_xw (h : Tight12 a0 a1 a2 a3 a4 a5) :
    IsTightGap (lightTripleGap a0 a4 a1) :=
  TightFour.isTightGap_of_eq h.B4 (gap_swap12 a4 a0 a1)

/-- **Each atom of the cyclic class is heavy (the report, step R1).**  The tree lemma
`Gtz.TightFour.one_lt_dot_self` applies to the triples `{0, 2, 1}`, `{0, 2, 3}` and
`{2, 1, 3}`. -/
theorem Tight12.heavy (h : Tight12 a0 a1 a2 a3 a4 a5) : 1 < a0 ⬝ᵥ a0 :=
  TightFour.one_lt_dot_self (TightFour.isTightGap_of_eq h.A0 (gap_swap23 a0 a1 a2)) h.B0
    (TightFour.isTightGap_of_eq h.A1 (gap_swap12 a1 a2 a3))

/-- The link form of the two neighbors of a position is not zero, by the triangle law. -/
theorem Tight12.link_ne (h : Tight12 a0 a1 a2 a3 a4 a5) : linkForm a0 a5 a1 ≠ 0 :=
  (ne_zero_of_mul_neg (link_triangle h.heavy h.hub_xy h.hub_xw h.hub_yw)).2.2

/-- The cosine of two consecutive atoms is strictly between `-1` and `1`. -/
theorem Tight12.pair_lt (h : Tight12 a0 a1 a2 a3 a4 a5) :
    (a0 ⬝ᵥ a1) ^ 2 < (a0 ⬝ᵥ a0 - 1) * (a1 ⬝ᵥ a1 - 1) := by
  obtain ⟨hay, haw, ryw⟩ := link_reading h.heavy h.hub_yw
  obtain ⟨-, paw⟩ := excess_pos_of_ne hay haw ryw h.link_ne
  simp only [linkExcess, linkForm] at paw
  linarith

/-- **A missing triple `{0, 1, 3}` with a determinant that is not negative has a positive
semidefinite gap (the report, step R2).**  Each pair of the triple is in a tight triple, and
`Gtz.LinkConfig.posSemidef_of_covered` applies. -/
theorem Tight12.psdC (h : Tight12 a0 a1 a2 a3 a4 a5) (hdet : 0 ≤ (lightTripleGap a0 a1 a3).det) :
    (lightTripleGap a0 a1 a3).PosSemidef :=
  posSemidef_of_covered h.A0 (TightFour.isTightGap_of_eq h.B0 (gap_swap23 a0 a2 a3))
    (TightFour.isTightGap_of_eq h.A1 (gap_swap23 a1 a2 a3)) hdet

/-- **The alternating triple `{0, 2, 4}` with a determinant that is not negative has a
positive semidefinite gap.** -/
theorem Tight12.psdAlt (h : Tight12 a0 a1 a2 a3 a4 a5)
    (hdet : 0 ≤ (lightTripleGap a0 a2 a4).det) : (lightTripleGap a0 a2 a4).PosSemidef :=
  posSemidef_of_covered (TightFour.isTightGap_of_eq h.A0 (gap_swap23 a0 a1 a2))
    (TightFour.isTightGap_of_eq h.A4 (gap_rot a4 a5 a0))
    (TightFour.isTightGap_of_eq h.A2 (gap_swap23 a2 a3 a4)) hdet

/-! ## The sign changes of the atoms -/

/-- The atom of a vector does not change under a sign change of the vector. -/
theorem atomMatrix_smul_sign {c : ℝ} (hc : c * c = 1) (a : Fin 3 → ℝ) :
    atomMatrix (c • a) = atomMatrix a := by
  ext i j
  simp only [atomMatrix, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (a i * a j) * hc

/-- The triple gap does not change under sign changes of the three vectors. -/
theorem gap_smul {c1 c2 c3 : ℝ} (h1 : c1 * c1 = 1) (h2 : c2 * c2 = 1) (h3 : c3 * c3 = 1)
    (a b c : Fin 3 → ℝ) : lightTripleGap (c1 • a) (c2 • b) (c3 • c) = lightTripleGap a b c := by
  simp only [lightTripleGap, atomMatrix_smul_sign h1, atomMatrix_smul_sign h2,
    atomMatrix_smul_sign h3]

/-- The link form under sign changes: the sign of the center has no effect, and the signs
of the two vectors multiply the form. -/
theorem linkForm_smul {c cx cy : ℝ} (hc : c * c = 1) (z x y : Fin 3 → ℝ) :
    linkForm (c • z) (cx • x) (cy • y) = cx * cy * linkForm z x y := by
  simp only [linkForm, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  linear_combination (cx * cy * ((z ⬝ᵥ z) * (x ⬝ᵥ y) - (z ⬝ᵥ x) * (z ⬝ᵥ y))) * hc

/-- The cyclic class does not change under sign changes of the six vectors. -/
theorem Tight12.smul (h : Tight12 a0 a1 a2 a3 a4 a5) {c0 c1 c2 c3 c4 c5 : ℝ}
    (h0 : c0 * c0 = 1) (h1 : c1 * c1 = 1) (h2 : c2 * c2 = 1) (h3 : c3 * c3 = 1)
    (h4 : c4 * c4 = 1) (h5 : c5 * c5 = 1) :
    Tight12 (c0 • a0) (c1 • a1) (c2 • a2) (c3 • a3) (c4 • a4) (c5 • a5) :=
  ⟨by rw [gap_smul h0 h1 h2]; exact h.A0, by rw [gap_smul h1 h2 h3]; exact h.A1,
    by rw [gap_smul h2 h3 h4]; exact h.A2, by rw [gap_smul h3 h4 h5]; exact h.A3,
    by rw [gap_smul h4 h5 h0]; exact h.A4, by rw [gap_smul h5 h0 h1]; exact h.A5,
    by rw [gap_smul h0 h2 h3]; exact h.B0, by rw [gap_smul h1 h3 h4]; exact h.B1,
    by rw [gap_smul h2 h4 h5]; exact h.B2, by rw [gap_smul h3 h5 h0]; exact h.B3,
    by rw [gap_smul h4 h0 h1]; exact h.B4, by rw [gap_smul h5 h1 h2]; exact h.B5⟩

/-- **The choice of the signs (the report, step R7).**  Three nonzero numbers `x, y, z` get
the same sign `-ε` after the multiplication by `α`, `β` and `α β`, for some signs `α, β`. -/
theorem sign_choice {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ α β ε : ℝ, (α = 1 ∨ α = -1) ∧ (β = 1 ∨ β = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      ε * (α * x) < 0 ∧ ε * (β * y) < 0 ∧ ε * (α * β * z) < 0 := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy <;>
    rcases lt_or_gt_of_ne hz with hz | hz
  · exact ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, by linarith, by linarith, by linarith⟩
  · exact ⟨-1, -1, -1, Or.inr rfl, Or.inr rfl, Or.inr rfl, by linarith, by linarith,
      by linarith⟩
  · exact ⟨-1, 1, -1, Or.inr rfl, Or.inl rfl, Or.inr rfl, by linarith, by linarith,
      by linarith⟩
  · exact ⟨1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by linarith, by linarith, by linarith⟩
  · exact ⟨1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by linarith, by linarith,
      by linarith⟩
  · exact ⟨-1, 1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl, by linarith, by linarith, by linarith⟩
  · exact ⟨-1, -1, 1, Or.inr rfl, Or.inr rfl, Or.inl rfl, by linarith, by linarith,
      by linarith⟩
  · exact ⟨1, 1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl, by linarith, by linarith, by linarith⟩

/-! ## The base data: the radii and the six angles -/

/-- **The base data of a cyclic configuration (the report, the model (M1)).**  The number
`r i` is the square root of `|a i|² - 1`.  The angle `p i` of `(0, π)` gives the cosine of the
consecutive pair `a i, a (i+1)`. -/
structure Base (a0 a1 a2 a3 a4 a5 : Fin 3 → ℝ) (r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5 : ℝ) :
    Prop where
  /-- The twelve triples are tight. -/
  tight : Tight12 a0 a1 a2 a3 a4 a5
  /-- The six angles are in `(0, π)`. -/
  box : InBox p0 p1 p2 p3 p4 p5
  /-- The six radii are positive. -/
  rpos : 0 < r0 ∧ 0 < r1 ∧ 0 < r2 ∧ 0 < r3 ∧ 0 < r4 ∧ 0 < r5
  /-- The square of a radius is the square norm minus one. -/
  rsq : r0 ^ 2 = a0 ⬝ᵥ a0 - 1 ∧ r1 ^ 2 = a1 ⬝ᵥ a1 - 1 ∧ r2 ^ 2 = a2 ⬝ᵥ a2 - 1 ∧
    r3 ^ 2 = a3 ⬝ᵥ a3 - 1 ∧ r4 ^ 2 = a4 ⬝ᵥ a4 - 1 ∧ r5 ^ 2 = a5 ⬝ᵥ a5 - 1
  /-- The cosines of the six consecutive pairs. -/
  m1 : a0 ⬝ᵥ a1 = r0 * r1 * cos p0 ∧ a1 ⬝ᵥ a2 = r1 * r2 * cos p1 ∧
    a2 ⬝ᵥ a3 = r2 * r3 * cos p2 ∧ a3 ⬝ᵥ a4 = r3 * r4 * cos p3 ∧
    a4 ⬝ᵥ a5 = r4 * r5 * cos p4 ∧ a5 ⬝ᵥ a0 = r5 * r0 * cos p5

/-- **A cyclic configuration has base data.**  The radii are square roots, and the angles
are arccosines.  Each consecutive pair has a cosine strictly between `-1` and `1`. -/
theorem Tight12.exists_base (h : Tight12 a0 a1 a2 a3 a4 a5) :
    ∃ r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5 : ℝ,
      Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5 := by
  have h1 := h.rot
  have h2 := h1.rot
  have h3 := h2.rot
  have h4 := h3.rot
  have h5 := h4.rot
  have hs : ∀ {z : Fin 3 → ℝ}, 1 < z ⬝ᵥ z →
      0 < Real.sqrt (z ⬝ᵥ z - 1) ∧ Real.sqrt (z ⬝ᵥ z - 1) ^ 2 = z ⬝ᵥ z - 1 :=
    fun hz => ⟨Real.sqrt_pos.mpr (sub_pos.mpr hz), Real.sq_sqrt (sub_pos.mpr hz).le⟩
  have key : ∀ {z w : Fin 3 → ℝ}, 1 < z ⬝ᵥ z → 1 < w ⬝ᵥ w →
      (z ⬝ᵥ w) ^ 2 < (z ⬝ᵥ z - 1) * (w ⬝ᵥ w - 1) →
      ∃ p : ℝ, (0 < p ∧ p < π) ∧
        z ⬝ᵥ w = Real.sqrt (z ⬝ᵥ z - 1) * Real.sqrt (w ⬝ᵥ w - 1) * cos p := by
    intro z w hz hw hlt
    obtain ⟨p, hp0, hp1, hp⟩ := exists_angle (g := z ⬝ᵥ w) (hs hz).1 (hs hw).1
      (by rw [(hs hz).2, (hs hw).2]; exact hlt)
    exact ⟨p, ⟨hp0, hp1⟩, hp⟩
  obtain ⟨p0, b0, e0⟩ := key h.heavy h1.heavy h.pair_lt
  obtain ⟨p1, b1, e1⟩ := key h1.heavy h2.heavy h1.pair_lt
  obtain ⟨p2, b2, e2⟩ := key h2.heavy h3.heavy h2.pair_lt
  obtain ⟨p3, b3, e3⟩ := key h3.heavy h4.heavy h3.pair_lt
  obtain ⟨p4, b4, e4⟩ := key h4.heavy h5.heavy h4.pair_lt
  obtain ⟨p5, b5, e5⟩ := key h5.heavy h.heavy h5.pair_lt
  exact ⟨_, _, _, _, _, _, p0, p1, p2, p3, p4, p5, h, ⟨b0, b1, b2, b3, b4, b5⟩,
    ⟨(hs h.heavy).1, (hs h1.heavy).1, (hs h2.heavy).1, (hs h3.heavy).1, (hs h4.heavy).1,
      (hs h5.heavy).1⟩,
    ⟨(hs h.heavy).2, (hs h1.heavy).2, (hs h2.heavy).2, (hs h3.heavy).2, (hs h4.heavy).2,
      (hs h5.heavy).2⟩, ⟨e0, e1, e2, e3, e4, e5⟩⟩

variable {r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5 : ℝ}

/-- The base data do not change under the shift by one position. -/
theorem Base.rot (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5) :
    Base a1 a2 a3 a4 a5 a0 r1 r2 r3 r4 r5 r0 p1 p2 p3 p4 p5 p0 :=
  ⟨B.tight.rot, B.box.rot, rot6 B.rpos, rot6 B.rsq, rot6 B.m1⟩

/-- **The model (M2) at the hub `0`.**  The cosine of the pair `5, 1` is the cosine of
`p5 + p0` if the link form of the hub is negative, and of `p5 - p0` if it is positive. -/
theorem Base.m2 (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5) :
    (linkForm a0 a5 a1 < 0 → a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 + p0)) ∧
      (0 < linkForm a0 a5 a1 → a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 - p0)) := by
  obtain ⟨hr0, hr1, -, -, -, hr5⟩ := B.rpos
  obtain ⟨e0, e1, -, -, -, e5⟩ := B.rsq
  obtain ⟨m0, -, -, -, -, m5⟩ := B.m1
  obtain ⟨⟨u0, v0⟩, -, -, -, -, u5, v5⟩ := B.box
  exact hub_first hr0 hr5 hr1 e0 e5 e1 (sin_pos_of_pos_of_lt_pi u5 v5)
    (sin_pos_of_pos_of_lt_pi u0 v0) m5 m0 B.tight.hub_yw

/-- **The model (M3) at the hub `0`, the general form.**  The phases of the link triangle
`4, 5, 1` are `θx, p5, θw`. -/
theorem Base.m3 (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5) {θx θw : ℝ}
    (hxz : a4 ⬝ᵥ a0 = r4 * r0 * cos θx) (hzw : a0 ⬝ᵥ a1 = r0 * r1 * cos θw)
    (hxy : a4 ⬝ᵥ a5 = r4 * r5 * cos (θx + p5)) (hyw : a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 + θw)) :
    a4 ⬝ᵥ a1 = r4 * r1 * cos (θx + θw) := by
  obtain ⟨hr0, -, -, -, -, hr5⟩ := B.rpos
  obtain ⟨e0, -, -, -, -, e5⟩ := B.rsq
  exact hub_third hr0 hr5 e0 e5 hxz B.m1.2.2.2.2.2 hzw hxy hyw B.tight.hub_xy B.tight.hub_yw
    B.tight.hub_xw

/-- The model (M3) at the hub `0`, when the hubs `5` and `0` have the sign minus. -/
theorem Base.m3mm (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (m25 : a4 ⬝ᵥ a0 = r4 * r0 * cos (p4 - p5)) (m20 : a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 - p0)) :
    a4 ⬝ᵥ a1 = r4 * r1 * cos (p4 - p5 - p0) := by
  have h := B.m3 (θx := p4 - p5) (θw := -p0) m25 (by rw [cos_neg]; exact B.m1.1)
    (by rw [sub_add_cancel]; exact B.m1.2.2.2.2.1) (by rw [← sub_eq_add_neg]; exact m20)
  rwa [← sub_eq_add_neg] at h

/-- The model (M3) at the hub `0`, when the hubs `5` and `0` have the sign plus. -/
theorem Base.m3pp (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (m25 : a4 ⬝ᵥ a0 = r4 * r0 * cos (p4 + p5)) (m20 : a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 + p0)) :
    a4 ⬝ᵥ a1 = r4 * r1 * cos (p0 - p5 - p4) := by
  have h := B.m3 (θx := -(p4 + p5)) (θw := p0) (by rw [cos_neg]; exact m25) B.m1.1
    (by rw [show -(p4 + p5) + p5 = -p4 by ring, cos_neg]; exact B.m1.2.2.2.2.1) m20
  rwa [show -(p4 + p5) + p0 = p0 - p5 - p4 by ring] at h

/-- The model (M3) at the hub `0`, when the hub `5` has the sign minus and the hub `0` has
the sign plus. -/
theorem Base.m3mp (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (m25 : a4 ⬝ᵥ a0 = r4 * r0 * cos (p4 - p5)) (m20 : a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 + p0)) :
    a4 ⬝ᵥ a1 = r4 * r1 * cos (p4 - p5 + p0) :=
  B.m3 (θx := p4 - p5) (θw := p0) m25 B.m1.1
    (by rw [sub_add_cancel]; exact B.m1.2.2.2.2.1) m20

/-- The model (M3) at the hub `0`, when the hub `5` has the sign plus and the hub `0` has
the sign minus. -/
theorem Base.m3pm (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (m25 : a4 ⬝ᵥ a0 = r4 * r0 * cos (p4 + p5)) (m20 : a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 - p0)) :
    a4 ⬝ᵥ a1 = r4 * r1 * cos (p4 + p5 + p0) := by
  have h := B.m3 (θx := -(p4 + p5)) (θw := -p0) (by rw [cos_neg]; exact m25)
    (by rw [cos_neg]; exact B.m1.1)
    (by rw [show -(p4 + p5) + p5 = -p4 by ring, cos_neg]; exact B.m1.2.2.2.2.1)
    (by rw [← sub_eq_add_neg]; exact m20)
  rwa [show -(p4 + p5) + -p0 = -(p4 + p5 + p0) by ring, cos_neg] at h

/-- The link triangle `4, 5, 1` of the hub `0` below the level, in the sector `(-,-)`. -/
theorem Base.mm_below (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (m20 : a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 - p0)) (m30 : a4 ⬝ᵥ a1 = r4 * r1 * cos (p4 - p5 - p0))
    (hdet : (lightTripleGap a4 a5 a1).det < 0) : (p4 < p5 ∧ p4 < p0) ∨ (p5 < p4 ∧ p0 < p4) := by
  obtain ⟨-, hr1, -, -, hr4, hr5⟩ := B.rpos
  obtain ⟨-, e1, -, -, e4, e5⟩ := B.rsq
  obtain ⟨⟨u0, v0⟩, -, -, -, ⟨u4, v4⟩, u5, v5⟩ := B.box
  exact mm_tri u4 v4 u5 v5 u0 v0
    (delta_neg_of_det_neg hr4 hr5 hr1 e4 e5 e1 B.m1.2.2.2.2.1 m30 m20 hdet)

/-- The link triangle `4, 5, 1` of the hub `0` below the level, when the hub `5` has the
sign plus and the hub `0` has the sign minus. -/
theorem Base.pm_below (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (m20 : a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 - p0)) (m30 : a4 ⬝ᵥ a1 = r4 * r1 * cos (p4 + p5 + p0))
    (hdet : (lightTripleGap a4 a5 a1).det < 0) : 0 < sin (p4 + p5) * sin (p4 + p0) := by
  obtain ⟨-, hr1, -, -, hr4, hr5⟩ := B.rpos
  obtain ⟨-, e1, -, -, e4, e5⟩ := B.rsq
  obtain ⟨⟨u0, v0⟩, -, -, -, -, u5, v5⟩ := B.box
  exact pm_tri u5 v5 u0 v0
    (delta_neg_of_det_neg hr4 hr5 hr1 e4 e5 e1 B.m1.2.2.2.2.1 m30 m20 hdet)

/-- **The condition (R5) at the hub `0` in the sector `(+,+)`.**  The five atoms are at the
positions `4, 5, 0, 1, 2`. -/
theorem Base.R0pp (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5) {h : ℝ}
    (m25 : a4 ⬝ᵥ a0 = r4 * r0 * cos (p4 + p5)) (m20 : a5 ⬝ᵥ a1 = r5 * r1 * cos (p5 + p0))
    (m21 : a0 ⬝ᵥ a2 = r0 * r2 * cos (p0 + p1)) (m23 : a2 ⬝ᵥ a4 = r2 * r4 * cos (p2 + p3))
    (m30 : a4 ⬝ᵥ a1 = r4 * r1 * cos (p0 - p5 - p4))
    (m31 : a5 ⬝ᵥ a2 = r5 * r2 * cos (p1 - p0 - p5))
    (hh : 2 * h = p0 + p1 + p2 + p3 + p4 + p5) :
    sin (p4 + p5) * sin (p5 + p0) * sin (h - (p4 + p5)) * sin (h - (p0 + p1)) < 0 := by
  obtain ⟨hr0, hr1, hr2, -, hr4, hr5⟩ := B.rpos
  obtain ⟨e0, e1, e2, -, e4, e5⟩ := B.rsq
  obtain ⟨m0, m1, -, -, m4, m5⟩ := B.m1
  obtain ⟨-, ⟨u1, v1⟩, -, -, -, u5, v5⟩ := B.box
  have raw := hub_quad (z := a0) (u := a4) (v := a5) (w := a1) (y := a2) (θu := -(p4 + p5))
    (θv := p5) (θw := p0) (θy := -(p0 + p1)) (cuy := cos (p2 + p3))
    (cvy := cos (p1 - p0 - p5)) hr0 hr4 hr5 hr1 hr2 e0 e4 e5 e1 e2
    (by rw [dotProduct_comm, m25, cos_neg]; ring) (by rw [dotProduct_comm, m5]; ring) m0
    (by rw [cos_neg]; exact m21)
    (by rw [show -(p4 + p5) + p5 = -p4 by ring, cos_neg]; exact m4)
    (by rw [show -(p4 + p5) + p0 = p0 - p5 - p4 by ring]; exact m30) m20
    (by rw [show p0 + -(p0 + p1) = -p1 by ring, cos_neg]; exact m1)
    (by rw [dotProduct_comm, m23]; ring) m31 B.tight.hub_xy B.tight.hub_xw B.tight.hub_yw
  rw [show -(p4 + p5) - -(p0 + p1) = p0 + p1 - (p4 + p5) by ring,
    show p5 - -(p0 + p1) = p5 + p0 + p1 by ring] at raw
  exact pp_R u5 v5 u1 v1 (by linarith) raw

/-! ## The four sectors on the vectors -/

/-- **The sector `(+,+)` has no configuration (the report, 3.3 and 3.6 (a)).**  Each of the
six hubs has a negative link form of its two neighbors. -/
theorem sector_pp (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (l0 : linkForm a0 a5 a1 < 0) (l1 : linkForm a1 a0 a2 < 0) (l2 : linkForm a2 a1 a3 < 0)
    (l3 : linkForm a3 a2 a4 < 0) (l4 : linkForm a4 a3 a5 < 0) (l5 : linkForm a5 a4 a0 < 0) :
    False := by
  have B1 := B.rot
  have B2 := B1.rot
  have B3 := B2.rot
  have B4 := B3.rot
  have B5 := B4.rot
  have m20 := B.m2.1 l0
  have m21 := B1.m2.1 l1
  have m22 := B2.m2.1 l2
  have m23 := B3.m2.1 l3
  have m24 := B4.m2.1 l4
  have m25 := B5.m2.1 l5
  have m30 := B.m3pp m25 m20
  have m31 := B1.m3pp m20 m21
  have m32 := B2.m3pp m21 m22
  have m33 := B3.m3pp m22 m23
  have m34 := B4.m3pp m23 m24
  have m35 := B5.m3pp m24 m25
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := B.rpos
  obtain ⟨h, hh⟩ : ∃ h : ℝ, 2 * h = p0 + p1 + p2 + p3 + p4 + p5 :=
    ⟨(p0 + p1 + p2 + p3 + p4 + p5) / 2, by ring⟩
  exact pp_false B.box hh (cos_eq_of_dot hr4 hr1 m30 m33) (cos_eq_of_dot hr5 hr2 m31 m34)
    (cos_eq_of_dot hr0 hr3 m32 m35) (B.R0pp m25 m20 m21 m23 m30 m31 hh)
    (B1.R0pp m20 m21 m22 m24 m31 m32 (by linarith))
    (B2.R0pp m21 m22 m23 m25 m32 m33 (by linarith))
    (B3.R0pp m22 m23 m24 m20 m33 m34 (by linarith))
    (B4.R0pp m23 m24 m25 m21 m34 m35 (by linarith))
    (B5.R0pp m24 m25 m20 m22 m35 m30 (by linarith))

/-- **The sector `(-,-)` (the report, 3.2).**  Each of the six hubs has a positive link form
of its two neighbors.  Then the six link triangles are not all below the level. -/
theorem sector_mm (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (l0 : 0 < linkForm a0 a5 a1) (l1 : 0 < linkForm a1 a0 a2) (l2 : 0 < linkForm a2 a1 a3)
    (l3 : 0 < linkForm a3 a2 a4) (l4 : 0 < linkForm a4 a3 a5) (l5 : 0 < linkForm a5 a4 a0)
    (d0 : (lightTripleGap a0 a1 a3).det < 0) (d1 : (lightTripleGap a1 a2 a4).det < 0)
    (d2 : (lightTripleGap a2 a3 a5).det < 0) (d3 : (lightTripleGap a3 a4 a0).det < 0)
    (d4 : (lightTripleGap a4 a5 a1).det < 0) (d5 : (lightTripleGap a5 a0 a2).det < 0) :
    False := by
  have B1 := B.rot
  have B2 := B1.rot
  have B3 := B2.rot
  have B4 := B3.rot
  have B5 := B4.rot
  have m20 := B.m2.2 l0
  have m21 := B1.m2.2 l1
  have m22 := B2.m2.2 l2
  have m23 := B3.m2.2 l3
  have m24 := B4.m2.2 l4
  have m25 := B5.m2.2 l5
  have m30 := B.m3mm m25 m20
  have m31 := B1.m3mm m20 m21
  have m32 := B2.m3mm m21 m22
  have m33 := B3.m3mm m22 m23
  have m34 := B4.m3mm m23 m24
  have m35 := B5.m3mm m24 m25
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := B.rpos
  exact mm_false B.box (cos_eq_of_dot hr4 hr1 m30 m33) (cos_eq_of_dot hr5 hr2 m31 m34)
    (cos_eq_of_dot hr0 hr3 m32 m35) (B2.mm_below m22 m32 d0) (B3.mm_below m23 m33 d1)
    (B4.mm_below m24 m34 d2) (B5.mm_below m25 m35 d3) (B.mm_below m20 m30 d4)
    (B1.mm_below m21 m31 d5)

/-- **The sector `(+,-)` (the report, 3.4).**  The even hubs have a negative link form and
the odd hubs have a positive link form.  Then the alternating triple of the even positions
and the three link triangles of the odd hubs are not all below the level. -/
theorem sector_pm (B : Base a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5 p0 p1 p2 p3 p4 p5)
    (l0 : linkForm a0 a5 a1 < 0) (l1 : 0 < linkForm a1 a0 a2) (l2 : linkForm a2 a1 a3 < 0)
    (l3 : 0 < linkForm a3 a2 a4) (l4 : linkForm a4 a3 a5 < 0) (l5 : 0 < linkForm a5 a4 a0)
    (dA : (lightTripleGap a0 a2 a4).det < 0) (d1 : (lightTripleGap a1 a2 a4).det < 0)
    (d3 : (lightTripleGap a3 a4 a0).det < 0) (d5 : (lightTripleGap a5 a0 a2).det < 0) :
    False := by
  have B1 := B.rot
  have B2 := B1.rot
  have B3 := B2.rot
  have B4 := B3.rot
  have B5 := B4.rot
  have m20 := B.m2.1 l0
  have m21 := B1.m2.2 l1
  have m22 := B2.m2.1 l2
  have m23 := B3.m2.2 l3
  have m24 := B4.m2.1 l4
  have m25 := B5.m2.2 l5
  have m30 := B.m3mp m25 m20
  have m31 := B1.m3pm m20 m21
  have m32 := B2.m3mp m21 m22
  have m33 := B3.m3pm m22 m23
  have m34 := B4.m3mp m23 m24
  have m35 := B5.m3pm m24 m25
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := B.rpos
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := B.rsq
  have alt := delta_neg_of_det_neg (B := cos (p4 - p5)) hr0 hr2 hr4 e0 e2 e4 m21
    (by rw [dotProduct_comm, m25]; ring) m23 dA
  exact pm_false B.box (cos_eq_of_dot hr4 hr1 m30 m33) (cos_eq_of_dot hr5 hr2 m31 m34)
    (cos_eq_of_dot hr0 hr3 m32 m35) alt (B3.pm_below m23 m33 d1) (B5.pm_below m25 m35 d3)
    (B1.pm_below m21 m31 d5)

/-! ## The conclusion on the determinants -/

/-- One of the eight missing triples has a gap with a determinant that is not negative.
The first six triples are `{j, j+1, j+3}`, and the last two triples are `{0, 2, 4}` and
`{1, 3, 5}`. -/
def MissingDet (a0 a1 a2 a3 a4 a5 : Fin 3 → ℝ) : Prop :=
  0 ≤ (lightTripleGap a0 a1 a3).det ∨ 0 ≤ (lightTripleGap a1 a2 a4).det ∨
    0 ≤ (lightTripleGap a2 a3 a5).det ∨ 0 ≤ (lightTripleGap a3 a4 a0).det ∨
    0 ≤ (lightTripleGap a4 a5 a1).det ∨ 0 ≤ (lightTripleGap a5 a0 a2).det ∨
    0 ≤ (lightTripleGap a0 a2 a4).det ∨ 0 ≤ (lightTripleGap a1 a3 a5).det

/-- The conclusion does not change under sign changes of the six vectors. -/
theorem MissingDet.of_smul {c0 c1 c2 c3 c4 c5 : ℝ} (h0 : c0 * c0 = 1) (h1 : c1 * c1 = 1)
    (h2 : c2 * c2 = 1) (h3 : c3 * c3 = 1) (h4 : c4 * c4 = 1) (h5 : c5 * c5 = 1)
    (h : MissingDet (c0 • a0) (c1 • a1) (c2 • a2) (c3 • a3) (c4 • a4) (c5 • a5)) :
    MissingDet a0 a1 a2 a3 a4 a5 := by
  unfold MissingDet at h ⊢
  rwa [gap_smul h0 h1 h3, gap_smul h1 h2 h4, gap_smul h2 h3 h5, gap_smul h3 h4 h0,
    gap_smul h4 h5 h1, gap_smul h5 h0 h2, gap_smul h0 h2 h4, gap_smul h1 h3 h5] at h

/-- **THEOREM I IN THE NORMAL FORM.**  The even hubs have the sign `ε` and the odd hubs have
the sign `η`.  The four sectors are `Gtz.Cyclic12.sector_pp`, `Gtz.Cyclic12.sector_pm`, its
image under the shift by one position, and `Gtz.Cyclic12.sector_mm`. -/
theorem missingDet_of_normal (h : Tight12 a0 a1 a2 a3 a4 a5) {ε η : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hη : η = 1 ∨ η = -1) (E0 : ε * linkForm a0 a5 a1 < 0) (E1 : η * linkForm a1 a0 a2 < 0)
    (E2 : ε * linkForm a2 a1 a3 < 0) (E3 : η * linkForm a3 a2 a4 < 0)
    (E4 : ε * linkForm a4 a3 a5 < 0) (E5 : η * linkForm a5 a4 a0 < 0) :
    MissingDet a0 a1 a2 a3 a4 a5 := by
  by_contra hno
  simp only [MissingDet, not_or, not_le] at hno
  obtain ⟨d0, d1, d2, d3, d4, d5, dA0, dA1⟩ := hno
  obtain ⟨r0, r1, r2, r3, r4, r5, p0, p1, p2, p3, p4, p5, B⟩ := h.exists_base
  rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
  · exact sector_pp B (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  · exact sector_pm B (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) dA0 d1 d3 d5
  · exact sector_pm B.rot (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) dA1 d2 d4 d0
  · exact sector_mm B (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) d0 d1 d2 d3 d4 d5

/-- **THEOREM I ON THE DETERMINANTS.**  The twelve triples of the cyclic class are tight.
Then one of the eight missing triples has a gap with a determinant that is not negative.
Sign changes of the atoms `0, 3, 4, 5` give the normal form (the report, step R7). -/
theorem missingDet (h : Tight12 a0 a1 a2 a3 a4 a5) : MissingDet a0 a1 a2 a3 a4 a5 := by
  have h1 := h.rot
  have h2 := h1.rot
  have h3 := h2.rot
  have h4 := h3.rot
  have h5 := h4.rot
  obtain ⟨α, β, ε, hα, hβ, hε, e0, e2, e4⟩ := sign_choice h.link_ne h2.link_ne h4.link_ne
  obtain ⟨α', β', η, hα', hβ', hη, e1, e3, e5⟩ :=
    sign_choice h1.link_ne h3.link_ne h5.link_ne
  have sq : ∀ {c : ℝ}, c = 1 ∨ c = -1 → c * c = 1 := by
    rintro c (rfl | rfl) <;> norm_num
  have q1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have hb := h.smul (sq hα') q1 q1 (sq hβ) (sq hβ') (sq hα)
  refine MissingDet.of_smul (sq hα') q1 q1 (sq hβ) (sq hβ') (sq hα)
    (missingDet_of_normal hb hε hη ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [linkForm_smul (sq hα')]
    linarith
  · rw [linkForm_smul q1]
    linarith
  · rw [linkForm_smul q1]
    linarith
  · rw [linkForm_smul (sq hβ)]
    linarith
  · rw [linkForm_smul (sq hβ')]
    linarith
  · rw [linkForm_smul (sq hα)]
    linarith

end Vectors

/-! ## The count of the argmax family -/

/-- The twelve triples of the cyclic class as sets of positions. -/
def positions12 : Finset (Finset (Fin 6)) :=
  (Finset.univ.image fun i : Fin 6 => ({i, i + 1, i + 2} : Finset (Fin 6))) ∪
    (Finset.univ.image fun i : Fin 6 => ({i, i + 2, i + 3} : Finset (Fin 6)))

/-- **A family that holds the cyclic class and one more triple has thirteen triples.**  The
labelling `b` is injective, and the positions `x, y, z` make a triple that is not one of the
twelve position triples. -/
theorem thirteen_le_card {family : Finset (Finset (Fin 6))} {b : Fin 6 → Fin 6}
    (hinj : Function.Injective b)
    (mA : ∀ i : Fin 6, ({b i, b (i + 1), b (i + 2)} : Finset (Fin 6)) ∈ family)
    (mB : ∀ i : Fin 6, ({b i, b (i + 2), b (i + 3)} : Finset (Fin 6)) ∈ family) {x y z : Fin 6}
    (hcard : (insert ({x, y, z} : Finset (Fin 6)) positions12).card = 13)
    (hT : ({b x, b y, b z} : Finset (Fin 6)) ∈ family) : 13 ≤ family.card := by
  have himg : ∀ u v w : Fin 6, Finset.image b {u, v, w} = {b u, b v, b w} := by
    intro u v w
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have hsub : (insert ({x, y, z} : Finset (Fin 6)) positions12).image (Finset.image b)
      ⊆ family := by
    intro S hS
    obtain ⟨T, hT', rfl⟩ := Finset.mem_image.mp hS
    rcases Finset.mem_insert.mp hT' with rfl | hT'
    · rw [himg]
      exact hT
    · rcases Finset.mem_union.mp hT' with hm | hm
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
        rw [himg]
        exact mA i
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
        rw [himg]
        exact mB i
  calc 13 = ((insert ({x, y, z} : Finset (Fin 6)) positions12).image (Finset.image b)).card := by
        rw [Finset.card_image_of_injective _ (Finset.image_injective hinj), hcard]
    _ ≤ family.card := Finset.card_le_card hsub

end Cyclic12

/-! ## Theorem I -/

/-- **THEOREM I, THE VECTOR FORM (the cyclic class 12.I).**  The six vectors `a 0, …, a 5`
are in the cyclic order.  The twelve triples `{i, i+1, i+2}` and `{i, i+2, i+3}` are tight.
Then one of the eight other triples, `{i, i+1, i+3}` or one of the two alternating triples,
has a positive semidefinite gap.  There is no other hypothesis.  Real-only. -/
theorem exists_posSemidef_of_cyclic {a : Fin 6 → Fin 3 → ℝ}
    (hA : ∀ i : Fin 6, IsTightGap (lightTripleGap (a i) (a (i + 1)) (a (i + 2))))
    (hB : ∀ i : Fin 6, IsTightGap (lightTripleGap (a i) (a (i + 2)) (a (i + 3)))) :
    (∃ i : Fin 6, (lightTripleGap (a i) (a (i + 1)) (a (i + 3))).PosSemidef) ∨
      (lightTripleGap (a 0) (a 2) (a 4)).PosSemidef ∨
      (lightTripleGap (a 1) (a 3) (a 5)).PosSemidef := by
  have h : Cyclic12.Tight12 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) :=
    ⟨hA 0, hA 1, hA 2, hA 3, hA 4, hA 5, hB 0, hB 1, hB 2, hB 3, hB 4, hB 5⟩
  rcases Cyclic12.missingDet h with d | d | d | d | d | d | d | d
  · exact Or.inl ⟨0, h.psdC d⟩
  · exact Or.inl ⟨1, h.rot.psdC d⟩
  · exact Or.inl ⟨2, h.rot.rot.psdC d⟩
  · exact Or.inl ⟨3, h.rot.rot.rot.psdC d⟩
  · exact Or.inl ⟨4, h.rot.rot.rot.rot.psdC d⟩
  · exact Or.inl ⟨5, h.rot.rot.rot.rot.rot.psdC d⟩
  · exact Or.inr (Or.inl (h.psdAlt d))
  · exact Or.inr (Or.inr (h.rot.psdAlt d))

/-! ## The crux form -/

/-- The cyclic class in a family of triples, with the cyclic order `b 0, …, b 5`.  The
labelling `b` is injective, and the twelve triples `{b i, b (i+1), b (i+2)}` and
`{b i, b (i+2), b (i+3)}` are in the family. -/
def IsCyclicTwelveConfiguration (family : Finset (Finset (Fin 6))) (b : Fin 6 → Fin 6) : Prop :=
  Function.Injective b ∧
    (∀ i : Fin 6, ({b i, b (i + 1), b (i + 2)} : Finset (Fin 6)) ∈ family) ∧
    (∀ i : Fin 6, ({b i, b (i + 2), b (i + 3)} : Finset (Fin 6)) ∈ family)

/-- **NO CRUX HAS THE CYCLIC CLASS IN ITS ARGMAX FAMILY.**  The twelve triples are tight for
the scaled atoms (`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`).  Theorem I gives a missing
triple with a positive semidefinite scaled gap.  This triple is in the argmax family
(`Gtz.SixThreeCrux.not_posSemidef_cruxScaledGap_of_notMem`).  A triple `{j, j+1, j+3}` makes
the tight four-set `{j, j+1, j+2, j+3}`, against `Gtz.SixThreeCrux.false_of_isTightFourSet`.
An alternating triple makes thirteen argmax triples, against
`Gtz.SixThreeCrux.card_chartArgmaxFamily_le_twelve`.  Real-only. -/
theorem SixThreeCrux.false_of_cyclicTwelve_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b : Fin 6 → Fin 6}
    (hconfig : IsCyclicTwelveConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b) : False := by
  obtain ⟨hinj, mA, mB⟩ := hconfig
  have i1 : ∀ i : Fin 6, i ≠ i + 1 := by decide
  have i2 : ∀ i : Fin 6, i ≠ i + 2 := by decide
  have i3 : ∀ i : Fin 6, i ≠ i + 3 := by decide
  have i12 : ∀ i : Fin 6, i + 1 ≠ i + 2 := by decide
  have i13 : ∀ i : Fin 6, i + 1 ≠ i + 3 := by decide
  have i23 : ∀ i : Fin 6, i + 2 ≠ i + 3 := by decide
  have e1 : ∀ i : Fin 6, i + 1 + 1 = i + 2 := by decide
  have e2 : ∀ i : Fin 6, i + 1 + 2 = i + 3 := by decide
  have hA : ∀ i : Fin 6, IsTightGap (lightTripleGap (cruxScaledAtom crux (b i))
      (cruxScaledAtom crux (b (i + 1))) (cruxScaledAtom crux (b (i + 2)))) := fun i =>
    crux.isTightGap_cruxScaledAtom (hinj.ne (i1 i)) (hinj.ne (i2 i)) (hinj.ne (i12 i)) (mA i)
  have hB : ∀ i : Fin 6, IsTightGap (lightTripleGap (cruxScaledAtom crux (b i))
      (cruxScaledAtom crux (b (i + 2))) (cruxScaledAtom crux (b (i + 3)))) := fun i =>
    crux.isTightGap_cruxScaledAtom (hinj.ne (i2 i)) (hinj.ne (i3 i)) (hinj.ne (i23 i)) (mB i)
  have hceiling := crux.card_chartArgmaxFamily_le_twelve
  rcases exists_posSemidef_of_cyclic (a := fun i => cruxScaledAtom crux (b i)) hA hB with
    ⟨j, hj⟩ | h0 | h1
  · have hmem : ({b j, b (j + 1), b (j + 3)} : Finset (Fin 6))
        ∈ chartArgmaxFamily (chartPointOfDesign crux.design) := by
      by_contra hnot
      exact crux.not_posSemidef_cruxScaledGap_of_notMem (hinj.ne (i1 j)) (hinj.ne (i3 j))
        (hinj.ne (i13 j)) hnot hj
    have m4 := mA (j + 1)
    rw [e1, e2] at m4
    exact crux.false_of_isTightFourSet ⟨hinj.ne (i1 j), hinj.ne (i2 j), hinj.ne (i3 j),
      hinj.ne (i12 j), hinj.ne (i13 j), hinj.ne (i23 j), mA j, hmem, mB j, m4⟩
  · have hmem : ({b 0, b 2, b 4} : Finset (Fin 6))
        ∈ chartArgmaxFamily (chartPointOfDesign crux.design) := by
      by_contra hnot
      exact crux.not_posSemidef_cruxScaledGap_of_notMem
        (hinj.ne (show (0 : Fin 6) ≠ 2 by decide)) (hinj.ne (show (0 : Fin 6) ≠ 4 by decide))
        (hinj.ne (show (2 : Fin 6) ≠ 4 by decide)) hnot h0
    have h13 := Cyclic12.thirteen_le_card hinj mA mB (x := 0) (y := 2) (z := 4) (by decide) hmem
    omega
  · have hmem : ({b 1, b 3, b 5} : Finset (Fin 6))
        ∈ chartArgmaxFamily (chartPointOfDesign crux.design) := by
      by_contra hnot
      exact crux.not_posSemidef_cruxScaledGap_of_notMem
        (hinj.ne (show (1 : Fin 6) ≠ 3 by decide)) (hinj.ne (show (1 : Fin 6) ≠ 5 by decide))
        (hinj.ne (show (3 : Fin 6) ≠ 5 by decide)) hnot h1
    have h13 := Cyclic12.thirteen_le_card hinj mA mB (x := 1) (y := 3) (z := 5) (by decide) hmem
    omega

end Gtz
