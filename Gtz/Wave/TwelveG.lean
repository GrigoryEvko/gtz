/-
# The class 12.G of twelve tight triples (agent LA19)

## What this module does

The class 12.G is the family of the twelve triples
`125 134 136 145 146 156 234 235 236 246 256 345` of six labels.  This module proves Theorem G12
of agent CF16 (report `cf16_report.txt`, section 3) in the form of agent VR4 (report
`vr4_report.txt`, sections 2.2 to 2.4: no machine identity, no Lemma U, no independence
hypothesis): six vectors with the twelve tight triples, with five gaps that are not positive
semidefinite and with a Parseval identity with `s₅ ≠ 0` and `s₆ ≠ 1` have a sum of the weights
above one.  So no crux has the class 12.G in its argmax family.

## The parts

1. **The line of the weights** (`Gtz.TwelveG.weights_line`): ten pair identities in the product
   form give `sin y (3 - W) = 4 sin a sin z sin (a + x) q₁` and the weight `s₁`.
2. **The gap** (`Gtz.TwelveG.gap_final`): the scale relation and the identity (GAP) of CF16,
   step 11, give `(3 - W)² < 4`.
3. **The signs** (`Gtz.TwelveG.chart_signs`): the cell of the chart and Lemma Phi.  The proof
   takes real angles only in `Gtz.TwelveG.phi_angle_pos`.
4. **The chart** (`Gtz.TwelveG.one_lt_of_isChart`): a chart of the type (3,-) has `W > 1`.
5. **The types** (`Gtz.TwelveG.false_of_typeZero`, `Gtz.TwelveG.false_of_typeSix`,
   `Gtz.TwelveG.one_lt_of_typeThree`): the types `p = 0, 3, 4, 6` of the two hubs.  The scalar
   identities of the types have their certificates from the script `la19_check6.py`.
6. **Theorem G12** (`Gtz.one_lt_sum_of_g12`) and the crux form
   (`Gtz.SixThreeCrux.false_of_g12_mem_chartArgmaxFamily`).

## Field status

Real-only: the phases of the hubs, the open pair of a hub and Lemma Phi use the real field.
-/
import Mathlib
import Gtz.Wave.AngleModel
import Gtz.Wave.TwelveGChart
import Gtz.Wave.TwinEleven
import Gtz.Wave.CyclicTwelve
import Gtz.Wave.ComplementPatterns

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace TwelveG

open Pivot AngleModel LightAtom LinkConfig TightFour SpectralChain Light9

/-! ## Small tools for signs -/

/-- A positive product with a positive first factor has a positive second factor. -/
theorem pos_of_mul_pos_of_pos_left {a b : ℝ} (h : 0 < a * b) (ha : 0 < a) : 0 < b := by
  rcases mul_pos_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2
  · linarith

/-- A positive product with a positive second factor has a positive first factor. -/
theorem pos_of_mul_pos_of_pos_right {a b : ℝ} (h : 0 < a * b) (hb : 0 < b) : 0 < a := by
  rcases mul_pos_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact h1
  · linarith

/-- Two numbers with a positive product and a positive sum are positive. -/
theorem pos_pos_of_mul_pos_of_add_pos {a b : ℝ} (h : 0 < a * b) (hs : 0 < a + b) :
    0 < a ∧ 0 < b := by
  rcases mul_pos_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · linarith

/-- A number that is not zero has a sign `ε` with `ε x > 0`. -/
theorem exists_sign {x : ℝ} (hx : x ≠ 0) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

/-- A sign is not zero. -/
theorem sign_ne_zero {ε : ℝ} (h : ε = 1 ∨ ε = -1) : ε ≠ 0 := by
  rcases h with rfl | rfl <;> norm_num

/-- A unit pair after a sign change `ε` of the pair and a sign change `η` of the sine. -/
theorem unit_sign {ε η c s : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1)
    (h : c ^ 2 + s ^ 2 = 1) : (ε * c) ^ 2 + (ε * η * s) ^ 2 = 1 := by
  rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> linear_combination h

/-! ## The line of the weights -/

/-- **THE LINE OF THE WEIGHTS (VR4, section 2.3, and CF19, step 10).**  The letters are the
sines of the chart: `α = sin a`, `β = sin y`, `γ = sin z`, `ξ = sin x`, `p = sin (a + x)`,
`e = sin (a + y)`, `f = sin (a + z)`, `g = sin (z - a)`, `h = sin (a - x)`,
`k = sin (2 a - x)`, `n = sin (2 a + z)`, `j = sin (a - y)`, `l = sin (2 a + y)`,
`cA = cos a`, and `Φ` is the number of Lemma Phi.  The hypotheses are ten pair identities in
the product form, four product formulas and the two closing identities.  The numbers `sᵢ` are
the weights and `qᵢ = sᵢ mᵢ`.  Then `β (3 - W) = 4 α γ p q₁`, the weight `s₁` is on the line
(the identity (IW) of CF19), and `γ e q₂ = α k q₁`.

The proof solves the triangular system: `P₁₂`, `q₂`, `q₃`, `P₁₃`, `P₂₃`, `P₃₆`, then `q₅` from
the pairs `15`, `35`, and `q₄` from the pairs `24`, `34`.  The sum of the three pair sums
`P₁₅ + P₂₄ + P₃₆` is `W - 3`.  No trace and no weight `q₆` is necessary. -/
theorem weights_line {α β γ ξ p e f g h k n j l cA Φ q1 q2 q3 q4 q5 s1 s2 s3 s4 s5 s6 : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hp : p ≠ 0) (he : e ≠ 0) (hg : g ≠ 0) (hk : k ≠ 0)
    (hI2 : (-p * β) * (s1 + s2 - 1) + (-2 * p * α ^ 2 * β) * q1 = 0)
    (hI1 : (k * e) * (s1 + s2 - 1) + (2 * e ^ 2 * γ * α) * q2 = 0)
    (hI3 : (-e * g) * (s1 + s3 - 1) + (-2 * p * e * γ * ξ) * q1 + (2 * e ^ 2 * h * α) * q3 = 0)
    (hI4 : (p * α) * (s1 + s3 - 1) + (-2 * p * f * ξ * β) * q1 + (2 * p * e ^ 2 * α) * q3 = 0)
    (hI7 : (-p * β) * (s2 + s3 - 1) + (2 * p * f * α * ξ) * q2 + (-2 * p * α ^ 2 * β) * q3 = 0)
    (hI13 : (-p * e) * (s3 + s6 - 1) + (-2 * p * e * α ^ 2) * q3 = 0)
    (hI12 : (-e * j) * (s3 + s5 - 1) + (-2 * e * γ * α * ξ) * q5 = 0)
    (hI5 : (-e ^ 2) * (s1 + s5 - 1) + (-4 * cA * p * e * γ * α) * q1
      + (-2 * e ^ 2 * α ^ 2) * q5 = 0)
    (hI8 : (k * β) * (s2 + s4 - 1) + (2 * n * f * γ * α) * q2 + (2 * k * α ^ 2 * β) * q4 = 0)
    (hI11 : (e * γ) * (s3 + s4 - 1) + (2 * l * p * e * α) * q3 + (2 * e * j * α * ξ) * q4 = 0)
    (PF1 : e * g + h * α - γ * β = 0)
    (PFB : p * γ * α + f * g * β - f * α * ξ - γ ^ 2 * β = 0)
    (PF3 : -p * g - j * α + γ * ξ = 0) (PF4 : -p * β - j * ξ + γ * α = 0)
    (hCLa : 4 * cA * g * k * p ^ 2 * α * β ^ 2 * γ ^ 2 + 4 * cA * j * k * p * α ^ 2 * β ^ 2 * γ ^ 2
      - 2 * e ^ 2 * f * g * k * α * γ * ξ ^ 2 - 2 * e ^ 2 * g * k * β * γ ^ 3 * ξ
      + 2 * e * f * g * k * β ^ 2 * γ ^ 2 * ξ - 4 * e * g * k * p ^ 2 * α * β * γ ^ 2
      + 2 * e * g * k * α ^ 3 * β * γ ^ 2 - 2 * e * j * k * α ^ 3 * β ^ 2 * γ
      + 2 * f * g * k * l * p * α ^ 2 * ξ ^ 2 + 2 * f * g * k * n * p * α ^ 2 * β * γ
      - 2 * f * g * k * n * α ^ 3 * γ ^ 2 + 2 * f * g * k * p * α ^ 2 * β * ξ ^ 2
      - 2 * f * j * k ^ 2 * α ^ 3 * β * ξ + 2 * f * j * k * α ^ 3 * β * ξ ^ 2
      + 2 * g * k * l * p * α * β * γ ^ 2 * ξ + 2 * g * k * p * α * β ^ 2 * γ ^ 2 * ξ
      + 2 * j * k * α ^ 2 * β ^ 2 * γ ^ 2 * ξ = 0)
    (hCLb : -2 * e ^ 2 * f * α * ξ ^ 2 - 2 * e ^ 2 * β * γ ^ 2 * ξ + 2 * e * f * β ^ 2 * γ * ξ
      + 2 * e * p * α ^ 2 * γ ^ 2 - 2 * e * α ^ 3 * β * γ - 2 * f * k * α ^ 3 * ξ
      + 2 * f * α ^ 3 * ξ ^ 2 + 2 * h * Φ * α ^ 2 * ξ - 4 * h * α * β ^ 2 * γ * ξ
      + 2 * α ^ 2 * β * γ ^ 2 * ξ = 0) :
    β * (3 - (s1 + s2 + s3 + s4 + s5 + s6)) = 4 * α * γ * p * q1 ∧
      β * γ * e * (2 * s1 - 1)
        + 2 * (α * γ ^ 2 * e * p + ξ * h * (α * Φ - 2 * β ^ 2 * γ)) * q1 = 0 ∧
      γ * e * q2 = α * k * q1 := by
  have hS1 : s1 + s2 - 1 + 2 * α ^ 2 * q1 = 0 := by
    have h0 : p * β * (s1 + s2 - 1 + 2 * α ^ 2 * q1) = 0 := by
      linear_combination (-1 : ℝ) * hI2
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hp hβ)
  have hS2 : γ * e * q2 - α * k * q1 = 0 := by
    have h0 : 2 * α * e * (γ * e * q2 - α * k * q1) = 0 := by
      linear_combination hI1 - (e * k) * hS1
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hα) he)
  have hS3 : α * β * γ * e * q3 - ξ * (α * ξ * f + β * γ ^ 2) * q1 = 0 := by
    have h0 : 2 * p * e * (α * β * γ * e * q3 - ξ * (α * ξ * f + β * γ ^ 2) * q1) = 0 := by
      linear_combination (p * α) * hI3 + (e * g) * hI4 - (2 * p * e * α * e * q3) * PF1
        + (2 * p * e * ξ * q1) * PFB
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hp) he)
  have hS4 : α * (s1 + s3 - 1) - 2 * ξ * β * f * q1 + 2 * α * e ^ 2 * q3 = 0 := by
    have h0 : p * (α * (s1 + s3 - 1) - 2 * ξ * β * f * q1 + 2 * α * e ^ 2 * q3) = 0 := by
      linear_combination hI4
    exact (mul_eq_zero.mp h0).resolve_left hp
  have hS5 : β * (s2 + s3 - 1) - 2 * α * ξ * f * q2 + 2 * α ^ 2 * β * q3 = 0 := by
    have h0 : p * (β * (s2 + s3 - 1) - 2 * α * ξ * f * q2 + 2 * α ^ 2 * β * q3) = 0 := by
      linear_combination (-1 : ℝ) * hI7
    exact (mul_eq_zero.mp h0).resolve_left hp
  have hS6 : s3 + s6 - 1 + 2 * α ^ 2 * q3 = 0 := by
    have h0 : p * e * (s3 + s6 - 1 + 2 * α ^ 2 * q3) = 0 := by
      linear_combination (-1 : ℝ) * hI13
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hp he)
  have hS7 : e * (s1 + s5 - 1) + 4 * γ * α * cA * p * q1 + 2 * α ^ 2 * e * q5 = 0 := by
    have h0 : e * (e * (s1 + s5 - 1) + 4 * γ * α * cA * p * q1 + 2 * α ^ 2 * e * q5) = 0 := by
      linear_combination (-1 : ℝ) * hI5
    exact (mul_eq_zero.mp h0).resolve_left he
  have hQ5 : 2 * α * e * p * g * q5
      - j * (e * (s1 + s2 - 1 - (s2 + s3 - 1)) + 4 * γ * α * cA * p * q1) = 0 := by
    have h0 : e * (2 * α * e * p * g * q5
        - j * (e * (s1 + s2 - 1 - (s2 + s3 - 1)) + 4 * γ * α * cA * p * q1)) = 0 := by
      linear_combination j * hI5 - e * hI12 - (2 * α * e ^ 2 * q5) * PF3
    exact (mul_eq_zero.mp h0).resolve_left he
  have hQ4 : 2 * α * β ^ 2 * k * p * q4 + β * k * γ * (s1 + s2 - 1 - (s1 + s3 - 1))
      + 2 * α * γ ^ 2 * f * n * q2 - 2 * α * β * k * p * l * q3 = 0 := by
    have h0 : e * (2 * α * β ^ 2 * k * p * q4 + β * k * γ * (s1 + s2 - 1 - (s1 + s3 - 1))
        + 2 * α * γ ^ 2 * f * n * q2 - 2 * α * β * k * p * l * q3) = 0 := by
      linear_combination (γ * e) * hI8 - (β * k) * hI11 - (2 * α * β * k * e * q4) * PF4
    exact (mul_eq_zero.mp h0).resolve_left he
  have hS9 : β * k * (s2 + s4 - 1) + 2 * α * γ * f * n * q2 + 2 * α ^ 2 * β * k * q4 = 0 := by
    linear_combination hI8
  refine ⟨?_, ?_, ?_⟩
  · have h0 : e * g * k * p * β * γ
        * (β * (3 - (s1 + s2 + s3 + s4 + s5 + s6)) - 4 * α * γ * p * q1) = 0 := by
      linear_combination (-e * k * α * β * γ * (g * γ - j * β)) * hS1
        + (2 * f * α * (g * n * p * β * γ - g * n * α * γ ^ 2 - j * k * α * β * ξ)) * hS2
        + (2 * k * (-e ^ 2 * g * γ + g * l * p * α + g * p * α * β + j * α ^ 2 * β)) * hS3
        + (e * g * k * β * γ ^ 2) * hS4 + (-e * j * k * α * β * γ) * hS5
        + (-e * g * k * p * β ^ 2 * γ) * hS6 + (k * α * β ^ 2 * γ) * hQ5
        + (-g * k * p * β ^ 2 * γ) * hS7 + (e * g * α * γ) * hQ4
        + (-e * g * p * β * γ) * hS9 + q1 * hCLa
    have hM : e * g * k * p * β * γ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero he hg) hk) hp) hβ) hγ
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hM)
  · have h0 : α * (β * γ * e * (2 * s1 - 1)
        + 2 * (α * γ ^ 2 * e * p + ξ * h * (α * Φ - 2 * β ^ 2 * γ)) * q1) = 0 := by
      linear_combination (e * α * β * γ) * hS1 + (-2 * f * α ^ 2 * ξ) * hS2
        + (-2 * (e - α) * (e + α)) * hS3 + (e * β * γ) * hS4 + (-e * α * γ) * hS5 + q1 * hCLb
    exact (mul_eq_zero.mp h0).resolve_left hα
  · exact sub_eq_zero.mp hS2

/-! ## The gap -/

/-- **THE GAP (CF16, step 11, and VR4, section 2.4).**  With `T = 3 - W` and `u = 2 s₁ - 1`:
the line of the weights gives `β T = 4 α γ p q₁` and the weight `s₁`, and the scale relation
gives `e (1 - u²) = 16 α γ ξ h p q₁²`.  If `ξ h e p Φ > 0`, then `T² < 4`.

The proof.  With `X = α γ² e p` and `Y = ξ h Π`, `Π = α Φ - 2 β² γ`: `2 X u + T (X + Y) = 0`
and `X (1 - u²) = γ ξ h β² T²`.  So `T² (X² + G) = 4 X²` with
`G = 2 α² γ² (ξ h e p Φ) + Y² > 0`.  This is the identity
`4 N₀ - Q₀² = 8 sin² a ε (Q₀ Φ + 2 ε Π²)` of the hand text with no square root. -/
theorem gap_final {α β γ ξ p e h Φ q1 u T : ℝ}
    (ha : β * T = 4 * α * γ * p * q1)
    (hb : β * γ * e * u + 2 * (α * γ ^ 2 * e * p + ξ * h * (α * Φ - 2 * β ^ 2 * γ)) * q1 = 0)
    (hc : e * (1 - u ^ 2) = 16 * α * γ * ξ * h * p * q1 ^ 2) (hβ : β ≠ 0) (hα : α ≠ 0)
    (hγ : γ ≠ 0) (hpos : 0 < ξ * h * e * p * Φ) : T ^ 2 < 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = α * γ ^ 2 * e * p := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ξ * h * (α * Φ - 2 * β ^ 2 * γ) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * α ^ 2 * γ ^ 2 * (ξ * h * e * p * Φ) + Y ^ 2 := ⟨_, rfl⟩
  have h1 : 2 * X * u + T * (X + Y) = 0 := by
    have h0 : β * (2 * X * u + T * (X + Y)) = 0 := by
      rw [hX, hY]
      linear_combination (2 * α * γ * p) * hb
        + (α * γ ^ 2 * e * p + ξ * h * (α * Φ - 2 * β ^ 2 * γ)) * ha
    exact (mul_eq_zero.mp h0).resolve_left hβ
  have h2 : X * (1 - u ^ 2) = γ * ξ * h * β ^ 2 * T ^ 2 := by
    rw [hX]
    linear_combination (α * γ ^ 2 * p) * hc - (γ * ξ * h * (β * T + 4 * α * γ * p * q1)) * ha
  have key : T ^ 2 * (X ^ 2 + G) = 4 * X ^ 2 := by
    have e1 : G = 2 * α * X * (ξ * h * Φ) + Y ^ 2 := by
      rw [hG, hX]
      ring
    have e2 : Y + 2 * γ * β ^ 2 * (ξ * h) = α * (ξ * h * Φ) := by
      rw [hY]
      ring
    rw [e1]
    linear_combination (T * (X + Y) - 2 * X * u) * h1 - 4 * X * h2 - (2 * X * T ^ 2) * e2
  have hαγ : 0 < α ^ 2 * γ ^ 2 :=
    mul_pos (lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 hα)))
      (lt_of_le_of_ne (sq_nonneg γ) (Ne.symm (pow_ne_zero 2 hγ)))
  have hGpos : 0 < G := by
    have h3 := mul_pos hαγ hpos
    rw [hG]
    linarith [sq_nonneg Y]
  by_contra hcon
  have h4 : 4 ≤ T ^ 2 := not_lt.mp hcon
  have h5 := mul_nonneg (sub_nonneg.mpr h4) (add_pos_of_nonneg_of_pos (sq_nonneg X) hGpos).le
  linarith

/-! ## Lemma Phi -/

section Angles

open Real

/-- An angle above `-π` with a positive sine is positive. -/
theorem pos_of_sin_pos {t : ℝ} (h : 0 < sin t) (h1 : -π < t) : 0 < t := by
  by_contra hc
  have hc' : t ≤ 0 := not_lt.mp hc
  have h3 := sin_nonneg_of_nonneg_of_le_pi (x := -t) (by linarith) (by linarith)
  rw [sin_neg] at h3
  linarith

/-- An angle below `2 π` with a positive sine is below `π`. -/
theorem lt_pi_of_sin_pos {t : ℝ} (h : 0 < sin t) (h2 : t < 2 * π) : t < π := by
  by_contra hc
  have hc' : π ≤ t := not_lt.mp hc
  have h3 := sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith) (by linarith)
  rw [sin_sub, cos_pi, sin_pi] at h3
  linarith

/-- A positive angle with a negative sine is above `π`. -/
theorem pi_lt_of_sin_neg {t : ℝ} (h : sin t < 0) (h1 : 0 < t) : π < t := by
  by_contra hc
  have hc' : t ≤ π := not_lt.mp hc
  have h3 := sin_nonneg_of_nonneg_of_le_pi h1.le hc'
  linarith

/-- A unit pair with a positive cosine and a positive sine is the pair of an angle between `0`
and `π / 2`. -/
theorem exists_angle_quadrant {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hs : 0 < s) :
    ∃ a : ℝ, 0 < a ∧ a < π / 2 ∧ cos a = c ∧ sin a = s := by
  have hs1 : s < 1 := by
    by_contra hcon
    have h1 : 1 ≤ s := not_lt.mp hcon
    nlinarith [mul_pos hc hc, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1)]
  refine ⟨arcsin s, arcsin_pos.mpr hs, arcsin_lt_pi_div_two.mpr hs1, ?_,
    sin_arcsin (by linarith) hs1.le⟩
  have e : 1 - s ^ 2 = c ^ 2 := by linarith
  rw [cos_arcsin, e, sqrt_sq hc.le]

/-- A unit pair with a positive sine is the pair of an angle between `0` and `π`. -/
theorem exists_angle_upper {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    ∃ y : ℝ, 0 < y ∧ y < π ∧ cos y = c ∧ sin y = s := by
  have hc1 : c < 1 := by
    by_contra hcon
    have h1 : 1 ≤ c := not_lt.mp hcon
    nlinarith [mul_pos hs hs, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1)]
  have hc0 : -1 < c := by
    by_contra hcon
    have h1 : c ≤ -1 := not_lt.mp hcon
    have h2 : 0 ≤ -1 - c := by linarith
    nlinarith [mul_pos hs hs, mul_nonneg h2 h2]
  refine ⟨arccos c, arccos_pos.mpr hc1, arccos_lt_pi.mpr hc0, cos_arccos hc0.le hc1.le, ?_⟩
  have e : 1 - c ^ 2 = s ^ 2 := by linarith
  rw [sin_arccos, e, sqrt_sq hs.le]

/-- **LEMMA PHI WITH REAL ANGLES (CF16, step 11).**  The cell is `0 < a < z < π - a`,
`z > π - 2 a`, `0 < y < z`.  The hypothesis `hform` is the second form of the number `Φ`.
Then `Φ = sin 2a sin (a + z) - sin y sin (a + z + y)` is positive.

The proof.  If `a + z + y ≥ π`, the second product is not positive.  If `a + z + y < π`, then
`sin (2 a + z + y) < 0`.  For `y ≥ a` the second product of the second form is not negative.
For `y < a`: `sin (a - y) < sin a`, and `u = 2 a + z + y - π` is below `z` and below `π - z`, so
`sin u < sin z`. -/
theorem phi_angle_pos {a z y : ℝ} (ha0 : 0 < a) (hy0 : 0 < y) (hyz : y < z) (haz : a < z)
    (hazπ : a + z < π) (h2az : π < a + a + z)
    (hform : sin (a + a) * sin (a + z) - sin y * sin (a + z + y)
      = sin a * sin z + sin (a - y) * sin (a + a + z + y)) :
    0 < sin (a + a) * sin (a + z) - sin y * sin (a + z + y) := by
  have hpi := pi_pos
  have s2a : 0 < sin (a + a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have saz : 0 < sin (a + z) := sin_pos_of_pos_of_lt_pi (by linarith) hazπ
  have sy : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith)
  have sa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have sz : 0 < sin z := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have shift : ∀ t : ℝ, sin (t - π) = -sin t := fun t => by
    rw [sin_sub, cos_pi, sin_pi]
    ring
  rcases le_or_gt π (a + z + y) with hc | hc
  · have h1 : 0 ≤ sin (a + z + y - π) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [shift] at h1
    have h2 := mul_pos s2a saz
    have h3 := mul_nonneg sy.le h1
    linarith
  · rw [hform]
    have hu0 : 0 < a + a + z + y - π := by linarith
    have huz : a + a + z + y - π < z := by linarith
    have huz' : a + a + z + y - π < π - z := by linarith
    have su : 0 < sin (a + a + z + y - π) := sin_pos_of_pos_of_lt_pi hu0 (by linarith)
    have hW : sin (a + a + z + y) = -sin (a + a + z + y - π) := by
      rw [shift]
      ring
    have h4 := mul_pos sa sz
    rcases le_or_gt a y with hay | hay
    · have h1 : 0 ≤ sin (y - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have h2 : sin (a - y) = -sin (y - a) := by
        have e := sin_neg (y - a)
        rw [neg_sub] at e
        exact e
      have h3 := mul_nonneg h1 su.le
      rw [hW, h2]
      linarith
    · have h1 : 0 < sin (a - y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h2 : sin (a - y) < sin a :=
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have h3 : sin (a + a + z + y - π) < sin z := by
        rcases le_or_gt z (π / 2) with hz | hz
        · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hz huz
        · rw [← sin_pi_sub z]
          exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) huz'
      have h5 := mul_lt_mul'' h2 h3 h1.le su.le
      rw [hW]
      linarith

/-- **LEMMA PHI ON THE CELL.**  The unit pairs of `a` and `x` have positive cosines and sines,
and the pair of `y` has a positive sine.  The sines of `a - x`, `z`, `z - a`, `a + z` are
positive and the sine of `2 a + z` is negative.  Then the number `Φ` is positive.  The proof
takes the three angles and uses `Gtz.TwelveG.phi_angle_pos`. -/
theorem phi_pos_of_signs {ca sa cx sx cy sy : ℝ} (ha : ca ^ 2 + sa ^ 2 = 1)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (pca : 0 < ca) (psa : 0 < sa)
    (pcx : 0 < cx) (psx : 0 < sx) (psy : 0 < sy) (ph : 0 < sAmX ca sa cx sx)
    (pγ : 0 < sZ cx sx cy sy) (pg : 0 < sZmA ca sa cx sx cy sy)
    (pf : 0 < sAZ ca sa cx sx cy sy) (nn : s2AZ ca sa cx sx cy sy < 0) :
    0 < phi ca sa cx sx cy sy := by
  obtain ⟨a, a0, a2, rfl, rfl⟩ := exists_angle_quadrant ha pca psa
  obtain ⟨x, x0, x2, rfl, rfl⟩ := exists_angle_quadrant hx pcx psx
  obtain ⟨y, y0, yπ, rfl, rfl⟩ := exists_angle_upper hy psy
  have hpi := pi_pos
  have eh : sAmX (cos a) (sin a) (cos x) (sin x) = sin (a - x) := by
    rw [sin_sub]
    unfold sAmX
    ring
  have eγ : sZ (cos x) (sin x) (cos y) (sin y) = sin (x + y) := by
    rw [sin_add]
    unfold sZ
    ring
  have eg : sZmA (cos a) (sin a) (cos x) (sin x) (cos y) (sin y) = sin (x + y - a) := by
    simp only [sin_sub, sin_add, cos_add]
    unfold sZmA sZ cZ
    ring
  have ef : sAZ (cos a) (sin a) (cos x) (sin x) (cos y) (sin y) = sin (a + (x + y)) := by
    simp only [sin_add, cos_add]
    unfold sAZ sZ cZ
    ring
  have en : s2AZ (cos a) (sin a) (cos x) (sin x) (cos y) (sin y)
      = sin (a + a + (x + y)) := by
    simp only [sin_add, cos_add]
    unfold s2AZ s2A c2A sZ cZ
    ring
  have ephi : phi (cos a) (sin a) (cos x) (sin x) (cos y) (sin y)
      = sin (a + a) * sin (a + (x + y)) - sin y * sin (a + (x + y) + y) := by
    simp only [sin_add, cos_add]
    unfold phi sAZY sAZ cAZ s2A sZ cZ
    ring
  have eform : sin (a + a) * sin (a + (x + y)) - sin y * sin (a + (x + y) + y)
      = sin a * sin (x + y) + sin (a - y) * sin (a + a + (x + y) + y) := by
    have key := PFPhi (cos a) (sin a) (cos x) (sin x) (cos y) (sin y) (cos_sq_add_sin_sq a)
      (cos_sq_add_sin_sq y)
    simp only [c2A, cZ, sAmY, sAZ, s2AZ, s2A, sAZY, sZ, cAZ] at key
    simp only [sin_add, cos_add, sin_sub]
    linear_combination key
  rw [eh] at ph
  rw [eγ] at pγ
  rw [eg] at pg
  rw [ef] at pf
  rw [en] at nn
  rw [ephi]
  have hax := pos_of_sin_pos ph (by linarith)
  have hzπ : x + y < π := lt_pi_of_sin_pos pγ (by linarith)
  have haz := pos_of_sin_pos pg (by linarith)
  have hazπ : a + (x + y) < π := lt_pi_of_sin_pos pf (by linarith)
  have h2az : π < a + a + (x + y) := pi_lt_of_sin_neg nn (by linarith)
  exact phi_angle_pos a0 y0 (by linarith) (by linarith) hazπ h2az eform

end Angles

/-! ## The signs of the chart -/

/-- **THE CELL IN THE NORMAL FORM (CF16, step 9).**  The sines of `a`, `x`, `y` and the cosine
of `x` are positive.  The hypotheses are the signs of the determinants of the triples `135`,
`124`, `245`, `456`, `123` in the product form and the two open pairs.  Then `cos a > 0`, each
sine of the cell has its sign, and with Lemma Phi: `sin x sin (2 a - x) > 0` and
`sin x sin (a - x) sin (a + y) sin (a + x) Φ > 0`. -/
theorem chart_signs_normal {ca sa cx sx cy sy : ℝ} (ha : ca ^ 2 + sa ^ 2 = 1)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (psa : 0 < sa) (psx : 0 < sx)
    (pcx : 0 < cx) (psy : 0 < sy)
    (h135 : 0 < sAX ca sa cx sx * sAmX ca sa cx sx)
    (ho1 : 0 < ca * sx * sAmX ca sa cx sx)
    (ho2 : 0 < sa * sx * sy * sAZ ca sa cx sx cy sy)
    (h124 : 0 < sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sx)
    (h245 : 0 < sAY ca sa cy sy * sZ cx sx cy sy * sa * sx)
    (h456 : 0 < sZmA ca sa cx sx cy sy * sa * sx * sy)
    (h123 : s2AZ ca sa cx sx cy sy * sAX ca sa cx sx * sAmX ca sa cx sx * sZ cx sx cy sy < 0) :
    0 < sx * s2AmX ca sa cx sx ∧
      0 < sx * sAmX ca sa cx sx * sAY ca sa cy sy * sAX ca sa cx sx * phi ca sa cx sx cy sy := by
  have hsum : sAX ca sa cx sx + sAmX ca sa cx sx = 2 * sa * cx := by
    unfold sAX sAmX
    ring
  have hsum' : 0 < sAX ca sa cx sx + sAmX ca sa cx sx := by
    rw [hsum]
    exact mul_pos (mul_pos two_pos psa) pcx
  obtain ⟨pp, ph⟩ := pos_pos_of_mul_pos_of_add_pos h135 hsum'
  have pca : 0 < ca :=
    pos_of_mul_pos_of_pos_right (a := ca) (b := sx * sAmX ca sa cx sx) (by linarith)
      (mul_pos psx ph)
  have pf : 0 < sAZ ca sa cx sx cy sy :=
    pos_of_mul_pos_of_pos_left ho2 (mul_pos (mul_pos psa psx) psy)
  have pγ : 0 < sZ cx sx cy sy :=
    pos_of_mul_pos_of_pos_left
      (a := sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sx) (b := sZ cx sx cy sy) (by linarith)
      (mul_pos (mul_pos pp pf) psx)
  have pe : 0 < sAY ca sa cy sy :=
    pos_of_mul_pos_of_pos_left (a := sZ cx sx cy sy * sa * sx) (b := sAY ca sa cy sy)
      (by linarith) (mul_pos (mul_pos pγ psa) psx)
  have pg : 0 < sZmA ca sa cx sx cy sy :=
    pos_of_mul_pos_of_pos_left (a := sa * sx * sy) (b := sZmA ca sa cx sx cy sy)
      (by linarith) (mul_pos (mul_pos psa psx) psy)
  have nn : s2AZ ca sa cx sx cy sy < 0 := by
    by_contra hcon
    have h0 : 0 ≤ s2AZ ca sa cx sx cy sy := not_lt.mp hcon
    have h1 := mul_nonneg h0 (mul_pos (mul_pos pp ph) pγ).le
    linarith
  have pk : 0 < s2AmX ca sa cx sx := by
    have e := PFK ca sa cx sx
    have pc : 0 < cAmX ca sa cx sx := by
      unfold cAmX
      exact add_pos (mul_pos pca pcx) (mul_pos psa psx)
    linarith [mul_pos pc psa, mul_pos pca ph]
  have pphi := phi_pos_of_signs ha hx hy pca psa pcx psx psy ph pγ pg pf nn
  exact ⟨mul_pos psx pk, mul_pos (mul_pos (mul_pos (mul_pos psx ph) pe) pp) pphi⟩

/-! ### The sign changes of the three pairs -/

section Invariance

variable {εa εx εy η : ℝ} (hεa : εa = 1 ∨ εa = -1) (hεx : εx = 1 ∨ εx = -1)
  (hεy : εy = 1 ∨ εy = -1) (hη : η = 1 ∨ η = -1) (ca sa cx sx cy sy : ℝ)

include hεa hεx hη in
/-- The product of the triple `135` does not change under the sign changes of the pairs. -/
theorem inv135 : sAX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
      * sAmX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
    = sAX ca sa cx sx * sAmX ca sa cx sx := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hη with rfl | rfl <;>
    simp only [sAX, sAmX] <;> ring

include hεa hεx hη in
/-- The product of the open pair of the hub `1` does not change under the sign changes. -/
theorem invO1 : εa * ca * (εx * η * sx) * sAmX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
    = ca * sx * sAmX ca sa cx sx := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hη with rfl | rfl <;>
    simp only [sAmX] <;> ring

include hεa hεx hεy hη in
/-- The product of the open pair of the hub `2` does not change under the sign changes. -/
theorem invO2 : εa * η * sa * (εx * η * sx) * (εy * η * sy)
      * sAZ (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx) (εy * cy) (εy * η * sy)
    = sa * sx * sy * sAZ ca sa cx sx cy sy := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hεy with rfl | rfl <;>
    rcases hη with rfl | rfl <;> simp only [sAZ, sZ, cZ] <;> ring

include hεa hεx hεy hη in
/-- The product of the triple `124` does not change under the sign changes of the pairs. -/
theorem inv124 : sAX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
      * sAZ (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx) (εy * cy) (εy * η * sy)
      * sZ (εx * cx) (εx * η * sx) (εy * cy) (εy * η * sy) * (εx * η * sx)
    = sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sx := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hεy with rfl | rfl <;>
    rcases hη with rfl | rfl <;> simp only [sAX, sAZ, sZ, cZ] <;> ring

include hεa hεx hεy hη in
/-- The product of the triple `245` does not change under the sign changes of the pairs. -/
theorem inv245 : sAY (εa * ca) (εa * η * sa) (εy * cy) (εy * η * sy)
      * sZ (εx * cx) (εx * η * sx) (εy * cy) (εy * η * sy) * (εa * η * sa) * (εx * η * sx)
    = sAY ca sa cy sy * sZ cx sx cy sy * sa * sx := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hεy with rfl | rfl <;>
    rcases hη with rfl | rfl <;> simp only [sAY, sZ] <;> ring

include hεa hεx hεy hη in
/-- The product of the triple `456` does not change under the sign changes of the pairs. -/
theorem inv456 : sZmA (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx) (εy * cy) (εy * η * sy)
      * (εa * η * sa) * (εx * η * sx) * (εy * η * sy)
    = sZmA ca sa cx sx cy sy * sa * sx * sy := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hεy with rfl | rfl <;>
    rcases hη with rfl | rfl <;> simp only [sZmA, sZ, cZ] <;> ring

include hεa hεx hεy hη in
/-- The product of the triple `123` does not change under the sign changes of the pairs. -/
theorem inv123 : s2AZ (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx) (εy * cy) (εy * η * sy)
      * sAX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
      * sAmX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
      * sZ (εx * cx) (εx * η * sx) (εy * cy) (εy * η * sy)
    = s2AZ ca sa cx sx cy sy * sAX ca sa cx sx * sAmX ca sa cx sx * sZ cx sx cy sy := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hεy with rfl | rfl <;>
    rcases hη with rfl | rfl <;> simp only [s2AZ, s2A, c2A, sAX, sAmX, sZ, cZ] <;> ring

include hεa hεx hη in
/-- The product `sin x sin (2 a - x)` does not change under the sign changes of the pairs. -/
theorem invK : εx * η * sx * s2AmX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
    = sx * s2AmX ca sa cx sx := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hη with rfl | rfl <;>
    simp only [s2AmX, s2A, c2A] <;> ring

include hεa hεx hεy hη in
/-- The product with the number `Φ` does not change under the sign changes of the pairs. -/
theorem invPhi : εx * η * sx * sAmX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
      * sAY (εa * ca) (εa * η * sa) (εy * cy) (εy * η * sy)
      * sAX (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx)
      * phi (εa * ca) (εa * η * sa) (εx * cx) (εx * η * sx) (εy * cy) (εy * η * sy)
    = sx * sAmX ca sa cx sx * sAY ca sa cy sy * sAX ca sa cx sx * phi ca sa cx sx cy sy := by
  rcases hεa with rfl | rfl <;> rcases hεx with rfl | rfl <;> rcases hεy with rfl | rfl <;>
    rcases hη with rfl | rfl <;>
    simp only [sAmX, sAY, sAX, phi, s2A, sAZ, sAZY, cAZ, sZ, cZ] <;> ring

end Invariance

/-- **THE SIGNS OF THE CHART.**  The hypotheses are the signs of the determinants of the
triples `135`, `124`, `245`, `456`, `123` in the product form and the two open pairs, for unit
pairs with no normal form.  Then `sin x sin (2 a - x) > 0` and
`sin x sin (a - x) sin (a + y) sin (a + x) Φ > 0`.

The proof.  Sign changes of the three pairs and one common sign change of the sines give the
normal form of `Gtz.TwelveG.chart_signs_normal` (they are sign changes of atoms and the change
of the common sign of the phases).  Each hypothesis and each conclusion does not change. -/
theorem chart_signs {ca sa cx sx cy sy : ℝ} (ha : ca ^ 2 + sa ^ 2 = 1)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1)
    (h135 : 0 < sAX ca sa cx sx * sAmX ca sa cx sx)
    (ho1 : 0 < ca * sx * sAmX ca sa cx sx)
    (ho2 : 0 < sa * sx * sy * sAZ ca sa cx sx cy sy)
    (h124 : 0 < sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sx)
    (h245 : 0 < sAY ca sa cy sy * sZ cx sx cy sy * sa * sx)
    (h456 : 0 < sZmA ca sa cx sx cy sy * sa * sx * sy)
    (h123 : s2AZ ca sa cx sx cy sy * sAX ca sa cx sx * sAmX ca sa cx sx * sZ cx sx cy sy < 0) :
    0 < sx * s2AmX ca sa cx sx ∧
      0 < sx * sAmX ca sa cx sx * sAY ca sa cy sy * sAX ca sa cx sx * phi ca sa cx sx cy sy := by
  have hne := h456.ne'
  have hsy : sy ≠ 0 := right_ne_zero_of_mul hne
  have hsx : sx ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hsa : sa ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have hcx : cx ≠ 0 := by
    intro h0
    rw [h0] at h135
    have e : sAX ca sa 0 sx * sAmX ca sa 0 sx = -((ca * sx) ^ 2) := by
      unfold sAX sAmX
      ring
    rw [e] at h135
    linarith [sq_nonneg (ca * sx)]
  obtain ⟨εx, hεx, pcx⟩ := exists_sign hcx
  obtain ⟨η, hη, psx⟩ := exists_sign (mul_ne_zero (sign_ne_zero hεx) hsx)
  obtain ⟨εa, hεa, psa⟩ := exists_sign (mul_ne_zero (sign_ne_zero hη) hsa)
  obtain ⟨εy, hεy, psy⟩ := exists_sign (mul_ne_zero (sign_ne_zero hη) hsy)
  have key := chart_signs_normal (ca := εa * ca) (sa := εa * η * sa) (cx := εx * cx)
    (sx := εx * η * sx) (cy := εy * cy) (sy := εy * η * sy) (unit_sign hεa hη ha)
    (unit_sign hεx hη hx) (unit_sign hεy hη hy) (by linarith) (by linarith) pcx (by linarith)
    (by rw [inv135 hεa hεx hη]; exact h135) (by rw [invO1 hεa hεx hη]; exact ho1)
    (by rw [invO2 hεa hεx hεy hη]; exact ho2) (by rw [inv124 hεa hεx hεy hη]; exact h124)
    (by rw [inv245 hεa hεx hεy hη]; exact h245) (by rw [inv456 hεa hεx hεy hη]; exact h456)
    (by rw [inv123 hεa hεx hεy hη]; exact h123)
  rw [invK hεa hεx hη, invPhi hεa hεx hεy hη] at key
  exact key

/-! ## The chart of the type (3,-) -/

/-- The pair of the angle `2 a` is a unit pair. -/
theorem unit_2A {ca sa : ℝ} (ha : ca ^ 2 + sa ^ 2 = 1) : c2A ca sa ^ 2 + s2A ca sa ^ 2 = 1 := by
  unfold c2A s2A
  linear_combination (ca ^ 2 + sa ^ 2 + 1) * ha

/-- The pair of the angle `a + z` is a unit pair. -/
theorem unit_AZ {ca sa cx sx cy sy : ℝ} (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1)
    (hy : cy ^ 2 + sy ^ 2 = 1) :
    cAZ ca sa cx sx cy sy ^ 2 + sAZ ca sa cx sx cy sy ^ 2 = 1 := by
  unfold cAZ sAZ cZ sZ
  linear_combination ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2)) * ha + (cy ^ 2 + sy ^ 2) * hx + hy

/-- **THE CHART OF THE TYPE (3,-) HAS `W > 1` (CF16, steps 9 to 11, with VR4, sections 2.3 and
2.4).**  Six vectors have the chart of `Gtz.TwelveG.IsChart`.  The determinants of the triples
`123`, `124`, `456` of the cosine matrix are negative, and the two hubs have their open pairs.
Then the sum of the weights `s_c = q_c E_c` is above one.

The proof.  The open pairs give the negative determinants of the triples `135` and `245`
(`Gtz.AngleModel.detC_neg_of_open`).  The signs give each divisor
(`Gtz.TwelveG.chart_signs`).  The ten pair identities give the line of the weights
(`Gtz.TwelveG.weights_line`), the scale relation gives the scale, and
`Gtz.TwelveG.gap_final` gives `(3 - W)² < 4`.  No sign of a weight is a hypothesis. -/
theorem one_lt_of_isChart {b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ}
    {q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx sx cy sy : ℝ}
    (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx sx cy sy)
    (n123 : detC (cA2XY ca sa cx sx cy sy) (c2A ca sa) (cAY ca sa cy sy) < 0)
    (n124 : detC (cA2XY ca sa cx sx cy sy) ca cy < 0)
    (n456 : detC (cAmX ca sa cx sx) (cAmY ca sa cy sy) (cZ cx sx cy sy) < 0)
    (o1 : 0 < s2A ca sa * sx * (cx - (c2A ca sa * cx + s2A ca sa * sx)))
    (o2 : 0 < sy * sAZ ca sa cx sx cy sy
      * (cAmX ca sa cx sx - (cy * cAZ ca sa cx sx cy sy + sy * sAZ ca sa cx sx cy sy))) :
    1 < q1 * E1 + q2 * E2 + q3 * E3 + q4 * E4 + q5 * E5 + q6 * E6 := by
  have ha := h.ha
  have hx := h.hx
  have hy := h.hy
  have n135 : detC (c2A ca sa) cx cx < 0 := detC_neg_of_open (unit_2A ha) hx o1
  have n245 : detC cy (cAZ ca sa cx sx cy sy) (cAmX ca sa cx sx) < 0 :=
    detC_neg_of_open hy (unit_AZ ha hx hy) o2
  rw [detC_123 ca sa cx sx cy sy ha hx hy] at n123
  rw [detC_124 ca sa cx sx cy sy ha hx hy] at n124
  rw [detC_135 ca sa cx sx ha hx] at n135
  rw [detC_245 ca sa cx sx cy sy ha hx hy] at n245
  rw [detC_456 ca sa cx sx cy sy ha hx hy] at n456
  have h456 : 0 < sZmA ca sa cx sx cy sy * sa * sx * sy := by linarith
  have hne := h456.ne'
  have hβ : sy ≠ 0 := right_ne_zero_of_mul hne
  have hα : sa ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have hg : sZmA ca sa cx sx cy sy ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have psa2 : 0 < sa ^ 2 := lt_of_le_of_ne (sq_nonneg sa) (Ne.symm (pow_ne_zero 2 hα))
  have h135 : 0 < sAX ca sa cx sx * sAmX ca sa cx sx :=
    pos_of_mul_pos_of_pos_right (b := sa ^ 2) (by linarith) psa2
  have h124 : 0 < sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sx := by linarith
  have h245 : 0 < sAY ca sa cy sy * sZ cx sx cy sy * sa * sx := by linarith
  have h123 : s2AZ ca sa cx sx cy sy * sAX ca sa cx sx * sAmX ca sa cx sx * sZ cx sx cy sy
      < 0 := by linarith
  have ho1 : 0 < ca * sx * sAmX ca sa cx sx := by
    have e1 := PFO1 ca sa cx sx ha
    have e : s2A ca sa * sx * (cx - (c2A ca sa * cx + s2A ca sa * sx))
        = (ca * sx * sAmX ca sa cx sx) * (4 * sa ^ 2) := by
      unfold s2A at e1 ⊢
      linear_combination (2 * sa * ca * sx) * e1
    rw [e] at o1
    exact pos_of_mul_pos_of_pos_right o1 (mul_pos (by norm_num) psa2)
  have ho2 : 0 < sa * sx * sy * sAZ ca sa cx sx cy sy := by
    have e2 := PFO2 ca sa cx sx cy sy hy
    have e : sy * sAZ ca sa cx sx cy sy
        * (cAmX ca sa cx sx - (cy * cAZ ca sa cx sx cy sy + sy * sAZ ca sa cx sx cy sy))
        = 2 * (sa * sx * sy * sAZ ca sa cx sx cy sy) := by
      linear_combination (sy * sAZ ca sa cx sx cy sy) * e2
    rw [e] at o2
    linarith
  obtain ⟨pk, pphi⟩ := chart_signs ha hx hy h135 ho1 ho2 h124 h245 h456 h123
  have hk : s2AmX ca sa cx sx ≠ 0 := right_ne_zero_of_mul pk.ne'
  have hne4 := h124.ne'
  have hγ : sZ cx sx cy sy ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne4)
  have hp : sAX ca sa cx sx ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne4))
  have he : sAY ca sa cy sy ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h245.ne'))
  obtain ⟨hA, hB, hS2⟩ := weights_line (α := sa) (β := sy) (γ := sZ cx sx cy sy) (ξ := sx)
    (p := sAX ca sa cx sx) (e := sAY ca sa cy sy) (f := sAZ ca sa cx sx cy sy)
    (g := sZmA ca sa cx sx cy sy) (h := sAmX ca sa cx sx) (k := s2AmX ca sa cx sx)
    (n := s2AZ ca sa cx sx cy sy) (j := sAmY ca sa cy sy) (l := s2AY ca sa cy sy) (cA := ca)
    (Φ := phi ca sa cx sx cy sy) (q1 := q1) (q2 := q2) (q3 := q3) (q4 := q4) (q5 := q5)
    (s1 := q1 * E1) (s2 := q2 * E2) (s3 := q3 * E3) (s4 := q4 * E4) (s5 := q5 * E5)
    (s6 := q6 * E6) hα hβ hγ hp he hg hk
    (by linear_combination h.pair_I2) (by linear_combination h.pair_I1)
    (by linear_combination h.pair_I3) (by linear_combination h.pair_I4)
    (by linear_combination h.pair_I7) (by linear_combination h.pair_I13)
    (by linear_combination h.pair_I12) (by linear_combination h.pair_I5)
    (by linear_combination h.pair_I8) (by linear_combination h.pair_I11)
    (by linear_combination PF1 ca sa cx sx cy sy ha hy)
    (by linear_combination PFB ca sa cx sx cy sy ha hy)
    (by linear_combination PF3 ca sa cx sx cy sy ha hx)
    (by linear_combination PF4 ca sa cx sx cy sy)
    (by linear_combination (-2 * s2AmX ca sa cx sx) * CLa ca sa cx sx cy sy ha hx hy)
    (by
      unfold phi s2A
      linear_combination 2 * CLb ca sa cx sx cy sy ha hx hy)
  have hsc := h.scale
  have hC : sAY ca sa cy sy * (1 - (2 * (q1 * E1) - 1) ^ 2)
      = 16 * sa * sZ cx sx cy sy * sx * sAmX ca sa cx sx * sAX ca sa cx sx * q1 ^ 2 := by
    have h0 : s2AmX ca sa cx sx ^ 2 * sAY ca sa cy sy
        * (sAY ca sa cy sy * (1 - (2 * (q1 * E1) - 1) ^ 2)
          - 16 * sa * sZ cx sx cy sy * sx * sAmX ca sa cx sx * sAX ca sa cx sx * q1 ^ 2)
        = 0 := by
      linear_combination 4 * hsc
        + (16 * q1 * sAY ca sa cy sy * sAmX ca sa cx sx * sZ cx sx cy sy * sx
          * s2AmX ca sa cx sx * sAX ca sa cx sx) * hS2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero 2 hk) he))
  have hT := gap_final (α := sa) (β := sy) (γ := sZ cx sx cy sy) (ξ := sx)
    (p := sAX ca sa cx sx) (e := sAY ca sa cy sy) (h := sAmX ca sa cx sx)
    (Φ := phi ca sa cx sx cy sy) (q1 := q1) (u := 2 * (q1 * E1) - 1)
    (T := 3 - (q1 * E1 + q2 * E2 + q3 * E3 + q4 * E4 + q5 * E5 + q6 * E6)) hA hB hC hβ hα hγ
    pphi
  by_contra hcon
  have hW : q1 * E1 + q2 * E2 + q3 * E3 + q4 * E4 + q5 * E5 + q6 * E6 ≤ 1 := not_lt.mp hcon
  have h2 : 2 ≤ 3 - (q1 * E1 + q2 * E2 + q3 * E3 + q4 * E4 + q5 * E5 + q6 * E6) := by linarith
  have h3 := mul_le_mul h2 h2 (by norm_num) (by linarith)
  linarith

/-! ## The hypotheses of Theorem G12 -/

/-- The triple gap does not change if the first two vectors change places. -/
theorem gap_swap12 (a b c : Fin 3 → ℝ) : lightTripleGap a b c = lightTripleGap b a c := by
  simp only [lightTripleGap]
  abel

/-- **The hypotheses (H1) and (H2) of Theorem G12 (CF16, section 3).**  Six vectors with square
norms above one.  The twelve triples `125 134 136 145 146 156 234 235 236 246 256 345` are
tight.  The gaps of the five triples `123 124 346 356 456` are not positive semidefinite.  The
triples `126`, `135` and `245` have no hypothesis.  The proof does not use the triple `126`.
The gaps of the triples `135` and `245` are not positive semidefinite by the open pairs of the
two hubs (`Gtz.AngleModel.detC_neg_of_open`). -/
structure IsG12 (a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ) : Prop where
  /-- The atom `1` is heavy. -/
  v1 : 1 < a1 ⬝ᵥ a1
  /-- The atom `2` is heavy. -/
  v2 : 1 < a2 ⬝ᵥ a2
  /-- The atom `3` is heavy. -/
  v3 : 1 < a3 ⬝ᵥ a3
  /-- The atom `4` is heavy. -/
  v4 : 1 < a4 ⬝ᵥ a4
  /-- The atom `5` is heavy. -/
  v5 : 1 < a5 ⬝ᵥ a5
  /-- The atom `6` is heavy. -/
  v6 : 1 < a6 ⬝ᵥ a6
  /-- The triple `125` is tight. -/
  t125 : IsTightGap (lightTripleGap a1 a2 a5)
  /-- The triple `134` is tight. -/
  t134 : IsTightGap (lightTripleGap a1 a3 a4)
  /-- The triple `136` is tight. -/
  t136 : IsTightGap (lightTripleGap a1 a3 a6)
  /-- The triple `145` is tight. -/
  t145 : IsTightGap (lightTripleGap a1 a4 a5)
  /-- The triple `146` is tight. -/
  t146 : IsTightGap (lightTripleGap a1 a4 a6)
  /-- The triple `156` is tight. -/
  t156 : IsTightGap (lightTripleGap a1 a5 a6)
  /-- The triple `234` is tight. -/
  t234 : IsTightGap (lightTripleGap a2 a3 a4)
  /-- The triple `235` is tight. -/
  t235 : IsTightGap (lightTripleGap a2 a3 a5)
  /-- The triple `236` is tight. -/
  t236 : IsTightGap (lightTripleGap a2 a3 a6)
  /-- The triple `246` is tight. -/
  t246 : IsTightGap (lightTripleGap a2 a4 a6)
  /-- The triple `256` is tight. -/
  t256 : IsTightGap (lightTripleGap a2 a5 a6)
  /-- The triple `345` is tight. -/
  t345 : IsTightGap (lightTripleGap a3 a4 a5)
  /-- The gap of the triple `123` is not positive semidefinite. -/
  n123 : ¬ (lightTripleGap a1 a2 a3).PosSemidef
  /-- The gap of the triple `124` is not positive semidefinite. -/
  n124 : ¬ (lightTripleGap a1 a2 a4).PosSemidef
  /-- The gap of the triple `346` is not positive semidefinite. -/
  n346 : ¬ (lightTripleGap a3 a4 a6).PosSemidef
  /-- The gap of the triple `356` is not positive semidefinite. -/
  n356 : ¬ (lightTripleGap a3 a5 a6).PosSemidef
  /-- The gap of the triple `456` is not positive semidefinite. -/
  n456 : ¬ (lightTripleGap a4 a5 a6).PosSemidef

/-- **The automorphism `(1 2)(3 4)` of the class 12.G (CF16, section 1.3).**  The hypotheses
hold for the six vectors in the sequence `2, 1, 4, 3, 5, 6`. -/
theorem IsG12.swap {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} (h : IsG12 a1 a2 a3 a4 a5 a6) :
    IsG12 a2 a1 a4 a3 a5 a6 where
  v1 := h.v2
  v2 := h.v1
  v3 := h.v4
  v4 := h.v3
  v5 := h.v5
  v6 := h.v6
  t125 := isTightGap_of_eq h.t125 (gap_swap12 a1 a2 a5)
  t134 := isTightGap_of_eq h.t234 (Cyclic12.gap_swap23 a2 a3 a4)
  t136 := h.t246
  t145 := h.t235
  t146 := h.t236
  t156 := h.t256
  t234 := isTightGap_of_eq h.t134 (Cyclic12.gap_swap23 a1 a3 a4)
  t235 := h.t145
  t236 := h.t146
  t246 := h.t136
  t256 := h.t156
  t345 := isTightGap_of_eq h.t345 (gap_swap12 a3 a4 a5)
  n123 := by
    rw [← gap_swap12 a1 a2 a4]
    exact h.n124
  n124 := by
    rw [← gap_swap12 a1 a2 a3]
    exact h.n123
  n346 := by
    rw [← gap_swap12 a3 a4 a6]
    exact h.n346
  n356 := h.n456
  n456 := h.n356

/-! ## Tools for the scaled atoms and the phases -/

/-- A number above one has a positive root of its excess. -/
theorem exists_root {m : ℝ} (h : 1 < m) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = m - 1 :=
  ⟨Real.sqrt (m - 1), Real.sqrt_pos.mpr (sub_pos.mpr h), Real.sq_sqrt (sub_pos.mpr h).le⟩

/-- A positive number has a positive inverse. -/
theorem exists_inv {ρ : ℝ} (h : 0 < ρ) : ∃ u : ℝ, ρ * u = 1 ∧ 0 < u :=
  ⟨ρ⁻¹, mul_inv_cancel₀ h.ne', inv_pos.mpr h⟩

/-- The dot product of two scaled atoms from the dot product of the atoms.  The scale factors
are the inverse numbers of the roots. -/
theorem scaled_dot {a b : Fin 3 → ℝ} {ρ ρ' u u' X : ℝ} (hu : ρ * u = 1) (hu' : ρ' * u' = 1)
    (h : a ⬝ᵥ b = ρ * ρ' * X) : (u • a) ⬝ᵥ (u' • b) = X := by
  rw [smul_dot_smul, h]
  linear_combination (X * (ρ' * u')) * hu + X * hu'

/-- The dot product of two scaled atoms with the signs `ε`, `ε'` of the scale factors. -/
theorem scaled_dot_sign {a b : Fin 3 → ℝ} {ρ ρ' u u' X : ℝ} (ε ε' : ℝ) (hu : ρ * u = 1)
    (hu' : ρ' * u' = 1) (h : a ⬝ᵥ b = ρ * ρ' * X) :
    ((ε * u) • a) ⬝ᵥ ((ε' * u') • b) = ε * ε' * X := by
  rw [smul_dot_smul, h]
  linear_combination (ε * ε' * X * (ρ' * u')) * hu + (ε * ε' * X) * hu'

/-- The scale condition of the inverse number of the root. -/
theorem scale_of_inv {a : Fin 3 → ℝ} {ρ u : ℝ} (e : ρ ^ 2 = a ⬝ᵥ a - 1) (hu : ρ * u = 1) :
    u ^ 2 * (a ⬝ᵥ a - 1) = 1 := by
  rw [← e]
  linear_combination (ρ * u + 1) * hu

/-- The scale condition of the inverse number of the root, with a sign `ε`. -/
theorem scale_of_root {a : Fin 3 → ℝ} {ρ u ε : ℝ} (e : ρ ^ 2 = a ⬝ᵥ a - 1) (hu : ρ * u = 1)
    (hε : ε ^ 2 = 1) : (ε * u) ^ 2 * (a ⬝ᵥ a - 1) = 1 := by
  rw [← e]
  linear_combination (ε ^ 2 * (ρ * u + 1)) * hu + hε

/-- The weight of a scaled atom times the square of the scale factor is the weight. -/
theorem div_mul_sq {w σ : ℝ} (h : σ ≠ 0) : w / σ ^ 2 * σ ^ 2 = w := by
  have e : w / σ ^ 2 * σ ^ 2 = w * (σ ^ 2 / σ ^ 2) := by ring
  rw [e, div_self (pow_ne_zero 2 h), mul_one]

/-- Two readings of one dot product with the same positive roots give equal cosines. -/
theorem eq_of_two_readings {g ρ ρ' X Y : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (h1 : g = ρ * ρ' * X)
    (h2 : g = ρ * ρ' * Y) : X = Y := by
  have h0 : ρ * ρ' * (X - Y) = 0 := by linear_combination h2 - h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_pos hρ hρ').ne')

/-- The square of a sign is one. -/
theorem sign_sq {κ : ℝ} (h : κ = 1 ∨ κ = -1) : κ ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-- **The second number of a pair product.**  The unit number `V₆ = d₆ + i t₆` and the product
`V₆ V₅ = A + i B` give `V₅ = conj V₆ (A + i B)`. -/
theorem solve_pair {d6 t6 d5 t5 A B : ℝ} (k6 : d6 ^ 2 + t6 ^ 2 = 1) (r : d6 * d5 - t6 * t5 = A)
    (i : d6 * t5 + t6 * d5 = B) : d5 = d6 * A + t6 * B ∧ t5 = d6 * B - t6 * A :=
  ⟨by linear_combination d6 * r + t6 * i - d5 * k6,
    by linear_combination (-t6) * r + d6 * i - t5 * k6⟩

/-- **The open pair in the scaled form.**  The open pair of a hub with the cosine `X` of the
pair from a second reading: `s s' (X - Y) > 0`, with `Y` the cosine of the difference of the
phases. -/
theorem open_scaled {g ρ ρ' s s' X Y : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : g = ρ * ρ' * X)
    (o : 0 < s * s' * (g - ρ * ρ' * Y)) : 0 < s * s' * (X - Y) := by
  rw [h] at o
  have e : s * s' * (ρ * ρ' * X - ρ * ρ' * Y) = ρ * ρ' * (s * s' * (X - Y)) := by ring
  rw [e] at o
  exact pos_of_mul_pos_of_pos_left o (mul_pos hρ hρ')

/-- **An open pair is not at the cosine of the sum.**  The number `p` is the product of the two
sines, `X` is the cosine of the pair and `Y` is the cosine of the difference of the phases.  At
the cosine of the sum the number `X - Y` is `-2 p`, against the open pair. -/
theorem open_sum_false {p X Y : ℝ} (o : 0 < p * (X - Y)) (e : X - Y = -(2 * p)) : False := by
  rw [e] at o
  have h : p * -(2 * p) = -(2 * p ^ 2) := by ring
  rw [h] at o
  linarith [sq_nonneg p]

/-- **The root of the triple `345` (CF16, step 4 (b)).**  The phases of the hub `1` give the
cosines of the pairs `34` and `45`, the triple `345` is tight, and the pair `35` is the open
pair of the hub `1`.  Then the cosine of the pair `35` is `cos (θ₃ + 2 θ₄ + θ₅)`.  The other
root `cos (θ₃ - θ₅)` is against the open pair.  The hand text takes the triple `135` here. -/
theorem root_345 {c3 s3 c4 s4 c5 s5 C : ℝ} (h3 : c3 ^ 2 + s3 ^ 2 = 1) (h4 : c4 ^ 2 + s4 ^ 2 = 1)
    (h5 : c5 ^ 2 + s5 ^ 2 = 1) (h345 : detC (c4 * c3 - s4 * s3) C (c4 * c5 - s4 * s5) = 0)
    (o1 : 0 < s3 * s5 * (C - (c3 * c5 + s3 * s5))) :
    C = (c3 * c4 - s3 * s4) * (c4 * c5 - s4 * s5) - (s3 * c4 + c3 * s4) * (s4 * c5 + c4 * s5) := by
  have u1 : (c3 * c4 - s3 * s4) ^ 2 + (s3 * c4 + c3 * s4) ^ 2 = 1 := by
    linear_combination (c4 ^ 2 + s4 ^ 2) * h3 + h4
  have u2 : (c4 * c5 - s4 * s5) ^ 2 + (s4 * c5 + c4 * s5) ^ 2 = 1 := by
    linear_combination (c5 ^ 2 + s5 ^ 2) * h4 + h5
  have hd : detC (c3 * c4 - s3 * s4) (c4 * c5 - s4 * s5) C = 0 := by
    have e : detC (c3 * c4 - s3 * s4) (c4 * c5 - s4 * s5) C
        = detC (c4 * c3 - s4 * s3) C (c4 * c5 - s4 * s5) := by
      unfold detC
      ring
    rw [e]
    exact h345
  rcases eq_or_eq_of_detC_eq_zero u1 u2 hd with hC | hC
  · exact hC
  · exfalso
    have e : C - (c3 * c5 + s3 * s5) = 0 := by
      rw [hC]
      linear_combination (c3 * c5 + s3 * s5) * h4
    rw [e, mul_zero] at o1
    exact lt_irrefl 0 o1

/-! ## The scalar identities of the types

Each identity takes the type of the two phase systems and the pair `56` in the solved form.
The proof replaces the phases of the hub `2` and closes with the unit relations.  The script
`la19_check6.py` gives each certificate. -/

/-- **The type (3,+) (CF16, step 5).**  The cosine of the pair `45` is the cosine of the sum of
the phases of the hub `2`. -/
theorem three_plus_id {c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (h6 : c6 ^ 2 + s6 ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hT : IsPhaseType c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ)
    (e5 : d5 = d6 * (c6 * c5 - s6 * s5) + t6 * (c6 * s5 + s6 * c5))
    (e5' : t5 = d6 * (c6 * s5 + s6 * c5) - t6 * (c6 * c5 - s6 * s5)) :
    c4 * c5 - s4 * s5 - (d4 * d5 + t4 * t5) = -(2 * (t4 * t5)) := by
  unfold IsPhaseType IsTypeZero at hT
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT
  subst e5 e5'
  linear_combination (κ ^ 2 * (-c4 * c5 + s4 * s5)) * h6 + (-c4 * c5 + s4 * s5) * hκ

/-- **The type (3,-): the relation of the phases (CF16, step 9).**  The two readings of the
cosine of the pair `35` give `sin (θ₃ + 2 θ₄) = 0`.  So the unit number of `θ₃` is the square
of the conjugate number of `θ₄` times a sign `ω`. -/
theorem three_minus_omega {c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (h3 : c3 ^ 2 + s3 ^ 2 = 1) (h4 : c4 ^ 2 + s4 ^ 2 = 1) (h6 : c6 ^ 2 + s6 ^ 2 = 1)
    (hs5 : s5 ≠ 0) (hκ : κ ^ 2 = 1)
    (hT : IsPhaseType c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ)
    (e5 : d5 = d6 * (c6 * c5 - s6 * s5) + t6 * -(c6 * s5 + s6 * c5))
    (e5' : t5 = d6 * -(c6 * s5 + s6 * c5) - t6 * (c6 * c5 - s6 * s5))
    (hR : d3 * d5 - t3 * t5
      = (c3 * c4 - s3 * s4) * (c4 * c5 - s4 * s5) - (s3 * c4 + c3 * s4) * (s4 * c5 + c4 * s5)) :
    ∃ ω : ℝ, ω ^ 2 = 1 ∧ c3 = ω * (c4 ^ 2 - s4 ^ 2) ∧ s3 = -(2 * ω * c4 * s4) := by
  unfold IsPhaseType IsTypeZero at hT
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT
  subst e5 e5'
  have h0 : 2 * s5 * ((s3 * c4 + c3 * s4) * c4 + (c3 * c4 - s3 * s4) * s4) = 0 := by
    linear_combination hR + (-(c3 * c5 + s3 * s5) * (c6 ^ 2 * κ ^ 2 + s6 ^ 2 * κ ^ 2 - 1)) * h4
      + (κ ^ 2 * (-2 * c3 * c4 * s4 * s5 + 2 * c3 * c5 * s4 ^ 2 - c3 * c5 + 2 * c4 * c5 * s3 * s4
        + 2 * s3 * s4 ^ 2 * s5 - s3 * s5)) * h6
      + (-2 * c3 * c4 * s4 * s5 + 2 * c3 * c5 * s4 ^ 2 - c3 * c5 + 2 * c4 * c5 * s3 * s4
        + 2 * s3 * s4 ^ 2 * s5 - s3 * s5) * hκ
  have him : (s3 * c4 + c3 * s4) * c4 + (c3 * c4 - s3 * s4) * s4 = 0 :=
    (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hs5)
  refine ⟨(c3 * c4 - s3 * s4) * c4 - (s3 * c4 + c3 * s4) * s4, ?_, ?_, ?_⟩
  · linear_combination ((c4 ^ 2 + s4 ^ 2) ^ 2) * h3 + (c4 ^ 2 + s4 ^ 2 + 1) * h4
      - ((s3 * c4 + c3 * s4) * c4 + (c3 * c4 - s3 * s4) * s4) * him
  · linear_combination (-c3 * (c4 ^ 2 + s4 ^ 2 + 1)) * h4 + (2 * c4 * s4) * him
  · linear_combination (-s3 * (c4 ^ 2 + s4 ^ 2 + 1)) * h4 + (c4 ^ 2 - s4 ^ 2) * him

/-- **The type (3,-): the cosines of the chart (CF16, step 9, in the form of VR4, section
2.3).**  The chart angles are `a = π - θ₄`, `x = θ₅`, `y = θ₆`.  The signs of the atoms are
`ω` at the atom `3`, `-1` at the atom `4` and `-κ` at the atom `2`.  The last two identities
are the two open pairs. -/
theorem three_minus_chart_ids {c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ ω : ℝ}
    (h4 : c4 ^ 2 + s4 ^ 2 = 1) (hω : ω ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hT : IsPhaseType c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ)
    (e5 : d5 = d6 * (c6 * c5 - s6 * s5) + t6 * -(c6 * s5 + s6 * c5))
    (e5' : t5 = d6 * -(c6 * s5 + s6 * c5) - t6 * (c6 * c5 - s6 * s5))
    (hc3 : c3 = ω * (c4 ^ 2 - s4 ^ 2)) (hs3 : s3 = -(2 * ω * c4 * s4)) :
    ω * c3 = c2A (-c4) s4 ∧
      -(κ * ω * d3) = cAY (-c4) s4 c6 s6 ∧
      κ * d4 = c6 ∧
      -(κ * d5) = cAZ (-c4) s4 c5 s5 c6 s6 ∧
      κ * d6 = c4 ∧
      ω * (c4 * c3 - s4 * s3) = c4 ∧
      ω * ((c3 * c4 - s3 * s4) * (c4 * c5 - s4 * s5) - (s3 * c4 + c3 * s4) * (s4 * c5 + c4 * s5))
        = c5 ∧
      ω * (c6 * c3 - s6 * s3) = c2AY (-c4) s4 c6 s6 ∧
      s3 * s5 * ((c3 * c4 - s3 * s4) * (c4 * c5 - s4 * s5)
          - (s3 * c4 + c3 * s4) * (s4 * c5 + c4 * s5) - (c3 * c5 + s3 * s5))
        = s2A (-c4) s4 * s5 * (c5 - (c2A (-c4) s4 * c5 + s2A (-c4) s4 * s5)) ∧
      t4 * t5 * (c4 * c5 - s4 * s5 - (d4 * d5 + t4 * t5))
        = s6 * sAZ (-c4) s4 c5 s5 c6 s6
          * (cAmX (-c4) s4 c5 s5
            - (c6 * cAZ (-c4) s4 c5 s5 c6 s6 + s6 * sAZ (-c4) s4 c5 s5 c6 s6)) := by
  unfold IsPhaseType IsTypeZero at hT
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT
  subst e5 e5' hc3 hs3
  simp only [c2A, s2A, cAY, cAZ, sAZ, cZ, sZ, c2AY, cAmX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-(-c4 + s4) * (c4 + s4)) * hω
  · linear_combination (-κ ^ 2 * (c4 ^ 2 + s4 ^ 2) * (c4 * c6 + s4 * s6)) * hω
      + (-(c4 ^ 2 + s4 ^ 2) * (c4 * c6 + s4 * s6)) * hκ + (-c4 * c6 - s4 * s6) * h4
  · linear_combination c6 * hκ
  · linear_combination (-c4 * c5 * c6 + c4 * s5 * s6 - c5 * s4 * s6 - c6 * s4 * s5) * hκ
  · linear_combination c4 * hκ
  · linear_combination (c4 * (c4 ^ 2 + s4 ^ 2)) * hω + c4 * h4
  · linear_combination (c5 * (c4 ^ 2 + s4 ^ 2) ^ 2) * hω + (c5 * (c4 ^ 2 + s4 ^ 2 + 1)) * h4
  · linear_combination (c4 ^ 2 * c6 + 2 * c4 * s4 * s6 - c6 * s4 ^ 2) * hω
  · linear_combination
      (-2 * c4 * s4 * s5 * (c4 ^ 4 * c5 + 2 * c4 ^ 2 * c5 * s4 ^ 2 - c4 ^ 2 * c5
        + 2 * c4 * s4 * s5 + c5 * s4 ^ 4 + c5 * s4 ^ 2)) * hω
      + (-2 * c4 * c5 * s4 * s5 * (c4 ^ 2 + s4 ^ 2 + 1)) * h4
  · linear_combination
      (-s6 * (c4 * c5 * s6 + c4 * c6 * s5 - c5 * c6 * s4 + s4 * s5 * s6)
        * (c4 * c5 * c6 ^ 2 * κ ^ 2 + c4 * c5 * c6 ^ 2 + c4 * c5 * s6 ^ 2 * κ ^ 2
          + c4 * c5 * s6 ^ 2 - c4 * c5 + c6 ^ 2 * s4 * s5 * κ ^ 2 + c6 ^ 2 * s4 * s5
          + s4 * s5 * s6 ^ 2 * κ ^ 2 + s4 * s5 * s6 ^ 2 + s4 * s5)) * hκ

/-- **The type (6,-) (CF19, step 5).**  The cosine of the pair `35` minus the cosine of the
difference of the phases of the hub `1` is `-2 sin (θ₃ + θ₄ + θ₆) sin (θ₄ + θ₅ + θ₆)`. -/
theorem six_minus_id {c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (h4 : c4 ^ 2 + s4 ^ 2 = 1) (h6 : c6 ^ 2 + s6 ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hT : IsPhaseType c6 s6 c4 s4 c3 s3 d6 t6 d4 t4 d3 t3 κ)
    (e5 : d5 = d6 * (c6 * c5 - s6 * s5) + t6 * -(c6 * s5 + s6 * c5))
    (e5' : t5 = d6 * -(c6 * s5 + s6 * c5) - t6 * (c6 * c5 - s6 * s5)) :
    d3 * d5 - t3 * t5 - (c3 * c5 + s3 * s5)
      = -(2 * ((c3 * c4 - s3 * s4) * s6 + (c3 * s4 + s3 * c4) * c6)
        * ((c4 * c5 - s4 * s5) * s6 + (c4 * s5 + s4 * c5) * c6)) := by
  unfold IsPhaseType IsTypeZero at hT
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT
  subst e5 e5'
  linear_combination
    (c3 * c5 * c6 ^ 2 * κ ^ 2 - c3 * c5 * s6 ^ 2 * κ ^ 2 + 2 * c3 * c5 * s6 ^ 2
      - 2 * c3 * c6 * s5 * s6 * κ ^ 2 + 2 * c3 * c6 * s5 * s6 - 2 * c5 * c6 * s3 * s6 * κ ^ 2
      + 2 * c5 * c6 * s3 * s6 - c6 ^ 2 * s3 * s5 * κ ^ 2 + 2 * c6 ^ 2 * s3 * s5
      + s3 * s5 * s6 ^ 2 * κ ^ 2) * h4
    + (-2 * c3 * c4 * s4 * s5 * κ ^ 2 + 2 * c3 * c4 * s4 * s5 - 2 * c3 * c5 * s4 ^ 2 * κ ^ 2
      + 2 * c3 * c5 * s4 ^ 2 + c3 * c5 * κ ^ 2 - 2 * c4 * c5 * s3 * s4 * κ ^ 2
      + 2 * c4 * c5 * s3 * s4 + 2 * s3 * s4 ^ 2 * s5 * κ ^ 2 - 2 * s3 * s4 ^ 2 * s5
      - s3 * s5 * κ ^ 2 + 2 * s3 * s5) * h6
    + (-4 * c3 * c4 * c5 * c6 * s4 * s6 + 4 * c3 * c4 * s4 * s5 * s6 ^ 2 - 2 * c3 * c4 * s4 * s5
      + 4 * c3 * c5 * s4 ^ 2 * s6 ^ 2 - 2 * c3 * c5 * s4 ^ 2 - 2 * c3 * c5 * s6 ^ 2 + c3 * c5
      + 4 * c3 * c6 * s4 ^ 2 * s5 * s6 - 2 * c3 * c6 * s5 * s6 + 4 * c4 * c5 * s3 * s4 * s6 ^ 2
      - 2 * c4 * c5 * s3 * s4 + 4 * c4 * c6 * s3 * s4 * s5 * s6 + 4 * c5 * c6 * s3 * s4 ^ 2 * s6
      - 2 * c5 * c6 * s3 * s6 - 4 * s3 * s4 ^ 2 * s5 * s6 ^ 2 + 2 * s3 * s4 ^ 2 * s5
      + 2 * s3 * s5 * s6 ^ 2 - s3 * s5) * hκ

/-- **The type (6,+): the minor `D` (CF19, step 6).**  The cosine of the pair `35` minus the
cosine of the sum of the phases of the hub `1` is `2 κ D`, with the minor
`D = C₁₄ C₂₅ - C₁₅ C₂₄` of the balanced hub. -/
theorem six_plus_E {c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (h4 : c4 ^ 2 + s4 ^ 2 = 1) (h6 : c6 ^ 2 + s6 ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hT : IsPhaseType c6 s6 c4 s4 c3 s3 d6 t6 d4 t4 d3 t3 κ)
    (e5 : d5 = d6 * (c6 * c5 - s6 * s5) + t6 * (c6 * s5 + s6 * c5))
    (e5' : t5 = d6 * (c6 * s5 + s6 * c5) - t6 * (c6 * c5 - s6 * s5)) :
    d3 * d5 - t3 * t5 - (c3 * c5 - s3 * s5) = 2 * κ * (c4 * d5 - c5 * d4) := by
  unfold IsPhaseType IsTypeZero at hT
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT
  subst e5 e5'
  linear_combination (-κ ^ 2 * (c6 ^ 2 + s6 ^ 2) * (c3 * c5 + s3 * s5)) * h4
    + (-κ ^ 2 * (c3 * c5 + s3 * s5)) * h6 + (c3 * c5 - s3 * s5) * hκ

/-- **The type (6,+): the rank condition of the balanced hub `6` (CF19, section 2.3).**  The
determinant of the cosines of the rows `1, 2, 6` and the columns `4, 5, 3` is zero. -/
theorem six_plus_rank {c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (h3 : c3 ^ 2 + s3 ^ 2 = 1) (h4 : c4 ^ 2 + s4 ^ 2 = 1) (h6 : c6 ^ 2 + s6 ^ 2 = 1)
    (hT : IsPhaseType c6 s6 c4 s4 c3 s3 d6 t6 d4 t4 d3 t3 κ)
    (e5 : d5 = d6 * (c6 * c5 - s6 * s5) + t6 * (c6 * s5 + s6 * c5))
    (e5' : t5 = d6 * (c6 * s5 + s6 * c5) - t6 * (c6 * c5 - s6 * s5)) :
    det3 c4 c5 c3 d4 d5 d3 (c4 * c6 - s4 * s6) (c6 * c5 - s6 * s5) (c6 * c3 - s6 * s3) = 0 := by
  unfold IsPhaseType IsTypeZero at hT
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT
  subst e5 e5'
  unfold det3
  linear_combination
    (s6 * κ * (c4 * c5 * c6 ^ 2 * s4 + c4 * c5 * s4 * s6 ^ 2 + c6 ^ 2 * s4 ^ 2 * s5
      + s4 ^ 2 * s5 * s6 ^ 2 - s5)) * h3
    + (-s6 * κ * (c3 * c5 * c6 ^ 2 * s3 + c3 * c5 * s3 * s6 ^ 2 + c6 ^ 2 * s3 ^ 2 * s5
      + s3 ^ 2 * s5 * s6 ^ 2 - s5)) * h4
    + (-s6 * κ * (c3 * c5 * s3 - c4 * c5 * s4 + s3 ^ 2 * s5 - s4 ^ 2 * s5)) * h6

/-- **The type (6,+): the hub `6` is balanced (CF19, section 2.3).**  The determinant of the
cosines of the rows `1, 2, 6` and the columns `4, 5, 6` with the entry one at the place
`(6, 6)` is zero: the number `μ₆` of the pair identity `36 | 12 | 45` is zero. -/
theorem six_plus_bal {c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (h4 : c4 ^ 2 + s4 ^ 2 = 1) (h6 : c6 ^ 2 + s6 ^ 2 = 1)
    (hT : IsPhaseType c6 s6 c4 s4 c3 s3 d6 t6 d4 t4 d3 t3 κ)
    (e5 : d5 = d6 * (c6 * c5 - s6 * s5) + t6 * (c6 * s5 + s6 * c5))
    (e5' : t5 = d6 * (c6 * s5 + s6 * c5) - t6 * (c6 * c5 - s6 * s5)) :
    det3 c4 c5 c6 d4 d5 d6 (c4 * c6 - s4 * s6) (c6 * c5 - s6 * s5) 1 = 0 := by
  unfold IsPhaseType IsTypeZero at hT
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT
  subst e5 e5'
  unfold det3
  linear_combination
    (-κ * (c3 * c5 * c6 ^ 4 + c3 * c5 * c6 ^ 2 * s6 ^ 2 - c3 * c5 * c6 ^ 2 - c3 * c5 * s6 ^ 2
      - c3 * c6 * s5 * s6 + c6 ^ 4 * s3 * s5 + c6 ^ 2 * s3 * s5 * s6 ^ 2 - c6 ^ 2 * s3 * s5)) * h4
    + (κ * (c3 * c4 * c5 * c6 * s4 * s6 - c3 * c4 * c6 ^ 2 * s4 * s5 + c3 * c5 * c6 ^ 2 * s4 ^ 2
      - c3 * c5 * c6 ^ 2 + c3 * c5 + c3 * c6 * s4 ^ 2 * s5 * s6 + c4 * c5 * c6 ^ 2 * s3 * s4
      + c4 * c6 * s3 * s4 * s5 * s6 - c5 * c6 * s3 * s4 ^ 2 * s6 + c6 ^ 2 * s3 * s4 ^ 2 * s5
      - c6 ^ 2 * s3 * s5)) * h6

/-- **The type (6,-): the signs (CF16, step 8).**  The open pair of the hub `1` and the
negative determinants of the link triangles `346` and `456` are not compatible. -/
theorem six_minus_scalar {s3 s4 s5 s6 S T X Y : ℝ} (o : 0 < s3 * s5 * (X - Y))
    (n346 : 4 * S * s3 * s4 * s6 < 0) (n456 : 4 * T * s4 * s5 * s6 < 0)
    (e : X - Y = -(2 * S * T)) : False := by
  rw [e] at o
  have h := mul_pos_of_neg_of_neg n346 n456
  have k : 4 * S * s3 * s4 * s6 * (4 * T * s4 * s5 * s6)
      = -(8 * (s4 * s6) ^ 2 * (s3 * s5 * -(2 * S * T))) := by ring
  rw [k] at h
  have h2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg (s4 * s6))) o.le
  linarith

/-! ## The type zero -/

/-- **THE TYPE `p = 0` IS NOT POSSIBLE (CF16, step 3).**  The phases of the hub `2` at the
atoms `3, 4, 6` are the phases of the hub `1` times one sign.  Then the dot products of `a₂`
with `a₃, a₄, a₆` are one multiple of the dot products of `a₁`, and the twin lemma
`Gtz.Pivot.weight_eq_zero_of_proportional_rows` gives the weight `w₅ = 0`. -/
theorem false_of_typeZero {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsG12 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1) (hw5 : w5 ≠ 0) (hρ1 : 0 < ρ1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hT : IsTypeZero c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ) : False := by
  obtain ⟨e3, -, e4, -, e6, -⟩ := hT
  obtain ⟨u1, hu1, -⟩ := exists_inv hρ1
  have h3 : a2 ⬝ᵥ a3 = κ * ρ2 * u1 * (a1 ⬝ᵥ a3) := by
    linear_combination hub2.dot₁ + (ρ2 * ρ3) * e3 - (κ * ρ2 * u1) * hub1.dot₃
      - (κ * ρ2 * ρ3 * c3) * hu1
  have h4 : a2 ⬝ᵥ a4 = κ * ρ2 * u1 * (a1 ⬝ᵥ a4) := by
    linear_combination hub2.dot₃ + (ρ2 * ρ4) * e4 - (κ * ρ2 * u1) * hub1.dot₁
      - (κ * ρ2 * ρ4 * c4) * hu1
  have h6 : a2 ⬝ᵥ a6 = κ * ρ2 * u1 * (a1 ⬝ᵥ a6) := by
    linear_combination hub2.dot₂ + (ρ2 * ρ6) * e6 - (κ * ρ2 * u1) * hub1.dot₂
      - (κ * ρ2 * ρ6 * c6) * hu1
  have hb1 : a5 ⬝ᵥ (a1 ⨯₃ a2) ≠ 0 := by
    rw [triple_product_permutation]
    exact triple_ne_zero_of_heavy hG.t125.1
  have hb2 : a5 ⬝ᵥ (a3 ⨯₃ a4) ≠ 0 := by
    rw [triple_product_permutation]
    exact triple_ne_zero_of_heavy hG.t345.1
  exact hw5 (weight_eq_zero_of_proportional_rows hpars h3 h4 h6 hb1 hb2)

/-! ## The root of the pair `35` from the two hubs -/

/-- **The pair `35` from the two hubs.**  The hub `2` gives the cosine of the pair `35` as
`Re (V₃ V₅)`.  The triple `345` and the open pair of the hub `1` give the root
`cos (θ₃ + 2 θ₄ + θ₅)` and the open pair in the scaled form. -/
theorem hub_root {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 : ℝ}
    (hG : IsG12 a1 a2 a3 a4 a5 a6) (hρ3 : 0 < ρ3) (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5)
    (eρ3 : ρ3 ^ 2 = a3 ⬝ᵥ a3 - 1) (eρ4 : ρ4 ^ 2 = a4 ⬝ᵥ a4 - 1) (eρ5 : ρ5 ^ 2 = a5 ⬝ᵥ a5 - 1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5) :
    d3 * d5 - t3 * t5
        = (c3 * c4 - s3 * s4) * (c4 * c5 - s4 * s5) - (s3 * c4 + c3 * s4) * (s4 * c5 + c4 * s5) ∧
      0 < s3 * s5 * (d3 * d5 - t3 * t5 - (c3 * c5 + s3 * s5)) := by
  obtain ⟨u3, hu3, -⟩ := exists_inv hρ3
  obtain ⟨u4, hu4, -⟩ := exists_inv hρ4
  obtain ⟨u5, hu5, -⟩ := exists_inv hρ5
  have z := detC_eq_zero_of_isTightGap hG.t345 (scale_of_inv eρ3 hu3) (scale_of_inv eρ4 hu4)
    (scale_of_inv eρ5 hu5)
  have r34 : a3 ⬝ᵥ a4 = ρ3 * ρ4 * (c4 * c3 - s4 * s3) := by
    rw [dotProduct_comm a3 a4, hub1.re₁₃]
    ring
  rw [scaled_dot hu3 hu4 r34, scaled_dot hu3 hu5 hub2.re₁₄, scaled_dot hu4 hu5 hub1.re₁₄] at z
  have o1 := open_scaled hρ3 hρ5 hub2.re₁₄ hub1.open₃₄
  exact ⟨root_345 hub1.unit₃ hub1.unit₁ hub1.unit₄ z o1, o1⟩

/-! ## The type three -/

/-- **THE TYPE (3,+) IS NOT POSSIBLE (CF16, step 5).**  The cosine of the pair `45` is the
cosine of the sum of the phases of the hub `2`, against the open pair `45` of the hub `2`.  The
hand text makes the triple `245` tight here, against (H2).  No hypothesis on the triple `245`
is necessary. -/
theorem false_of_three_plus {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hκ : κ ^ 2 = 1) (hT : IsPhaseType c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ)
    (r56 : d6 * d5 - t6 * t5 = c6 * c5 - s6 * s5)
    (i56 : d6 * t5 + t6 * d5 = c6 * s5 + s6 * c5) : False := by
  have o2 := open_scaled hρ4 hρ5 hub1.re₁₄ hub2.open₃₄
  obtain ⟨e5, e5'⟩ := solve_pair hub2.unit₂ r56 i56
  exact open_sum_false o2 (three_plus_id hub1.unit₂ hκ hT e5 e5')

/-- **THE CHART FROM THE COSINES.**  Six atoms with the hypotheses of Theorem G12 and a Parseval
identity have scale factors `σ_c`, and the scaled atoms have the cosines of the chart of the
type (3,-) at the fourteen pairs other than `12`.  The two hubs have their open pairs.  Then
the sum of the weights is above one.

The proof.  The triple `125` is tight, so the cosine of the pair `12` is `cos (a + 2 x + y)` or
`cos (a + y)`.  The second root makes the triple `124` tight, against (H2).  So the scaled
atoms have the chart `Gtz.TwelveG.IsChart`, and `Gtz.TwelveG.one_lt_of_isChart` gives the
bound. -/
theorem one_lt_of_cosines {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ}
    {w1 w2 w3 w4 w5 w6 σ1 σ2 σ3 σ4 σ5 σ6 ca sa cx sx cy sy : ℝ}
    (hG : IsG12 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (sc1 : σ1 ^ 2 * (a1 ⬝ᵥ a1 - 1) = 1) (sc2 : σ2 ^ 2 * (a2 ⬝ᵥ a2 - 1) = 1)
    (sc3 : σ3 ^ 2 * (a3 ⬝ᵥ a3 - 1) = 1) (sc4 : σ4 ^ 2 * (a4 ⬝ᵥ a4 - 1) = 1)
    (sc5 : σ5 ^ 2 * (a5 ⬝ᵥ a5 - 1) = 1) (sc6 : σ6 ^ 2 * (a6 ⬝ᵥ a6 - 1) = 1)
    (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1)
    (g13 : (σ1 • a1) ⬝ᵥ (σ3 • a3) = c2A ca sa)
    (g14 : (σ1 • a1) ⬝ᵥ (σ4 • a4) = ca)
    (g15 : (σ1 • a1) ⬝ᵥ (σ5 • a5) = cx)
    (g16 : (σ1 • a1) ⬝ᵥ (σ6 • a6) = cy)
    (g23 : (σ2 • a2) ⬝ᵥ (σ3 • a3) = cAY ca sa cy sy)
    (g24 : (σ2 • a2) ⬝ᵥ (σ4 • a4) = cy)
    (g25 : (σ2 • a2) ⬝ᵥ (σ5 • a5) = cAZ ca sa cx sx cy sy)
    (g26 : (σ2 • a2) ⬝ᵥ (σ6 • a6) = ca)
    (g34 : (σ3 • a3) ⬝ᵥ (σ4 • a4) = ca)
    (g35 : (σ3 • a3) ⬝ᵥ (σ5 • a5) = cx)
    (g36 : (σ3 • a3) ⬝ᵥ (σ6 • a6) = c2AY ca sa cy sy)
    (g45 : (σ4 • a4) ⬝ᵥ (σ5 • a5) = cAmX ca sa cx sx)
    (g46 : (σ4 • a4) ⬝ᵥ (σ6 • a6) = cAmY ca sa cy sy)
    (g56 : (σ5 • a5) ⬝ᵥ (σ6 • a6) = cZ cx sx cy sy)
    (o1 : 0 < s2A ca sa * sx * (cx - (c2A ca sa * cx + s2A ca sa * sx)))
    (o2 : 0 < sy * sAZ ca sa cx sx cy sy
      * (cAmX ca sa cx sx - (cy * cAZ ca sa cx sx cy sy + sy * sAZ ca sa cx sx cy sy))) :
    1 < w1 + w2 + w3 + w4 + w5 + w6 := by
  have z125 := detC_eq_zero_of_isTightGap hG.t125 sc1 sc2 sc5
  rw [g15, g25, detC_rot] at z125
  have n124 := detC_neg_of_not_posSemidef hG.t125 hG.t145 hG.t246 hG.n124 sc1 sc2 sc4
  rw [g14, g24] at n124
  have g12 : (σ1 • a1) ⬝ᵥ (σ2 • a2) = cA2XY ca sa cx sx cy sy := by
    rcases eq_or_eq_of_detC_eq_zero hx (unit_AZ ha hx hy) z125 with h | h
    · rw [h]
      unfold cA2XY cAZ sAZ cAX sAX
      ring
    · exfalso
      have e : cx * cAZ ca sa cx sx cy sy + sx * sAZ ca sa cx sx cy sy = ca * cy - sa * sy := by
        unfold cAZ sAZ cZ sZ
        linear_combination (ca * cy - sa * sy) * hx
      rw [h, e, detC_rot, detC_sum ha hy] at n124
      exact lt_irrefl 0 n124
  rw [g12] at n124
  have n123 := detC_neg_of_not_posSemidef hG.t125 hG.t134 hG.t234 hG.n123 sc1 sc2 sc3
  rw [g12, g13, g23] at n123
  have n456 := detC_neg_of_not_posSemidef
    (isTightGap_of_eq hG.t145 (Cyclic12.gap_rot a4 a5 a1).symm)
    (isTightGap_of_eq hG.t146 (Cyclic12.gap_rot a4 a6 a1).symm)
    (isTightGap_of_eq hG.t156 (Cyclic12.gap_rot a5 a6 a1).symm) hG.n456 sc4 sc5 sc6
  rw [g45, g46, g56] at n456
  have hchart : IsChart (σ1 • a1) (σ2 • a2) (σ3 • a3) (σ4 • a4) (σ5 • a5) (σ6 • a6)
      (w1 / σ1 ^ 2) (w2 / σ2 ^ 2) (w3 / σ3 ^ 2) (w4 / σ4 ^ 2) (w5 / σ5 ^ 2) (w6 / σ6 ^ 2)
      (σ1 ^ 2) (σ2 ^ 2) (σ3 ^ 2) (σ4 ^ 2) (σ5 ^ 2) (σ6 ^ 2) ca sa cx sx cy sy :=
    { pars := by
        rw [smul_atomMatrix_scaled (scale_ne_zero sc1) w1 a1,
          smul_atomMatrix_scaled (scale_ne_zero sc2) w2 a2,
          smul_atomMatrix_scaled (scale_ne_zero sc3) w3 a3,
          smul_atomMatrix_scaled (scale_ne_zero sc4) w4 a4,
          smul_atomMatrix_scaled (scale_ne_zero sc5) w5 a5,
          smul_atomMatrix_scaled (scale_ne_zero sc6) w6 a6]
        exact hpars
      ha := ha
      hx := hx
      hy := hy
      d1 := smul_dot_self sc1
      d2 := smul_dot_self sc2
      d3 := smul_dot_self sc3
      d4 := smul_dot_self sc4
      d5 := smul_dot_self sc5
      d6 := smul_dot_self sc6
      g12 := g12
      g13 := g13
      g14 := g14
      g15 := g15
      g16 := g16
      g23 := g23
      g24 := g24
      g25 := g25
      g26 := g26
      g34 := g34
      g35 := g35
      g36 := g36
      g45 := g45
      g46 := g46
      g56 := g56 }
  have key := one_lt_of_isChart hchart n123 n124 n456 o1 o2
  rw [div_mul_sq (scale_ne_zero sc1), div_mul_sq (scale_ne_zero sc2),
    div_mul_sq (scale_ne_zero sc3), div_mul_sq (scale_ne_zero sc4),
    div_mul_sq (scale_ne_zero sc5), div_mul_sq (scale_ne_zero sc6)] at key
  exact key

/-- **THE TYPE (3,-) HAS `W > 1` (CF16, steps 9 to 11).**  The two readings of the cosine of
the pair `35` give `θ₃ = -2 θ₄` after a sign change `ω` of the atom `3`.  The sign changes
`ω`, `-1`, `-κ` of the atoms `3`, `4`, `2` give the chart of VR4, section 2.3, with
`a = π - θ₄`, `x = θ₅`, `y = θ₆`.  The cell II- of the hand text and the other roots are not
possible by the open pairs of the two hubs. -/
theorem one_lt_of_three_minus {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsG12 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2) (hρ3 : 0 < ρ3) (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5) (hρ6 : 0 < ρ6)
    (eρ1 : ρ1 ^ 2 = a1 ⬝ᵥ a1 - 1) (eρ2 : ρ2 ^ 2 = a2 ⬝ᵥ a2 - 1) (eρ3 : ρ3 ^ 2 = a3 ⬝ᵥ a3 - 1)
    (eρ4 : ρ4 ^ 2 = a4 ⬝ᵥ a4 - 1) (eρ5 : ρ5 ^ 2 = a5 ⬝ᵥ a5 - 1) (eρ6 : ρ6 ^ 2 = a6 ⬝ᵥ a6 - 1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hκ : κ ^ 2 = 1) (hT : IsPhaseType c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ)
    (r56 : d6 * d5 - t6 * t5 = c6 * c5 - s6 * s5)
    (i56 : d6 * t5 + t6 * d5 = -(c6 * s5 + s6 * c5)) :
    1 < w1 + w2 + w3 + w4 + w5 + w6 := by
  obtain ⟨hR, o1⟩ := hub_root hG hρ3 hρ4 hρ5 eρ3 eρ4 eρ5 hub1 hub2
  have o2 := open_scaled hρ4 hρ5 hub1.re₁₄ hub2.open₃₄
  obtain ⟨e5, e5'⟩ := solve_pair hub2.unit₂ r56 i56
  obtain ⟨ω, hω, hc3, hs3⟩ :=
    three_minus_omega hub1.unit₃ hub1.unit₁ hub1.unit₂ hub1.ne₄ hκ hT e5 e5' hR
  obtain ⟨i13, i23, i24, i25, i26, i34, i35, i36, io1, io2⟩ :=
    three_minus_chart_ids hub1.unit₁ hω hκ hT e5 e5' hc3 hs3
  obtain ⟨u1, hu1, -⟩ := exists_inv hρ1
  obtain ⟨u2, hu2, -⟩ := exists_inv hρ2
  obtain ⟨u3, hu3, -⟩ := exists_inv hρ3
  obtain ⟨u4, hu4, -⟩ := exists_inv hρ4
  obtain ⟨u5, hu5, -⟩ := exists_inv hρ5
  obtain ⟨u6, hu6, -⟩ := exists_inv hρ6
  have r34 : a3 ⬝ᵥ a4 = ρ3 * ρ4 * (c4 * c3 - s4 * s3) := by
    rw [dotProduct_comm a3 a4, hub1.re₁₃]
    ring
  have r36 : a3 ⬝ᵥ a6 = ρ3 * ρ6 * (c6 * c3 - s6 * s3) := by
    rw [dotProduct_comm a3 a6, hub1.re₂₃]
    ring
  have r56' : a5 ⬝ᵥ a6 = ρ5 * ρ6 * (c6 * c5 - s6 * s5) := by
    rw [dotProduct_comm a5 a6, hub1.re₂₄]
    ring
  have r35 : a3 ⬝ᵥ a5 = ρ3 * ρ5
      * ((c3 * c4 - s3 * s4) * (c4 * c5 - s4 * s5) - (s3 * c4 + c3 * s4) * (s4 * c5 + c4 * s5)) := by
    rw [hub2.re₁₄, hR]
  have one : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have mone : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hκ' : (-κ) ^ 2 = 1 := by linear_combination hκ
  rw [hR] at o1
  exact one_lt_of_cosines hG hpars (scale_of_root eρ1 hu1 one) (scale_of_root eρ2 hu2 hκ')
    (scale_of_root eρ3 hu3 hω) (scale_of_root eρ4 hu4 mone) (scale_of_root eρ5 hu5 one)
    (scale_of_root eρ6 hu6 one) (by linear_combination hub1.unit₁ : (-c4) ^ 2 + s4 ^ 2 = 1)
    hub1.unit₄ hub1.unit₂
    ((scaled_dot_sign 1 ω hu1 hu3 hub1.dot₃).trans (by linear_combination i13))
    ((scaled_dot_sign 1 (-1) hu1 hu4 hub1.dot₁).trans (by ring))
    ((scaled_dot_sign 1 1 hu1 hu5 hub1.dot₄).trans (by ring))
    ((scaled_dot_sign 1 1 hu1 hu6 hub1.dot₂).trans (by ring))
    ((scaled_dot_sign (-κ) ω hu2 hu3 hub2.dot₁).trans (by linear_combination i23))
    ((scaled_dot_sign (-κ) (-1) hu2 hu4 hub2.dot₃).trans (by linear_combination i24))
    ((scaled_dot_sign (-κ) 1 hu2 hu5 hub2.dot₄).trans (by linear_combination i25))
    ((scaled_dot_sign (-κ) 1 hu2 hu6 hub2.dot₂).trans (by linear_combination (-1 : ℝ) * i26))
    ((scaled_dot_sign ω (-1) hu3 hu4 r34).trans (by linear_combination (-1 : ℝ) * i34))
    ((scaled_dot_sign ω 1 hu3 hu5 r35).trans (by linear_combination i35))
    ((scaled_dot_sign ω 1 hu3 hu6 r36).trans (by linear_combination i36))
    ((scaled_dot_sign (-1) 1 hu4 hu5 hub1.re₁₄).trans (by unfold cAmX; ring))
    ((scaled_dot_sign (-1) 1 hu4 hu6 hub1.re₁₂).trans (by unfold cAmY; ring))
    ((scaled_dot_sign 1 1 hu5 hu6 r56').trans (by unfold cZ; ring))
    (lt_of_lt_of_eq o1 io1) (lt_of_lt_of_eq o2 io2)

/-- **THE TYPE `p = 3` HAS `W > 1` (CF16, steps 5 and 9 to 11).**  The pair `56` has the sign
`+` or `-`.  The sign `+` is not possible, and the sign `-` has the chart. -/
theorem one_lt_of_typeThree {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsG12 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2) (hρ3 : 0 < ρ3) (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5) (hρ6 : 0 < ρ6)
    (eρ1 : ρ1 ^ 2 = a1 ⬝ᵥ a1 - 1) (eρ2 : ρ2 ^ 2 = a2 ⬝ᵥ a2 - 1) (eρ3 : ρ3 ^ 2 = a3 ⬝ᵥ a3 - 1)
    (eρ4 : ρ4 ^ 2 = a4 ⬝ᵥ a4 - 1) (eρ5 : ρ5 ^ 2 = a5 ⬝ᵥ a5 - 1) (eρ6 : ρ6 ^ 2 = a6 ⬝ᵥ a6 - 1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hκ : κ ^ 2 = 1) (hT : IsPhaseType c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ) :
    1 < w1 + w2 + w3 + w4 + w5 + w6 := by
  have r56 : d6 * d5 - t6 * t5 = c6 * c5 - s6 * s5 :=
    eq_of_two_readings hρ6 hρ5 hub2.re₂₄ hub1.re₂₄
  rcases im_eq_or_eq_neg hub2.unit₂ hub2.unit₄ hub1.unit₂ hub1.unit₄ r56 with i56 | i56
  · exact (false_of_three_plus hρ4 hρ5 hub1 hub2 hκ hT r56 i56).elim
  · exact one_lt_of_three_minus hG hpars hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 eρ1 eρ2 eρ3 eρ4 eρ5 eρ6 hub1
      hub2 hκ hT r56 i56

/-! ## The type six -/

/-- **THE TYPE (6,-) IS NOT POSSIBLE (CF16, step 8, in the form of CF19, step 5).**  The open
pair `35` of the hub `1` has the sign of `-sin θ₃ sin θ₅ sin (θ₃ + θ₄ + θ₆) sin (θ₄ + θ₅ + θ₆)`.
The determinants of the link triangles `346` and `456` of the hub `1` are negative by (H2), and
their product has the opposite sign.  No five-set determinant is necessary. -/
theorem false_of_six_minus {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsG12 a1 a2 a3 a4 a5 a6)
    (hρ3 : 0 < ρ3) (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5) (hρ6 : 0 < ρ6)
    (eρ3 : ρ3 ^ 2 = a3 ⬝ᵥ a3 - 1) (eρ4 : ρ4 ^ 2 = a4 ⬝ᵥ a4 - 1) (eρ5 : ρ5 ^ 2 = a5 ⬝ᵥ a5 - 1)
    (eρ6 : ρ6 ^ 2 = a6 ⬝ᵥ a6 - 1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hκ : κ ^ 2 = 1) (hT : IsPhaseType c6 s6 c4 s4 c3 s3 d6 t6 d4 t4 d3 t3 κ)
    (r56 : d6 * d5 - t6 * t5 = c6 * c5 - s6 * s5)
    (i56 : d6 * t5 + t6 * d5 = -(c6 * s5 + s6 * c5)) : False := by
  have o1 := open_scaled hρ3 hρ5 hub2.re₁₄ hub1.open₃₄
  obtain ⟨e5, e5'⟩ := solve_pair hub2.unit₂ r56 i56
  obtain ⟨u3, hu3, -⟩ := exists_inv hρ3
  obtain ⟨u4, hu4, -⟩ := exists_inv hρ4
  obtain ⟨u5, hu5, -⟩ := exists_inv hρ5
  obtain ⟨u6, hu6, -⟩ := exists_inv hρ6
  have sc3 := scale_of_inv eρ3 hu3
  have sc4 := scale_of_inv eρ4 hu4
  have sc5 := scale_of_inv eρ5 hu5
  have sc6 := scale_of_inv eρ6 hu6
  have r34 : a3 ⬝ᵥ a4 = ρ3 * ρ4 * (c3 * c4 - s3 * s4) := by
    rw [dotProduct_comm a3 a4, hub1.re₁₃]
    ring
  have r36 : a3 ⬝ᵥ a6 = ρ3 * ρ6 * (c3 * c6 - s3 * s6) := by
    rw [dotProduct_comm a3 a6, hub1.re₂₃]
    ring
  have r56' : a5 ⬝ᵥ a6 = ρ5 * ρ6 * (c5 * c6 - s5 * s6) := by
    rw [dotProduct_comm a5 a6, hub1.re₂₄]
    ring
  have h46 := isTightGap_of_eq hG.t146 (Cyclic12.gap_rot a4 a6 a1).symm
  have n346 := detC_neg_of_not_posSemidef hG.t345
    (isTightGap_of_eq hG.t136 (Cyclic12.gap_rot a3 a6 a1).symm) h46 hG.n346 sc3 sc4 sc6
  rw [scaled_dot hu3 hu4 r34, scaled_dot hu3 hu6 r36, scaled_dot hu4 hu6 hub1.re₁₂,
    detC_link_triangle hub1.unit₃ hub1.unit₁ hub1.unit₂] at n346
  have n456 := detC_neg_of_not_posSemidef
    (isTightGap_of_eq hG.t145 (Cyclic12.gap_rot a4 a5 a1).symm) h46
    (isTightGap_of_eq hG.t156 (Cyclic12.gap_rot a5 a6 a1).symm) hG.n456 sc4 sc5 sc6
  rw [scaled_dot hu4 hu5 hub1.re₁₄, scaled_dot hu4 hu6 hub1.re₁₂, scaled_dot hu5 hu6 r56',
    detC_link_triangle hub1.unit₁ hub1.unit₄ hub1.unit₂] at n456
  exact six_minus_scalar o1 n346 n456 (six_minus_id hub1.unit₁ hub1.unit₂ hκ hT e5 e5')

/-- **THE TYPE (6,+) IS NOT POSSIBLE (CF19, step 6, with Lemma B).**  The hub `6` is balanced
on the pairs `{1, 2} × {4, 5}`, and the cosines of the rows `1, 2, 6` and the columns `4, 5, 3`
have the rank two.  The minor `D` is not zero by the open pair `35` of the hub `1`.  Then the
weight of the atom `6` is one (`Gtz.AngleModel.weight_eq_one_of_balanced`).  The hand text of
CF16, step 7, takes a twin vector and the weight `s₆ ≠ 0` here. -/
theorem false_of_six_plus {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1) (hw6 : w6 ≠ 1)
    (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2) (hρ3 : 0 < ρ3) (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5)
    (eρ6 : ρ6 ^ 2 = a6 ⬝ᵥ a6 - 1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hκ : κ ^ 2 = 1) (hT : IsPhaseType c6 s6 c4 s4 c3 s3 d6 t6 d4 t4 d3 t3 κ)
    (r56 : d6 * d5 - t6 * t5 = c6 * c5 - s6 * s5)
    (i56 : d6 * t5 + t6 * d5 = c6 * s5 + s6 * c5) : False := by
  have o1 := open_scaled hρ3 hρ5 hub2.re₁₄ hub1.open₃₄
  obtain ⟨e5, e5'⟩ := solve_pair hub2.unit₂ r56 i56
  have hE := six_plus_E hub1.unit₁ hub1.unit₂ hκ hT e5 e5'
  have hA := six_plus_rank hub1.unit₃ hub1.unit₁ hub1.unit₂ hT e5 e5'
  have hB := six_plus_bal hub1.unit₁ hub1.unit₂ hT e5 e5'
  have hD0 : c4 * d5 - c5 * d4 ≠ 0 := by
    intro h0
    exact open_sum_false o1 (by linear_combination hE + (2 * κ) * h0)
  have hp : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w4 • atomMatrix a4 + w5 • atomMatrix a5
      + w6 • atomMatrix a6 + w3 • atomMatrix a3 = 1 := by
    rw [← hpars]
    abel
  have e66 : a6 ⬝ᵥ a6 = 1 + ρ6 ^ 2 := by linarith
  have r64 : a6 ⬝ᵥ a4 = ρ4 * ρ6 * (c4 * c6 - s4 * s6) := by
    rw [dotProduct_comm a6 a4]
    exact hub1.re₁₂
  refine hw6 (weight_eq_one_of_balanced hp ?_ ?_ ?_)
  · rw [hub1.dot₁, hub1.dot₄, hub1.dot₃, hub2.dot₃, hub2.dot₄, hub2.dot₁, r64, hub1.re₂₄,
      hub1.re₂₃]
    unfold det3 at hA ⊢
    linear_combination (ρ1 * ρ2 * ρ3 * ρ4 * ρ5 * ρ6) * hA
  · rw [hub1.dot₁, hub1.dot₄, hub1.dot₂, hub2.dot₃, hub2.dot₄, hub2.dot₂, r64, hub1.re₂₄, e66]
    unfold det3 at hB ⊢
    linear_combination (ρ1 * ρ2 * ρ4 * ρ5 * ρ6 ^ 2) * hB
  · rw [hub1.dot₁, hub1.dot₄, hub2.dot₃, hub2.dot₄]
    intro h0
    have hpos := mul_pos (mul_pos (mul_pos hρ1 hρ2) hρ4) hρ5
    have e : ρ1 * ρ2 * ρ4 * ρ5 * (c4 * d5 - c5 * d4) = 0 := by linear_combination h0
    exact hD0 ((mul_eq_zero.mp e).resolve_left hpos.ne')

/-- **THE TYPE `p = 6` IS NOT POSSIBLE (CF16, steps 7 and 8).**  The pair `56` has the sign
`+` or `-`, and each sign is not possible. -/
theorem false_of_typeSix {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsG12 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1) (hw6 : w6 ≠ 1)
    (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2) (hρ3 : 0 < ρ3) (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5) (hρ6 : 0 < ρ6)
    (eρ3 : ρ3 ^ 2 = a3 ⬝ᵥ a3 - 1) (eρ4 : ρ4 ^ 2 = a4 ⬝ᵥ a4 - 1) (eρ5 : ρ5 ^ 2 = a5 ⬝ᵥ a5 - 1)
    (eρ6 : ρ6 ^ 2 = a6 ⬝ᵥ a6 - 1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hκ : κ ^ 2 = 1) (hT : IsPhaseType c6 s6 c4 s4 c3 s3 d6 t6 d4 t4 d3 t3 κ) : False := by
  have r56 : d6 * d5 - t6 * t5 = c6 * c5 - s6 * s5 :=
    eq_of_two_readings hρ6 hρ5 hub2.re₂₄ hub1.re₂₄
  rcases im_eq_or_eq_neg hub2.unit₂ hub2.unit₄ hub1.unit₂ hub1.unit₄ r56 with i56 | i56
  · exact false_of_six_plus hpars hw6 hρ1 hρ2 hρ3 hρ4 hρ5 eρ6 hub1 hub2 hκ hT r56 i56
  · exact false_of_six_minus hG hρ3 hρ4 hρ5 hρ6 eρ3 eρ4 eρ5 eρ6 hub1 hub2 hκ hT r56 i56

end TwelveG

/-! ## Theorem G12 -/

open TwelveG AngleModel LightAtom TightFour in
/-- **THEOREM G12 (CF16, section 3), the form with six vectors.**  Six vectors of `ℝ³` have
square norms above one and a Parseval identity `Σ w_c a_c a_cᵀ = 1` with `w₅ ≠ 0` and
`w₆ ≠ 1`.  The twelve triples `125 134 136 145 146 156 234 235 236 246 256 345` are tight, and
the gaps of the five triples `123 124 346 356 456` are not positive semidefinite.  Then the sum
of the weights is above one.

The proof.  The hubs `1` and `2` have unit phases on the atoms `3, 4, 5, 6`
(`Gtz.AngleModel.exists_isUnitHub`).  The two phase systems have a type `p = 0, 3, 4, 6` on the
triangle `346` (`Gtz.AngleModel.exists_phase_type`).  The type `0` gives `w₅ = 0`.  The type
`6` is not possible: the sign `-` of the pair `56` by the open pair of the hub `1`, and the
sign `+` by the balanced hub `6` (`w₆ = 1`).  The type `3` with the sign `+` is not possible by
the open pair of the hub `2`, and with the sign `-` it has the chart with `W > 1`.  The type
`4` is the type `3` after the automorphism `(1 2)(3 4)`.  Real-only. -/
theorem one_lt_sum_of_g12 {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    (hG : IsG12 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1) (hw5 : w5 ≠ 0) (hw6 : w6 ≠ 1) :
    1 < w1 + w2 + w3 + w4 + w5 + w6 := by
  obtain ⟨ρ1, hρ1, eρ1⟩ := exists_root hG.v1
  obtain ⟨ρ2, hρ2, eρ2⟩ := exists_root hG.v2
  obtain ⟨ρ3, hρ3, eρ3⟩ := exists_root hG.v3
  obtain ⟨ρ4, hρ4, eρ4⟩ := exists_root hG.v4
  obtain ⟨ρ5, hρ5, eρ5⟩ := exists_root hG.v5
  obtain ⟨ρ6, hρ6, eρ6⟩ := exists_root hG.v6
  obtain ⟨c4, c6, c3, c5, s4, s6, s3, s5, hub1⟩ := exists_isUnitHub hG.v1 hG.t146
    (isTightGap_of_eq hG.t134 (Cyclic12.gap_swap23 a1 a3 a4)) hG.t145
    (isTightGap_of_eq hG.t136 (Cyclic12.gap_swap23 a1 a3 a6))
    (isTightGap_of_eq hG.t156 (Cyclic12.gap_swap23 a1 a5 a6)) hρ1 eρ1 hρ4 eρ4 hρ6 eρ6 hρ3 eρ3
    hρ5 eρ5
  obtain ⟨d3, d6, d4, d5, t3, t6, t4, t5, hub2'⟩ := exists_isUnitHub hG.v2 hG.t236 hG.t234
    hG.t235 (isTightGap_of_eq hG.t246 (Cyclic12.gap_swap23 a2 a4 a6))
    (isTightGap_of_eq hG.t256 (Cyclic12.gap_swap23 a2 a5 a6)) hρ2 eρ2 hρ3 eρ3 hρ6 eρ6 hρ4 eρ4
    hρ5 eρ5
  have r34 : d3 * d4 - t3 * t4 = c3 * c4 - s3 * s4 :=
    eq_of_two_readings hρ3 hρ4 hub2'.re₁₃ (by
      rw [dotProduct_comm a3 a4, hub1.re₁₃]
      ring)
  have r36 : d3 * d6 - t3 * t6 = c3 * c6 - s3 * s6 :=
    eq_of_two_readings hρ3 hρ6 hub2'.re₁₂ (by
      rw [dotProduct_comm a3 a6, hub1.re₂₃]
      ring)
  have r46 : d4 * d6 - t4 * t6 = c4 * c6 - s4 * s6 :=
    eq_of_two_readings hρ4 hρ6 (by
      rw [dotProduct_comm a4 a6, hub2'.re₂₃]
      ring) hub1.re₁₂
  obtain ⟨η, κ, hη, hκ, hcases⟩ := exists_phase_type hub1.unit₃ hub1.unit₁ hub1.unit₂
    hub2'.unit₁ hub2'.unit₃ hub2'.unit₂ r34 r36 r46
  have hub2 := hub2'.gauge hη
  have hκ2 := sign_sq hκ
  rcases hcases with hT | hT | hT | hT
  · exact (false_of_typeZero hG hpars hw5 hρ1 hub1 hub2 hT).elim
  · exact one_lt_of_typeThree hG hpars hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 eρ1 eρ2 eρ3 eρ4 eρ5 eρ6 hub1 hub2
      hκ2 hT
  · have hp : w2 • atomMatrix a2 + w1 • atomMatrix a1 + w4 • atomMatrix a4 + w3 • atomMatrix a3
        + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1 := by
      rw [← hpars]
      abel
    have key := one_lt_of_typeThree hG.swap hp hρ2 hρ1 hρ4 hρ3 hρ5 hρ6 eρ2 eρ1 eρ4 eρ3 eρ5 eρ6
      hub2 hub1 hκ2 (IsPhaseType.symm hub1.unit₃ hub1.unit₂ hκ2 hT)
    linarith
  · exact (false_of_typeSix hG hpars hw6 hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 eρ3 eρ4 eρ5 eρ6 hub1 hub2 hκ2
      hT).elim

/-! ## The crux form -/

/-- A configuration of the class 12.G in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the twelve triples `125 134 136 145 146 156 234 235 236 246 256 345` of the
labels in the family.  The labels `b₁`, `b₂` are the two hubs. -/
def IsG12Configuration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₅} ∈ family ∧ {b₁, b₃, b₄} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧
    {b₁, b₄, b₅} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧ {b₁, b₅, b₆} ∈ family ∧
    {b₂, b₃, b₄} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₆} ∈ family ∧ {b₂, b₅, b₆} ∈ family ∧ {b₃, b₄, b₅} ∈ family

open Pivot Light9 LightAtom TightFour TwelveG in
/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 12.G IN ITS ARGMAX FAMILY (THEOREM G12 of CF16,
the crux form).**  Six distinct labels `b₁, …, b₆` do not have the twelve triples
`125 134 136 145 146 156 234 235 236 246 256 345` in the argmax family of a crux.

The proof.  If the triple `123` is in the family, the four triples of the pair `23` are in the
family, against `Gtz.SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily`.  The triple `124`
gives the four triples of the pair `14` in the same way.  If one of the triples `346`, `356`,
`456` is in the family, the labels `1346`, `2356` or `1456` are a tight four-set, against
`Gtz.SixThreeCrux.false_of_isTightFourSet`.  If not, the gaps of the scaled atoms of the five
triples are not positive semidefinite, each weight `t_c + v` is in `(0, 1)`, and
`Gtz.one_lt_sum_of_g12` gives `1 < Σ (t_c + v) = 1 + 6 v`, against `v < 0`.  Real-only. -/
theorem SixThreeCrux.false_of_g12_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsG12Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m125, m134, m136, m145, m146, m156, m234, m235, m236, m246, m256, m345⟩ :=
    hconfig
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  by_cases h123 : ({b₁, b₂, b₃} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d23 d12.symm d24 d25 d26 d13.symm d34 d35 d36 d14 d15
        d16 d45 d46 d56) ?_ m234 m235 m236
    rw [triple_rot']
    exact h123
  by_cases h124 : ({b₁, b₂, b₄} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d14 d12 d13 d15 d16 d24.symm d34.symm d45 d46 d23 d25
        d26 d35 d36 d56) ?_ ?_ m145 m146
    · rw [triple_swap]
      exact h124
    · rw [triple_swap]
      exact m134
  by_cases h346 : ({b₃, b₄, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d13, d14, d16, d34, d36, d46, m134, m136, m146, h346⟩
  by_cases h356 : ({b₃, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d23, d25, d26, d35, d36, d56, m235, m236, m256, h356⟩
  by_cases h456 : ({b₄, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d14, d15, d16, d45, d46, d56, m145, m146, m156, h456⟩
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hvneg := crux.hasNegativeChartValue
  have hlt : crux.design.weight b₆ + chartObjective (chartPointOfDesign crux.design) < 1 := by
    have h1 : crux.design.weight b₆ ≤ ∑ c', crux.design.weight c' :=
      Finset.single_le_sum (fun i _ => (crux.design.weight_pos i).le) (Finset.mem_univ b₆)
    rw [crux.design.weight_sum_one] at h1
    linarith
  have hP := crux.sum_smul_atomMatrix_cruxScaledAtom
  rw [sum_six_labels hinj] at hP
  have hS := crux.sum_weight_add_value
  rw [sum_six_labels hinj] at hS
  have hG : IsG12 (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₂) (cruxScaledAtom crux b₃)
      (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₅) (cruxScaledAtom crux b₆) :=
    { v1 := crux.one_lt_cruxScaledAtom_dot b₁
      v2 := crux.one_lt_cruxScaledAtom_dot b₂
      v3 := crux.one_lt_cruxScaledAtom_dot b₃
      v4 := crux.one_lt_cruxScaledAtom_dot b₄
      v5 := crux.one_lt_cruxScaledAtom_dot b₅
      v6 := crux.one_lt_cruxScaledAtom_dot b₆
      t125 := crux.isTightGap_cruxScaledAtom d12 d15 d25 m125
      t134 := crux.isTightGap_cruxScaledAtom d13 d14 d34 m134
      t136 := crux.isTightGap_cruxScaledAtom d13 d16 d36 m136
      t145 := crux.isTightGap_cruxScaledAtom d14 d15 d45 m145
      t146 := crux.isTightGap_cruxScaledAtom d14 d16 d46 m146
      t156 := crux.isTightGap_cruxScaledAtom d15 d16 d56 m156
      t234 := crux.isTightGap_cruxScaledAtom d23 d24 d34 m234
      t235 := crux.isTightGap_cruxScaledAtom d23 d25 d35 m235
      t236 := crux.isTightGap_cruxScaledAtom d23 d26 d36 m236
      t246 := crux.isTightGap_cruxScaledAtom d24 d26 d46 m246
      t256 := crux.isTightGap_cruxScaledAtom d25 d26 d56 m256
      t345 := crux.isTightGap_cruxScaledAtom d34 d35 d45 m345
      n123 := crux.not_posSemidef_cruxScaledGap_of_notMem d12 d13 d23 h123
      n124 := crux.not_posSemidef_cruxScaledGap_of_notMem d12 d14 d24 h124
      n346 := crux.not_posSemidef_cruxScaledGap_of_notMem d34 d36 d46 h346
      n356 := crux.not_posSemidef_cruxScaledGap_of_notMem d35 d36 d56 h356
      n456 := crux.not_posSemidef_cruxScaledGap_of_notMem d45 d46 d56 h456 }
  have key := one_lt_sum_of_g12 hG hP (crux.weight_add_value_pos hdata b₅).ne' hlt.ne
  linarith

end Gtz
