/-
# Theorem A in full: the classes 32504 and 89580 (agent LA22)

## What this module does

Theorem A of agent CF19 (report `cf19_report.txt`, section 3) is for the class with the mask
32504 (the class 12.G without the triple `345`).  Six vectors of `ℝ³` have the eleven triples
`125 134 136 145 146 156 234 235 236 246 256` tight, the other triples are not positive
semidefinite, and the weights are Parseval weights.  Then the weight total is above one.  The
module `Gtz.Wave.ElevenA` (agent VR7) has the analytic core: the steps 7 to 11 on the chart
(`Gtz.ElevenA.one_lt_of_phase_chart_det`).  This module has the steps 0 to 6 and the assembly:
the open statement (O1) of the report `vr7_report.txt`, the stages 2, 3 and 4.

## The primary results

* `Gtz.one_lt_sum_of_elevenA`: Theorem A on six vectors.
* `Gtz.SixThreeCrux.false_of_elevenA_mem_chartArgmaxFamily`: no crux has the eleven triples of
  Theorem A in its argmax family (a membership form).
* `Gtz.SixThreeCrux.false_of_class32504_mem_chartArgmaxFamily` and
  `Gtz.SixThreeCrux.false_of_class89580_mem_chartArgmaxFamily`: the same in the labels of the
  list of the classes.  The class 89580 is the flip partner of the class 32504.

## The proof

The steps are the steps of Theorem G12 (`Gtz.Wave.TwelveG`), with unit pairs `(c, s)` in the
place of angles until the last step.

1. The hubs `1` and `2` have unit phases on the atoms `3, 4, 5, 6`
   (`Gtz.AngleModel.exists_isUnitHub`).  The two phase systems have a type `p = 0, 3, 4, 6` on
   the triangle `346` (`Gtz.AngleModel.exists_phase_type`).
2. **The type zero** (`typeZero_false`, CF19 step 3).  The vector `u = a₂ - k a₁` is orthogonal
   to `a₃, a₄, a₆`.  The Parseval identity at `u` and `l = a₁ × a₂` and the weight `w₅ ≠ 0`
   give `u ⬝ a₅ = 0`.  Then the quadric `u lᵀ + l uᵀ` is zero at the six atoms.
3. **The type (3,+)**: `Gtz.TwelveG.false_of_three_plus` (the open pair of the hub `2`).
4. **The type six**: the sign `-` by the open pair of the hub `1` (`sixMinus_false`), the sign
   `+` by the balanced hub (`Gtz.TwelveG.false_of_six_plus`, the weight `w₆ ≠ 1`).
5. **The type (3,-)** (`threeMinus_pos`, `threeMinus`, CF19 step 7).  Sign changes of the atoms
   `3, 4, 5, 6` make the four sines of the hub `1` positive.  The four phases are angles
   `v, t, x, y` of `(0, π)`.  The scaled atoms have the fifteen cosines of the chart, the seven
   determinants are negative, and the open pairs of the two hubs give the two conditions
   `sin (v + t - x) ≤ 0` and `sin (x + y - t) ≤ 0`.  Then
   `Gtz.ElevenA.one_lt_of_phase_chart_det` gives the bound.
6. The type `4` is the type `3` after the automorphism `(1 2)(3 4)`.

## Deviations from the hand text (no error found in the hand text)

* The type zero ends with a common quadric.  The hand text has "four dyads in a space of the
  dimension three".
* The types (3,+), (6,-) and (6,+) use the open pairs of the two hubs
  (`Gtz.AngleModel.open_pair_of_isPhase`).  The hand text has the determinants of the triples
  `245`, `135` and the condition (R5) of two five-sets.
* The normal form of the type (3,-) has sign changes of the atoms only.  The map
  `(v, t, x, y) → (-v, -t, -x, -y)` and the inversion of the hand text are not in the Lean text
  of this module.
* There is no hypothesis on the triple `126`.

## Field status

Real-only: the phases, the open pairs and the cell use the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.ElevenA
import Gtz.Wave.TwelveG

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace ElevenASix

open Pivot AngleModel TwelveG LightAtom LinkConfig TightFour SpectralChain Light9

/-! ## Sign changes of atoms -/

/-- A number with the square one has the product one with itself. -/
theorem mul_self_of_sq {ε : ℝ} (h : ε ^ 2 = 1) : ε * ε = 1 := by
  linear_combination h

/-- A number with the square one is not zero. -/
theorem ne_zero_of_sq {ε : ℝ} (h : ε ^ 2 = 1) : ε ≠ 0 := by
  intro h0
  rw [h0] at h
  norm_num at h

/-- The dyad of an atom does not change under a sign change of the atom. -/
theorem atomMatrix_sign {ε : ℝ} (h : ε ^ 2 = 1) (a : Fin 3 → ℝ) :
    atomMatrix (ε • a) = atomMatrix a :=
  Cyclic12.atomMatrix_smul_sign (mul_self_of_sq h) a

/-- The square norm of an atom does not change under a sign change of the atom. -/
theorem dot_sign {ε : ℝ} (h : ε ^ 2 = 1) (a : Fin 3 → ℝ) : (ε • a) ⬝ᵥ (ε • a) = a ⬝ᵥ a := by
  rw [smul_dot_smul, mul_self_of_sq h, one_mul]

/-- The gap of a triple does not change under a sign change of the third atom. -/
theorem gap_sign₃ {e : ℝ} (h : e ^ 2 = 1) (a b c : Fin 3 → ℝ) :
    lightTripleGap a b (e • c) = lightTripleGap a b c := by
  simp only [lightTripleGap, atomMatrix_sign h]

/-- The gap of a triple does not change under sign changes of the second and the third
atom. -/
theorem gap_sign₂₃ {e₂ e₃ : ℝ} (h₂ : e₂ ^ 2 = 1) (h₃ : e₃ ^ 2 = 1) (a b c : Fin 3 → ℝ) :
    lightTripleGap a (e₂ • b) (e₃ • c) = lightTripleGap a b c := by
  simp only [lightTripleGap, atomMatrix_sign h₂, atomMatrix_sign h₃]

/-- The gap of a triple does not change under sign changes of the three atoms. -/
theorem gap_sign₁₂₃ {e₁ e₂ e₃ : ℝ} (h₁ : e₁ ^ 2 = 1) (h₂ : e₂ ^ 2 = 1) (h₃ : e₃ ^ 2 = 1)
    (a b c : Fin 3 → ℝ) : lightTripleGap (e₁ • a) (e₂ • b) (e₃ • c) = lightTripleGap a b c := by
  simp only [lightTripleGap, atomMatrix_sign h₁, atomMatrix_sign h₂, atomMatrix_sign h₃]

/-- **The unit phases of a hub after sign changes of the four atoms (CF19, step 1).**  A sign
change of an atom adds `π` to its phase: the unit pair `(c, s)` becomes `(-c, -s)`.  The open
pair stays open. -/
theorem unitHub_signs {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ}
    {ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ e₁ e₂ e₃ e₄ : ℝ}
    (h : IsUnitHub z a₁ a₂ a₃ a₄ ρ ρ₁ ρ₂ ρ₃ ρ₄ c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄)
    (h₁ : e₁ ^ 2 = 1) (h₂ : e₂ ^ 2 = 1) (h₃ : e₃ ^ 2 = 1) (h₄ : e₄ ^ 2 = 1) :
    IsUnitHub z (e₁ • a₁) (e₂ • a₂) (e₃ • a₃) (e₄ • a₄) ρ ρ₁ ρ₂ ρ₃ ρ₄ (e₁ * c₁) (e₂ * c₂)
      (e₃ * c₃) (e₄ * c₄) (e₁ * s₁) (e₂ * s₂) (e₃ * s₃) (e₄ * s₄) where
  unit₁ := by linear_combination (c₁ ^ 2 + s₁ ^ 2) * h₁ + h.unit₁
  unit₂ := by linear_combination (c₂ ^ 2 + s₂ ^ 2) * h₂ + h.unit₂
  unit₃ := by linear_combination (c₃ ^ 2 + s₃ ^ 2) * h₃ + h.unit₃
  unit₄ := by linear_combination (c₄ ^ 2 + s₄ ^ 2) * h₄ + h.unit₄
  ne₁ := mul_ne_zero (ne_zero_of_sq h₁) h.ne₁
  ne₂ := mul_ne_zero (ne_zero_of_sq h₂) h.ne₂
  ne₃ := mul_ne_zero (ne_zero_of_sq h₃) h.ne₃
  ne₄ := mul_ne_zero (ne_zero_of_sq h₄) h.ne₄
  dot₁ := by
    rw [dotProduct_smul, smul_eq_mul, h.dot₁]
    ring
  dot₂ := by
    rw [dotProduct_smul, smul_eq_mul, h.dot₂]
    ring
  dot₃ := by
    rw [dotProduct_smul, smul_eq_mul, h.dot₃]
    ring
  dot₄ := by
    rw [dotProduct_smul, smul_eq_mul, h.dot₄]
    ring
  re₁₂ := by
    rw [smul_dot_smul, h.re₁₂]
    ring
  re₁₃ := by
    rw [smul_dot_smul, h.re₁₃]
    ring
  re₁₄ := by
    rw [smul_dot_smul, h.re₁₄]
    ring
  re₂₃ := by
    rw [smul_dot_smul, h.re₂₃]
    ring
  re₂₄ := by
    rw [smul_dot_smul, h.re₂₄]
    ring
  open₃₄ := by
    refine lt_of_lt_of_eq h.open₃₄ ?_
    rw [smul_dot_smul]
    linear_combination
      (-(e₄ ^ 2 * (s₃ * s₄ * (a₃ ⬝ᵥ a₄ - ρ₃ * ρ₄ * (c₃ * c₄ + s₃ * s₄))))) * h₃
        - (s₃ * s₄ * (a₃ ⬝ᵥ a₄ - ρ₃ * ρ₄ * (c₃ * c₄ + s₃ * s₄))) * h₄

/-- The weight of a scaled atom times the excess of its square norm is the weight of the
atom. -/
theorem weight_of_scaled {σ : ℝ} {a : Fin 3 → ℝ} (h : σ ^ 2 * (a ⬝ᵥ a - 1) = 1) (w : ℝ) :
    w / σ ^ 2 * ((σ • a) ⬝ᵥ (σ • a) - 1) = w := by
  rw [smul_dot_self h, add_sub_cancel_left]
  exact div_mul_sq (scale_ne_zero h)

/-! ## The hypotheses of Theorem A -/

/-- **The hypotheses (H1) and (H2) of Theorem A (CF19, section 3).**  Six vectors with square
norms above one.  The eleven triples `125 134 136 145 146 156 234 235 236 246 256` are tight.
The gaps of the eight triples `123 124 135 245 345 346 356 456` are not positive semidefinite.
The triple `126` has no hypothesis. -/
structure IsA11 (a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ) : Prop where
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
  /-- The gap of the triple `123` is not positive semidefinite. -/
  n123 : ¬ (lightTripleGap a1 a2 a3).PosSemidef
  /-- The gap of the triple `124` is not positive semidefinite. -/
  n124 : ¬ (lightTripleGap a1 a2 a4).PosSemidef
  /-- The gap of the triple `135` is not positive semidefinite. -/
  n135 : ¬ (lightTripleGap a1 a3 a5).PosSemidef
  /-- The gap of the triple `245` is not positive semidefinite. -/
  n245 : ¬ (lightTripleGap a2 a4 a5).PosSemidef
  /-- The gap of the triple `345` is not positive semidefinite. -/
  n345 : ¬ (lightTripleGap a3 a4 a5).PosSemidef
  /-- The gap of the triple `346` is not positive semidefinite. -/
  n346 : ¬ (lightTripleGap a3 a4 a6).PosSemidef
  /-- The gap of the triple `356` is not positive semidefinite. -/
  n356 : ¬ (lightTripleGap a3 a5 a6).PosSemidef
  /-- The gap of the triple `456` is not positive semidefinite. -/
  n456 : ¬ (lightTripleGap a4 a5 a6).PosSemidef

/-- **The automorphism `(1 2)(3 4)` of the class 32504 (CF19, step 2).**  The hypotheses hold
for the six vectors in the sequence `2, 1, 4, 3, 5, 6`. -/
theorem IsA11.swap {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} (h : IsA11 a1 a2 a3 a4 a5 a6) :
    IsA11 a2 a1 a4 a3 a5 a6 where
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
  n123 := by
    rw [← gap_swap12 a1 a2 a4]
    exact h.n124
  n124 := by
    rw [← gap_swap12 a1 a2 a3]
    exact h.n123
  n135 := h.n245
  n245 := h.n135
  n345 := by
    rw [← gap_swap12 a3 a4 a5]
    exact h.n345
  n346 := by
    rw [← gap_swap12 a3 a4 a6]
    exact h.n346
  n356 := h.n456
  n456 := h.n356

/-- **Sign changes of the atoms `3, 4, 5, 6` (CF19, step 1).**  A sign change of an atom changes
no gap.  The hypotheses hold for the six vectors after the sign changes. -/
theorem IsA11.signs {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {ε3 ε4 ε5 ε6 : ℝ}
    (h : IsA11 a1 a2 a3 a4 a5 a6) (k3 : ε3 ^ 2 = 1) (k4 : ε4 ^ 2 = 1) (k5 : ε5 ^ 2 = 1)
    (k6 : ε6 ^ 2 = 1) : IsA11 a1 a2 (ε3 • a3) (ε4 • a4) (ε5 • a5) (ε6 • a6) where
  v1 := h.v1
  v2 := h.v2
  v3 := by
    rw [dot_sign k3]
    exact h.v3
  v4 := by
    rw [dot_sign k4]
    exact h.v4
  v5 := by
    rw [dot_sign k5]
    exact h.v5
  v6 := by
    rw [dot_sign k6]
    exact h.v6
  t125 := by
    rw [gap_sign₃ k5]
    exact h.t125
  t134 := by
    rw [gap_sign₂₃ k3 k4]
    exact h.t134
  t136 := by
    rw [gap_sign₂₃ k3 k6]
    exact h.t136
  t145 := by
    rw [gap_sign₂₃ k4 k5]
    exact h.t145
  t146 := by
    rw [gap_sign₂₃ k4 k6]
    exact h.t146
  t156 := by
    rw [gap_sign₂₃ k5 k6]
    exact h.t156
  t234 := by
    rw [gap_sign₂₃ k3 k4]
    exact h.t234
  t235 := by
    rw [gap_sign₂₃ k3 k5]
    exact h.t235
  t236 := by
    rw [gap_sign₂₃ k3 k6]
    exact h.t236
  t246 := by
    rw [gap_sign₂₃ k4 k6]
    exact h.t246
  t256 := by
    rw [gap_sign₂₃ k5 k6]
    exact h.t256
  n123 := by
    rw [gap_sign₃ k3]
    exact h.n123
  n124 := by
    rw [gap_sign₃ k4]
    exact h.n124
  n135 := by
    rw [gap_sign₂₃ k3 k5]
    exact h.n135
  n245 := by
    rw [gap_sign₂₃ k4 k5]
    exact h.n245
  n345 := by
    rw [gap_sign₁₂₃ k3 k4 k5]
    exact h.n345
  n346 := by
    rw [gap_sign₁₂₃ k3 k4 k6]
    exact h.n346
  n356 := by
    rw [gap_sign₁₂₃ k3 k5 k6]
    exact h.n356
  n456 := by
    rw [gap_sign₁₂₃ k4 k5 k6]
    exact h.n456

/-! ## The type zero -/

/-- **THE TYPE `p = 0` IS NOT POSSIBLE (CF19, step 3).**  The phases of the hub `2` at the atoms
`3, 4, 6` are the phases of the hub `1` times one sign.  Then the dot products of `a₂` with
`a₃, a₄, a₆` are one multiple `k` of the dot products of `a₁`.  The vector `u = a₂ - k a₁` is
orthogonal to `a₃, a₄, a₆`, and the vector `l = a₁ × a₂` is orthogonal to `a₁, a₂`.  The
Parseval identity at `l, u` and the weight `w₅ ≠ 0` give `u ⬝ a₅ = 0` (the triple `125` is a
basis).  So the quadric `u lᵀ + l uᵀ` is zero at the six atoms, against the hypothesis that no
nonzero quadric is zero at the six atoms.

The class 12.G has the triple `345` as a basis here (`Gtz.TwelveG.false_of_typeZero`).  This
class does not have it. -/
theorem typeZero_false {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsA11 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1) (hw5 : w5 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → a1 ⬝ᵥ (S *ᵥ a1) = 0 →
      a2 ⬝ᵥ (S *ᵥ a2) = 0 → a3 ⬝ᵥ (S *ᵥ a3) = 0 → a4 ⬝ᵥ (S *ᵥ a4) = 0 →
      a5 ⬝ᵥ (S *ᵥ a5) = 0 → a6 ⬝ᵥ (S *ᵥ a6) = 0 → S = 0)
    (hρ1 : 0 < ρ1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hT : IsTypeZero c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ) : False := by
  obtain ⟨e3, -, e4, -, e6, -⟩ := hT
  obtain ⟨u1, hu1, -⟩ := exists_inv hρ1
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = κ * ρ2 * u1 := ⟨_, rfl⟩
  have h3 : a2 ⬝ᵥ a3 = k * (a1 ⬝ᵥ a3) := by
    rw [hk]
    linear_combination hub2.dot₁ + (ρ2 * ρ3) * e3 - (κ * ρ2 * u1) * hub1.dot₃
      - (κ * ρ2 * ρ3 * c3) * hu1
  have h4 : a2 ⬝ᵥ a4 = k * (a1 ⬝ᵥ a4) := by
    rw [hk]
    linear_combination hub2.dot₃ + (ρ2 * ρ4) * e4 - (κ * ρ2 * u1) * hub1.dot₁
      - (κ * ρ2 * ρ4 * c4) * hu1
  have h6 : a2 ⬝ᵥ a6 = k * (a1 ⬝ᵥ a6) := by
    rw [hk]
    linear_combination hub2.dot₂ + (ρ2 * ρ6) * e6 - (κ * ρ2 * u1) * hub1.dot₂
      - (κ * ρ2 * ρ6 * c6) * hu1
  have hb1 : a5 ⬝ᵥ (a1 ⨯₃ a2) ≠ 0 := by
    rw [triple_product_permutation]
    exact triple_ne_zero_of_heavy hG.t125.1
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, u = a2 - k • a1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin 3 → ℝ, l = a1 ⨯₃ a2 := ⟨_, rfl⟩
  have hl1 : a1 ⬝ᵥ l = 0 := by
    rw [hl]
    exact dot_self_cross a1 a2
  have hl2 : a2 ⬝ᵥ l = 0 := by
    rw [hl]
    exact dot_cross_self a1 a2
  have hl5 : a5 ⬝ᵥ l ≠ 0 := by
    rw [hl]
    exact hb1
  have hl0 : l ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hl5
    exact hl5 rfl
  have hux : ∀ x : Fin 3 → ℝ, a2 ⬝ᵥ x = k * (a1 ⬝ᵥ x) → x ⬝ᵥ u = 0 := by
    intro x hx
    rw [hu, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x a2,
      dotProduct_comm x a1, hx]
    ring
  have hu3 := hux a3 h3
  have hu4 := hux a4 h4
  have hu6 := hux a6 h6
  have hlu : l ⬝ᵥ u = 0 := by
    rw [hu, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm l a2,
      dotProduct_comm l a1, hl1, hl2]
    ring
  have hu0 : u ≠ 0 := by
    intro h0
    rw [hu] at h0
    have e : a2 = k • a1 := sub_eq_zero.mp h0
    apply hb1
    rw [e, map_smul, cross_self, smul_zero, dotProduct_zero]
  have P := parseval_dot hpars l u
  have hx5 : (a5 ⬝ᵥ l) * (a5 ⬝ᵥ u) = 0 := by
    have e : w5 * ((a5 ⬝ᵥ l) * (a5 ⬝ᵥ u)) = 0 := by
      linear_combination P - (w1 * (a1 ⬝ᵥ u)) * hl1 - (w2 * (a2 ⬝ᵥ u)) * hl2
        - (w3 * (a3 ⬝ᵥ l)) * hu3 - (w4 * (a4 ⬝ᵥ l)) * hu4 - (w6 * (a6 ⬝ᵥ l)) * hu6 + hlu
    exact (mul_eq_zero.mp e).resolve_left hw5
  have hS := hquad (vecMulVec u l + vecMulVec l u)
    (by rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm])
    (by rw [quad_rank_two, dotProduct_comm l a1, hl1]; ring)
    (by rw [quad_rank_two, dotProduct_comm l a2, hl2]; ring)
    (by rw [quad_rank_two, dotProduct_comm u a3, hu3]; ring)
    (by rw [quad_rank_two, dotProduct_comm u a4, hu4]; ring)
    (by rw [quad_rank_two, dotProduct_comm u a5, dotProduct_comm l a5]
        linear_combination 2 * hx5)
    (by rw [quad_rank_two, dotProduct_comm u a6, hu6]; ring)
  have q2 := quad_rank_two u l (u + l)
  rw [hS, zero_mulVec, dotProduct_zero, dotProduct_add, dotProduct_add, dotProduct_comm u l,
    hlu] at q2
  nlinarith [mul_pos (dot_self_pos hu0) (dot_self_pos hl0)]

/-! ## The type three -/

open Real in
/-- **THE TYPE (3,-) WITH POSITIVE SINES HAS `W > 1` (CF19, step 7, and the steps 8 to 11 of
`Gtz.ElevenA.one_lt_of_phase_chart_det`).**  The four sines of the phases of the hub `1` are
positive.  The phases are angles `v, t, x, y` of `(0, π)` at the atoms `3, 4, 5, 6`.  The atom
`2` gets the sign `κ`.  The scaled atoms have the fourteen cosines of the chart at the pairs
other than `12`.  The triple `125` is tight, so the cosine of the pair `12` is `cos (t - y)` or
`cos (2 x + y - t)`.  The first root makes the triple `124` tight, against (H2).  The seven
determinants are negative by (H2).  The open pairs of the two hubs give `sin (v + t - x) < 0`
and `sin (x + y - t) < 0`: they replace the condition (R5) of the five-sets `13456` and
`23456`. -/
theorem threeMinus_pos {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsA11 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hw5 : w5 ≠ 0) (hw6 : w6 ≠ 0) (hw6' : w6 ≠ 1)
    (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2) (hρ3 : 0 < ρ3) (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5) (hρ6 : 0 < ρ6)
    (eρ1 : ρ1 ^ 2 = a1 ⬝ᵥ a1 - 1) (eρ2 : ρ2 ^ 2 = a2 ⬝ᵥ a2 - 1) (eρ3 : ρ3 ^ 2 = a3 ⬝ᵥ a3 - 1)
    (eρ4 : ρ4 ^ 2 = a4 ⬝ᵥ a4 - 1) (eρ5 : ρ5 ^ 2 = a5 ⬝ᵥ a5 - 1) (eρ6 : ρ6 ^ 2 = a6 ⬝ᵥ a6 - 1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (p3 : 0 < s3) (p4 : 0 < s4) (p5 : 0 < s5) (p6 : 0 < s6)
    (hκ : κ ^ 2 = 1) (hT : IsPhaseType c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ)
    (r56 : d6 * d5 - t6 * t5 = c6 * c5 - s6 * s5)
    (i56 : d6 * t5 + t6 * d5 = -(c6 * s5 + s6 * c5)) :
    1 < w1 + w2 + w3 + w4 + w5 + w6 := by
  obtain ⟨v, hv, hv', cv, sv⟩ := exists_angle_upper hub1.unit₃ p3
  obtain ⟨t, ht, ht', ct, st⟩ := exists_angle_upper hub1.unit₁ p4
  obtain ⟨x, hx, hx', cx, sx⟩ := exists_angle_upper hub1.unit₄ p5
  obtain ⟨y, hy, hy', cy, sy⟩ := exists_angle_upper hub1.unit₂ p6
  have o1 := open_scaled hρ3 hρ5 hub2.re₁₄ hub1.open₃₄
  have o2 := open_scaled hρ4 hρ5 hub1.re₁₄ hub2.open₃₄
  obtain ⟨e5, e5'⟩ := solve_pair hub2.unit₂ r56 i56
  have h4 := hub1.unit₁
  have h6 := hub1.unit₂
  unfold IsPhaseType IsTypeZero at hT
  obtain ⟨ed3, et3, ed4, et4, ed6, et6⟩ := hT
  obtain ⟨u1, hu1, -⟩ := exists_inv hρ1
  obtain ⟨u2, hu2, -⟩ := exists_inv hρ2
  obtain ⟨u3, hu3, -⟩ := exists_inv hρ3
  obtain ⟨u4, hu4, -⟩ := exists_inv hρ4
  obtain ⟨u5, hu5, -⟩ := exists_inv hρ5
  obtain ⟨u6, hu6, -⟩ := exists_inv hρ6
  have one : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have sc1 := scale_of_root eρ1 hu1 one
  have sc2 := scale_of_root eρ2 hu2 hκ
  have sc3 := scale_of_root eρ3 hu3 one
  have sc4 := scale_of_root eρ4 hu4 one
  have sc5 := scale_of_root eρ5 hu5 one
  have sc6 := scale_of_root eρ6 hu6 one
  have r34 : a3 ⬝ᵥ a4 = ρ3 * ρ4 * (c4 * c3 - s4 * s3) := by
    rw [dotProduct_comm a3 a4, hub1.re₁₃]
    ring
  have r36 : a3 ⬝ᵥ a6 = ρ3 * ρ6 * (c6 * c3 - s6 * s3) := by
    rw [dotProduct_comm a3 a6, hub1.re₂₃]
    ring
  have r56' : a5 ⬝ᵥ a6 = ρ5 * ρ6 * (c6 * c5 - s6 * s5) := by
    rw [dotProduct_comm a5 a6, hub1.re₂₄]
    ring
  -- the fourteen cosines of the chart
  have g13 : ((1 * u1) • a1) ⬝ᵥ ((1 * u3) • a3) = cos v :=
    (scaled_dot_sign 1 1 hu1 hu3 hub1.dot₃).trans (by rw [cv]; ring)
  have g14 : ((1 * u1) • a1) ⬝ᵥ ((1 * u4) • a4) = cos t :=
    (scaled_dot_sign 1 1 hu1 hu4 hub1.dot₁).trans (by rw [ct]; ring)
  have g15 : ((1 * u1) • a1) ⬝ᵥ ((1 * u5) • a5) = cos x :=
    (scaled_dot_sign 1 1 hu1 hu5 hub1.dot₄).trans (by rw [cx]; ring)
  have g16 : ((1 * u1) • a1) ⬝ᵥ ((1 * u6) • a6) = cos y :=
    (scaled_dot_sign 1 1 hu1 hu6 hub1.dot₂).trans (by rw [cy]; ring)
  have g23 : ((κ * u2) • a2) ⬝ᵥ ((1 * u3) • a3) = cos (v + t + y) :=
    (scaled_dot_sign κ 1 hu2 hu3 hub2.dot₁).trans (by
      rw [ed3]
      simp only [Real.cos_add, Real.sin_add, cv, sv, ct, st, cy, sy]
      linear_combination ((c3 * c4 - s3 * s4) * c6 - (c3 * s4 + s3 * c4) * s6) * hκ)
  have g24 : ((κ * u2) • a2) ⬝ᵥ ((1 * u4) • a4) = cos y :=
    (scaled_dot_sign κ 1 hu2 hu4 hub2.dot₃).trans (by
      rw [ed4, cy]
      linear_combination c6 * hκ)
  have g25 : ((κ * u2) • a2) ⬝ᵥ ((1 * u5) • a5) = cos (t - x - y) :=
    (scaled_dot_sign κ 1 hu2 hu5 hub2.dot₄).trans (by
      rw [e5, ed6, et6]
      simp only [Real.cos_sub, Real.sin_sub, ct, st, cx, sx, cy, sy]
      linear_combination (c4 * (c6 * c5 - s6 * s5) + s4 * (c6 * s5 + s6 * c5)) * hκ)
  have g26 : ((κ * u2) • a2) ⬝ᵥ ((1 * u6) • a6) = cos t :=
    (scaled_dot_sign κ 1 hu2 hu6 hub2.dot₂).trans (by
      rw [ed6, ct]
      linear_combination c4 * hκ)
  have g34 : ((1 * u3) • a3) ⬝ᵥ ((1 * u4) • a4) = cos (v + t) :=
    (scaled_dot_sign 1 1 hu3 hu4 r34).trans (by rw [Real.cos_add, cv, sv, ct, st]; ring)
  have g35 : ((1 * u3) • a3) ⬝ᵥ ((1 * u5) • a5) = cos (v + 2 * t - x) :=
    (scaled_dot_sign 1 1 hu3 hu5 hub2.re₁₄).trans (by
      rw [show v + 2 * t - x = v + t + t - x by ring, ed3, et3, e5, e5', ed6, et6]
      simp only [Real.cos_sub, Real.cos_add, Real.sin_add, cv, sv, ct, st, cx, sx]
      linear_combination
        (κ ^ 2 * (((c3 * c4 - s3 * s4) * c4 - (s3 * c4 + c3 * s4) * s4) * c5
          + ((s3 * c4 + c3 * s4) * c4 + (c3 * c4 - s3 * s4) * s4) * s5)) * h6
        + (((c3 * c4 - s3 * s4) * c4 - (s3 * c4 + c3 * s4) * s4) * c5
          + ((s3 * c4 + c3 * s4) * c4 + (c3 * c4 - s3 * s4) * s4) * s5) * hκ)
  have g36 : ((1 * u3) • a3) ⬝ᵥ ((1 * u6) • a6) = cos (v + y) :=
    (scaled_dot_sign 1 1 hu3 hu6 r36).trans (by rw [Real.cos_add, cv, sv, cy, sy]; ring)
  have g45 : ((1 * u4) • a4) ⬝ᵥ ((1 * u5) • a5) = cos (t + x) :=
    (scaled_dot_sign 1 1 hu4 hu5 hub1.re₁₄).trans (by rw [Real.cos_add, ct, st, cx, sx]; ring)
  have g46 : ((1 * u4) • a4) ⬝ᵥ ((1 * u6) • a6) = cos (t + y) :=
    (scaled_dot_sign 1 1 hu4 hu6 hub1.re₁₂).trans (by rw [Real.cos_add, ct, st, cy, sy]; ring)
  have g56 : ((1 * u5) • a5) ⬝ᵥ ((1 * u6) • a6) = cos (x + y) :=
    (scaled_dot_sign 1 1 hu5 hu6 r56').trans (by rw [Real.cos_add, cx, sx, cy, sy]; ring)
  -- the cosine of the pair `12`
  have z125 := detC_eq_zero_of_isTightGap hG.t125 sc1 sc2 sc5
  rw [g15, g25, detC_rot] at z125
  have n124 := detC_neg_of_not_posSemidef hG.t125 hG.t145 hG.t246 hG.n124 sc1 sc2 sc4
  rw [g14, g24] at n124
  have g12 : ((1 * u1) • a1) ⬝ᵥ ((κ * u2) • a2) = cos (2 * x + y - t) := by
    rcases eq_or_eq_of_detC_eq_zero (Real.cos_sq_add_sin_sq x)
      (Real.cos_sq_add_sin_sq (t - x - y)) z125 with h | h
    · exfalso
      have e : cos x * cos (t - x - y) - sin x * sin (t - x - y)
          = cos t * cos y + sin t * sin y := by
        rw [← Real.cos_add, ← Real.cos_sub]
        congr 1
        ring
      rw [h, e, detC_rot, detC_diff (Real.cos_sq_add_sin_sq t) (Real.cos_sq_add_sin_sq y)]
        at n124
      exact lt_irrefl 0 n124
    · rw [h, ← Real.cos_sub]
      congr 1
      ring
  rw [g12] at n124
  -- the six other determinants
  have h45 := isTightGap_of_eq hG.t145 (Cyclic12.gap_rot a4 a5 a1).symm
  have h46 := isTightGap_of_eq hG.t146 (Cyclic12.gap_rot a4 a6 a1).symm
  have h56 := isTightGap_of_eq hG.t156 (Cyclic12.gap_rot a5 a6 a1).symm
  have h34 := isTightGap_of_eq hG.t134 (Cyclic12.gap_rot a3 a4 a1).symm
  have h36 := isTightGap_of_eq hG.t136 (Cyclic12.gap_rot a3 a6 a1).symm
  have h35 := isTightGap_of_eq hG.t235 (Cyclic12.gap_rot a3 a5 a2).symm
  have n245 := detC_neg_of_not_posSemidef hG.t246 hG.t256 h45 hG.n245 sc2 sc4 sc5
  rw [g24, g25, g45] at n245
  have n456 := detC_neg_of_not_posSemidef h45 h46 h56 hG.n456 sc4 sc5 sc6
  rw [g45, g46, g56] at n456
  have n135 := detC_neg_of_not_posSemidef hG.t134 hG.t156 h35 hG.n135 sc1 sc3 sc5
  rw [g13, g15, g35] at n135
  have n345 := detC_neg_of_not_posSemidef h34 h35 h45 hG.n345 sc3 sc4 sc5
  rw [g34, g35, g45] at n345
  have n346 := detC_neg_of_not_posSemidef h34 h36 h46 hG.n346 sc3 sc4 sc6
  rw [g34, g36, g46] at n346
  have n123 := detC_neg_of_not_posSemidef hG.t125 hG.t134 hG.t234 hG.n123 sc1 sc2 sc3
  rw [g12, g13, g23] at n123
  -- the two conditions of the open pairs
  have r1 : sin (v + t - x) ≤ 0 := by
    have key : d3 * d5 - t3 * t5 - (c3 * c5 + s3 * s5) = -(sin (v + t - x)) * (2 * s4) := by
      rw [ed3, et3, e5, e5', ed6, et6]
      simp only [Real.sin_sub, Real.sin_add, Real.cos_add, cv, sv, ct, st, cx, sx]
      linear_combination
        (κ ^ 2 * (((c3 * c4 - s3 * s4) * c4 - (s3 * c4 + c3 * s4) * s4) * c5
          + ((s3 * c4 + c3 * s4) * c4 + (c3 * c4 - s3 * s4) * s4) * s5)) * h6
        + (((c3 * c4 - s3 * s4) * c4 - (s3 * c4 + c3 * s4) * s4) * c5
          + ((s3 * c4 + c3 * s4) * c4 + (c3 * c4 - s3 * s4) * s4) * s5) * hκ
        + (c3 * c5 + s3 * s5) * h4
    rw [key] at o1
    have e : s3 * s5 * (-(sin (v + t - x)) * (2 * s4))
        = -(sin (v + t - x)) * (2 * s3 * s5 * s4) := by ring
    rw [e] at o1
    have hp : 0 < 2 * s3 * s5 * s4 := mul_pos (mul_pos (mul_pos two_pos p3) p5) p4
    have h := pos_of_mul_pos_of_pos_right o1 hp
    linarith only [h]
  have r2 : sin (x + y - t) ≤ 0 := by
    have key : t4 * t5 * (c4 * c5 - s4 * s5 - (d4 * d5 + t4 * t5))
        = -(sin (x + y - t)) * (2 * s4 * s5 * s6) := by
      rw [ed4, et4, e5, e5', ed6, et6]
      simp only [Real.sin_sub, Real.sin_add, Real.cos_add, cx, sx, cy, sy, ct, st]
      linear_combination
        (s6 * ((s5 * c6 + c5 * s6) * c4 - (c5 * c6 - s5 * s6) * s4)
          * (c4 * c5 - s4 * s5 - (κ ^ 2 + 1) * (c4 * c5 + s4 * s5))) * hκ
        - (s6 * ((s5 * c6 + c5 * s6) * c4 - (c5 * c6 - s5 * s6) * s4) * κ ^ 4
          * (c4 * c5 + s4 * s5)) * h6
    rw [key] at o2
    have hp : 0 < 2 * s4 * s5 * s6 := mul_pos (mul_pos (mul_pos two_pos p4) p5) p6
    have h := pos_of_mul_pos_of_pos_right o2 hp
    linarith only [h]
  -- the chart of `Gtz.ElevenA`
  have hpars' : (w1 / (1 * u1) ^ 2) • atomMatrix ((1 * u1) • a1)
      + (w2 / (κ * u2) ^ 2) • atomMatrix ((κ * u2) • a2)
      + (w3 / (1 * u3) ^ 2) • atomMatrix ((1 * u3) • a3)
      + (w4 / (1 * u4) ^ 2) • atomMatrix ((1 * u4) • a4)
      + (w5 / (1 * u5) ^ 2) • atomMatrix ((1 * u5) • a5)
      + (w6 / (1 * u6) ^ 2) • atomMatrix ((1 * u6) • a6) = 1 := by
    rw [smul_atomMatrix_scaled (scale_ne_zero sc1) w1 a1,
      smul_atomMatrix_scaled (scale_ne_zero sc2) w2 a2,
      smul_atomMatrix_scaled (scale_ne_zero sc3) w3 a3,
      smul_atomMatrix_scaled (scale_ne_zero sc4) w4 a4,
      smul_atomMatrix_scaled (scale_ne_zero sc5) w5 a5,
      smul_atomMatrix_scaled (scale_ne_zero sc6) w6 a6]
    exact hpars
  have key := ElevenA.one_lt_of_phase_chart_det hpars' g12 g13 g14 g15 g16 g23 g24 g25 g26 g34
    g35 g36 g45 g46 g56 hv hv' ht ht' hx hx' hy hy' r1 r2 n124 n245 n456 n135 n345 n346 n123
    (div_ne_zero hw5 (pow_ne_zero 2 (scale_ne_zero sc5)))
    (by rw [weight_of_scaled sc6 w6]; exact hw6) (by rw [weight_of_scaled sc6 w6]; exact hw6')
  rw [weight_of_scaled sc1 w1, weight_of_scaled sc2 w2, weight_of_scaled sc3 w3,
    weight_of_scaled sc4 w4, weight_of_scaled sc5 w5, weight_of_scaled sc6 w6] at key
  exact key

/-- **THE TYPE (3,-) HAS `W > 1` (CF19, step 7, the normal form).**  A sign change of the atom
`h` adds `π` to its phase at the two hubs.  The sign changes that make the four sines of the
hub `1` positive keep the hypotheses, the two hubs, the type (with the sign
`κ ε₄ ε₆`) and the sign `-` of the pair `56`.  Then `threeMinus_pos` gives the bound. -/
theorem threeMinus {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsA11 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hw5 : w5 ≠ 0) (hw6 : w6 ≠ 0) (hw6' : w6 ≠ 1)
    (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2) (hρ3 : 0 < ρ3) (hρ4 : 0 < ρ4) (hρ5 : 0 < ρ5) (hρ6 : 0 < ρ6)
    (eρ1 : ρ1 ^ 2 = a1 ⬝ᵥ a1 - 1) (eρ2 : ρ2 ^ 2 = a2 ⬝ᵥ a2 - 1) (eρ3 : ρ3 ^ 2 = a3 ⬝ᵥ a3 - 1)
    (eρ4 : ρ4 ^ 2 = a4 ⬝ᵥ a4 - 1) (eρ5 : ρ5 ^ 2 = a5 ⬝ᵥ a5 - 1) (eρ6 : ρ6 ^ 2 = a6 ⬝ᵥ a6 - 1)
    (hub1 : IsUnitHub a1 a4 a6 a3 a5 ρ1 ρ4 ρ6 ρ3 ρ5 c4 c6 c3 c5 s4 s6 s3 s5)
    (hub2 : IsUnitHub a2 a3 a6 a4 a5 ρ2 ρ3 ρ6 ρ4 ρ5 d3 d6 d4 d5 t3 t6 t4 t5)
    (hκ : κ ^ 2 = 1) (hT : IsPhaseType c3 s3 c4 s4 c6 s6 d3 t3 d4 t4 d6 t6 κ)
    (r56 : d6 * d5 - t6 * t5 = c6 * c5 - s6 * s5)
    (i56 : d6 * t5 + t6 * d5 = -(c6 * s5 + s6 * c5)) :
    1 < w1 + w2 + w3 + w4 + w5 + w6 := by
  obtain ⟨ε3, hε3, q3⟩ := exists_sign hub1.ne₃
  obtain ⟨ε4, hε4, q4⟩ := exists_sign hub1.ne₁
  obtain ⟨ε5, hε5, q5⟩ := exists_sign hub1.ne₄
  obtain ⟨ε6, hε6, q6⟩ := exists_sign hub1.ne₂
  have k3 := sign_sq hε3
  have k4 := sign_sq hε4
  have k5 := sign_sq hε5
  have k6 := sign_sq hε6
  have hpars' : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix (ε3 • a3)
      + w4 • atomMatrix (ε4 • a4) + w5 • atomMatrix (ε5 • a5) + w6 • atomMatrix (ε6 • a6)
      = 1 := by
    rw [atomMatrix_sign k3, atomMatrix_sign k4, atomMatrix_sign k5, atomMatrix_sign k6]
    exact hpars
  have hκ' : (κ * ε4 * ε6) ^ 2 = 1 := by
    linear_combination (ε4 ^ 2 * ε6 ^ 2) * hκ + ε6 ^ 2 * k4 + k6
  have hT' : IsPhaseType (ε3 * c3) (ε3 * s3) (ε4 * c4) (ε4 * s4) (ε6 * c6) (ε6 * s6) (ε3 * d3)
      (ε3 * t3) (ε4 * d4) (ε4 * t4) (ε6 * d6) (ε6 * t6) (κ * ε4 * ε6) := by
    unfold IsPhaseType IsTypeZero at hT ⊢
    obtain ⟨ed3, et3, ed4, et4, ed6, et6⟩ := hT
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ed3]
      linear_combination
        (-(κ * ε3 * ((c3 * c4 - s3 * s4) * c6 - (c3 * s4 + s3 * c4) * s6) * ε6 ^ 2)) * k4
          - (κ * ε3 * ((c3 * c4 - s3 * s4) * c6 - (c3 * s4 + s3 * c4) * s6)) * k6
    · rw [et3]
      linear_combination
        (-(κ * ε3 * ((c3 * c4 - s3 * s4) * s6 + (c3 * s4 + s3 * c4) * c6) * ε6 ^ 2)) * k4
          - (κ * ε3 * ((c3 * c4 - s3 * s4) * s6 + (c3 * s4 + s3 * c4) * c6)) * k6
    · rw [ed4]
      linear_combination (-(κ * ε4 * c6)) * k6
    · rw [et4]
      linear_combination (κ * ε4 * s6) * k6
    · rw [ed6]
      linear_combination (-(κ * ε6 * c4)) * k4
    · rw [et6]
      linear_combination (κ * ε6 * s4) * k4
  have r56' : ε6 * d6 * (ε5 * d5) - ε6 * t6 * (ε5 * t5)
      = ε6 * c6 * (ε5 * c5) - ε6 * s6 * (ε5 * s5) := by
    linear_combination (ε6 * ε5) * r56
  have i56' : ε6 * d6 * (ε5 * t5) + ε6 * t6 * (ε5 * d5)
      = -(ε6 * c6 * (ε5 * s5) + ε6 * s6 * (ε5 * c5)) := by
    linear_combination (ε6 * ε5) * i56
  exact threeMinus_pos (hG.signs k3 k4 k5 k6) hpars' hw5 hw6 hw6' hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 eρ1
    eρ2 (by rw [dot_sign k3]; exact eρ3) (by rw [dot_sign k4]; exact eρ4)
    (by rw [dot_sign k5]; exact eρ5) (by rw [dot_sign k6]; exact eρ6)
    (unitHub_signs hub1 k4 k6 k3 k5) (unitHub_signs hub2 k3 k6 k4 k5) q3 q4 q5 q6 hκ' hT' r56'
    i56'

/-- **THE TYPE `p = 3` HAS `W > 1` (CF19, steps 4 and 7 to 11).**  The pair `56` has the sign
`+` or `-`.  The sign `+` is not possible (`Gtz.TwelveG.false_of_three_plus`), and the sign `-`
has the chart. -/
theorem typeThree {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsA11 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hw5 : w5 ≠ 0) (hw6 : w6 ≠ 0) (hw6' : w6 ≠ 1)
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
  · exact threeMinus hG hpars hw5 hw6 hw6' hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 eρ1 eρ2 eρ3 eρ4 eρ5 eρ6 hub1
      hub2 hκ hT r56 i56

/-! ## The type six -/

/-- **THE TYPE (6,-) IS NOT POSSIBLE (CF19, step 5).**  The open pair `35` of the hub `1` has
the sign of `-sin θ₃ sin θ₅ sin (θ₃ + θ₄ + θ₆) sin (θ₄ + θ₅ + θ₆)`.  The determinants of the
link triangles `346` and `456` of the hub `1` are negative by (H2), and their product has the
opposite sign.  This is `Gtz.TwelveG.false_of_six_minus` with the triple `134` in the place of
the triple `345`. -/
theorem sixMinus_false {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsA11 a1 a2 a3 a4 a5 a6)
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
  have n346 := detC_neg_of_not_posSemidef
    (isTightGap_of_eq hG.t134 (Cyclic12.gap_rot a3 a4 a1).symm)
    (isTightGap_of_eq hG.t136 (Cyclic12.gap_rot a3 a6 a1).symm) h46 hG.n346 sc3 sc4 sc6
  rw [scaled_dot hu3 hu4 r34, scaled_dot hu3 hu6 r36, scaled_dot hu4 hu6 hub1.re₁₂,
    detC_link_triangle hub1.unit₃ hub1.unit₁ hub1.unit₂] at n346
  have n456 := detC_neg_of_not_posSemidef
    (isTightGap_of_eq hG.t145 (Cyclic12.gap_rot a4 a5 a1).symm) h46
    (isTightGap_of_eq hG.t156 (Cyclic12.gap_rot a5 a6 a1).symm) hG.n456 sc4 sc5 sc6
  rw [scaled_dot hu4 hu5 hub1.re₁₄, scaled_dot hu4 hu6 hub1.re₁₂, scaled_dot hu5 hu6 r56',
    detC_link_triangle hub1.unit₁ hub1.unit₄ hub1.unit₂] at n456
  exact six_minus_scalar o1 n346 n456 (six_minus_id hub1.unit₁ hub1.unit₂ hκ hT e5 e5')

/-- **THE TYPE `p = 6` IS NOT POSSIBLE (CF19, steps 5 and 6).**  The pair `56` has the sign `+`
or `-`.  The sign `+` is not possible by the balanced hub `6`
(`Gtz.TwelveG.false_of_six_plus`, the weight `w₆ ≠ 1`), and the sign `-` by `sixMinus_false`. -/
theorem typeSix_false {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    {ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 c3 s3 c4 s4 c5 s5 c6 s6 d3 t3 d4 t4 d5 t5 d6 t6 κ : ℝ}
    (hG : IsA11 a1 a2 a3 a4 a5 a6)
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
  · exact sixMinus_false hG hρ3 hρ4 hρ5 hρ6 eρ3 eρ4 eρ5 eρ6 hub1 hub2 hκ hT r56 i56

end ElevenASix

/-! ## Theorem A -/

open ElevenASix TwelveG AngleModel LightAtom TightFour in
/-- **THEOREM A (CF19, section 3), the form with six vectors.**  Six vectors of `ℝ³` have square
norms above one and a Parseval identity `Σ w_c a_c a_cᵀ = 1` with `w₅ ≠ 0`, `w₆ ≠ 0` and
`w₆ ≠ 1`, and no nonzero quadric is zero at the six vectors.  The eleven triples
`125 134 136 145 146 156 234 235 236 246 256` are tight, and the gaps of the eight triples
`123 124 135 245 345 346 356 456` are not positive semidefinite (`Gtz.ElevenASix.IsA11`).  Then
the sum of the weights is above one.  There is no hypothesis on the triple `126`.

The proof.  The hubs `1` and `2` have unit phases on the atoms `3, 4, 5, 6`.  The two phase
systems have a type `p = 0, 3, 4, 6` on the triangle `346`.  The type `0` gives a common
quadric.  The type `6` is not possible.  The type `3` with the sign `+` of the pair `56` is not
possible, and with the sign `-` it has the chart of `Gtz.ElevenA.one_lt_of_phase_chart_det`
with `W > 1`.  The type `4` is the type `3` after the automorphism `(1 2)(3 4)`.  Real-only. -/
theorem one_lt_sum_of_elevenA {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    (hG : IsA11 a1 a2 a3 a4 a5 a6)
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hw5 : w5 ≠ 0) (hw6 : w6 ≠ 0) (hw6' : w6 ≠ 1)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → a1 ⬝ᵥ (S *ᵥ a1) = 0 →
      a2 ⬝ᵥ (S *ᵥ a2) = 0 → a3 ⬝ᵥ (S *ᵥ a3) = 0 → a4 ⬝ᵥ (S *ᵥ a4) = 0 →
      a5 ⬝ᵥ (S *ᵥ a5) = 0 → a6 ⬝ᵥ (S *ᵥ a6) = 0 → S = 0) :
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
  · exact (typeZero_false hG hpars hw5 hquad hρ1 hub1 hub2 hT).elim
  · exact typeThree hG hpars hw5 hw6 hw6' hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 eρ1 eρ2 eρ3 eρ4 eρ5 eρ6 hub1
      hub2 hκ2 hT
  · have hp : w2 • atomMatrix a2 + w1 • atomMatrix a1 + w4 • atomMatrix a4 + w3 • atomMatrix a3
        + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1 := by
      rw [← hpars]
      abel
    have key := typeThree hG.swap hp hw5 hw6 hw6' hρ2 hρ1 hρ4 hρ3 hρ5 hρ6 eρ2 eρ1 eρ4 eρ3 eρ5
      eρ6 hub2 hub1 hκ2 (IsPhaseType.symm hub1.unit₃ hub1.unit₂ hκ2 hT)
    linarith only [key]
  · exact (typeSix_false hG hpars hw6' hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 eρ3 eρ4 eρ5 eρ6 hub1 hub2 hκ2
      hT).elim

/-! ## The crux form -/

/-- A configuration of Theorem A in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the eleven triples `125 134 136 145 146 156 234 235 236 246 256` of the labels
in the family.  The labels `b₁`, `b₂` are the two hubs.  The family can hold more triples. -/
def IsElevenAConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₅} ∈ family ∧ {b₁, b₃, b₄} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧
    {b₁, b₄, b₅} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧ {b₁, b₅, b₆} ∈ family ∧
    {b₂, b₃, b₄} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₆} ∈ family ∧ {b₂, b₅, b₆} ∈ family

open Pivot Light9 LightAtom TightFour ElevenASix in
/-- **NO CRUX HAS A CONFIGURATION OF THEOREM A IN ITS ARGMAX FAMILY (THEOREM A of CF19, the crux
form).**  Six distinct labels `b₁, …, b₆` do not have the eleven triples
`125 134 136 145 146 156 234 235 236 246 256` in the argmax family of a crux.  The family can
hold more triples: this is a membership form.

The proof.  If the triple `345` is in the family, the twelve triples are the class 12.G, against
`Gtz.SixThreeCrux.false_of_g12_mem_chartArgmaxFamily`.  The triples `123`, `124`, `135`, `245`
give the four triples of the pairs `23`, `14`, `15`, `25`, against
`Gtz.SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily`.  The triples `346`, `356`, `456`
give the tight four-sets `1346`, `2356`, `1456`, against
`Gtz.SixThreeCrux.false_of_isTightFourSet`.  If none of the eight triples is in the family,
`Gtz.one_lt_sum_of_elevenA` gives `1 < Σ (t_c + v) = 1 + 6 v`, against `v < 0`.  Real-only. -/
theorem SixThreeCrux.false_of_elevenA_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsElevenAConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m125, m134, m136, m145, m146, m156, m234, m235, m236, m246, m256⟩ := hconfig
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  by_cases h345 : ({b₃, b₄, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_g12_mem_chartArgmaxFamily
      ⟨hinj, m125, m134, m136, m145, m146, m156, m234, m235, m236, m246, m256, h345⟩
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
  by_cases h135 : ({b₁, b₃, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d15 d12 d13 d14 d16 d25.symm d35.symm d45.symm d56 d23
        d24 d26 d34 d36 d46) ?_ ?_ ?_ m156
    · rw [triple_swap]
      exact m125
    · rw [triple_swap]
      exact h135
    · rw [triple_swap]
      exact m145
  by_cases h245 : ({b₂, b₄, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d25 d12.symm d23 d24 d26 d15.symm d35.symm d45.symm
        d56 d13 d14 d16 d34 d36 d46) ?_ ?_ ?_ m256
    · rw [triple_rot']
      exact m125
    · rw [triple_swap]
      exact m235
    · rw [triple_swap]
      exact h245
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
  have hG : IsA11 (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₂) (cruxScaledAtom crux b₃)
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
      n123 := crux.not_posSemidef_cruxScaledGap_of_notMem d12 d13 d23 h123
      n124 := crux.not_posSemidef_cruxScaledGap_of_notMem d12 d14 d24 h124
      n135 := crux.not_posSemidef_cruxScaledGap_of_notMem d13 d15 d35 h135
      n245 := crux.not_posSemidef_cruxScaledGap_of_notMem d24 d25 d45 h245
      n345 := crux.not_posSemidef_cruxScaledGap_of_notMem d34 d35 d45 h345
      n346 := crux.not_posSemidef_cruxScaledGap_of_notMem d34 d36 d46 h346
      n356 := crux.not_posSemidef_cruxScaledGap_of_notMem d35 d36 d56 h356
      n456 := crux.not_posSemidef_cruxScaledGap_of_notMem d45 d46 d56 h456 }
  have key := one_lt_sum_of_elevenA hG hP (crux.weight_add_value_pos hdata b₅).ne'
    (crux.weight_add_value_pos hdata b₆).ne' hlt.ne
    (fun S hS q1 q2 q3 q4 q5 q6 => no_common_quadric_of_linearIndependent
      (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj) hS (fun c => by
        fin_cases c
        exacts [q1, q2, q3, q4, q5, q6]))
  linarith

/-! ## The classes 32504 and 89580 -/

/-- A configuration of the class with the mask 32504 in a family of triples of `Fin 6`, in the
labels of the list of the classes: six distinct labels `c₁, …, c₆` and the eleven triples
`126 134 135 136 145 156 234 235 236 245 246` of the labels in the family. -/
def IsClass32504Configuration (family : Finset (Finset (Fin 6)))
    (c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6) : Prop :=
  Function.Injective ![c₁, c₂, c₃, c₄, c₅, c₆] ∧
    {c₁, c₂, c₆} ∈ family ∧ {c₁, c₃, c₄} ∈ family ∧ {c₁, c₃, c₅} ∈ family ∧
    {c₁, c₃, c₆} ∈ family ∧ {c₁, c₄, c₅} ∈ family ∧ {c₁, c₅, c₆} ∈ family ∧
    {c₂, c₃, c₄} ∈ family ∧ {c₂, c₃, c₅} ∈ family ∧ {c₂, c₃, c₆} ∈ family ∧
    {c₂, c₄, c₅} ∈ family ∧ {c₂, c₄, c₆} ∈ family

open Pivot in
/-- The eleven triples of the class 32504 are a configuration of Theorem A with the labels
`c₁, c₂, c₄, c₅, c₆, c₃` (the map `1 → 1, 2 → 2, 3 → 4, 4 → 5, 5 → 6, 6 → 3` of the frame of
Theorem A to the labels of the class).  The kernel checks each of the eleven images. -/
theorem IsClass32504Configuration.isElevenA {family : Finset (Finset (Fin 6))}
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6} (h : IsClass32504Configuration family c₁ c₂ c₃ c₄ c₅ c₆) :
    IsElevenAConfiguration family c₁ c₂ c₄ c₅ c₆ c₃ := by
  obtain ⟨hinj, m126, m134, m135, m136, m145, m156, m234, m235, m236, m245, m246⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d12 d14 d15 d16 d13 d24 d25 d26 d23 d45 d46
    d34.symm d56 d35.symm d36.symm, m126, m145, ?_, m156, ?_, ?_, m245, m246, ?_, ?_, ?_⟩
  · rw [triple_swap]
    exact m134
  · rw [triple_swap]
    exact m135
  · rw [triple_swap]
    exact m136
  · rw [triple_swap]
    exact m234
  · rw [triple_swap]
    exact m235
  · rw [triple_swap]
    exact m236

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 32504 IN ITS ARGMAX FAMILY (Theorem A of CF19, the
crux form in the labels of the class).**  A membership form: the family can hold more
triples. -/
theorem SixThreeCrux.false_of_class32504_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6}
    (hconfig : IsClass32504Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      c₁ c₂ c₃ c₄ c₅ c₆) : False :=
  crux.false_of_elevenA_mem_chartArgmaxFamily hconfig.isElevenA

/-- A configuration of the class with the mask 89580 in a family of triples of `Fin 6`, in the
labels of the list of the classes: six distinct labels `c₁, …, c₆` and the eleven triples
`125 126 135 136 145 146 234 235 236 246 345` of the labels in the family. -/
def IsClass89580Configuration (family : Finset (Finset (Fin 6)))
    (c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6) : Prop :=
  Function.Injective ![c₁, c₂, c₃, c₄, c₅, c₆] ∧
    {c₁, c₂, c₅} ∈ family ∧ {c₁, c₂, c₆} ∈ family ∧ {c₁, c₃, c₅} ∈ family ∧
    {c₁, c₃, c₆} ∈ family ∧ {c₁, c₄, c₅} ∈ family ∧ {c₁, c₄, c₆} ∈ family ∧
    {c₂, c₃, c₄} ∈ family ∧ {c₂, c₃, c₅} ∈ family ∧ {c₂, c₃, c₆} ∈ family ∧
    {c₂, c₄, c₆} ∈ family ∧ {c₃, c₄, c₅} ∈ family

open Pivot ComplementPattern in
/-- The complements of the eleven triples of the class 89580 are a configuration of Theorem A
with the labels `c₅, c₆, c₂, c₃, c₁, c₄`.  The kernel checks each of the eleven complements. -/
theorem IsClass89580Configuration.isElevenA_compl {family : Finset (Finset (Fin 6))}
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6} (h : IsClass89580Configuration family c₁ c₂ c₃ c₄ c₅ c₆) :
    IsElevenAConfiguration (family.image fun T => Tᶜ) c₅ c₆ c₂ c₃ c₁ c₄ := by
  obtain ⟨hinj, m125, m126, m135, m136, m145, m146, m234, m235, m236, m246, m345⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  have e1 : ({c₅, c₆, c₁} : Finset (Fin 6))ᶜ = {c₂, c₃, c₄} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![4, 5, 0, 1, 2, 3]) (by decide)
  have e2 : ({c₅, c₂, c₃} : Finset (Fin 6))ᶜ = {c₁, c₄, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![4, 1, 2, 0, 3, 5]) (by decide)
  have e3 : ({c₅, c₂, c₄} : Finset (Fin 6))ᶜ = {c₁, c₃, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![4, 1, 3, 0, 2, 5]) (by decide)
  have e4 : ({c₅, c₃, c₁} : Finset (Fin 6))ᶜ = {c₂, c₄, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![4, 2, 0, 1, 3, 5]) (by decide)
  have e5 : ({c₅, c₃, c₄} : Finset (Fin 6))ᶜ = {c₁, c₂, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![4, 2, 3, 0, 1, 5]) (by decide)
  have e6 : ({c₅, c₁, c₄} : Finset (Fin 6))ᶜ = {c₂, c₃, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![4, 0, 3, 1, 2, 5]) (by decide)
  have e7 : ({c₆, c₂, c₃} : Finset (Fin 6))ᶜ = {c₁, c₄, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 1, 2, 0, 3, 4]) (by decide)
  have e8 : ({c₆, c₂, c₁} : Finset (Fin 6))ᶜ = {c₃, c₄, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 1, 0, 2, 3, 4]) (by decide)
  have e9 : ({c₆, c₂, c₄} : Finset (Fin 6))ᶜ = {c₁, c₃, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 1, 3, 0, 2, 4]) (by decide)
  have e10 : ({c₆, c₃, c₄} : Finset (Fin 6))ᶜ = {c₁, c₂, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 2, 3, 0, 1, 4]) (by decide)
  have e11 : ({c₆, c₁, c₄} : Finset (Fin 6))ᶜ = {c₂, c₃, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 0, 3, 1, 2, 4]) (by decide)
  exact ⟨RungFourteen.injective_of_distinct6 d56 d25.symm d35.symm d15.symm d45.symm d26.symm
      d36.symm d16.symm d46.symm d23 d12.symm d24 d13.symm d34 d14,
    mem_image_compl_of_compl_eq e1 m234, mem_image_compl_of_compl_eq e2 m146,
    mem_image_compl_of_compl_eq e3 m136, mem_image_compl_of_compl_eq e4 m246,
    mem_image_compl_of_compl_eq e5 m126, mem_image_compl_of_compl_eq e6 m236,
    mem_image_compl_of_compl_eq e7 m145, mem_image_compl_of_compl_eq e8 m345,
    mem_image_compl_of_compl_eq e9 m135, mem_image_compl_of_compl_eq e10 m125,
    mem_image_compl_of_compl_eq e11 m235⟩

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 89580 IN ITS ARGMAX FAMILY (the flip partner of the
class 32504, CF19 section 4).**  The complement image of the family holds a configuration of
Theorem A, and the level flip `Gtz.SixThreeCrux.false_of_pattern_compl` gives the result.  A
membership form: the family can hold more triples. -/
theorem SixThreeCrux.false_of_class89580_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6}
    (hconfig : IsClass89580Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      c₁ c₂ c₃ c₄ c₅ c₆) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsElevenAConfiguration family c₅ c₆ c₂ c₃ c₁ c₄)
    (fun other hother => other.false_of_elevenA_mem_chartArgmaxFamily hother)
    hconfig.isElevenA_compl

end Gtz
