/-
# The class 97126: Theorem C11 on six vectors, the crux form and the class form (agent LA23)

## What this module does

The class with the mask 97126 of the campaign reports is the class 12.C without one reading.
In the labels of CF10 the pivot atoms are `h₁, h₂, h₃ = 1, 4, 5` and the light atoms are
`x₁, x₂, x₃ = 2, 3, 6`.  The eleven triples are `124 134 135 136 146 156 235 236 245 246 345`:
seven readings, the three matching triples `Ta = h₁ x₂ x₃`, `Tb = h₂ x₁ x₃`, `Tc = h₃ x₁ x₂`
and the light triple.  The two free places are `(h₁, x₃) = 456` and `(h₂, x₁) = 125`.

Agent SH1 (report `sh1_report.txt`, sections 1 to 3) gives a hand proof text of one pass: a
configuration with these tight triples has a weight sum `W ≥ 1`.  This module is the Lean text.

1. **The pivot form** (`Base`, `exists_base`, SH1 2.1 and 2.7 (a)): the inverse `N` of the gap of
   the pivot atoms, the numbers `β, τ > 0`, the seven readings and the two free places.  The
   numbers `τ` come from Lemma T of CF8 (`tau_pos_T`) for each light atom.  No basis and no
   hypothesis on the dyads is necessary.
2. **The canonical gauge** (`Gauge`, `exists_canonical_scales`, CF12 3.0 (P4)): each scaled reading
   of a pair of one side is below `-1`.
3. **The signs of the cross block** (`signs_of_canonical`, SH1 2.3 and 2.4 (a)): the three tight
   matching triples and one pair identity with the minor zero leave the cross block
   `[[a, 1, f], [e, s, -s], [1, -s, s]]` with two signs `a, s` and `e, f > 1`.
4. **The four patterns** (SH1 2.4): `false_of_aplus` (`a = s = 1`, the light triple),
   `false_of_cminus` (`a = -1, s = 1`, the light triple and the outside triple `h₂ x₁ x₂`),
   `false_of_cplus` (`a = 1, s = -1`, one relation of the weights and the outside triple
   `h₁ x₁ x₂`), and `one_le_sum_canonical` (`a = s = -1`): the stratum, the three sheets, the two
   walls, Theorem A of SH1 and the line of the weights.
5. **The theorems** `one_le_sum_of_elevenC_pivot`, `Gtz.one_le_sum_of_elevenC`, the crux form
   `Gtz.SixThreeCrux.false_of_elevenC_mem_chartArgmaxFamily` and the class form
   `Gtz.SixThreeCrux.false_of_class97126_mem_chartArgmaxFamily`.

## Deviations from the hand text

* The hand text fixes five signs of the cross block first and has eight sign patterns of the
  readings of the pairs.  The Lean text has the canonical gauge first.  Then one pair identity
  (the relation (R14) of R7A) removes the four patterns `B, D` of SH1 in one step, and three
  patterns `A+`, `C+`, `C-` stay beside the canonical pattern.
* Lemma BASIS of SH1 2.7 is not in the Lean text.  The Lean text uses `det(E) ≠ 0` only in the
  lemma of the light triple (`lightD2_eq_zero`, `lightD3_eq_zero`).
* The conclusion is `W ≥ 1`, not `W > 1`.  This is sufficient: a crux has `W < 1`.

## Field status

Real-only: the proofs use the signs of the readings and the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.ElevenESix
import Gtz.Wave.ElevenCGap
import Gtz.Wave.ElevenCLight

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace ElevenC

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The pivot form -/

/-- **LEMMA T (CF8 2.6, CF15 step (1d)), with explicit hypotheses.**  The pivot atoms are
`p, q, g`.  The light atom `x` has the squares `β_q τ` and `β_g τ` of its readings with `q` and
`g`, and `β_q > 0`.  The pair `p, x` has the two completions `q` and `y`, and the gap of
`p, q, y` is positive semidefinite.  Then `τ > 0`.  This is `Gtz.TypeCGauge.tau_free_pos`
without the structure of the eight readings. -/
theorem tau_pos_T {p q g x y : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hFN : lightTripleGap p q g * N = 1) (hβq : 0 < 1 - q ⬝ᵥ (N *ᵥ q))
    (hq : (q ⬝ᵥ (N *ᵥ x)) ^ 2 = (1 - q ⬝ᵥ (N *ᵥ q)) * (-1 - x ⬝ᵥ (N *ᵥ x)))
    (hg : (g ⬝ᵥ (N *ᵥ x)) ^ 2 = (1 - g ⬝ᵥ (N *ᵥ g)) * (-1 - x ⬝ᵥ (N *ᵥ x)))
    (hp : 1 < p ⬝ᵥ p) (t1 : IsTightGap (lightTripleGap p x q))
    (t2 : IsTightGap (lightTripleGap p x y)) (t3 : (lightTripleGap p q y).PosSemidef) :
    0 < -1 - x ⬝ᵥ (N *ᵥ x) := by
  have hΔ := pairGap_pos hp t1 t2 t3
  rcases lt_trichotomy (-1 - x ⬝ᵥ (N *ᵥ x)) 0 with h | h | h
  · exfalso
    have hp' := mul_neg_of_pos_of_neg hβq h
    rw [← hq] at hp'
    exact absurd hp' (not_lt.mpr (sq_nonneg _))
  · exfalso
    have e2 := hq
    have e3 := hg
    rw [h, mul_zero] at e2 e3
    have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
    have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
    have hz : lightTripleGap p q g *ᵥ (N *ᵥ x) = x := by
      rw [mulVec_mulVec, hFN, one_mulVec]
    rw [gap_mulVec, z2, z3, zero_smul, zero_smul, add_zero, add_zero] at hz
    have E1 := congrArg (fun w : Fin 3 → ℝ => p ⬝ᵥ w) hz
    have E2 := congrArg (fun w : Fin 3 → ℝ => x ⬝ᵥ w) hz
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at E1 E2
    rw [dotProduct_comm x p] at E2
    have hX : x ⬝ᵥ (N *ᵥ x) = -1 := by linarith only [h]
    have e0 : (p ⬝ᵥ p - 1) * (x ⬝ᵥ x - 1) - (p ⬝ᵥ x) ^ 2 = 0 := by
      linear_combination (-(p ⬝ᵥ p - 1)) * E2 - (p ⬝ᵥ p - 1) * hX + (p ⬝ᵥ x) * E1
    rw [e0] at hΔ
    exact lt_irrefl _ hΔ
  · exact h

/-- **The readings of the pivot form of the class 97126.**  The inverse `N` of the gap of the
pivot atoms `h₁, h₂, h₃`: the determinants, the numbers `β = 1 - hᵀ N h > 0` and
`τ = -1 - xᵀ N x > 0`, the root steps of the three pairs of pivot atoms, the squares `β τ` of
the seven readings (`q11 … q33`), the strict inequalities of the two free places `(h₁, x₃)` and
`(h₂, x₁)`, and the reverse Cauchy-Schwarz inequalities of the three pairs of light atoms. -/
structure Base (h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  hFN : lightTripleGap h1 h2 h3 * N = 1
  hNF : N * lightTripleGap h1 h2 h3 = 1
  hsym : Nᵀ = N
  hdet : (lightTripleGap h1 h2 h3).det < 0
  hdetN : N.det < 0
  hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1)
  hβ2 : 0 < 1 - h2 ⬝ᵥ (N *ᵥ h2)
  hβ3 : 0 < 1 - h3 ⬝ᵥ (N *ᵥ h3)
  hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1)
  hτ2 : 0 < -1 - x2 ⬝ᵥ (N *ᵥ x2)
  hτ3 : 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3)
  root12 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2
  root13 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2
  root23 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2
  q11 : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1))
  q12 : (h1 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2))
  q22 : (h2 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2))
  q23 : (h2 ⬝ᵥ (N *ᵥ x3)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3))
  q31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1))
  q32 : (h3 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2))
  q33 : (h3 ⬝ᵥ (N *ᵥ x3)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3))
  f13 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) < (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2
  f21 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) < (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2
  rev12 : x1 ⬝ᵥ (N *ᵥ x1) * (x2 ⬝ᵥ (N *ᵥ x2)) ≤ (x1 ⬝ᵥ (N *ᵥ x2)) ^ 2
  rev13 : x1 ⬝ᵥ (N *ᵥ x1) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x1 ⬝ᵥ (N *ᵥ x3)) ^ 2
  rev23 : x2 ⬝ᵥ (N *ᵥ x2) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x2 ⬝ᵥ (N *ᵥ x3)) ^ 2

/-- **THE READINGS OF THE CLASS 97126 EXIST (SH1 2.1, 2.7 (a)).**  The seven triples of two pivot
atoms and one light atom other than `h₂ h₃ x₃` and `h₁ h₃ x₁` are tight, the matching triples
`Ta = h₁ x₂ x₃`, `Tb = h₂ x₁ x₃`, `Tc = h₃ x₁ x₂` are tight, each pivot atom has a square norm
above one, and the gaps of `h₁ h₂ h₃`, `h₂ h₃ x₃`, `h₁ h₃ x₁` are not positive semidefinite.

The proof.  The pair gaps of the pivot atoms are positive by `Gtz.Light9.pairGap_pos` (the
completions `x₂, x₃` with `Ta` for the pairs of `h₁`, the completions `x₁, x₂` with `Tc` for the
pair `h₂ h₃`).  Each free triple has three covered pairs, so its determinant is negative.  Each
number `τ` is positive by Lemma T (`tau_pos_T`).  No weight and no hypothesis on the dyads. -/
theorem exists_base {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} (hh1 : 1 < h1 ⬝ᵥ h1)
    (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t132 : IsTightGap (lightTripleGap h1 h3 x2))
    (t133 : IsTightGap (lightTripleGap h1 h3 x3)) (t231 : IsTightGap (lightTripleGap h2 h3 x1))
    (t232 : IsTightGap (lightTripleGap h2 h3 x2))
    (ta : IsTightGap (lightTripleGap h1 x2 x3)) (tb : IsTightGap (lightTripleGap h2 x1 x3))
    (tc : IsTightGap (lightTripleGap h3 x1 x2))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hf13 : ¬ (lightTripleGap h2 h3 x3).PosSemidef)
    (hf21 : ¬ (lightTripleGap h1 h3 x1).PosSemidef) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ, Base h1 h2 h3 x1 x2 x3 N := by
  obtain ⟨N, hFN, hNF, hsym, hdet, hdetN⟩ := exists_inverse_gap t121 t132 t231 hH
  have Δ12 : 0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2 :=
    pairGap_pos hh1 t122 t123 ta.1
  have Δ13 : 0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2 :=
    pairGap_pos hh1 t132 t133 ta.1
  have Δ32 : 0 < (h3 ⬝ᵥ h3 - 1) * (h2 ⬝ᵥ h2 - 1) - (h3 ⬝ᵥ h2) ^ 2 :=
    pairGap_pos hh3 (by rw [gap_swap]; exact t231) (by rw [gap_swap]; exact t232) tc.1
  have hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) :=
    beta_pos_of hFN hdet (u := h3) (v := h2) (by simp only [lightTripleGap]; abel) Δ32
  have hβ2 : 0 < 1 - h2 ⬝ᵥ (N *ᵥ h2) :=
    beta_pos_of hFN hdet (u := h1) (v := h3) (by simp only [lightTripleGap]; abel) Δ13
  have hβ3 : 0 < 1 - h3 ⬝ᵥ (N *ᵥ h3) :=
    beta_pos_of hFN hdet (u := h1) (v := h2) (by simp only [lightTripleGap]; abel) Δ12
  have q11 := reading_sq_of hFN hsym hdet (p := h1) (x := x1)
    (by rw [gap_replace_first]; exact t231.2)
  have q12 := reading_sq_of hFN hsym hdet (p := h1) (x := x2)
    (by rw [gap_replace_first]; exact t232.2)
  have q22 := reading_sq_of hFN hsym hdet (p := h2) (x := x2)
    (by rw [gap_replace_second]; exact t132.2)
  have q23 := reading_sq_of hFN hsym hdet (p := h2) (x := x3)
    (by rw [gap_replace_second]; exact t133.2)
  have q31 := reading_sq_of hFN hsym hdet (p := h3) (x := x1)
    (by rw [gap_replace_third]; exact t121.2)
  have q32 := reading_sq_of hFN hsym hdet (p := h3) (x := x2)
    (by rw [gap_replace_third]; exact t122.2)
  have q33 := reading_sq_of hFN hsym hdet (p := h3) (x := x3)
    (by rw [gap_replace_third]; exact t123.2)
  -- the free place `(h₁, x₃)`
  have f13 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) < (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 := by
    have hd := N1037.det_sub_add_atom hFN hsym h1 x3
    rw [gap_replace_first] at hd
    have hneg := (not_posSemidef_iff_det_neg_of_covered t231
      (isTightGap_of_eq t123 (show lightTripleGap h1 h2 x3 = lightTripleGap h2 x3 h1 by
        simp only [lightTripleGap]; abel))
      (isTightGap_of_eq t133 (show lightTripleGap h1 h3 x3 = lightTripleGap h3 x3 h1 by
        simp only [lightTripleGap]; abel))).mp hf13
    rw [hd] at hneg
    have hp := pos_of_neg_mul_neg hdet hneg
    have e : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3))
        = -((1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 + x3 ⬝ᵥ (N *ᵥ x3))) := by ring
    rw [e]
    linarith only [hp]
  -- the free place `(h₂, x₁)`
  have f21 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) < (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 := by
    have hd := N1037.det_sub_add_atom hFN hsym h2 x1
    rw [gap_replace_second] at hd
    have hneg := (not_posSemidef_iff_det_neg_of_covered t132
      (isTightGap_of_eq t121 (show lightTripleGap h1 h2 x1 = lightTripleGap h1 x1 h2 by
        simp only [lightTripleGap]; abel)) tc).mp hf21
    rw [hd] at hneg
    have hp := pos_of_neg_mul_neg hdet hneg
    have e : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1))
        = -((1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 + x1 ⬝ᵥ (N *ᵥ x1))) := by ring
    rw [e]
    linarith only [hp]
  -- the three numbers `τ`
  have hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1) :=
    tau_pos_T (p := h2) (q := h1) (g := h3) (y := x3) (by rw [gap_swap]; exact hFN) hβ1 q11 q31
      hh2 (isTightGap_of_eq t121 (show lightTripleGap h1 h2 x1 = lightTripleGap h2 x1 h1 by
        simp only [lightTripleGap]; abel)) tb (by rw [gap_swap]; exact t123.1)
  have hτ2 : 0 < -1 - x2 ⬝ᵥ (N *ᵥ x2) :=
    tau_pos_T (p := h1) (q := h2) (g := h3) (y := x3) hFN hβ2 q22 q32 hh1
      (isTightGap_of_eq t122 (show lightTripleGap h1 h2 x2 = lightTripleGap h1 x2 h2 by
        simp only [lightTripleGap]; abel)) ta t123.1
  have hτ3 : 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3) :=
    tau_pos_T (p := h1) (q := h2) (g := h3) (y := x2) hFN hβ2 q23 q33 hh1
      (isTightGap_of_eq t123 (show lightTripleGap h1 h2 x3 = lightTripleGap h1 x3 h2 by
        simp only [lightTripleGap]; abel))
      (isTightGap_of_eq ta (show lightTripleGap h1 x2 x3 = lightTripleGap h1 x3 x2 by
        simp only [lightTripleGap]; abel)) t122.1
  exact ⟨N, hFN, hNF, hsym, hdet, hdetN, hβ1, hβ2, hβ3, hτ1, hτ2, hτ3,
    root_of hFN hsym hdet (g := h3) (by simp only [lightTripleGap]; abel) hh3,
    root_of hFN hsym hdet (g := h2) (by simp only [lightTripleGap]; abel) hh2,
    root_of hFN hsym hdet (g := h1) (by simp only [lightTripleGap]; abel) hh1,
    q11, q12, q22, q23, q31, q32, q33, f13, f21,
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t121.1 x2),
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t121.1 x3),
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t122.1 x3)⟩

/-! ## The canonical gauge -/

/-- **A canonical gauge of the pivot form of the class 97126.**  The readings of `Base`, scale
factors with `κ² β = 1` and `μ² τ = 1`, and each scaled reading of a pair of one side is below
`-1` (the fields `hl` for the pivot atoms and `hk` for the light atoms). -/
structure Gauge (h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ)
    (κ1 κ2 κ3 μ1 μ2 μ3 : ℝ) : Prop where
  base : Base h1 h2 h3 x1 x2 x3 N
  hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1
  hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1
  hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1
  hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1
  hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1
  hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1
  hl1 : κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) < -1
  hl2 : κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) < -1
  hl3 : κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) < -1
  hk1 : μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) < -1
  hk2 : μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) < -1
  hk3 : μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) < -1

/-- **THE CANONICAL GAUGE EXISTS (CF12 3.0 (P4)).**  The triangle rule of the pivot atoms
(`Gtz.TenK.heavy_triangle`, no weight) and the cone step of the light atoms
(`Gtz.Light9.light_cone`) give two negative products of three readings.  Sign changes
(`Gtz.ElevenESix.exists_signs`) make each reading of a pair negative, and the root steps give
the squares above one.  This is `Gtz.ElevenESix.exists_canonical_scales` for the readings of
`Base`. -/
theorem exists_canonical_scales {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (b : Base h1 h2 h3 x1 x2 x3 N) :
    ∃ κ1 κ2 κ3 μ1 μ2 μ3 : ℝ, Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 μ1 μ2 μ3 := by
  obtain ⟨k1, hk1ne, hk1⟩ := Light8.exists_scale b.hβ1
  obtain ⟨k2, hk2ne, hk2⟩ := Light8.exists_scale b.hβ2
  obtain ⟨k3, hk3ne, hk3⟩ := Light8.exists_scale b.hβ3
  obtain ⟨m1, hm1ne, hm1⟩ := Light8.exists_scale b.hτ1
  obtain ⟨m2, hm2ne, hm2⟩ := Light8.exists_scale b.hτ2
  obtain ⟨m3, hm3ne, hm3⟩ := Light8.exists_scale b.hτ3
  -- the triangle rule of the pivot atoms
  have hTR := TenK.heavy_triangle b.hFN b.hsym b.hdet (g1 := h1) (g2 := h2) (g3 := h3)
    (by simp only [lightTripleGap]) b.hβ1 b.hβ2 b.hβ3 b.root12 b.root13 b.root23
  have hprodH : (k1 * k2 * (h1 ⬝ᵥ (N *ᵥ h2))) * (k1 * k3 * (h1 ⬝ᵥ (N *ᵥ h3)))
      * (k2 * k3 * (h2 ⬝ᵥ (N *ᵥ h3))) < 0 := by
    have e : (k1 * k2 * (h1 ⬝ᵥ (N *ᵥ h2))) * (k1 * k3 * (h1 ⬝ᵥ (N *ᵥ h3)))
        * (k2 * k3 * (h2 ⬝ᵥ (N *ᵥ h3))) = (k1 * k2 * k3) * (k1 * k2 * k3)
        * (h1 ⬝ᵥ (N *ᵥ h2) * (h1 ⬝ᵥ (N *ᵥ h3)) * (h2 ⬝ᵥ (N *ᵥ h3))) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg
      (mul_self_pos.mpr (mul_ne_zero (mul_ne_zero hk1ne hk2ne) hk3ne)) hTR
  obtain ⟨s1, s2, s3, hs1, hs2, hs3, n12, n13, n23⟩ := ElevenESix.exists_signs hprodH
  -- the cone step of the light atoms
  have hcone := light_cone b.hsym b.hdetN (y1 := x1) (y2 := x2) (y3 := x3)
    (by linarith only [b.hτ1]) (by linarith only [b.hτ2]) (by linarith only [b.hτ3]) b.rev12
    b.rev13 b.rev23
  have hprodX : (m1 * m2 * (x1 ⬝ᵥ (N *ᵥ x2))) * (m1 * m3 * (x1 ⬝ᵥ (N *ᵥ x3)))
      * (m2 * m3 * (x2 ⬝ᵥ (N *ᵥ x3))) < 0 := by
    have e : (m1 * m2 * (x1 ⬝ᵥ (N *ᵥ x2))) * (m1 * m3 * (x1 ⬝ᵥ (N *ᵥ x3)))
        * (m2 * m3 * (x2 ⬝ᵥ (N *ᵥ x3))) = (m1 * m2 * m3) * (m1 * m2 * m3)
        * (x1 ⬝ᵥ (N *ᵥ x2) * (x1 ⬝ᵥ (N *ᵥ x3)) * (x2 ⬝ᵥ (N *ᵥ x3))) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg
      (mul_self_pos.mpr (mul_ne_zero (mul_ne_zero hm1ne hm2ne) hm3ne)) hcone
  obtain ⟨t1, t2, t3, ht1, ht2, ht3, y12, y13, y23⟩ := ElevenESix.exists_signs hprodX
  -- the scale factors with the signs
  have hκ1 : s1 * k1 * (s1 * k1) * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1 := by
    linear_combination (s1 ^ 2) * hk1 + hs1
  have hκ2 : s2 * k2 * (s2 * k2) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1 := by
    linear_combination (s2 ^ 2) * hk2 + hs2
  have hκ3 : s3 * k3 * (s3 * k3) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1 := by
    linear_combination (s3 ^ 2) * hk3 + hs3
  have hμ1 : t1 * m1 * (t1 * m1) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1 := by
    linear_combination (t1 ^ 2) * hm1 + ht1
  have hμ2 : t2 * m2 * (t2 * m2) * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1 := by
    linear_combination (t2 ^ 2) * hm2 + ht2
  have hμ3 : t3 * m3 * (t3 * m3) * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1 := by
    linear_combination (t3 ^ 2) * hm3 + ht3
  refine ⟨s1 * k1, s2 * k2, s3 * k3, t1 * m1, t2 * m2, t3 * m3, b, hκ1, hκ2, hκ3, hμ1, hμ2,
    hμ3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hκ2 hκ3 (Frame.ne_zero_of_scale hκ2)
      (Frame.ne_zero_of_scale hκ3) b.root23) ?_
    linarith only [n23]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hκ1 hκ3 (Frame.ne_zero_of_scale hκ1)
      (Frame.ne_zero_of_scale hκ3) b.root13) ?_
    linarith only [n13]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hκ1 hκ2 (Frame.ne_zero_of_scale hκ1)
      (Frame.ne_zero_of_scale hκ2) b.root12) ?_
    linarith only [n12]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hμ2 hμ3 (Frame.ne_zero_of_scale hμ2)
      (Frame.ne_zero_of_scale hμ3) (prod_lt_of_rev rfl rfl b.hτ2 b.hτ3 b.rev23)) ?_
    linarith only [y23]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hμ1 hμ3 (Frame.ne_zero_of_scale hμ1)
      (Frame.ne_zero_of_scale hμ3) (prod_lt_of_rev rfl rfl b.hτ1 b.hτ3 b.rev13)) ?_
    linarith only [y13]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hμ1 hμ2 (Frame.ne_zero_of_scale hμ1)
      (Frame.ne_zero_of_scale hμ2) (prod_lt_of_rev rfl rfl b.hτ1 b.hτ2 b.rev12)) ?_
    linarith only [y12]

/-- **The entries of the two sides in a canonical gauge.**  The numbers `Pₖ, Qₖ > 1` with the
scaled readings `-P₁` (the pair `h₂ h₃`), `-P₂` (`h₁ h₃`), `-P₃` (`h₁ h₂`), `-Q₁` (`x₂ x₃`),
`-Q₂` (`x₁ x₃`), `-Q₃` (`x₁ x₂`), in the two sequences of the vectors that the proofs use. -/
theorem Gauge.numbers {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {κ1 κ2 κ3 μ1 μ2 μ3 : ℝ} (g : Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 μ1 μ2 μ3) :
    ∃ P1 P2 P3 Q1 Q2 Q3 : ℝ, 1 < P1 ∧ 1 < P2 ∧ 1 < P3 ∧ 1 < Q1 ∧ 1 < Q2 ∧ 1 < Q3
      ∧ κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) = -P1 ∧ κ3 * κ2 * (h3 ⬝ᵥ (N *ᵥ h2)) = -P1
      ∧ κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) = -P2 ∧ κ3 * κ1 * (h3 ⬝ᵥ (N *ᵥ h1)) = -P2
      ∧ κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) = -P3 ∧ μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) = -Q1
      ∧ μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) = -Q2 ∧ μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) = -Q3
      ∧ μ2 * μ1 * (x2 ⬝ᵥ (N *ᵥ x1)) = -Q3 := by
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm g.base.hsym p q
  refine ⟨-(κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3))), -(κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3))),
    -(κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2))), -(μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3))),
    -(μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3))), -(μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2))), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [g.hl1]
  · linarith only [g.hl2]
  · linarith only [g.hl3]
  · linarith only [g.hk1]
  · linarith only [g.hk2]
  · linarith only [g.hk3]
  · ring
  · rw [sw h3 h2]
    ring
  · ring
  · rw [sw h3 h1]
    ring
  · ring
  · ring
  · ring
  · ring
  · rw [sw x2 x1]
    ring

/-! ## A matching triple with three signs and one arbitrary reading -/

/-- **THE DETERMINANT OF A MATCHING TRIPLE IN A GAUGE WITH THREE SIGNS (the minor formula (M2) of
R7A 2.5 for one free entry).**  Two pivot atoms and two light atoms have scale factors, and the
scaled cross readings are `p, q, r, s` with `p² = q² = r² = 1`.  The reading `s` is arbitrary.
This is the first step of the proof of `Gtz.TypeCGauge.matching_signed`, as a statement: the
determinant formula for a triple that is not tight.  Blind to the field. -/
theorem det_matching_signed {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    {hi hj xi xj : Fin 3 → ℝ} {κi κj μi μj p q r s : ℝ}
    (hκi : κi * κi * (1 - hi ⬝ᵥ (N *ᵥ hi)) = 1) (hκj : κj * κj * (1 - hj ⬝ᵥ (N *ᵥ hj)) = 1)
    (hμi : μi * μi * (-1 - xi ⬝ᵥ (N *ᵥ xi)) = 1) (hμj : μj * μj * (-1 - xj ⬝ᵥ (N *ᵥ xj)) = 1)
    (e11 : κi * μi * (hi ⬝ᵥ (N *ᵥ xi)) = p) (e12 : κi * μj * (hi ⬝ᵥ (N *ᵥ xj)) = q)
    (e21 : κj * μi * (hj ⬝ᵥ (N *ᵥ xi)) = r) (e22 : κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) = s)
    (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) (hr : r ^ 2 = 1) :
    (F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj).det
      = F.det * ((1 - hi ⬝ᵥ (N *ᵥ hi)) * (1 - hj ⬝ᵥ (N *ᵥ hj)) * (-1 - xi ⬝ᵥ (N *ᵥ xi))
        * (-1 - xj ⬝ᵥ (N *ᵥ xj))
        * ((-(p * q) * (μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) - 1)
          * (-(p * r) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) - 1)
          * ((-(p * q) * (μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) + 1)
            * (-(p * r) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) + 1) - 2 * (1 + p * q * r * s)))) := by
  have d := TypeCGauge.det_matching_gauge hFN hsym (hi := hi) (hj := hj) (xi := xi) (xj := xj)
    (κi := κi) (κj := -(p * r) * κj) (μi := -p * μi) (μj := q * μj) (ε := -(p * q * r) * s) hκi
    (by linear_combination (p ^ 2 * r ^ 2) * hκj + r ^ 2 * hp + hr)
    (by linear_combination (p ^ 2) * hμi + hp) (by linear_combination (q ^ 2) * hμj + hq)
    (by linear_combination (-p) * e11 - hp) (by linear_combination q * e12 + hq)
    (by linear_combination (p ^ 2 * r) * e21 + r ^ 2 * hp + hr)
    (by linear_combination (-(p * q * r)) * e22)
  rw [d]
  ring

/-- **A MATCHING TRIPLE BELOW THE LEVEL IN A GAUGE WITH THREE SIGNS.**  The gap of the pivot atoms
has a negative determinant, and the gap `G` of the third pivot atom and the two light atoms
has a negative determinant.  Then the product of the three factors of the minor formula is
positive. -/
theorem bracket_pos {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {hi hj xi xj : Fin 3 → ℝ} {κi κj μi μj p q r s : ℝ}
    (hκi : κi * κi * (1 - hi ⬝ᵥ (N *ᵥ hi)) = 1) (hκj : κj * κj * (1 - hj ⬝ᵥ (N *ᵥ hj)) = 1)
    (hμi : μi * μi * (-1 - xi ⬝ᵥ (N *ᵥ xi)) = 1) (hμj : μj * μj * (-1 - xj ⬝ᵥ (N *ᵥ xj)) = 1)
    (e11 : κi * μi * (hi ⬝ᵥ (N *ᵥ xi)) = p) (e12 : κi * μj * (hi ⬝ᵥ (N *ᵥ xj)) = q)
    (e21 : κj * μi * (hj ⬝ᵥ (N *ᵥ xi)) = r) (e22 : κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) = s)
    (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) (hr : r ^ 2 = 1) {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj = G)
    (hneg : G.det < 0) :
    0 < (-(p * q) * (μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) - 1)
        * (-(p * r) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) - 1)
        * ((-(p * q) * (μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) + 1)
          * (-(p * r) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) + 1) - 2 * (1 + p * q * r * s)) := by
  have d := det_matching_signed hFN hsym hκi hκj hμi hμj e11 e12 e21 e22 hp hq hr
  rw [hG] at d
  rw [d] at hneg
  exact pos_of_pos_mul_pos (mul_pos (mul_pos (mul_pos (Frame.pos_of_scale hκi)
    (Frame.pos_of_scale hκj)) (Frame.pos_of_scale hμi)) (Frame.pos_of_scale hμj))
    (pos_of_neg_mul_neg hdet hneg)

/-- **The block of four signs of a tight matching triple in the canonical gauge (SH1 2.3 (i)).**
The four readings are signs `p, q, r, s`, the entries `P, Q` of the two pairs are above one,
and the minor rule holds.  Then the block is `[[p, -p], [-p, p]]`. -/
theorem ta_block {p q r s P Q : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) (hr : r ^ 2 = 1)
    (hs : s ^ 2 = 1) (hP : 1 < P) (hQ : 1 < Q)
    (h : (1 + p * q * Q) * (1 + p * r * P) = 2 * (1 + p * q * r * s)) :
    q = -p ∧ r = -p ∧ s = p := by
  have h1 := mul_pos (sub_pos.mpr hQ) (sub_pos.mpr hP)
  rcases ElevenESix.sign_cases hp with rfl | rfl <;>
    rcases ElevenESix.sign_cases hq with rfl | rfl <;>
    rcases ElevenESix.sign_cases hr with rfl | rfl <;>
    rcases ElevenESix.sign_cases hs with rfl | rfl <;>
    first
      | (exfalso; linarith only [h, h1, hP, hQ])
      | exact ⟨by norm_num, by norm_num, by norm_num⟩

/-! ## The light triple: the six linear equations -/

/-- **THE LIGHT TRIPLE IN THE PIVOT FORM: A NULL VECTOR OF THE MATRIX OF THE READINGS.**  The gap of
the light atoms has the determinant zero.  A null vector `v` of this gap gives the six numbers
`aᵢ = κᵢ βᵢ (hᵢ ⬝ v)` and `bⱼ = -μⱼ τⱼ (xⱼ ⬝ v)`.  They are not all zero, and they are a null
vector of the matrix of the scaled readings with the diagonal `-1`.  There is no hypothesis on
the cross block.  This is the step of the kernel text of the class 12.C
(`Gtz.C12.lightDet_eq_zero`) as a statement.  Blind to the field. -/
theorem light_rows {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {κ1 κ2 κ3 μ1 μ2 μ3 : ℝ} (hNF : N * lightTripleGap h1 h2 h3 = 1) (hsym : Nᵀ = N)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (hX : (lightTripleGap x1 x2 x3).det = 0) :
    ∃ a1 a2 a3 b1 b2 b3 : ℝ, ¬ (a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0)
      ∧ κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) * a2 + κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) * a3 - a1
          + κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) * b1 + κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) * b2
          + κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) * b3 = 0
      ∧ κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) * a1 + κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) * a3 - a2
          + κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) * b1 + κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) * b2
          + κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) * b3 = 0
      ∧ κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) * a1 + κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) * a2 - a3
          + κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) * b1 + κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) * b2
          + κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) * b3 = 0
      ∧ κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) * a1 + κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) * a2
          + κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) * a3 + μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) * b2
          + μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) * b3 - b1 = 0
      ∧ κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) * a1 + κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) * a2
          + κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) * a3 + μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) * b1
          + μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) * b3 - b2 = 0
      ∧ κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) * a1 + κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) * a2
          + κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) * a3 + μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) * b1
          + μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) * b2 - b3 = 0 := by
  obtain ⟨v0, hv0, hgapv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hX
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm hsym p q
  have hvec : lightTripleGap h1 h2 h3 *ᵥ v0 = (h1 ⬝ᵥ v0) • h1 + (h2 ⬝ᵥ v0) • h2
      + (h3 ⬝ᵥ v0) • h3 - ((x1 ⬝ᵥ v0) • x1 + (x2 ⬝ᵥ v0) • x2 + (x3 ⬝ᵥ v0) • x3) := by
    have h2' := gap_mulVec x1 x2 x3 v0
    rw [hgapv] at h2'
    have e : v0 = (x1 ⬝ᵥ v0) • x1 + (x2 ⬝ᵥ v0) • x2 + (x3 ⬝ᵥ v0) • x3 :=
      (sub_eq_zero.mp h2'.symm).symm
    rw [gap_mulVec h1 h2 h3 v0]
    exact congrArg (fun w : Fin 3 → ℝ =>
      (h1 ⬝ᵥ v0) • h1 + (h2 ⬝ᵥ v0) • h2 + (h3 ⬝ᵥ v0) • h3 - w) e
  have hrow : ∀ p : Fin 3 → ℝ,
      (h1 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ h1)) + (h2 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ h2))
        + (h3 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ h3))
        - ((x1 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ x1)) + (x2 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ x2))
          + (x3 ⬝ᵥ v0) * (p ⬝ᵥ (N *ᵥ x3))) = p ⬝ᵥ v0 := by
    intro p
    have h := congrArg (fun v => p ⬝ᵥ (N *ᵥ v)) hvec
    simp only [mulVec_mulVec, hNF, one_mulVec, mulVec_add, mulVec_sub, mulVec_smul,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
    linarith only [h]
  refine ⟨κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (h1 ⬝ᵥ v0), κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (h2 ⬝ᵥ v0),
    κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (h3 ⬝ᵥ v0), -(μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) * (x1 ⬝ᵥ v0)),
    -(μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) * (x2 ⬝ᵥ v0)), -(μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) * (x3 ⬝ᵥ v0)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z1, z2, z3, w1, w2, w3⟩
    have n1 := mul_ne_zero (Frame.ne_zero_of_scale hκ1) (Frame.pos_of_scale hκ1).ne'
    have n2 := mul_ne_zero (Frame.ne_zero_of_scale hκ2) (Frame.pos_of_scale hκ2).ne'
    have n3 := mul_ne_zero (Frame.ne_zero_of_scale hκ3) (Frame.pos_of_scale hκ3).ne'
    have m1 := mul_ne_zero (Frame.ne_zero_of_scale hμ1) (Frame.pos_of_scale hμ1).ne'
    have m2 := mul_ne_zero (Frame.ne_zero_of_scale hμ2) (Frame.pos_of_scale hμ2).ne'
    have m3 := mul_ne_zero (Frame.ne_zero_of_scale hμ3) (Frame.pos_of_scale hμ3).ne'
    have a1' : h1 ⬝ᵥ v0 = 0 := (mul_eq_zero.mp z1).resolve_left n1
    have a2' : h2 ⬝ᵥ v0 = 0 := (mul_eq_zero.mp z2).resolve_left n2
    have a3' : h3 ⬝ᵥ v0 = 0 := (mul_eq_zero.mp z3).resolve_left n3
    have b1' : x1 ⬝ᵥ v0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp w1)).resolve_left m1
    have b2' : x2 ⬝ᵥ v0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp w2)).resolve_left m2
    have b3' : x3 ⬝ᵥ v0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp w3)).resolve_left m3
    rw [a1', a2', a3', b1', b2', b3'] at hvec
    simp only [zero_smul, add_zero, sub_zero] at hvec
    apply hv0
    have h := congrArg (fun v => N *ᵥ v) hvec
    simp only [mulVec_mulVec, hNF, one_mulVec, mulVec_zero] at h
    exact h
  · have h := hrow h1
    linear_combination κ1 * h + (κ1 * (h1 ⬝ᵥ (N *ᵥ h2)) * (h2 ⬝ᵥ v0)) * hκ2
      + (κ1 * (h1 ⬝ᵥ (N *ᵥ h3)) * (h3 ⬝ᵥ v0)) * hκ3
      - (κ1 * (h1 ⬝ᵥ (N *ᵥ x1)) * (x1 ⬝ᵥ v0)) * hμ1
      - (κ1 * (h1 ⬝ᵥ (N *ᵥ x2)) * (x2 ⬝ᵥ v0)) * hμ2
      - (κ1 * (h1 ⬝ᵥ (N *ᵥ x3)) * (x3 ⬝ᵥ v0)) * hμ3
  · have h := hrow h2
    rw [sw h2 h1] at h
    linear_combination κ2 * h + (κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) * (h1 ⬝ᵥ v0)) * hκ1
      + (κ2 * (h2 ⬝ᵥ (N *ᵥ h3)) * (h3 ⬝ᵥ v0)) * hκ3
      - (κ2 * (h2 ⬝ᵥ (N *ᵥ x1)) * (x1 ⬝ᵥ v0)) * hμ1
      - (κ2 * (h2 ⬝ᵥ (N *ᵥ x2)) * (x2 ⬝ᵥ v0)) * hμ2
      - (κ2 * (h2 ⬝ᵥ (N *ᵥ x3)) * (x3 ⬝ᵥ v0)) * hμ3
  · have h := hrow h3
    rw [sw h3 h1, sw h3 h2] at h
    linear_combination κ3 * h + (κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) * (h1 ⬝ᵥ v0)) * hκ1
      + (κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) * (h2 ⬝ᵥ v0)) * hκ2
      - (κ3 * (h3 ⬝ᵥ (N *ᵥ x1)) * (x1 ⬝ᵥ v0)) * hμ1
      - (κ3 * (h3 ⬝ᵥ (N *ᵥ x2)) * (x2 ⬝ᵥ v0)) * hμ2
      - (κ3 * (h3 ⬝ᵥ (N *ᵥ x3)) * (x3 ⬝ᵥ v0)) * hμ3
  · have h := hrow x1
    rw [sw x1 h1, sw x1 h2, sw x1 h3] at h
    linear_combination μ1 * h + (μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) * (h1 ⬝ᵥ v0)) * hκ1
      + (μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) * (h2 ⬝ᵥ v0)) * hκ2
      + (μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) * (h3 ⬝ᵥ v0)) * hκ3
      - (μ1 * (x1 ⬝ᵥ (N *ᵥ x2)) * (x2 ⬝ᵥ v0)) * hμ2
      - (μ1 * (x1 ⬝ᵥ (N *ᵥ x3)) * (x3 ⬝ᵥ v0)) * hμ3
  · have h := hrow x2
    rw [sw x2 h1, sw x2 h2, sw x2 h3, sw x2 x1] at h
    linear_combination μ2 * h + (μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) * (h1 ⬝ᵥ v0)) * hκ1
      + (μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) * (h2 ⬝ᵥ v0)) * hκ2
      + (μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) * (h3 ⬝ᵥ v0)) * hκ3
      - (μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) * (x1 ⬝ᵥ v0)) * hμ1
      - (μ2 * (x2 ⬝ᵥ (N *ᵥ x3)) * (x3 ⬝ᵥ v0)) * hμ3
  · have h := hrow x3
    rw [sw x3 h1, sw x3 h2, sw x3 h3, sw x3 x1, sw x3 x2] at h
    linear_combination μ3 * h + (μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) * (h1 ⬝ᵥ v0)) * hκ1
      + (μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) * (h2 ⬝ᵥ v0)) * hκ2
      + (μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) * (h3 ⬝ᵥ v0)) * hκ3
      - (μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) * (x1 ⬝ᵥ v0)) * hμ1
      - (μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) * (x2 ⬝ᵥ v0)) * hμ2

/-! ## The signs of the cross block in the canonical gauge -/

/-- **THE SIGNS OF THE CROSS BLOCK IN THE CANONICAL GAUGE (SH1 2.3, 2.4 (a)).**  The six atoms have
a Parseval identity with `s₁ < 1` and `r₁ > 0`.  The scale factors are a canonical gauge, the
scaled reading `e` at the free place `(h₂, x₁)` is above one, and the three matching triples
`Ta, Tb, Tc` have the determinant zero.  Then the cross block is
`[[a, 1, f], [e, s, -s], [1, -s, s]]` with `f > 1`.

The proof.  (1) `Ta` has four signs: the minor rule and `ta_block` give the block
`[[s, -s], [-s, s]]`.  (2) `Tc` has the free entry `e > 1`: the sign lemma
(`Gtz.ElevenESix.one_of_matching`) gives the entry `1` at `(h₁, x₂)`.  (3) `Tb` has the free
entry `f`: the sign lemma gives `c₃₁ f > 1`.  (4) The pair `h₁, x₁` with the partition
`h₂ h₃ | x₂ x₃` has the minor zero (`PairIds.r14`):
`(1 + f) (P₂ + P₃) θ(h₁) + (e + c₃₁) (Q₂ + Q₃) θ(x₁) = 0` with `θ(h₁) > 0 > θ(x₁)`.  So `f > -1`,
then `f > 1` and `c₃₁ = 1`.  Real-only. -/
theorem signs_of_canonical {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hr1 : 0 < r1) (g : Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 μ1 μ2 μ3)
    (he : 1 < κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)))
    (ta : (lightTripleGap h1 x2 x3).det = 0) (tb : (lightTripleGap h2 x1 x3).det = 0)
    (tc : (lightTripleGap h3 x1 x2).det = 0) :
    κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1 ∧ κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1
      ∧ κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = -(κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)))
      ∧ κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = -(κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)))
      ∧ κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2))
      ∧ 1 < κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) := by
  obtain ⟨P1, P2, P3, Q1, Q2, Q3, a1, a2, a3, b1, b2, b3, l23, -, l13, l31, l12, k23, k13, k12,
    k21⟩ := g.numbers
  have b := g.base
  have hsq : ∀ {P : ℝ}, 1 < P → 1 < (-P) ^ 2 := fun h =>
    ElevenESix.one_lt_sq_of_lt_neg_one (by linarith only [h])
  obtain ⟨c11, h11⟩ : ∃ c : ℝ, κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = c := ⟨_, rfl⟩
  obtain ⟨c12, h12⟩ : ∃ c : ℝ, κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = c := ⟨_, rfl⟩
  obtain ⟨f, h13⟩ : ∃ c : ℝ, κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = c := ⟨_, rfl⟩
  obtain ⟨e, h21⟩ : ∃ c : ℝ, κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = c := ⟨_, rfl⟩
  obtain ⟨c22, h22⟩ : ∃ c : ℝ, κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = c := ⟨_, rfl⟩
  obtain ⟨c23, h23⟩ : ∃ c : ℝ, κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = c := ⟨_, rfl⟩
  obtain ⟨c31, h31⟩ : ∃ c : ℝ, κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = c := ⟨_, rfl⟩
  obtain ⟨c32, h32⟩ : ∃ c : ℝ, κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = c := ⟨_, rfl⟩
  obtain ⟨c33, h33⟩ : ∃ c : ℝ, κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = c := ⟨_, rfl⟩
  rw [h12, h31, h23, h32, h33, h22, h13]
  rw [h21] at he
  have q11 : c11 ^ 2 = 1 := by rw [← h11]; exact sq_cross_eq_one g.hκ1 g.hμ1 b.q11
  have q12 : c12 ^ 2 = 1 := by rw [← h12]; exact sq_cross_eq_one g.hκ1 g.hμ2 b.q12
  have q22 : c22 ^ 2 = 1 := by rw [← h22]; exact sq_cross_eq_one g.hκ2 g.hμ2 b.q22
  have q23 : c23 ^ 2 = 1 := by rw [← h23]; exact sq_cross_eq_one g.hκ2 g.hμ3 b.q23
  have q31 : c31 ^ 2 = 1 := by rw [← h31]; exact sq_cross_eq_one g.hκ3 g.hμ1 b.q31
  have q32 : c32 ^ 2 = 1 := by rw [← h32]; exact sq_cross_eq_one g.hκ3 g.hμ2 b.q32
  have q33 : c33 ^ 2 = 1 := by rw [← h33]; exact sq_cross_eq_one g.hκ3 g.hμ3 b.q33
  have hf2 : 1 < f ^ 2 := by
    rw [← h13]
    exact one_lt_sq_scaled g.hκ1 g.hμ3 (Frame.ne_zero_of_scale g.hκ1)
      (Frame.ne_zero_of_scale g.hμ3) b.f13
  -- the triple `Ta`: the rows `h₂, h₃` and the columns `x₂, x₃`
  have RA := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ2 g.hκ3 g.hμ2 g.hμ3 h22 h23
    h32 h33 q22 q23 q32 (by rw [k23]; exact hsq b1) (by rw [l23]; exact hsq a1)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
        + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
      exact ta)
  rw [k23, l23] at RA
  obtain ⟨e23, e32, e33⟩ := ta_block q22 q23 q32 q33 a1 b1 (by linear_combination RA)
  -- the triple `Tc`: the rows `h₁, h₂` and the columns `x₂, x₁`
  have RC := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ1 g.hκ2 g.hμ2 g.hμ1 h12 h11
    h22 h21 q12 q11 q22 (by rw [k21]; exact hsq b3) (by rw [l12]; exact hsq a3)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x2
        + atomMatrix x1 = lightTripleGap h3 x1 x2 by simp only [lightTripleGap]; abel]
      exact tc)
  rw [k21, l12] at RC
  have e12 : c12 = 1 :=
    ElevenESix.one_of_matching q12 q11 q22 a3 b3 he (by linear_combination RC)
  -- the triple `Tb`: the rows `h₃, h₁` and the columns `x₁, x₃`
  have RB := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ3 g.hκ1 g.hμ1 g.hμ3 h31 h33
    h11 h13 q31 q33 q11 (by rw [k13]; exact hsq b2) (by rw [l31]; exact hsq a2)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
        + atomMatrix x3 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
      exact tb)
  rw [k13, l31] at RB
  have hpf : 1 < c31 * f := by
    have hu : 1 < (c31 * f) ^ 2 := by
      have e1 : (c31 * f) ^ 2 = f ^ 2 := by linear_combination (f ^ 2) * q31
      rw [e1]
      exact hf2
    exact ElevenESix.sign_lemma (a := c31 * c33) (b := c31 * c11) (u := c31 * f)
      (by linear_combination (c33 ^ 2) * q31 + q33)
      (by linear_combination (c11 ^ 2) * q31 + q11) a2 b2 hu
      (by linear_combination RB - (2 * c31 * c33 * c11 * f) * q31)
  -- the pair `h₁, x₁` with the minor zero
  have hL := pairIds_of_gauge (L12 := -P3) (L13 := -P2) (L23 := -P1) (K12 := -Q3) (K13 := -Q2)
    (K23 := -Q1) b.hFN b.hsym hpars g.hκ1 g.hκ2 g.hκ3 g.hμ1 g.hμ2 g.hμ3 l12 l13 l23 k12 k13
    k23 h11 (h12.trans e12) h13 h21 h22 (h23.trans e23) h31 (h32.trans e32) (h33.trans e33)
  have r14 := (mul_eq_zero.mp hL.r14).resolve_left (ElevenESix.ne_zero_of_sq_one q22)
  have hθ1 : 0 < 2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs1) b.hβ1)
  have hθ4 : 2 * (-r1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1))) < 0 := by
    have h := mul_pos hr1 b.hτ1
    linarith only [h]
  have hc31 : -1 ≤ c31 := by
    rcases ElevenESix.sign_cases q31 with h | h <;> linarith only [h]
  have hpos2 : 0 < (e + c31) * (Q2 + Q3) :=
    mul_pos (by linarith only [he, hc31]) (by linarith only [b2, b3])
  have hneg2 := mul_neg_of_pos_of_neg hpos2 hθ4
  have hpos1 : 0 < (P2 + P3) * (2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1)))) :=
    mul_pos (by linarith only [a2, a3]) hθ1
  have h1f : 0 < 1 + f := by
    by_contra hcon
    rw [not_lt] at hcon
    have h := mul_nonpos_of_nonpos_of_nonneg hcon hpos1.le
    linarith only [r14, hneg2, h]
  have hf1 : 1 < f := by
    rcases TenK.sq_cases hf2 with h | h
    · linarith only [h, h1f]
    · exact h
  have e31 : c31 = 1 := by
    rcases ElevenESix.sign_cases q31 with h | h
    · exact h
    · rw [h] at hpf
      linarith only [hpf, hf1]
  exact ⟨e12, e31, e23, e32, e33, hf1⟩

/-! ## The four patterns -/

/-- **THE PATTERN `A+` IS NOT POSSIBLE (SH1 2.4 (c)).**  In a canonical gauge with `e, f > 1` the
cross block is `[[1, 1, f], [e, 1, -1], [1, -1, 1]]`, and the three matching triples and the
light triple have the determinant zero.  This is a contradiction.

The proof.  The matching triples give the stratum `(P₁ - 1) (Q₁ - 1) = 4`,
`(1 + P₂) (1 + Q₂) = 2 (1 + f)`, `(1 + P₃) (1 + Q₃) = 2 (1 + e)`.  The six equations of the light
triple (`light_rows`), after the sign changes of `h₂, h₃, x₁`, are the equations of the cross
block `D2`, and `false_of_lightD2_aplus` gives the result.  No weight. -/
theorem false_of_aplus {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {κ1 κ2 κ3 μ1 μ2 μ3 : ℝ} (g : Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 μ1 μ2 μ3)
    (he : 1 < κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1))) (hf : 1 < κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)))
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = 1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = 1) (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = -1)
    (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1) (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = -1)
    (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (ta : (lightTripleGap h1 x2 x3).det = 0) (tb : (lightTripleGap h2 x1 x3).det = 0)
    (tc : (lightTripleGap h3 x1 x2).det = 0) (tX : (lightTripleGap x1 x2 x3).det = 0) :
    False := by
  obtain ⟨P1, P2, P3, Q1, Q2, Q3, a1, a2, a3, b1, b2, b3, l23, -, l13, l31, l12, k23, k13, k12,
    k21⟩ := g.numbers
  have b := g.base
  have hsq : ∀ {P : ℝ}, 1 < P → 1 < (-P) ^ 2 := fun h =>
    ElevenESix.one_lt_sq_of_lt_neg_one (by linarith only [h])
  obtain ⟨e, hE⟩ : ∃ e : ℝ, κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = e := ⟨_, rfl⟩
  obtain ⟨f, hF⟩ : ∃ f : ℝ, κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = f := ⟨_, rfl⟩
  rw [hE] at he
  rw [hF] at hf
  have RA := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ2 g.hκ3 g.hμ2 g.hμ3 c22 c23
    c32 c33 (by norm_num) (by norm_num) (by norm_num) (by rw [k23]; exact hsq b1)
    (by rw [l23]; exact hsq a1)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
        + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
      exact ta)
  rw [k23, l23] at RA
  have eA : (P1 - 1) * (Q1 - 1) = 4 := by linear_combination RA
  have RB := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ3 g.hκ1 g.hμ1 g.hμ3 c31 c33
    c11 hF (by norm_num) (by norm_num) (by norm_num) (by rw [k13]; exact hsq b2)
    (by rw [l31]; exact hsq a2)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
        + atomMatrix x3 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
      exact tb)
  rw [k13, l31] at RB
  have eB : (1 + P2) * (1 + Q2) = 2 * (1 + f) := by linear_combination RB
  have RC := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ1 g.hκ2 g.hμ2 g.hμ1 c12 c11
    c22 hE (by norm_num) (by norm_num) (by norm_num) (by rw [k21]; exact hsq b3)
    (by rw [l12]; exact hsq a3)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x2
        + atomMatrix x1 = lightTripleGap h3 x1 x2 by simp only [lightTripleGap]; abel]
      exact tc)
  rw [k21, l12] at RC
  have eC : (1 + P3) * (1 + Q3) = 2 * (1 + e) := by linear_combination RC
  obtain ⟨u1, u2, u3, v1, v2, v3, hne, H1, H2, H3, K1, K2, K3⟩ :=
    light_rows b.hNF b.hsym g.hκ1 g.hκ2 g.hκ3 g.hμ1 g.hμ2 g.hμ3 tX
  rw [l12, l13, c11, c12, hF] at H1
  rw [l12, l23, hE, c22, c23] at H2
  rw [l13, l23, c31, c32, c33] at H3
  rw [c11, hE, c31, k12, k13] at K1
  rw [c12, c22, c32, k12, k23] at K2
  rw [hF, c23, c33, k13, k23] at K3
  have hD := lightD2_eq_zero (L12 := P3) (L13 := P2) (L23 := -P1) (K12 := Q3) (K13 := Q2)
    (K23 := -Q1) (e := e) (f := f) (a1 := u1) (a2 := -u2) (a3 := -u3) (b1 := -v1) (b2 := v2)
    (b3 := v3) (by linear_combination H1) (by linear_combination (-1 : ℝ) * H2)
    (by linear_combination (-1 : ℝ) * H3) (by linear_combination (-1 : ℝ) * K1)
    (by linear_combination K2) (by linear_combination K3)
    (mul_pos (by linarith only [he]) (by linarith only [hf])).ne'
    (fun ⟨z1, z2, z3, w1, w2, w3⟩ =>
      hne ⟨z1, neg_eq_zero.mp z2, neg_eq_zero.mp z3, neg_eq_zero.mp w1, w2, w3⟩)
  exact false_of_lightD2_aplus a2 a3 b1 b2 b3 eA eB eC hD

/-- **THE PATTERN `C-` IS NOT POSSIBLE (SH1 2.4 (d)).**  In a canonical gauge with `e, f > 1` the
cross block is `[[-1, 1, f], [e, 1, -1], [1, -1, 1]]`, the three matching triples and the light
triple have the determinant zero, and the outside triple `h₂ x₁ x₂` has a negative determinant.
This is a contradiction.

The proof.  The matching triples give the stratum `(P₁ - 1) (Q₁ - 1) = 4`,
`(1 + Q₂) (1 - P₂) = 2 (1 - f)`, `(1 - Q₃) (1 + P₃) = 2 (1 - e)`.  The outside triple gives
`(P₂ - 1) (Q₃ - 1) > 4`.  The six equations of the light triple, after the sign changes of
`h₂, h₃, x₁`, are the equations of the cross block `D3`, and `false_of_lightD3_cminus` gives the
result.  No weight. -/
theorem false_of_cminus {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {κ1 κ2 κ3 μ1 μ2 μ3 : ℝ} (g : Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 μ1 μ2 μ3)
    (he : 1 < κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1))) (hf : 1 < κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)))
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = 1) (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = -1)
    (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1) (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = -1)
    (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (ta : (lightTripleGap h1 x2 x3).det = 0) (tb : (lightTripleGap h2 x1 x3).det = 0)
    (tc : (lightTripleGap h3 x1 x2).det = 0) (tX : (lightTripleGap x1 x2 x3).det = 0)
    (d234 : (lightTripleGap h2 x1 x2).det < 0) : False := by
  obtain ⟨P1, P2, P3, Q1, Q2, Q3, a1, a2, a3, b1, b2, b3, l23, -, l13, l31, l12, k23, k13, k12,
    k21⟩ := g.numbers
  have b := g.base
  have hsq : ∀ {P : ℝ}, 1 < P → 1 < (-P) ^ 2 := fun h =>
    ElevenESix.one_lt_sq_of_lt_neg_one (by linarith only [h])
  obtain ⟨e, hE⟩ : ∃ e : ℝ, κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = e := ⟨_, rfl⟩
  obtain ⟨f, hF⟩ : ∃ f : ℝ, κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = f := ⟨_, rfl⟩
  rw [hE] at he
  rw [hF] at hf
  have RA := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ2 g.hκ3 g.hμ2 g.hμ3 c22 c23
    c32 c33 (by norm_num) (by norm_num) (by norm_num) (by rw [k23]; exact hsq b1)
    (by rw [l23]; exact hsq a1)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
        + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
      exact ta)
  rw [k23, l23] at RA
  have eA : (P1 - 1) * (Q1 - 1) = 4 := by linear_combination RA
  have RB := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ3 g.hκ1 g.hμ1 g.hμ3 c31 c33
    c11 hF (by norm_num) (by norm_num) (by norm_num) (by rw [k13]; exact hsq b2)
    (by rw [l31]; exact hsq a2)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
        + atomMatrix x3 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
      exact tb)
  rw [k13, l31] at RB
  have eB : (1 + Q2) * (1 - P2) = 2 * (1 - f) := by linear_combination RB
  have RC := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ1 g.hκ2 g.hμ2 g.hμ1 c12 c11
    c22 hE (by norm_num) (by norm_num) (by norm_num) (by rw [k21]; exact hsq b3)
    (by rw [l12]; exact hsq a3)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x2
        + atomMatrix x1 = lightTripleGap h3 x1 x2 by simp only [lightTripleGap]; abel]
      exact tc)
  rw [k21, l12] at RC
  have eC : (1 - Q3) * (1 + P3) = 2 * (1 - e) := by linear_combination RC
  -- the outside triple `h₂ x₁ x₂`: the rows `h₁, h₃` and the columns `x₁, x₂`
  have B234 := bracket_pos b.hFN b.hsym b.hdet g.hκ1 g.hκ3 g.hμ1 g.hμ2 c11 c12 c31 c32
    (by norm_num) (by norm_num) (by norm_num)
    (show lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h3 + atomMatrix x1
      + atomMatrix x2 = lightTripleGap h2 x1 x2 by simp only [lightTripleGap]; abel) d234
  rw [k12, l13] at B234
  have h234 : 4 < (P2 - 1) * (Q3 - 1) := by
    have h' : 0 < (Q3 + 1) * (P2 + 1) * ((P2 - 1) * (Q3 - 1) - 4) := by linarith only [B234]
    have h'' := pos_of_pos_mul_pos
      (mul_pos (by linarith only [b3]) (by linarith only [a2])) h'
    linarith only [h'']
  obtain ⟨u1, u2, u3, v1, v2, v3, hne, H1, H2, H3, K1, K2, K3⟩ :=
    light_rows b.hNF b.hsym g.hκ1 g.hκ2 g.hκ3 g.hμ1 g.hμ2 g.hμ3 tX
  rw [l12, l13, c11, c12, hF] at H1
  rw [l12, l23, hE, c22, c23] at H2
  rw [l13, l23, c31, c32, c33] at H3
  rw [c11, hE, c31, k12, k13] at K1
  rw [c12, c22, c32, k12, k23] at K2
  rw [hF, c23, c33, k13, k23] at K3
  have hD := lightD3_eq_zero (L12 := P3) (L13 := P2) (L23 := -P1) (K12 := Q3) (K13 := Q2)
    (K23 := -Q1) (e := e) (f := f) (a1 := u1) (a2 := -u2) (a3 := -u3) (b1 := -v1) (b2 := v2)
    (b3 := v3) (by linear_combination H1) (by linear_combination (-1 : ℝ) * H2)
    (by linear_combination (-1 : ℝ) * H3) (by linear_combination (-1 : ℝ) * K1)
    (by linear_combination K2) (by linear_combination K3)
    (mul_pos (by linarith only [he]) (by linarith only [hf])).ne'
    (fun ⟨z1, z2, z3, w1, w2, w3⟩ =>
      hne ⟨z1, neg_eq_zero.mp z2, neg_eq_zero.mp z3, neg_eq_zero.mp w1, w2, w3⟩)
  exact false_of_lightD3_cminus a2 a3 b1 b2 b3 eA eB eC h234 hD

/-- **THE PATTERN `C+` IS NOT POSSIBLE (SH1 2.4 (e)).**  The six atoms have a Parseval identity with
`s₁ < 1` and `r₃ > 0`.  In a canonical gauge with `e, f > 1` the cross block is
`[[1, 1, f], [e, -1, 1], [1, 1, -1]]`, the matching triple `Tc` has the determinant zero, and
the outside triple `h₁ x₁ x₂` has a negative determinant.  This is a contradiction.

The proof.  `Tc` gives `(1 + Q₃) (P₃ - 1) = 2 (e - 1)`, and the outside triple gives
`(P₁ - 1) (Q₃ + 1) > 2 (e - 1)`.  So `P₃ < P₁`.  The relation of the pair `h₁, x₃`
(`PairIds.cplus`) is `(Q₂ + Q₃) (P₁ Q₁ - 1) θ(x₃) = (P₁ - P₃) (P₂ Q₃ - 1) θ(h₁)`.  The left side is
negative and the right side is positive.  Real-only. -/
theorem false_of_cplus {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hr3 : 0 < r3) (g : Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 μ1 μ2 μ3)
    (he : 1 < κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)))
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = 1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1) (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1) (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (tc : (lightTripleGap h3 x1 x2).det = 0)
    (d123 : (lightTripleGap h1 x1 x2).det < 0) : False := by
  obtain ⟨P1, P2, P3, Q1, Q2, Q3, a1, a2, a3, b1, b2, b3, l23, l32, l13, -, l12, k23, k13, k12,
    k21⟩ := g.numbers
  have b := g.base
  have hsq : ∀ {P : ℝ}, 1 < P → 1 < (-P) ^ 2 := fun h =>
    ElevenESix.one_lt_sq_of_lt_neg_one (by linarith only [h])
  obtain ⟨e, hE⟩ : ∃ e : ℝ, κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = e := ⟨_, rfl⟩
  obtain ⟨f, hF⟩ : ∃ f : ℝ, κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = f := ⟨_, rfl⟩
  rw [hE] at he
  have RC := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ1 g.hκ2 g.hμ2 g.hμ1 c12 c11
    c22 hE (by norm_num) (by norm_num) (by norm_num) (by rw [k21]; exact hsq b3)
    (by rw [l12]; exact hsq a3)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x2
        + atomMatrix x1 = lightTripleGap h3 x1 x2 by simp only [lightTripleGap]; abel]
      exact tc)
  rw [k21, l12] at RC
  have eC : (1 + Q3) * (P3 - 1) = 2 * (e - 1) := by linear_combination (-1 : ℝ) * RC
  -- the outside triple `h₁ x₁ x₂`: the rows `h₃, h₂` and the columns `x₂, x₁`
  have B123 := bracket_pos b.hFN b.hsym b.hdet g.hκ3 g.hκ2 g.hμ2 g.hμ1 c32 c31 c22 hE
    (by norm_num) (by norm_num) (by norm_num)
    (show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h2 + atomMatrix x2
      + atomMatrix x1 = lightTripleGap h1 x1 x2 by simp only [lightTripleGap]; abel) d123
  rw [k21, l32] at B123
  have hP : 0 < P1 - P3 := by
    have h' : 0 < (Q3 - 1) * (P1 + 1) * ((P1 - 1) * (Q3 + 1) - 2 * (e - 1)) := by
      linarith only [B123]
    have h'' := pos_of_pos_mul_pos
      (mul_pos (sub_pos.mpr b3) (by linarith only [a1])) h'
    have h3 : 0 < (Q3 + 1) * (P1 - P3) := by linarith only [h'', eC]
    exact pos_of_pos_mul_pos (by linarith only [b3]) h3
  have hL := pairIds_of_gauge (L12 := -P3) (L13 := -P2) (L23 := -P1) (K12 := -Q3) (K13 := -Q2)
    (K23 := -Q1) b.hFN b.hsym hpars g.hκ1 g.hκ2 g.hκ3 g.hμ1 g.hμ2 g.hμ3 l12 l13 l23 k12 k13
    k23 c11 c12 hF hE c22 c23 c31 c32 c33
  have rel := hL.cplus (by linarith only [he] : (0 : ℝ) < e + 1).ne'
  have hθ1 : 0 < 2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs1) b.hβ1)
  have hθ6 : 2 * (-r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3))) < 0 := by
    have h := mul_pos hr3 b.hτ3
    linarith only [h]
  have hg1 : 0 < P1 * Q1 - 1 := by
    have h := mul_pos (sub_pos.mpr a1) (sub_pos.mpr b1)
    linarith only [h, a1, b1]
  have hg2 : 0 < P2 * Q3 - 1 := by
    have h := mul_pos (sub_pos.mpr a2) (sub_pos.mpr b3)
    linarith only [h, a2, b3]
  have hl := mul_neg_of_pos_of_neg (mul_pos (by linarith only [b2, b3] : (0 : ℝ) < Q2 + Q3) hg1)
    hθ6
  have hr := mul_pos (mul_pos hP hg2) hθ1
  linarith only [rel, hl, hr]

/-- **THE CANONICAL PATTERN: THE WEIGHT SUM IS NOT BELOW ONE (SH1 2.5, 2.6, Theorem A).**  The six
atoms have a Parseval identity with `s₁ < 1`.  In a canonical gauge with `e, f > 1` the cross
block is `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`, the three matching triples and the light triple
have the determinant zero, and the outside triples `h₁ x₁ x₂` and `h₂ x₂ x₃` have a negative
determinant.  Then `W ≥ 1`.

The proof.  The matching triples give the canonical stratum.  The two outside triples give the
two walls of the cell.  The light triple gives the three sheets (`light_rows`,
`lightD2_eq_zero`, `sheet_of_lightD2`).  Theorem A of SH1 (`gap_nonneg`) gives a gap of the
generator that is not negative, and the line of the weights (`pairIds_of_gauge`,
`PairIds.le_four`) gives `W ≥ 1`.  Real-only. -/
theorem one_le_sum_canonical {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (g : Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 μ1 μ2 μ3)
    (he : 1 < κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1))) (hf : 1 < κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)))
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1) (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1) (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (ta : (lightTripleGap h1 x2 x3).det = 0) (tb : (lightTripleGap h2 x1 x3).det = 0)
    (tc : (lightTripleGap h3 x1 x2).det = 0) (tX : (lightTripleGap x1 x2 x3).det = 0)
    (d123 : (lightTripleGap h1 x1 x2).det < 0) (d346 : (lightTripleGap h2 x2 x3).det < 0) :
    1 ≤ s1 + s2 + s3 + r1 + r2 + r3 := by
  obtain ⟨P1, P2, P3, Q1, Q2, Q3, a1, a2, a3, b1, b2, b3, l23, l32, l13, l31, l12, k23, k13, k12,
    k21⟩ := g.numbers
  have b := g.base
  have hsq : ∀ {P : ℝ}, 1 < P → 1 < (-P) ^ 2 := fun h =>
    ElevenESix.one_lt_sq_of_lt_neg_one (by linarith only [h])
  obtain ⟨e, hE⟩ : ∃ e : ℝ, κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = e := ⟨_, rfl⟩
  obtain ⟨f, hF⟩ : ∃ f : ℝ, κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = f := ⟨_, rfl⟩
  rw [hE] at he
  rw [hF] at hf
  -- the canonical stratum
  have RA := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ2 g.hκ3 g.hμ2 g.hμ3 c22 c23
    c32 c33 (by norm_num) (by norm_num) (by norm_num) (by rw [k23]; exact hsq b1)
    (by rw [l23]; exact hsq a1)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
        + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
      exact ta)
  rw [k23, l23] at RA
  have eA : (P1 - 1) * (Q1 - 1) = 4 := by linear_combination RA
  have RB := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ3 g.hκ1 g.hμ1 g.hμ3 c31 c33
    c11 hF (by norm_num) (by norm_num) (by norm_num) (by rw [k13]; exact hsq b2)
    (by rw [l31]; exact hsq a2)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
        + atomMatrix x3 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
      exact tb)
  rw [k13, l31] at RB
  have eB : (P2 - 1) * (Q2 - 1) = 2 * (1 + f) := by linear_combination RB
  have RC := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne g.hκ1 g.hκ2 g.hμ2 g.hμ1 c12 c11
    c22 hE (by norm_num) (by norm_num) (by norm_num) (by rw [k21]; exact hsq b3)
    (by rw [l12]; exact hsq a3)
    (by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x2
        + atomMatrix x1 = lightTripleGap h3 x1 x2 by simp only [lightTripleGap]; abel]
      exact tc)
  rw [k21, l12] at RC
  have eC : (P3 - 1) * (Q3 - 1) = 2 * (1 + e) := by linear_combination RC
  -- the wall of the outside triple `h₁ x₁ x₂`: the rows `h₃, h₂` and the columns `x₂, x₁`
  have B123 := bracket_pos b.hFN b.hsym b.hdet g.hκ3 g.hκ2 g.hμ2 g.hμ1 c32 c31 c22 hE
    (by norm_num) (by norm_num) (by norm_num)
    (show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h2 + atomMatrix x2
      + atomMatrix x1 = lightTripleGap h1 x1 x2 by simp only [lightTripleGap]; abel) d123
  rw [k21, l32] at B123
  have w1 : 2 * (e - 1) ≤ (P1 - 1) * (Q3 + 1) := by
    have h' : 0 < (Q3 - 1) * (P1 + 1) * ((P1 - 1) * (Q3 + 1) - 2 * (e - 1)) := by
      linarith only [B123]
    have h'' := pos_of_pos_mul_pos
      (mul_pos (sub_pos.mpr b3) (by linarith only [a1])) h'
    linarith only [h'']
  -- the wall of the outside triple `h₂ x₂ x₃`: the rows `h₃, h₁` and the columns `x₂, x₃`
  have B346 := bracket_pos b.hFN b.hsym b.hdet g.hκ3 g.hκ1 g.hμ2 g.hμ3 c32 c33 c12 hF
    (by norm_num) (by norm_num) (by norm_num)
    (show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h2 x2 x3 by simp only [lightTripleGap]; abel) d346
  rw [k23, l31] at B346
  have w2 : 2 * (f - 1) ≤ (Q1 - 1) * (P2 + 1) := by
    have h' : 0 < (Q1 + 1) * (P2 - 1) * ((Q1 - 1) * (P2 + 1) - 2 * (f - 1)) := by
      linarith only [B346]
    have h'' := pos_of_pos_mul_pos
      (mul_pos (by linarith only [b1]) (sub_pos.mpr a2)) h'
    linarith only [h'']
  -- the light triple: the three sheets
  obtain ⟨u1, u2, u3, v1, v2, v3, hne, H1, H2, H3, K1, K2, K3⟩ :=
    light_rows b.hNF b.hsym g.hκ1 g.hκ2 g.hκ3 g.hμ1 g.hμ2 g.hμ3 tX
  rw [l12, l13, c11, c12, hF] at H1
  rw [l12, l23, hE, c22, c23] at H2
  rw [l13, l23, c31, c32, c33] at H3
  rw [c11, hE, c31, k12, k13] at K1
  rw [c12, c22, c32, k12, k23] at K2
  rw [hF, c23, c33, k13, k23] at K3
  have hD := lightD2_eq_zero (L12 := -P3) (L13 := -P2) (L23 := -P1) (K12 := -Q3) (K13 := -Q2)
    (K23 := -Q1) (e := e) (f := f) (a1 := u1) (a2 := u2) (a3 := u3) (b1 := v1) (b2 := v2)
    (b3 := v3) (by linear_combination H1) (by linear_combination H2)
    (by linear_combination H3) (by linear_combination K1) (by linear_combination K2)
    (by linear_combination K3) (mul_pos (by linarith only [he]) (by linarith only [hf])).ne' hne
  have hsheet := sheet_of_lightD2 a2 a3 b1 b2 b3 he hf eA eB eC hD
  have hgap := gap_nonneg b1 b2 b3 he hf eA eB eC w1 w2 hsheet
  -- the line of the weights
  have hL := pairIds_of_gauge (L12 := -P3) (L13 := -P2) (L23 := -P1) (K12 := -Q3) (K13 := -Q2)
    (K23 := -Q1) b.hFN b.hsym hpars g.hκ1 g.hκ2 g.hκ3 g.hμ1 g.hμ2 g.hμ3 l12 l13 l23 k12 k13
    k23 c11 c12 hF hE c22 c23 c31 c32 c33
  have hθ1 : 0 < 2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs1) b.hβ1)
  have hg1 : 0 < P1 * Q1 - 1 := by
    have h := mul_pos (sub_pos.mpr a1) (sub_pos.mpr b1)
    linarith only [h, a1, b1]
  have hle := hL.le_four (by linarith only [b2, b3]) (by linarith only [b1, b2]) hg1
    (by linarith only [he]) hθ1 hgap
  linarith only [hle]

/-! ## Theorem C11 in the pivot form -/

/-- **THEOREM C11 AFTER THE CANONICAL GAUGE.**  The six atoms have a Parseval identity with
`s₁ < 1`, `r₁ > 0`, `r₃ > 0`.  The scale factors are a canonical gauge with the scaled reading
`e > 1` at the free place `(h₂, x₁)`.  The three matching triples and the light triple have
the determinant zero, and the outside triples `h₁ x₁ x₂`, `h₂ x₂ x₃`, `h₂ x₁ x₂` have a negative
determinant.  Then `W ≥ 1`.

The proof.  `signs_of_canonical` leaves two signs `a, s` of the cross block.  The four cases
are `false_of_aplus`, `false_of_cplus`, `false_of_cminus` and `one_le_sum_canonical`. -/
theorem one_le_sum_of_gauge {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hr1 : 0 < r1) (hr3 : 0 < r3)
    (g : Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 μ1 μ2 μ3)
    (he : 1 < κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)))
    (ta : (lightTripleGap h1 x2 x3).det = 0) (tb : (lightTripleGap h2 x1 x3).det = 0)
    (tc : (lightTripleGap h3 x1 x2).det = 0) (tX : (lightTripleGap x1 x2 x3).det = 0)
    (d123 : (lightTripleGap h1 x1 x2).det < 0) (d346 : (lightTripleGap h2 x2 x3).det < 0)
    (d234 : (lightTripleGap h2 x1 x2).det < 0) : 1 ≤ s1 + s2 + s3 + r1 + r2 + r3 := by
  obtain ⟨e12, e31, e23, e32, e33, hf⟩ := signs_of_canonical hpars hs1 hr1 g he ta tb tc
  have q11 : (κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1))) ^ 2 = 1 :=
    sq_cross_eq_one g.hκ1 g.hμ1 g.base.q11
  have q22 : (κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2))) ^ 2 = 1 :=
    sq_cross_eq_one g.hκ2 g.hμ2 g.base.q22
  rcases ElevenESix.sign_cases q11 with h11 | h11 <;>
    rcases ElevenESix.sign_cases q22 with h22 | h22
  · exact (false_of_aplus g he hf h11 e12 h22 (by rw [e23, h22]) e31 (by rw [e32, h22])
      (by rw [e33, h22]) ta tb tc tX).elim
  · exact (false_of_cplus hpars hs1 hr3 g he h11 e12 h22 (by rw [e23, h22]; norm_num) e31
      (by rw [e32, h22]; norm_num) (by rw [e33, h22]) tc d123).elim
  · exact (false_of_cminus g he hf h11 e12 h22 (by rw [e23, h22]) e31 (by rw [e32, h22])
      (by rw [e33, h22]) ta tb tc tX d234).elim
  · exact one_le_sum_canonical hpars hs1 g he hf h11 e12 h22 (by rw [e23, h22]; norm_num) e31
      (by rw [e32, h22]; norm_num) (by rw [e33, h22]) ta tb tc tX d123 d346

/-- **THEOREM C11 IN THE PIVOT FORM (the hand text of SH1, section 2.7b).**  Three pivot atoms
`h₁, h₂, h₃` and three light atoms `x₁, x₂, x₃` have a Parseval identity with the weights
`s₁ < 1`, `r₁ > 0` and `r₃ > 0`.  Each pivot atom has a square norm above one.  The seven
triples of two pivot atoms and one light atom other than `h₂ h₃ x₃` and `h₁ h₃ x₁` are tight,
the matching triples `Ta = h₁ x₂ x₃`, `Tb = h₂ x₁ x₃`, `Tc = h₃ x₁ x₂` and the light triple
`x₁ x₂ x₃` are tight.  The gaps of the six triples `h₁ h₂ h₃`, `h₂ h₃ x₃`, `h₁ h₃ x₁`,
`h₁ x₁ x₂`, `h₂ x₂ x₃`, `h₂ x₁ x₂` are not positive semidefinite.  Then the weight sum is not
below one.

There is no hypothesis on the triples `h₁ x₁ x₃`, `h₃ x₁ x₃`, `h₃ x₂ x₃`, no hypothesis on the
weights `s₂, s₃, r₂`, no hypothesis on the norms of the light atoms, and no hypothesis on the
dyads.  Real-only. -/
theorem one_le_sum_of_elevenC_pivot {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hr1 : 0 < r1) (hr3 : 0 < r3)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t132 : IsTightGap (lightTripleGap h1 h3 x2))
    (t133 : IsTightGap (lightTripleGap h1 h3 x3)) (t231 : IsTightGap (lightTripleGap h2 h3 x1))
    (t232 : IsTightGap (lightTripleGap h2 h3 x2))
    (ta : IsTightGap (lightTripleGap h1 x2 x3)) (tb : IsTightGap (lightTripleGap h2 x1 x3))
    (tc : IsTightGap (lightTripleGap h3 x1 x2)) (tX : IsTightGap (lightTripleGap x1 x2 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hf13 : ¬ (lightTripleGap h2 h3 x3).PosSemidef)
    (hf21 : ¬ (lightTripleGap h1 h3 x1).PosSemidef)
    (o123 : ¬ (lightTripleGap h1 x1 x2).PosSemidef)
    (o346 : ¬ (lightTripleGap h2 x2 x3).PosSemidef)
    (o234 : ¬ (lightTripleGap h2 x1 x2).PosSemidef) : 1 ≤ s1 + s2 + s3 + r1 + r2 + r3 := by
  obtain ⟨N, b⟩ := exists_base hh1 hh2 hh3 t121 t122 t123 t132 t133 t231 t232 ta tb tc hH hf13
    hf21
  obtain ⟨κ1, κ2, κ3, μ1, μ2, μ3, g⟩ := exists_canonical_scales b
  have d123 : (lightTripleGap h1 x1 x2).det < 0 :=
    (not_posSemidef_iff_det_neg_of_covered
      (isTightGap_of_eq t121 (show lightTripleGap h1 h2 x1 = lightTripleGap h1 x1 h2 by
        simp only [lightTripleGap]; abel)) ta tX).mp o123
  have d346 : (lightTripleGap h2 x2 x3).det < 0 :=
    (not_posSemidef_iff_det_neg_of_covered
      (isTightGap_of_eq t122 (show lightTripleGap h1 h2 x2 = lightTripleGap h2 x2 h1 by
        simp only [lightTripleGap]; abel))
      (isTightGap_of_eq t123 (show lightTripleGap h1 h2 x3 = lightTripleGap h2 x3 h1 by
        simp only [lightTripleGap]; abel))
      (isTightGap_of_eq tX (show lightTripleGap x1 x2 x3 = lightTripleGap x2 x3 x1 by
        simp only [lightTripleGap]; abel))).mp o346
  have d234 : (lightTripleGap h2 x1 x2).det < 0 :=
    (not_posSemidef_iff_det_neg_of_covered tb
      (isTightGap_of_eq t122 (show lightTripleGap h1 h2 x2 = lightTripleGap h2 x2 h1 by
        simp only [lightTripleGap]; abel)) tX).mp o234
  have he2 : 1 < (κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1))) ^ 2 :=
    one_lt_sq_scaled g.hκ2 g.hμ1 (Frame.ne_zero_of_scale g.hκ2) (Frame.ne_zero_of_scale g.hμ1)
      b.f21
  rcases TenK.sq_cases he2 with hneg | hpos
  · -- the free entry is negative: change the signs of the three light scale factors
    have g' : Gauge h1 h2 h3 x1 x2 x3 N κ1 κ2 κ3 (-μ1) (-μ2) (-μ3) :=
      ⟨b, g.hκ1, g.hκ2, g.hκ3, by linear_combination g.hμ1, by linear_combination g.hμ2,
        by linear_combination g.hμ3, g.hl1, g.hl2, g.hl3, by linarith only [g.hk1],
        by linarith only [g.hk2], by linarith only [g.hk3]⟩
    exact one_le_sum_of_gauge hpars hs1 hr1 hr3 g' (by linarith only [hneg]) ta.2 tb.2 tc.2
      tX.2 d123 d346 d234
  · exact one_le_sum_of_gauge hpars hs1 hr1 hr3 g hpos ta.2 tb.2 tc.2 tX.2 d123 d346 d234

end ElevenC

/-! ## Theorem C11 on six vectors -/

open ElevenC Pivot Light9 LightAtom TightFour in
/-- **THEOREM C11 (the hand text of SH1 for the class 97126), the form with six labels.**  Six
vectors `a 0, …, a 5` of `ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1` with `s 0 < 1`,
`s 1 > 0` and `s 5 > 0`.  The vectors `a 0`, `a 3`, `a 4` have a square norm above one.  The
eleven triples `124 134 135 136 146 156 235 236 245 246 345` of the labels `1 … 6` are tight
(the vector `a i` has the label `i + 1`, the labels of CF10).  The gaps of the six triples
`145`, `456`, `125`, `123`, `346`, `234` are not positive semidefinite.  Then the weight sum is
not below one.

There is no hypothesis on the triples `126`, `256`, `356`, no hypothesis on the weights
`s 2`, `s 3`, `s 4`, and no hypothesis on the independence of the atom matrices.  Real-only. -/
theorem one_le_sum_of_elevenC {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs1 : s 0 < 1) (hs2 : 0 < s 1) (hs6 : 0 < s 5)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hh1 : 1 < a 0 ⬝ᵥ a 0) (hh4 : 1 < a 3 ⬝ᵥ a 3) (hh5 : 1 < a 4 ⬝ᵥ a 4)
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h134 : IsTightGap (lightTripleGap (a 0) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h156 : IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (h235 : IsTightGap (lightTripleGap (a 1) (a 2) (a 4)))
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h245 : IsTightGap (lightTripleGap (a 1) (a 3) (a 4)))
    (h246 : IsTightGap (lightTripleGap (a 1) (a 3) (a 5)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h145 : ¬ (lightTripleGap (a 0) (a 3) (a 4)).PosSemidef)
    (h456 : ¬ (lightTripleGap (a 3) (a 4) (a 5)).PosSemidef)
    (h125 : ¬ (lightTripleGap (a 0) (a 1) (a 4)).PosSemidef)
    (h123 : ¬ (lightTripleGap (a 0) (a 1) (a 2)).PosSemidef)
    (h346 : ¬ (lightTripleGap (a 2) (a 3) (a 5)).PosSemidef)
    (h234 : ¬ (lightTripleGap (a 1) (a 2) (a 3)).PosSemidef) : 1 ≤ ∑ c, s c := by
  have hpars' : s 0 • atomMatrix (a 0) + s 3 • atomMatrix (a 3) + s 4 • atomMatrix (a 4)
      + s 1 • atomMatrix (a 1) + s 2 • atomMatrix (a 2) + s 5 • atomMatrix (a 5) = 1 := by
    rw [← hpars, Fin.sum_univ_six]
    abel
  have e125 : lightTripleGap (a 0) (a 4) (a 1) = lightTripleGap (a 0) (a 1) (a 4) := by
    simp only [lightTripleGap]
    abel
  have e346 : lightTripleGap (a 3) (a 2) (a 5) = lightTripleGap (a 2) (a 3) (a 5) := by
    simp only [lightTripleGap]
    abel
  have e234 : lightTripleGap (a 3) (a 1) (a 2) = lightTripleGap (a 1) (a 2) (a 3) := by
    simp only [lightTripleGap]
    abel
  have h := one_le_sum_of_elevenC_pivot hpars' hs1 hs2 hs6 hh1 hh4 hh5
    (isTightGap_of_eq h124 (show lightTripleGap (a 0) (a 1) (a 3)
      = lightTripleGap (a 0) (a 3) (a 1) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h134 (show lightTripleGap (a 0) (a 2) (a 3)
      = lightTripleGap (a 0) (a 3) (a 2) by simp only [lightTripleGap]; abel))
    h146
    (isTightGap_of_eq h135 (show lightTripleGap (a 0) (a 2) (a 4)
      = lightTripleGap (a 0) (a 4) (a 2) by simp only [lightTripleGap]; abel))
    h156
    (isTightGap_of_eq h245 (show lightTripleGap (a 1) (a 3) (a 4)
      = lightTripleGap (a 3) (a 4) (a 1) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h345 (show lightTripleGap (a 2) (a 3) (a 4)
      = lightTripleGap (a 3) (a 4) (a 2) by simp only [lightTripleGap]; abel))
    h136
    (isTightGap_of_eq h246 (show lightTripleGap (a 1) (a 3) (a 5)
      = lightTripleGap (a 3) (a 1) (a 5) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h235 (show lightTripleGap (a 1) (a 2) (a 4)
      = lightTripleGap (a 4) (a 1) (a 2) by simp only [lightTripleGap]; abel))
    h236 h145 h456 (by rw [e125]; exact h125) h123 (by rw [e346]; exact h346)
    (by rw [e234]; exact h234)
  rw [Fin.sum_univ_six]
  linarith only [h]

/-! ## The crux form and the class 97126 -/

/-- The triple of three labels in the reverse sequence. -/
theorem ElevenC.triple_rev (x y z : Fin 6) : ({z, y, x} : Finset (Fin 6)) = {x, y, z} := by
  ext c
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- A configuration of Theorem C11 in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the eleven triples `124 134 135 136 146 156 235 236 245 246 345` of the labels
in the family (the labels of CF10: the pivot labels are `b₁, b₄, b₅`).  The family can hold
more triples. -/
def IsElevenCConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₄} ∈ family ∧ {b₁, b₃, b₄} ∈ family ∧ {b₁, b₃, b₅} ∈ family ∧
    {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧ {b₁, b₅, b₆} ∈ family ∧
    {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧ {b₂, b₄, b₅} ∈ family ∧
    {b₂, b₄, b₆} ∈ family ∧ {b₃, b₄, b₅} ∈ family

open ElevenC Pivot Light9 LightAtom TightFour in
/-- **NO CRUX HAS A CONFIGURATION OF THEOREM C11 IN ITS ARGMAX FAMILY (the hand text of SH1 for the
class 97126, the crux form).**  Six distinct labels `b₁, …, b₆` do not have the eleven triples
`124 134 135 136 146 156 235 236 245 246 345` in the argmax family of a crux.  The family can
hold more triples: this is a membership form.

The proof.  If the triple `145` is in the family, the labels `1, 3, 4, 5` are a tight four-set.
The triple `346` gives the tight four-set `1, 3, 4, 6`.  The triple `125` gives the twelve
triples of the class 12.C, and the triple `456` gives the class 12.C at the labels
`4, 3, 6, 5, 1, 2` (`Gtz.SixThreeCrux.false_of_c12_mem_chartArgmaxFamily`).  The triple `123`
gives the four completions of the pair `13`, and the triple `234` gives the four completions
of the pair `24` (`Gtz.SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily`).  If none of the
six triples is in the family, `Gtz.one_le_sum_of_elevenC` gives a weight sum that is not below
one.  But the weight sum of a crux is `1 + 6 v < 1`.  Real-only. -/
theorem SixThreeCrux.false_of_elevenC_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsElevenCConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m124, m134, m135, m136, m146, m156, m235, m236, m245, m246, m345⟩ := hconfig
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  by_cases h145 : ({b₁, b₄, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d13, d14, d15, d34, d35, d45, m134, m135, h145, m345⟩
  by_cases h346 : ({b₃, b₄, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d13, d14, d16, d34, d36, d46, m134, m136, m146, h346⟩
  by_cases h125 : ({b₁, b₂, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_c12_mem_chartArgmaxFamily
      ⟨hinj, m124, h125, m134, m135, m136, m146, m156, m235, m236, m245, m246, m345⟩
  by_cases h456 : ({b₄, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_c12_mem_chartArgmaxFamily (b₁ := b₄) (b₂ := b₃) (b₃ := b₆) (b₄ := b₅)
      (b₅ := b₁) (b₆ := b₂)
      ⟨RungFourteen.injective_of_distinct6 d34.symm d46 d45 d14.symm d24.symm d36 d35 d13.symm
        d23.symm d56.symm d16.symm d26.symm d15.symm d25.symm d12, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.insert_comm]
      exact m345
    · rw [triple_rev]
      exact m134
    · rw [triple_swap]
      exact h456
    · rw [triple_rot']
      exact m146
    · rw [triple_rot']
      exact m246
    · rw [triple_rot']
      exact m245
    · rw [triple_rot]
      exact m124
    · rw [triple_rot']
      exact m136
    · rw [triple_rot']
      exact m236
    · rw [triple_rot']
      exact m135
    · rw [triple_rot']
      exact m235
    · rw [triple_rev]
      exact m156
  by_cases h123 : ({b₁, b₂, b₃} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d13 d12 d14 d15 d16 d23.symm d34 d35 d36 d24 d25 d26
        d45 d46 d56) ?_ m134 m135 m136
    rw [triple_swap]
    exact h123
  by_cases h234 : ({b₂, b₃, b₄} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d24 d12.symm d23 d25 d26 d14.symm d34.symm d45 d46
        d13 d15 d16 d35 d36 d56) ?_ ?_ m245 m246
    · rw [triple_rot']
      exact m124
    · rw [triple_swap]
      exact h234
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
  have h := one_le_sum_of_elevenC
    (a := fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i))
    (s := fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
      + chartObjective (chartPointOfDesign crux.design))
    (hlt b₁) (crux.weight_add_value_pos hdata b₂) (crux.weight_add_value_pos hdata b₆) hpars
    (crux.one_lt_cruxScaledAtom_dot _) (crux.one_lt_cruxScaledAtom_dot _)
    (crux.one_lt_cruxScaledAtom_dot _)
    (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
    (crux.isTightGap_cruxScaledAtom d13 d14 d34 m134)
    (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
    (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136)
    (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146)
    (crux.isTightGap_cruxScaledAtom d15 d16 d56 m156)
    (crux.isTightGap_cruxScaledAtom d23 d25 d35 m235)
    (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
    (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245)
    (crux.isTightGap_cruxScaledAtom d24 d26 d46 m246)
    (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d14 d15 d45 h145)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d45 d46 d56 h456)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d12 d15 d25 h125)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d12 d13 d23 h123)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d34 d36 d46 h346)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d23 d24 d34 h234)
  rw [Fin.sum_univ_six] at h
  have h' : 1 ≤ 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
    rw [← hW]
    exact h
  linarith

/-- A configuration of the class with the mask 97126 in a family of triples of `Fin 6`, in the
labels of the list of the classes (the file `residual_after_l9m2.txt`, line 582): six distinct
labels `c₁, …, c₆` and the eleven triples `124 125 135 136 146 156 235 236 245 246 345` of the
labels in the family. -/
def IsClass97126Configuration (family : Finset (Finset (Fin 6)))
    (c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6) : Prop :=
  Function.Injective ![c₁, c₂, c₃, c₄, c₅, c₆] ∧
    {c₁, c₂, c₄} ∈ family ∧ {c₁, c₂, c₅} ∈ family ∧ {c₁, c₃, c₅} ∈ family ∧
    {c₁, c₃, c₆} ∈ family ∧ {c₁, c₄, c₆} ∈ family ∧ {c₁, c₅, c₆} ∈ family ∧
    {c₂, c₃, c₅} ∈ family ∧ {c₂, c₃, c₆} ∈ family ∧ {c₂, c₄, c₅} ∈ family ∧
    {c₂, c₄, c₆} ∈ family ∧ {c₃, c₄, c₅} ∈ family

open ElevenC Pivot in
/-- The eleven triples of the class 97126 are a configuration of Theorem C11 with the labels
`c₅, c₆, c₂, c₁, c₄, c₃` (the map `1 → 5, 2 → 6, 3 → 2, 4 → 1, 5 → 4, 6 → 3` of the frame of
Theorem C11 to the labels of the class).  The kernel checks each of the eleven images. -/
theorem IsClass97126Configuration.isElevenC {family : Finset (Finset (Fin 6))}
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6} (h : IsClass97126Configuration family c₁ c₂ c₃ c₄ c₅ c₆) :
    IsElevenCConfiguration family c₅ c₆ c₂ c₁ c₄ c₃ := by
  obtain ⟨hinj, m124, m125, m135, m136, m146, m156, m235, m236, m245, m246, m345⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d56 d25.symm d15.symm d45.symm d35.symm d26.symm
    d16.symm d46.symm d36.symm d12.symm d24 d23 d14 d13 d34.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [triple_rot']
    exact m156
  · rw [triple_rev]
    exact m125
  · rw [triple_rot]
    exact m245
  · rw [triple_rot]
    exact m235
  · rw [triple_rot]
    exact m135
  · rw [triple_rev]
    exact m345
  · rw [triple_rot]
    exact m246
  · rw [triple_rot]
    exact m236
  · rw [triple_rot]
    exact m146
  · rw [triple_rot]
    exact m136
  · rw [Finset.insert_comm]
    exact m124

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 97126 IN ITS ARGMAX FAMILY (the hand text of SH1, the
crux form in the labels of the class).**  A membership form: the family can hold more triples.
The complement image of the class 97126 is the class 97126 (the map of the labels
`1 → 3, 2 → 4, 3 → 1, 4 → 2, 5 → 6, 6 → 5`), so the level flip gives no other class. -/
theorem SixThreeCrux.false_of_class97126_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6}
    (hconfig : IsClass97126Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      c₁ c₂ c₃ c₄ c₅ c₆) : False :=
  crux.false_of_elevenC_mem_chartArgmaxFamily hconfig.isElevenC

end Gtz
