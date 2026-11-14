/-
# Theorem E11 in full: the classes 15868 and 12.E (agent LA22)

## What this module does

Agent CF22 (report `cf22_report.txt`, section 2.3) gives Theorem E11 for the class with the
mask 15868 (the class 12.E without its light triple).  The module `Gtz.Wave.ElevenE` has
Theorem Q, the readings (`Gtz.ElevenE.exists_base`) and Theorem E11 after the gauge
(`Gtz.ElevenE.one_lt_sum_of_gauge`).  The canonical gauge was the open statement of that module
(report `la20_report.txt`, 7.4).  This module proves it (`exists_canonical_gauge`), and it has
Theorem E11 with no gauge hypothesis: the pivot form, the form with six labels, the crux form,
and the forms in the labels of the classes 15868 and 12.E.

The type C labels: the pivot atoms `h₁, h₂, h₃`, the light atoms `x₁, x₂, x₃`, the free place
`(h₁, x₃)`.  The tight matching triples are `Tb = h₂ x₁ x₃`, `Td = h₃ x₁ x₃`, `Te = h₂ x₂ x₃`.

## The primary results

* `Gtz.ElevenESix.exists_canonical_gauge`: the canonical gauge of Theorem E11 exists.
* `Gtz.ElevenESix.one_lt_sum_of_elevenE_pivot`: Theorem E11 in the pivot form.
* `Gtz.one_lt_sum_of_elevenE`: Theorem E11 on six vectors.
* `Gtz.SixThreeCrux.false_of_elevenE_mem_chartArgmaxFamily`: no crux has the eleven triples of
  Theorem E11 in its argmax family (a membership form).
* `Gtz.SixThreeCrux.false_of_class15868_mem_chartArgmaxFamily` and
  `Gtz.SixThreeCrux.false_of_class12E_mem_chartArgmaxFamily`: the same in the labels of the
  classes.

## The contents

1. **The step (P2)** (`tau_free_pos`, CF12 3.0 (P2) with the end of CF22 E11.1): the number `τ`
   of the free light atom `x₃` is positive.  If `τ₃ = 0`, the two tight triples `Tb, Td` give
   `κ₂ N(h₁, h₂) + κ₃ N(h₁, h₃) = 0` (two determinants `Gtz.TypeCGauge.det_gap_of_tau_zero`), and
   the combination `κ₂ h₂ + κ₃ h₃` is a twin vector, against the weight of `x₂`
   (`Gtz.TypeCGauge.false_of_twin_light`).
2. **The step (P3)** (`beta_pos`, CF12 3.0 (P3)): `β₁ > 0`.  If `β₁ = 0`, the two tight triples
   `Tb, Te` give `K₁ + K₂ = 0` (two determinants `Gtz.TypeCGauge.det_gap_of_beta_zero`), and a
   combination of `x₁, x₂` has the reading zero at `h₁, h₃, x₃`.  No weight.
3. **The pivot form** (`exists_scales`): the readings, `β₁ > 0`, the three `τ > 0`, and the
   square of the reading at the free place.
4. **The canonical gauge** (`exists_signs`, `exists_canonical_scales`, CF12 3.0 (P4)): scale
   factors with each scaled reading of a pair of one side below `-1`.
5. **The signs of the cross block** (`signs_of_canonical`, CF12 3.1 to 3.3).  The sign lemma
   (`sign_lemma`) for `Td, Tb, Te` gives three entries.  Two twin steps give `c₃₃ = -c₂₃` and
   `c₁₂ = -c₁₁`.  Lemma H4 (`Gtz.ElevenE.fourth_bracket` and
   `Gtz.TypeCGauge.det_matching_gauge`) gives `c₂₃ c₂₂ = -1` from the triple `Tf`.  Two signs
   stay.  The line of the weights (`Gtz.TypeC.frame_line`) and the signs of the weights reject
   three of the four patterns (`signs_of_line`).
6. **The theorem** (`exists_canonical_gauge`, `one_lt_sum_of_elevenE_pivot`,
   `Gtz.one_lt_sum_of_elevenE`) and the crux forms.

## Deviations from the hand text (no error found in the hand text)

* The step (P1) "the pivot atoms are a basis" is not in the Lean text.  The numbers `τ` of
  `x₁, x₂` come from `Gtz.Pivot.TwinBase.tau_pos` (a plane or a basis), `N(h₁, x₃) ≠ 0` in (P2)
  comes from the root step, and the end of (P2) is a common quadric, not four atoms in a plane.
* The two `4 × 4` determinants of (P2) and (P3) are not in the Lean text.  The update of the
  inverse by one atom and the rank-three determinant of the kernel give the two formulas.
* The patterns (a), (b), (c) of CF12 3.3 (v) are one lemma on real numbers (`signs_of_line`)
  with two signs `d, a`.  The pattern (c) is the image of the pattern (a) for the light atoms,
  and the lemma uses `Gtz.ElevenF.gB_neg` two times.
* The statement `exists_canonical_gauge` has two hypotheses more than the statement 7.4 of
  LA20: `h₂ × h₃ ≠ 0` and `x₁ × x₂ ≠ 0`.  It does not have the hypothesis `1 < x₃ ⬝ x₃`.  The
  forms with six labels and the crux forms get the two hypotheses from the linear independence
  of the atom matrices.

## Field status

Real-only: the proofs use the signs of the readings and the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.TypeCGauge
import Gtz.Wave.ElevenE
import Gtz.Wave.ElevenF
import Gtz.Wave.ComplementPatterns
import Gtz.Wave.TwoHubRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace ElevenESix

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The step (P2): the free light atom -/

/-- **THE STEP (P2) OF THEOREM E11 (CF12 3.0 (P2), CF22 E11.1): `τ₃ > 0`.**  The readings are known
(the free place is `(h₁, x₃)`), `τ₁ > 0`, the matching triples `Tb = h₂ x₁ x₃` and
`Td = h₃ x₁ x₃` are tight, the gap of `h₂ h₃ x₁` is positive semidefinite, the weight of `x₂` is
not zero, and no nonzero quadric is zero at the six atoms.  Then `τ₃ > 0`.

The proof.  `τ₃ ≥ 0` because the reading of `h₂, x₃` has the square `β₂ τ₃`.  Let `τ₃ = 0`.
Then the readings of `x₃` with `h₂, h₃` are zero.  In a gauge with `c₂₁ = -1`, `c₃₁ = 1` the two
determinants give `(ν - l₃) k + 2 g = 0` and `(ν + l₂) k + 2 g = 0` with `k ≠ 0`.  So
`l₂ + l₃ = 0`, and `p = κ₂ h₂ + κ₃ h₃` has the reading zero at `h₁, x₁, x₃`.  Real-only. -/
theorem tau_free_pos {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) (hr2 : r2 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (hc23 : h2 ⨯₃ h3 ≠ 0) (b : TwinBase h1 h2 h3 x3 x1 x2 N)
    (hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1))
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (td : IsTightGap (lightTripleGap h3 x1 x3))
    (t231 : (lightTripleGap h2 h3 x1).PosSemidef) : 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3) := by
  rcases lt_trichotomy (-1 - x3 ⬝ᵥ (N *ᵥ x3)) 0 with h | h | h
  · exfalso
    have hp := mul_neg_of_pos_of_neg b.hβ2 h
    rw [← b.q21] at hp
    exact absurd hp (not_lt.mpr (sq_nonneg _))
  · exfalso
    have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm b.hsym p q
    have hX : x3 ⬝ᵥ (N *ᵥ x3) = -1 := by linarith only [h]
    have e2 := b.q21
    have e3 := b.q31
    rw [h, mul_zero] at e2 e3
    have z23 : h2 ⬝ᵥ (N *ᵥ x3) = 0 := pow_eq_zero_iff two_ne_zero |>.mp e2
    have z33 : h3 ⬝ᵥ (N *ᵥ x3) = 0 := pow_eq_zero_iff two_ne_zero |>.mp e3
    -- a gauge of the rows `h₂, h₃` at the column `x₁`
    obtain ⟨κ2, κ3, _, μ1, _, _, hκ2, hκ3, _, hμ1, _, _, c21, _, _, c31, _⟩ :=
      exists_gauge b.hβ2 b.hβ3 b.hβ3 hτ1 hτ1 hτ1 b.q22 b.q22 b.q22 b.q32 b.q32
    have hκ2ne := Frame.ne_zero_of_scale hκ2
    have hκ3ne := Frame.ne_zero_of_scale hκ3
    have hμ1ne := Frame.ne_zero_of_scale hμ1
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = μ1 * (x3 ⬝ᵥ (N *ᵥ x1)) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = x3 ⬝ᵥ (N *ᵥ h1) := ⟨_, rfl⟩
    obtain ⟨l2, hl2⟩ : ∃ l : ℝ, l = κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) := ⟨_, rfl⟩
    obtain ⟨l3, hl3⟩ : ∃ l : ℝ, l = κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = μ1 * (x1 ⬝ᵥ (N *ᵥ h1)) := ⟨_, rfl⟩
    -- the reading of `x₃` with `x₁` is not zero
    have hkne : k ≠ 0 := by
      intro h0
      have hz : x3 ⬝ᵥ (N *ᵥ x1) = 0 := by
        rw [hk] at h0
        exact (mul_eq_zero.mp h0).resolve_left hμ1ne
      have hNx : N *ᵥ x3 = 0 :=
        TypeCGauge.eq_zero_of_orthogonal_psd t231 z23 z33 ((sw x1 x3).trans hz)
      rw [hNx, dotProduct_zero] at hX
      norm_num at hX
    -- the square of `ν` and the two root steps
    have hν2 : ν ^ 2 = 1 - h1 ⬝ᵥ (N *ᵥ h1) := by
      rw [hν, sw x1 h1]
      linear_combination (μ1 * μ1) * b.q12 + (1 - h1 ⬝ᵥ (N *ᵥ h1)) * hμ1
    have hroot3 : ν ^ 2 < l3 ^ 2 := by
      have hpos := mul_pos (mul_self_pos.mpr hκ3ne) (sub_pos.mpr b.root31)
      have e : l3 ^ 2 - ν ^ 2 = κ3 * κ3 * ((h3 ⬝ᵥ (N *ᵥ h1)) ^ 2
          - (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) := by
        rw [hν2, hl3, sw h3 h1]
        linear_combination (1 - h1 ⬝ᵥ (N *ᵥ h1)) * hκ3
      linarith only [hpos, e]
    have hroot2 : ν ^ 2 < l2 ^ 2 := by
      have hpos := mul_pos (mul_self_pos.mpr hκ2ne) (sub_pos.mpr b.root21)
      have e : l2 ^ 2 - ν ^ 2 = κ2 * κ2 * ((h2 ⬝ᵥ (N *ᵥ h1)) ^ 2
          - (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) := by
        rw [hν2, hl2, sw h2 h1]
        linear_combination (1 - h1 ⬝ᵥ (N *ᵥ h1)) * hκ2
      linarith only [hpos, e]
    have hFsym := gap_transpose h1 h2 h3
    -- the triple `Tb`
    have Db := TypeCGauge.det_gap_of_tau_zero b.hFN b.hsym hFsym b.hdet.ne (p := x3) (hj := h3)
      (q := x1) (x := h1) hκ3 hμ1 hX ((sw x3 h3).trans z33) c31 (by norm_num)
    have gDb : lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h3 + atomMatrix x1
        + atomMatrix x3 = lightTripleGap h2 x1 x3 := by
      simp only [lightTripleGap]
      abel
    rw [gDb, tb.2, ← hk, ← hg, ← hl3, ← hν] at Db
    have Eb : k * ((1 - h1 ⬝ᵥ (N *ᵥ h1) - l3 ^ 2) * k + 2 * g * (ν + 1 * l3)) = 0 := by
      have h1' := (mul_eq_zero.mp (neg_eq_zero.mp Db.symm)).resolve_left b.hdet.ne
      exact (mul_eq_zero.mp h1').resolve_left (mul_pos b.hβ3 hτ1).ne'
    -- the triple `Td`
    have Dd := TypeCGauge.det_gap_of_tau_zero b.hFN b.hsym hFsym b.hdet.ne (p := x3) (hj := h2)
      (q := x1) (x := h1) hκ2 hμ1 hX ((sw x3 h2).trans z23) c21 (by norm_num)
    have gDd : lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x1
        + atomMatrix x3 = lightTripleGap h3 x1 x3 := by
      simp only [lightTripleGap]
      abel
    rw [gDd, td.2, ← hk, ← hg, ← hl2, ← hν] at Dd
    have Ed : k * ((1 - h1 ⬝ᵥ (N *ᵥ h1) - l2 ^ 2) * k + 2 * g * (ν + -1 * l2)) = 0 := by
      have h1' := (mul_eq_zero.mp (neg_eq_zero.mp Dd.symm)).resolve_left b.hdet.ne
      exact (mul_eq_zero.mp h1').resolve_left (mul_pos b.hβ2 hτ1).ne'
    -- the two factor forms
    have fb : (ν + l3) * ((ν - l3) * k + 2 * g) = 0 := by
      have h0 := (mul_eq_zero.mp Eb).resolve_left hkne
      linear_combination h0 + k * hν2
    have fd : (ν - l2) * ((ν + l2) * k + 2 * g) = 0 := by
      have h0 := (mul_eq_zero.mp Ed).resolve_left hkne
      linear_combination h0 + k * hν2
    have n3 : ν + l3 ≠ 0 := by
      intro h0
      have e : ν ^ 2 = l3 ^ 2 := by linear_combination (ν - l3) * h0
      linarith only [hroot3, e]
    have n2 : ν - l2 ≠ 0 := by
      intro h0
      have e : ν ^ 2 = l2 ^ 2 := by linear_combination (ν + l2) * h0
      linarith only [hroot2, e]
    have gb := (mul_eq_zero.mp fb).resolve_left n3
    have gd := (mul_eq_zero.mp fd).resolve_left n2
    have hsum : l2 + l3 = 0 := by
      have e : k * (l2 + l3) = 0 := by linear_combination gd - gb
      exact (mul_eq_zero.mp e).resolve_left hkne
    -- the twin vector `κ₂ h₂ + κ₃ h₃`
    refine TypeCGauge.false_of_twin_light b.hFN b.hsym hc23 hpars hr2 hquad (c2 := κ2) (c3 := κ3)
      (Or.inl hκ2ne) ?_ ?_ ?_
    · rw [sw h2 h1, sw h3 h1, ← hl2, ← hl3]
      exact hsum
    · refine mul_left_cancel₀ hμ1ne ?_
      linear_combination c21 + c31
    · rw [z23, z33]
      ring
  · exact h

/-! ## The step (P3): the pivot atom `h₁` -/

/-- **THE STEP (P3) OF THEOREM E11 (CF12 3.0 (P3)): `β₁ > 0`.**  The readings are known (the free
place is `(h₁, x₃)`), the three numbers `τ` are positive, the light atoms `x₁, x₂` are not
parallel, the matching triples `Tb = h₂ x₁ x₃` and `Te = h₂ x₂ x₃` are tight, and the gap of
`h₁ h₃ x₃` is positive semidefinite.  Then `β₁ > 0`.  No weight.

The proof.  `β₁ ≥ 0` because the reading of `h₁, x₁` has the square `β₁ τ₁`.  Let `β₁ = 0`.
Then the readings of `h₁` with `x₁, x₂` are zero.  In a gauge with `c₃₁ = -1`, `c₃₂ = c₃₃ = 1`
the two determinants give `(1 + K₁) l₃ + 2 f = 0` and `(1 - K₂) l₃ + 2 f = 0`.  So
`K₁ + K₂ = 0`, and `μ₁ x₁ + μ₂ x₂` has the reading zero at `h₁, h₃, x₃`.  The gap of `h₁ h₃ x₃`
is positive semidefinite, so the combination is zero.  Real-only. -/
theorem beta_pos {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (b : TwinBase h1 h2 h3 x3 x1 x2 N)
    (hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1)) (hτ2 : 0 < -1 - x2 ⬝ᵥ (N *ᵥ x2))
    (hτ3 : 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3)) (hcx : x1 ⨯₃ x2 ≠ 0)
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (te : IsTightGap (lightTripleGap h2 x2 x3))
    (t133 : (lightTripleGap h1 h3 x3).PosSemidef) : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) := by
  rcases lt_trichotomy (1 - h1 ⬝ᵥ (N *ᵥ h1)) 0 with h | h | h
  · exfalso
    have hp := mul_neg_of_neg_of_pos h hτ1
    rw [← b.q12] at hp
    exact absurd hp (not_lt.mpr (sq_nonneg _))
  · exfalso
    have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm b.hsym p q
    have hN11 : h1 ⬝ᵥ (N *ᵥ h1) = 1 := by linarith only [h]
    have e1 := b.q12
    have e2 := b.q13
    have hroot3 := b.root31
    rw [h, zero_mul] at e1 e2
    rw [h, mul_zero] at hroot3
    have z11 : h1 ⬝ᵥ (N *ᵥ x1) = 0 := pow_eq_zero_iff two_ne_zero |>.mp e1
    have z12 : h1 ⬝ᵥ (N *ᵥ x2) = 0 := pow_eq_zero_iff two_ne_zero |>.mp e2
    have a3ne : h1 ⬝ᵥ (N *ᵥ h3) ≠ 0 := by
      intro h0
      rw [sw h3 h1, h0] at hroot3
      norm_num at hroot3
    -- a gauge of the row `h₃`
    obtain ⟨κ3, _, _, μ1, μ2, μ3, hκ3, _, _, hμ1, hμ2, hμ3, c31, c32, c33, _, _⟩ :=
      exists_gauge b.hβ3 b.hβ3 b.hβ3 hτ1 hτ2 hτ3 b.q32 b.q33 b.q31 b.q32 b.q32
    have hκ3ne := Frame.ne_zero_of_scale hκ3
    have hμ1ne := Frame.ne_zero_of_scale hμ1
    have hμ2ne := Frame.ne_zero_of_scale hμ2
    have hμ3ne := Frame.ne_zero_of_scale hμ3
    obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = μ3 * μ1 * (x3 ⬝ᵥ (N *ᵥ x1)) := ⟨_, rfl⟩
    obtain ⟨K2, hK2⟩ : ∃ K : ℝ, K = μ3 * μ2 * (x3 ⬝ᵥ (N *ᵥ x2)) := ⟨_, rfl⟩
    obtain ⟨l3, hl3⟩ : ∃ l : ℝ, l = κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : ℝ, f = μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) := ⟨_, rfl⟩
    have hl3ne : l3 ≠ 0 := by
      rw [hl3]
      exact mul_ne_zero hκ3ne a3ne
    have hK1sq : 1 < K1 ^ 2 := by
      have rev : x3 ⬝ᵥ (N *ᵥ x3) * (x1 ⬝ᵥ (N *ᵥ x1)) ≤ (x3 ⬝ᵥ (N *ᵥ x1)) ^ 2 := by
        rw [sw x3 x1, mul_comm]
        exact b.rev21
      rw [hK1]
      exact one_lt_sq_scaled hμ3 hμ1 hμ3ne hμ1ne (prod_lt_of_rev rfl rfl hτ3 hτ1 rev)
    have hK2sq : 1 < K2 ^ 2 := by
      have rev : x3 ⬝ᵥ (N *ᵥ x3) * (x2 ⬝ᵥ (N *ᵥ x2)) ≤ (x3 ⬝ᵥ (N *ᵥ x2)) ^ 2 := by
        rw [sw x3 x2, mul_comm]
        exact b.rev31
      rw [hK2]
      exact one_lt_sq_scaled hμ3 hμ2 hμ3ne hμ2ne (prod_lt_of_rev rfl rfl hτ3 hτ2 rev)
    have hFsym := gap_transpose h1 h2 h3
    -- the triple `Tb`
    have Db := TypeCGauge.det_gap_of_beta_zero b.hFN b.hsym hFsym b.hdet.ne (p := h1) (hj := h3)
      (x := x3) (y := x1) hκ3 hμ3 hμ1 hN11 z11 c33 c31 (by norm_num)
    have gDb : lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h3 + atomMatrix x3
        + atomMatrix x1 = lightTripleGap h2 x1 x3 := by
      simp only [lightTripleGap]
      abel
    rw [gDb, tb.2, ← hl3, ← hf, ← hK1] at Db
    have Eb : l3 * ((1 - K1 ^ 2) * l3 + 2 * f * (1 + -1 * K1)) = 0 := by
      have h1' := (mul_eq_zero.mp (neg_eq_zero.mp Db.symm)).resolve_left b.hdet.ne
      exact (mul_eq_zero.mp h1').resolve_left (mul_pos (mul_pos hτ1 b.hβ3) hτ3).ne'
    -- the triple `Te`
    have De := TypeCGauge.det_gap_of_beta_zero b.hFN b.hsym hFsym b.hdet.ne (p := h1) (hj := h3)
      (x := x3) (y := x2) hκ3 hμ3 hμ2 hN11 z12 c33 c32 (by norm_num)
    have gDe : lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h3 + atomMatrix x3
        + atomMatrix x2 = lightTripleGap h2 x2 x3 := by
      simp only [lightTripleGap]
      abel
    rw [gDe, te.2, ← hl3, ← hf, ← hK2] at De
    have Ee : l3 * ((1 - K2 ^ 2) * l3 + 2 * f * (1 + 1 * K2)) = 0 := by
      have h1' := (mul_eq_zero.mp (neg_eq_zero.mp De.symm)).resolve_left b.hdet.ne
      exact (mul_eq_zero.mp h1').resolve_left (mul_pos (mul_pos hτ2 b.hβ3) hτ3).ne'
    -- the two factor forms
    have n1 : 1 - K1 ≠ 0 := by
      intro h0
      have e : K1 ^ 2 = 1 := by linear_combination (-(1 + K1)) * h0
      linarith only [hK1sq, e]
    have n2 : 1 + K2 ≠ 0 := by
      intro h0
      have e : K2 ^ 2 = 1 := by linear_combination (K2 - 1) * h0
      linarith only [hK2sq, e]
    have fb : (1 - K1) * ((1 + K1) * l3 + 2 * f) = 0 := by
      have h0 := (mul_eq_zero.mp Eb).resolve_left hl3ne
      linear_combination h0
    have fe : (1 + K2) * ((1 - K2) * l3 + 2 * f) = 0 := by
      have h0 := (mul_eq_zero.mp Ee).resolve_left hl3ne
      linear_combination h0
    have gb := (mul_eq_zero.mp fb).resolve_left n1
    have ge := (mul_eq_zero.mp fe).resolve_left n2
    have hsum : K1 + K2 = 0 := by
      have e : l3 * (K1 + K2) = 0 := by linear_combination gb - ge
      exact (mul_eq_zero.mp e).resolve_left hl3ne
    -- the combination `μ₁ x₁ + μ₂ x₂`
    have hcomb : ∀ p : Fin 3 → ℝ, p ⬝ᵥ (N *ᵥ (μ1 • x1 + μ2 • x2))
        = μ1 * (p ⬝ᵥ (N *ᵥ x1)) + μ2 * (p ⬝ᵥ (N *ᵥ x2)) := fun p => by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hNq : N *ᵥ (μ1 • x1 + μ2 • x2) = 0 := by
      refine TypeCGauge.eq_zero_of_orthogonal_psd t133 ?_ ?_ ?_
      · rw [hcomb, z11, z12]
        ring
      · rw [hcomb]
        refine mul_left_cancel₀ hκ3ne ?_
        linear_combination c31 + c32
      · rw [hcomb]
        refine mul_left_cancel₀ hμ3ne ?_
        rw [hK1, hK2] at hsum
        linear_combination hsum
    have hq0 : μ1 • x1 + μ2 • x2 = 0 := by
      have h' := congrArg (fun v => lightTripleGap h1 h2 h3 *ᵥ v) hNq
      simp only [mulVec_mulVec, b.hFN, one_mulVec, mulVec_zero] at h'
      exact h'
    exact hμ1ne (comb_eq_zero_of_cross_ne hcx hq0).1
  · exact h

/-! ## The pivot form of Theorem E11 -/

/-- **THE PIVOT FORM OF THEOREM E11 (CF22, step E11.1, the steps (P0), (P2), (P3)).**  Three pivot
atoms `h₁, h₂, h₃` and three light atoms `x₁, x₂, x₃` have a Parseval identity with a weight
`r₂ ≠ 0` of `x₂`, and no nonzero quadric is zero at the six atoms.  The eight triples of two
pivot atoms and one light atom other than `h₂ h₃ x₃` are tight, the matching triples
`Tb = h₂ x₁ x₃`, `Td = h₃ x₁ x₃`, `Te = h₂ x₂ x₃` are tight, and the gaps of `h₁ h₂ h₃` and
`h₂ h₃ x₃` are not positive semidefinite.  Then the inverse `N` of the gap of the pivot atoms
has the readings of `Gtz.Pivot.TwinBase` with the free place `(h₁, x₃)`, each number `β` and
each number `τ` is positive, and the reading at the free place has a square above `β₁ τ₃`.

This is the part of the open statement `exists_canonical_gauge` of LA20 before the signs of
the cross block.  Real-only. -/
theorem exists_scales {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) (hr2 : r2 ≠ 0)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx1 : 1 < x1 ⬝ᵥ x1) (hx2 : 1 < x2 ⬝ᵥ x2)
    (hc23 : h2 ⨯₃ h3 ≠ 0) (hcx : x1 ⨯₃ x2 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t131 : IsTightGap (lightTripleGap h1 h3 x1))
    (t132 : IsTightGap (lightTripleGap h1 h3 x2)) (t133 : IsTightGap (lightTripleGap h1 h3 x3))
    (t231 : IsTightGap (lightTripleGap h2 h3 x1)) (t232 : IsTightGap (lightTripleGap h2 h3 x2))
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (td : IsTightGap (lightTripleGap h3 x1 x3))
    (te : IsTightGap (lightTripleGap h2 x2 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hfree : ¬ (lightTripleGap h2 h3 x3).PosSemidef) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ, TwinBase h1 h2 h3 x3 x1 x2 N
      ∧ 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) ∧ 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1) ∧ 0 < -1 - x2 ⬝ᵥ (N *ᵥ x2)
      ∧ 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3)
      ∧ (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) < (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 := by
  obtain ⟨N, b⟩ := ElevenE.exists_base hh1 hh2 hh3 t121 t122 t123 t131 t132 t133 t231 t232 tb td
    hH
  obtain ⟨hτ1, hτ2⟩ := b.tau_pos hc23 hx1 hx2
  have hτ3 := tau_free_pos hpars hr2 hquad hc23 b hτ1 tb td t231.1
  have hβ1 := beta_pos b hτ1 hτ2 hτ3 hcx tb te t133.1
  exact ⟨N, b, hβ1, hτ1, hτ2, hτ3, TypeCGauge.free_sq_lt b t123 t133 t231 hfree⟩

/-! ## The signs of the cross block: the tools on real numbers -/

/-- A number with the square one is `1` or `-1`. -/
theorem sign_cases {a : ℝ} (h : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  have e : (a - 1) * (a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h' | h'
  · left
    linarith only [h']
  · right
    linarith only [h']

/-- **The signs of the canonical gauge (CF12 3.0 (P4)).**  Three numbers with a negative product
have sign changes `s₁, s₂, s₃` that make the product of each pair negative. -/
theorem exists_signs {a b c : ℝ} (h : a * b * c < 0) :
    ∃ s1 s2 s3 : ℝ, s1 ^ 2 = 1 ∧ s2 ^ 2 = 1 ∧ s3 ^ 2 = 1 ∧ s1 * s2 * a < 0 ∧ s1 * s3 * b < 0
      ∧ s2 * s3 * c < 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · have hc : c < 0 := by
      by_contra hc
      rw [not_lt] at hc
      have h1 := mul_nonneg (mul_pos_of_neg_of_neg ha' hb').le hc
      linarith only [h, h1]
    exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by linarith only [ha'],
      by linarith only [hb'], by linarith only [hc]⟩
  · have hc : 0 < c := by
      by_contra hc
      rw [not_lt] at hc
      have h1 := mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_neg_of_pos ha' hb').le hc
      linarith only [h, h1]
    exact ⟨1, 1, -1, by norm_num, by norm_num, by norm_num, by linarith only [ha'],
      by linarith only [hb'], by linarith only [hc]⟩
  · have hc : 0 < c := by
      by_contra hc
      rw [not_lt] at hc
      have h1 := mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_pos_of_neg ha' hb').le hc
      linarith only [h, h1]
    exact ⟨1, -1, 1, by norm_num, by norm_num, by norm_num, by linarith only [ha'],
      by linarith only [hb'], by linarith only [hc]⟩
  · have hc : c < 0 := by
      by_contra hc
      rw [not_lt] at hc
      have h1 := mul_nonneg (mul_pos ha' hb').le hc
      linarith only [h, h1]
    exact ⟨-1, 1, 1, by norm_num, by norm_num, by norm_num, by linarith only [ha'],
      by linarith only [hb'], by linarith only [hc]⟩

/-- **THE SIGN LEMMA (CF12 3.2).**  In the canonical gauge (`P, Q > 1`) a tight matching triple
with the signs `a = p q`, `b = p r` and the free entry `u = p s`, `u² > 1`, has
`(1 + a Q) (1 + b P) = 2 (1 + a b u)`.  Then `u > 1`: the free entry has the sign of the entry
opposite to it. -/
theorem sign_lemma {a b u P Q : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hP : 1 < P) (hQ : 1 < Q)
    (hu : 1 < u ^ 2) (h : (1 + a * Q) * (1 + b * P) = 2 * (1 + a * b * u)) : 1 < u := by
  rcases TenK.sq_cases hu with hu' | hu'
  · exfalso
    rcases sign_cases ha with rfl | rfl <;> rcases sign_cases hb with rfl | rfl
    · have h1 := mul_pos (by linarith only [hQ] : (0 : ℝ) < 1 + Q)
        (by linarith only [hP] : (0 : ℝ) < 1 + P)
      linarith only [h, h1, hu']
    · have h1 := mul_pos (by linarith only [hQ] : (0 : ℝ) < 1 + Q)
        (by linarith only [hP] : (0 : ℝ) < P - 1)
      linarith only [h, h1, hu']
    · have h1 := mul_pos (by linarith only [hQ] : (0 : ℝ) < Q - 1)
        (by linarith only [hP] : (0 : ℝ) < 1 + P)
      linarith only [h, h1, hu']
    · have h1 := mul_pos (by linarith only [hQ] : (0 : ℝ) < Q - 1)
        (by linarith only [hP] : (0 : ℝ) < P - 1)
      linarith only [h, h1, hu']
  · exact hu'

/-- **The number `a₂` of the generator is negative in the region (b) of Theorem E11 (CF12 3.3
(v) (b)).**  The half entries are `A₂ = -1 - a`, `B₂ = -1 - b`, `B₃ = d` with `a, b, d > 0`, and
the relations of `Tb` and `Te` hold.  Then `a · a₂ = -2 (a sum of positive terms)`. -/
theorem gB_neg_b {P2 Q1 Q2 Q3 m : ℝ} (hP2 : P2 < -1) (hQ2 : Q2 < -1) (hQ3 : 1 < Q3)
    (hb : (P2 - 1) * (Q2 - 1) = 4 * m) (he : (Q1 - 1) * (P2 + 1) = 4 * (m - 1)) :
    TypeC.gB P2 Q1 Q2 Q3 m < 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, P2 = -1 - 2 * a := ⟨-(P2 + 1) / 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℝ, Q2 = -1 - 2 * b := ⟨-(Q2 + 1) / 2, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, Q1 = -1 - 2 * c := ⟨-(Q1 + 1) / 2, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℝ, Q3 = 1 + 2 * d := ⟨(Q3 - 1) / 2, by ring⟩
  have ha : 0 < a := by linarith only [hP2]
  have hb0 : 0 < b := by linarith only [hQ2]
  have hd : 0 < d := by linarith only [hQ3]
  have em : m = (1 + a) * (1 + b) := by linear_combination (-1 / 4 : ℝ) * hb
  subst em
  have hE : a * c = b * (1 + a) := by linear_combination he / 4
  have key : a * TypeC.gB (-1 - 2 * a) (-1 - 2 * c) (-1 - 2 * b) (1 + 2 * d) ((1 + a) * (1 + b))
      = -(2 * (d * (2 * a * b + 2 * b ^ 2 + 2 * a ^ 2 * b + 6 * a * b ^ 2 + 4 * a ^ 2 * b ^ 2)
        + b * (2 * a + 2 * a ^ 2 + 2 * b + 6 * a * b + 4 * a ^ 2 * b))) := by
    unfold TypeC.gB
    linear_combination (2 * ((d - b) * (2 + 4 * a)
      + (1 + a) * (1 + b) * (1 - (1 + 2 * a) * (1 + 2 * d)))) * hE
  have hpos : 0 < 2 * (d * (2 * a * b + 2 * b ^ 2 + 2 * a ^ 2 * b + 6 * a * b ^ 2
      + 4 * a ^ 2 * b ^ 2) + b * (2 * a + 2 * a ^ 2 + 2 * b + 6 * a * b + 4 * a ^ 2 * b)) := by
    positivity
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := mul_nonneg ha.le hcon
  linarith only [key, hpos, h1]

/-- The relation (G-12) of one side of the line of the type C, with no division:
`a₁ θ₂ = a₂ θ₁`. -/
theorem halfLine_two {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3 : ℝ}
    (h : TypeC.HalfLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3) :
    (Q2 + Q3) * (P1 * Q1 - 1) * θ2 = TypeC.gB P2 Q1 Q2 Q3 m * θ1 := by
  unfold TypeC.gB
  linear_combination ((Q1 + Q3) * h.r12a - (Q2 + Q3) * h.r12b) / 2

/-- The relation (G-13) of one side of the line of the type C, with no division:
`a₁ θ₃ = a₃ θ₁`. -/
theorem halfLine_three {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3 : ℝ}
    (h : TypeC.HalfLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3) :
    (Q2 + Q3) * (P1 * Q1 - 1) * θ3 = m * (Q1 + Q2) * (P3 * Q3 - 1) * θ1 := by
  linear_combination (-((Q1 + Q2) * h.r13a + (Q2 + Q3) * h.r13b)) / 2

/-- **THE THREE PATTERNS (a), (b), (c) OF THEOREM E11 ARE NOT POSSIBLE (CF12 3.3 (v)).**  In the
canonical gauge (`Pₖ, Qₖ > 1`, the free entry `e > 1`) the cross block is
`[[d, -d, e], [1, -1, a], [1, 1, -a]]` with two signs `d, a`.  The sign changes `κ₁ → -d κ₁`,
`μ₃ → a μ₃` give the cross block of the type C, with the entries `P₁, -d P₂, -d P₃` and
`a Q₁, a Q₂, Q₃` and `m = (1 - d a e) / 2`.  The numbers `θ` are on the line of the weights,
with the signs of a configuration, and the relations of `Td, Tb, Te` hold.  Then `d = -1` and
`a = 1`: the canonical gauge has the cross block of the type C.

The proof.  `d = a = 1` (the pattern (a)): `a₁ > 0 > a₂` (`Gtz.ElevenF.gB_neg`), against
`θ(h₁), θ(h₂) > 0`.  `d = 1, a = -1` (the pattern (b)): `a₃ > 0 > a₂` (`gB_neg_b`), against
`θ(h₁), θ(h₂), θ(h₃) > 0`.  `d = a = -1` (the pattern (c)): the image of (a) for the light
atoms, against `θ(x₂), θ(x₃) < 0`. -/
theorem signs_of_line {P1 P2 P3 Q1 Q2 Q3 e d a θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (h : TypeC.IsLine P1 (-(d * P2)) (-(d * P3)) (a * Q1) (a * Q2) Q3 ((1 - d * a * e) / 2)
      θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6)
    (hd : d ^ 2 = 1) (ha : a ^ 2 = 1) (hP1 : 1 < P1) (hP2 : 1 < P2) (hP3 : 1 < P3)
    (hQ1 : 1 < Q1) (hQ2 : 1 < Q2) (hQ3 : 1 < Q3) (he : 1 < e)
    (hθ1 : 0 < θ1) (hθ2 : 0 < θ2) (hθ3 : 0 < θ3) (hθ5 : θ5 < 0) (hθ6 : θ6 < 0)
    (Rd : (1 + a * Q2) * (1 + d * P3) = 2 * (1 + a * d * e))
    (Rb : (1 - a * Q2) * (1 + d * P2) = 2 * (1 - a * d * e))
    (Re : (1 - a * Q1) * (1 - d * P2) = 2 * (1 + a * d * e)) : d = -1 ∧ a = 1 := by
  rcases sign_cases hd with rfl | rfl <;> rcases sign_cases ha with rfl | rfl
  · -- the pattern (a)
    exfalso
    have hQ12 : 1 * Q2 < 1 * Q1 := by
      have e1 : P2 * (Q1 - Q2) = 2 + Q1 + Q2 := by linear_combination Rb + Re
      have h1 : 0 < P2 * (Q1 - Q2) := by
        rw [e1]
        linarith only [hQ1, hQ2]
      have h2 := (mul_pos_iff_of_pos_left (by linarith only [hP2] : (0 : ℝ) < P2)).mp h1
      linarith only [h2]
    have hg := ElevenF.gB_neg (P2 := -(1 * P2)) (Q1 := 1 * Q1) (Q2 := 1 * Q2) (Q3 := Q3)
      (m := (1 - 1 * 1 * e) / 2) (by linarith only [hP2]) (by linarith only [hQ2]) hQ3 hQ12
      (by linear_combination Rb)
    have I1 := halfLine_two h.heavy
    have hpq := mul_pos (sub_pos.mpr hP1) (sub_pos.mpr hQ1)
    have ha1 : 0 < (1 * Q2 + Q3) * (P1 * (1 * Q1) - 1) :=
      mul_pos (by linarith only [hQ2, hQ3]) (by linarith only [hpq, hP1, hQ1])
    have hl := mul_pos ha1 hθ2
    have hr := mul_neg_of_neg_of_pos hg hθ1
    linarith only [I1, hl, hr]
  · -- the pattern (b)
    exfalso
    have hg := gB_neg_b (P2 := -(1 * P2)) (Q1 := -1 * Q1) (Q2 := -1 * Q2) (Q3 := Q3)
      (m := (1 - 1 * -1 * e) / 2) (by linarith only [hP2]) (by linarith only [hQ2]) hQ3
      (by linear_combination Rb) (by linear_combination (-1 : ℝ) * Re)
    have I1 := halfLine_two h.heavy
    have I2 := halfLine_three h.heavy
    have hm : 0 < (1 - 1 * -1 * e) / 2 := by linarith only [he]
    have hq : -1 * Q1 + -1 * Q2 < 0 := by linarith only [hQ1, hQ2]
    have hpq := mul_pos (by linarith only [hP3] : (0 : ℝ) < P3)
      (by linarith only [hQ3] : (0 : ℝ) < Q3)
    have hg3 : -(1 * P3) * Q3 - 1 < 0 := by linarith only [hpq]
    have ha3 : 0 < (1 - 1 * -1 * e) / 2 * (-1 * Q1 + -1 * Q2) * (-(1 * P3) * Q3 - 1) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hm hq) hg3
    have hr2 := mul_pos ha3 hθ1
    have ha1 : 0 < (-1 * Q2 + Q3) * (P1 * (-1 * Q1) - 1) := by
      by_contra hc
      rw [not_lt] at hc
      have h1 := mul_nonpos_of_nonpos_of_nonneg hc hθ3.le
      linarith only [I2, h1, hr2]
    have hl := mul_pos ha1 hθ2
    have hr := mul_neg_of_neg_of_pos hg hθ1
    linarith only [I1, hl, hr]
  · exact ⟨rfl, rfl⟩
  · -- the pattern (c)
    exfalso
    have hP23 : -(-1 * P2) < -(-1 * P3) := by
      have e1 : Q2 * (P3 - P2) = 2 + P2 + P3 := by linear_combination Rd + Rb
      have h1 : 0 < Q2 * (P3 - P2) := by
        rw [e1]
        linarith only [hP2, hP3]
      have h2 := (mul_pos_iff_of_pos_left (by linarith only [hQ2] : (0 : ℝ) < Q2)).mp h1
      linarith only [h2]
    have hg := ElevenF.gB_neg (P2 := -1 * Q2) (Q1 := -(-1 * P3)) (Q2 := -(-1 * P2)) (Q3 := P1)
      (m := (1 - -1 * -1 * e) / 2) (by linarith only [hQ2]) (by linarith only [hP2]) hP1 hP23
      (by linear_combination Rb)
    have I1 := halfLine_two h.light
    have hpq := mul_pos (sub_pos.mpr hQ3) (sub_pos.mpr hP3)
    have ha1 : 0 < (-(-1 * P2) + P1) * (Q3 * -(-1 * P3) - 1) :=
      mul_pos (by linarith only [hP1, hP2]) (by linarith only [hpq, hP3, hQ3])
    have hl := mul_neg_of_pos_of_neg ha1 hθ5
    have hr := mul_pos_of_neg_of_neg hg hθ6
    linarith only [I1, hl, hr]

/-! ## The canonical gauge -/

/-- **THE CANONICAL GAUGE EXISTS (CF12 3.0 (P4)).**  The readings are known, and each number `β`
and each number `τ` is positive.  Then scale factors exist with each scaled reading of a pair
of one side below `-1`.

The proof.  The triangle rule of the pivot atoms (`Gtz.TenK.heavy_triangle`, no weight) and
the cone step of the light atoms (`Gtz.Light9.light_cone`) give two negative products of three
readings, and `exists_signs` gives the sign changes.  The root steps give the squares above
one. -/
theorem exists_canonical_scales {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (b : TwinBase h1 h2 h3 x3 x1 x2 N) (hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1))
    (hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1)) (hτ2 : 0 < -1 - x2 ⬝ᵥ (N *ᵥ x2))
    (hτ3 : 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3)) :
    ∃ κ1 κ2 κ3 μ1 μ2 μ3 : ℝ, κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1
      ∧ κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1 ∧ κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1
      ∧ μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1 ∧ μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1
      ∧ μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1
      ∧ κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) < -1 ∧ κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) < -1
      ∧ κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) < -1 ∧ μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) < -1
      ∧ μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) < -1 ∧ μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) < -1 := by
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm b.hsym p q
  obtain ⟨k2, k1, k3, m1, m2, m3, hk2, hk1, hk3, hm1, hm2, hm3, -, -, -, -, -⟩ :=
    exists_gauge b.hβ2 hβ1 b.hβ3 hτ1 hτ2 hτ3 b.q22 b.q23 b.q21 b.q12 b.q32
  have hk1ne := Frame.ne_zero_of_scale hk1
  have hk2ne := Frame.ne_zero_of_scale hk2
  have hk3ne := Frame.ne_zero_of_scale hk3
  have hm1ne := Frame.ne_zero_of_scale hm1
  have hm2ne := Frame.ne_zero_of_scale hm2
  have hm3ne := Frame.ne_zero_of_scale hm3
  -- the triangle rule of the pivot atoms
  have hTR := TenK.heavy_triangle b.hFN b.hsym b.hdet (g1 := h2) (g2 := h3) (g3 := h1)
    (by simp only [lightTripleGap]; abel) b.hβ2 b.hβ3 hβ1 b.root23 b.root21 b.root31
  rw [sw h2 h1, sw h3 h1] at hTR
  have hprodH : (k1 * k2 * (h1 ⬝ᵥ (N *ᵥ h2))) * (k1 * k3 * (h1 ⬝ᵥ (N *ᵥ h3)))
      * (k2 * k3 * (h2 ⬝ᵥ (N *ᵥ h3))) < 0 := by
    have e : (k1 * k2 * (h1 ⬝ᵥ (N *ᵥ h2))) * (k1 * k3 * (h1 ⬝ᵥ (N *ᵥ h3)))
        * (k2 * k3 * (h2 ⬝ᵥ (N *ᵥ h3))) = (k1 * k2 * k3) * (k1 * k2 * k3)
        * (h2 ⬝ᵥ (N *ᵥ h3) * (h1 ⬝ᵥ (N *ᵥ h2)) * (h1 ⬝ᵥ (N *ᵥ h3))) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg
      (mul_self_pos.mpr (mul_ne_zero (mul_ne_zero hk1ne hk2ne) hk3ne)) hTR
  obtain ⟨s1, s2, s3, hs1, hs2, hs3, n12, n13, n23⟩ := exists_signs hprodH
  -- the cone step of the light atoms
  have hdetN : N.det < 0 := by
    have h := congrArg Matrix.det b.hFN
    rw [det_mul, det_one] at h
    by_contra hc
    rw [not_lt] at hc
    linarith only [h, mul_nonneg (neg_nonneg.mpr b.hdet.le) hc]
  have hcone := light_cone b.hsym hdetN (y1 := x1) (y2 := x2) (y3 := x3)
    (by linarith only [hτ1]) (by linarith only [hτ2]) (by linarith only [hτ3]) b.rev23 b.rev21
    b.rev31
  have hprodX : (m1 * m2 * (x1 ⬝ᵥ (N *ᵥ x2))) * (m1 * m3 * (x1 ⬝ᵥ (N *ᵥ x3)))
      * (m2 * m3 * (x2 ⬝ᵥ (N *ᵥ x3))) < 0 := by
    have e : (m1 * m2 * (x1 ⬝ᵥ (N *ᵥ x2))) * (m1 * m3 * (x1 ⬝ᵥ (N *ᵥ x3)))
        * (m2 * m3 * (x2 ⬝ᵥ (N *ᵥ x3))) = (m1 * m2 * m3) * (m1 * m2 * m3)
        * (x1 ⬝ᵥ (N *ᵥ x2) * (x1 ⬝ᵥ (N *ᵥ x3)) * (x2 ⬝ᵥ (N *ᵥ x3))) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg
      (mul_self_pos.mpr (mul_ne_zero (mul_ne_zero hm1ne hm2ne) hm3ne)) hcone
  obtain ⟨t1, t2, t3, ht1, ht2, ht3, y12, y13, y23⟩ := exists_signs hprodX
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
  have r13 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2 := by
    rw [sw h1 h3, mul_comm]
    exact b.root31
  have r12 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2 := by
    rw [sw h1 h2, mul_comm]
    exact b.root21
  refine ⟨s1 * k1, s2 * k2, s3 * k3, t1 * m1, t2 * m2, t3 * m3, hκ1, hκ2, hκ3, hμ1, hμ2, hμ3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hκ2 hκ3 (Frame.ne_zero_of_scale hκ2)
      (Frame.ne_zero_of_scale hκ3) b.root23) ?_
    linarith only [n23]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hκ1 hκ3 (Frame.ne_zero_of_scale hκ1)
      (Frame.ne_zero_of_scale hκ3) r13) ?_
    linarith only [n13]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hκ1 hκ2 (Frame.ne_zero_of_scale hκ1)
      (Frame.ne_zero_of_scale hκ2) r12) ?_
    linarith only [n12]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hμ2 hμ3 (Frame.ne_zero_of_scale hμ2)
      (Frame.ne_zero_of_scale hμ3) (prod_lt_of_rev rfl rfl hτ2 hτ3 b.rev31)) ?_
    linarith only [y23]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hμ1 hμ3 (Frame.ne_zero_of_scale hμ1)
      (Frame.ne_zero_of_scale hμ3) (prod_lt_of_rev rfl rfl hτ1 hτ3 b.rev21)) ?_
    linarith only [y13]
  · refine lt_neg_one_of_sq (one_lt_sq_scaled hμ1 hμ2 (Frame.ne_zero_of_scale hμ1)
      (Frame.ne_zero_of_scale hμ2) (prod_lt_of_rev rfl rfl hτ1 hτ2 b.rev23)) ?_
    linarith only [y12]

/-! ## The signs of the cross block in the canonical gauge -/

/-- A number with the square one is not zero. -/
theorem ne_zero_of_sq_one {a : ℝ} (h : a ^ 2 = 1) : a ≠ 0 := by
  rintro rfl
  norm_num at h

/-- A number below `-1` has a square above one. -/
theorem one_lt_sq_of_lt_neg_one {x : ℝ} (h : x < -1) : 1 < x ^ 2 := by
  have h1 := mul_pos (by linarith only [h] : (0 : ℝ) < -x - 1)
    (by linarith only [h] : (0 : ℝ) < -x + 1)
  linarith only [h1]

/-- **The sign lemma for one entry (CF12 3.2).**  A tight matching triple in the canonical gauge
with the signs `p, q, r` and the free entry `e > 1`: the entry `p` opposite to the free entry
is `1`. -/
theorem one_of_matching {p q r e P Q : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) (hr : r ^ 2 = 1)
    (hP : 1 < P) (hQ : 1 < Q) (he : 1 < e)
    (h : (1 + p * q * Q) * (1 + p * r * P) = 2 * (1 + p * q * r * e)) : p = 1 := by
  have he2 : 1 < e ^ 2 := by
    have h1 := mul_pos (by linarith only [he] : (0 : ℝ) < e - 1)
      (by linarith only [he] : (0 : ℝ) < e + 1)
    linarith only [h1]
  have u1 := sign_lemma (a := p * q) (b := p * r) (u := p * e)
    (by linear_combination (q ^ 2) * hp + hq) (by linear_combination (r ^ 2) * hp + hr) hP hQ
    (by
      have e1 : (p * e) ^ 2 = e ^ 2 := by linear_combination (e ^ 2) * hp
      rw [e1]
      exact he2)
    (by linear_combination h - (2 * p * q * r * e) * hp)
  rcases sign_cases hp with h' | h'
  · exact h'
  · exfalso
    rw [h'] at u1
    linarith only [u1, he]

/-- **THE CROSS BLOCK OF THE CANONICAL GAUGE IS THE TYPE C (CF22, steps E11.2 to E11.4, CF12 3.2
and 3.3).**  The six atoms have a Parseval identity with the weights `s₁, s₂, s₃ < 1` and
`r₂, r₃ > 0`, no nonzero quadric is zero at the six atoms, and the readings are known.  The
scale factors are a canonical gauge: each scaled reading of a pair of one side is below `-1`,
and the scaled reading at the free place is above one.  The matching triples `Tb, Td, Te` are
tight, the gap of `h₁ h₃ x₃` is positive semidefinite, and the gap of `Tf = h₃ x₂ x₃` has a
negative determinant.  Then the cross block is `[[-1, 1, e], [1, -1, 1], [1, 1, -1]]`.

The proof.  (1) The sign lemma for `Td, Tb, Te`: the readings of `(h₂, x₁)`, `(h₃, x₁)`,
`(h₃, x₂)` are `1`.  (2) The readings of `(h₃, x₃)` and `(h₂, x₃)` are opposite: if not, `Td`
and `Tb` give `P₃ = P₂`, and `κ₂ h₂ - κ₃ h₃` is a twin vector (the weight of `x₂`).  (3) The
readings of `(h₁, x₂)` and `(h₁, x₁)` are opposite: if not, `Tb` and `Te` give `Q₂ = Q₁`, and
`μ₁ x₁ - μ₂ x₂` has the reading zero at `h₁, h₃, x₃`.  (4) The reading of `(h₂, x₂)` is `-1`:
if not, Lemma H4 (`Gtz.ElevenE.fourth_bracket`) makes the determinant of `Tf` zero.  (5) The
two remaining signs: `signs_of_line` (the patterns (a), (b), (c) of CF12 3.3 (v)).
Real-only. -/
theorem signs_of_canonical {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hs2 : s2 < 1) (hs3 : s3 < 1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (hc23 : h2 ⨯₃ h3 ≠ 0) (hcx : x1 ⨯₃ x2 ≠ 0) (b : TwinBase h1 h2 h3 x3 x1 x2 N)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (hl1 : κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) < -1) (hl2 : κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) < -1)
    (hl3 : κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) < -1) (hk1 : μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) < -1)
    (hk2 : μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) < -1) (hk3 : μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) < -1)
    (he : 1 < κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)))
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (td : IsTightGap (lightTripleGap h3 x1 x3))
    (te : IsTightGap (lightTripleGap h2 x2 x3)) (t133 : (lightTripleGap h1 h3 x3).PosSemidef)
    (hTf : (lightTripleGap h3 x2 x3).det < 0) :
    κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1 ∧ κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1
      ∧ κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1 ∧ κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1
      ∧ κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1 ∧ κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1
      ∧ κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1 ∧ κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1 := by
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm b.hsym p q
  have hκ1ne := Frame.ne_zero_of_scale hκ1
  have hκ2ne := Frame.ne_zero_of_scale hκ2
  have hκ3ne := Frame.ne_zero_of_scale hκ3
  have hμ1ne := Frame.ne_zero_of_scale hμ1
  have hμ3ne := Frame.ne_zero_of_scale hμ3
  -- the names of the cross readings
  obtain ⟨c11, h11⟩ : ∃ c : ℝ, κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = c := ⟨_, rfl⟩
  obtain ⟨c12, h12⟩ : ∃ c : ℝ, κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = c := ⟨_, rfl⟩
  obtain ⟨e, hE⟩ : ∃ c : ℝ, κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = c := ⟨_, rfl⟩
  obtain ⟨c21, h21⟩ : ∃ c : ℝ, κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = c := ⟨_, rfl⟩
  obtain ⟨c22, h22⟩ : ∃ c : ℝ, κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = c := ⟨_, rfl⟩
  obtain ⟨c23, h23⟩ : ∃ c : ℝ, κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = c := ⟨_, rfl⟩
  obtain ⟨c31, h31⟩ : ∃ c : ℝ, κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = c := ⟨_, rfl⟩
  obtain ⟨c32, h32⟩ : ∃ c : ℝ, κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = c := ⟨_, rfl⟩
  obtain ⟨c33, h33⟩ : ∃ c : ℝ, κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = c := ⟨_, rfl⟩
  rw [h11, h12, h21, h22, h23, h31, h32, h33]
  rw [hE] at he
  have q11 : c11 ^ 2 = 1 := by rw [← h11]; exact sq_cross_eq_one hκ1 hμ1 b.q12
  have q12 : c12 ^ 2 = 1 := by rw [← h12]; exact sq_cross_eq_one hκ1 hμ2 b.q13
  have q21 : c21 ^ 2 = 1 := by rw [← h21]; exact sq_cross_eq_one hκ2 hμ1 b.q22
  have q22 : c22 ^ 2 = 1 := by rw [← h22]; exact sq_cross_eq_one hκ2 hμ2 b.q23
  have q23 : c23 ^ 2 = 1 := by rw [← h23]; exact sq_cross_eq_one hκ2 hμ3 b.q21
  have q31 : c31 ^ 2 = 1 := by rw [← h31]; exact sq_cross_eq_one hκ3 hμ1 b.q32
  have q32 : c32 ^ 2 = 1 := by rw [← h32]; exact sq_cross_eq_one hκ3 hμ2 b.q33
  have q33 : c33 ^ 2 = 1 := by rw [← h33]; exact sq_cross_eq_one hκ3 hμ3 b.q31
  -- the entries of the two sides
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
  -- the squares of the scaled readings of the pairs
  have hK13 := one_lt_sq_of_lt_neg_one hk2
  have hK23 := one_lt_sq_of_lt_neg_one hk1
  have hΛ21 : 1 < (κ2 * κ1 * (h2 ⬝ᵥ (N *ᵥ h1))) ^ 2 := by
    refine one_lt_sq_of_lt_neg_one ?_
    rw [sw h2 h1]
    linarith only [hl3]
  have hΛ31 : 1 < (κ3 * κ1 * (h3 ⬝ᵥ (N *ᵥ h1))) ^ 2 := by
    refine one_lt_sq_of_lt_neg_one ?_
    rw [sw h3 h1]
    linarith only [hl2]
  -- the three tight matching triples
  have db : (lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
    exact tb.2
  have dd : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3 = lightTripleGap h3 x1 x3 by simp only [lightTripleGap]; abel]
    exact td.2
  have de : (lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h2 x2 x3 by simp only [lightTripleGap]; abel]
    exact te.2
  have Rd0 := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne hκ2 hκ1 hμ1 hμ3 h21 h23 h11 hE
    q21 q23 q11 hK13 hΛ21 dd
  have Rb0 := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne hκ3 hκ1 hμ1 hμ3 h31 h33 h11 hE
    q31 q33 q11 hK13 hΛ31 db
  have Re0 := TypeCGauge.matching_signed b.hFN b.hsym b.hdet.ne hκ3 hκ1 hμ2 hμ3 h32 h33 h12 hE
    q32 q33 q12 hK23 hΛ31 de
  rw [sw h2 h1] at Rd0
  rw [sw h3 h1] at Rb0 Re0
  have Rd : (1 + c21 * c23 * Q2) * (1 + c21 * c11 * P3) = 2 * (1 + c21 * c23 * c11 * e) := by
    rw [hQ2, hP3]
    linear_combination Rd0
  have Rb : (1 + c31 * c33 * Q2) * (1 + c31 * c11 * P2) = 2 * (1 + c31 * c33 * c11 * e) := by
    rw [hQ2, hP2]
    linear_combination Rb0
  have Re : (1 + c32 * c33 * Q1) * (1 + c32 * c12 * P2) = 2 * (1 + c32 * c33 * c12 * e) := by
    rw [hQ1, hP2]
    linear_combination Re0
  -- (1) the sign lemma
  have g21 : c21 = 1 := one_of_matching q21 q23 q11 a3 b2 he Rd
  have g31 : c31 = 1 := one_of_matching q31 q33 q11 a2 b2 he Rb
  have g32 : c32 = 1 := one_of_matching q32 q33 q12 a2 b1 he Re
  subst g21 g31 g32
  have n11 := ne_zero_of_sq_one q11
  have n33 := ne_zero_of_sq_one q33
  have nQ2 : 1 + 1 * c23 * Q2 ≠ 0 := by
    rcases sign_cases q23 with h' | h' <;> rw [h'] <;> intro h0 <;> linarith only [h0, b2]
  have nP2 : 1 + 1 * c11 * P2 ≠ 0 := by
    rcases sign_cases q11 with h' | h' <;> rw [h'] <;> intro h0 <;> linarith only [h0, a2]
  -- (2) the twin step: `c₃₃ = -c₂₃`
  have g33 : c33 = -c23 := by
    have e0 : (c33 - c23) * (c33 + c23) = 0 := by linear_combination q33 - q23
    rcases mul_eq_zero.mp e0 with h | h
    · exfalso
      have h' : c33 = c23 := by linarith only [h]
      rw [h'] at Rb
      have e1 : (1 + 1 * c23 * Q2) * (c11 * (P3 - P2)) = 0 := by linear_combination Rd - Rb
      have e2 := (mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left nQ2)).resolve_left n11
      have e3 : P3 = P2 := by linarith only [e2]
      rw [hP3, hP2] at e3
      refine TypeCGauge.false_of_twin_light b.hFN b.hsym hc23 hpars hr2.ne' hquad (c2 := κ2)
        (c3 := -κ3) (Or.inl hκ2ne) ?_ ?_ ?_
      · refine mul_left_cancel₀ hκ1ne ?_
        rw [sw h2 h1, sw h3 h1]
        linear_combination (-1 : ℝ) * e3
      · refine mul_left_cancel₀ hμ1ne ?_
        linear_combination h21 - h31
      · refine mul_left_cancel₀ hμ3ne ?_
        linear_combination h23 - h33 - h'
    · linarith only [h]
  -- (3) the light twin step: `c₁₂ = -c₁₁`
  have g12 : c12 = -c11 := by
    have e0 : (c12 - c11) * (c12 + c11) = 0 := by linear_combination q12 - q11
    rcases mul_eq_zero.mp e0 with h | h
    · exfalso
      have h' : c12 = c11 := by linarith only [h]
      rw [h'] at Re
      have e1 : (1 + 1 * c11 * P2) * (c33 * (Q2 - Q1)) = 0 := by linear_combination Rb - Re
      have e2 := (mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left nP2)).resolve_left n33
      have e3 : Q2 = Q1 := by linarith only [e2]
      rw [hQ2, hQ1] at e3
      have hcomb : ∀ p : Fin 3 → ℝ, p ⬝ᵥ (N *ᵥ (μ1 • x1 + (-μ2) • x2))
          = μ1 * (p ⬝ᵥ (N *ᵥ x1)) + -μ2 * (p ⬝ᵥ (N *ᵥ x2)) := fun p => by
        simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hNz : N *ᵥ (μ1 • x1 + (-μ2) • x2) = 0 := by
        refine TypeCGauge.eq_zero_of_orthogonal_psd t133 ?_ ?_ ?_
        · rw [hcomb]
          refine mul_left_cancel₀ hκ1ne ?_
          linear_combination h11 - h12 - h'
        · rw [hcomb]
          refine mul_left_cancel₀ hκ3ne ?_
          linear_combination h31 - h32
        · rw [hcomb, sw x3 x1, sw x3 x2]
          refine mul_left_cancel₀ hμ3ne ?_
          linear_combination (-1 : ℝ) * e3
      have hq0 : μ1 • x1 + (-μ2) • x2 = 0 := by
        have h'' := congrArg (fun v => lightTripleGap h1 h2 h3 *ᵥ v) hNz
        simp only [mulVec_mulVec, b.hFN, one_mulVec, mulVec_zero] at h''
        exact h''
      exact hμ1ne (comb_eq_zero_of_cross_ne hcx hq0).1
    · linarith only [h]
  subst g33 g12
  -- (4) Lemma H4: `c₂₂ = -1`
  have g22 : c22 = -1 := by
    rcases sign_cases q22 with h | h
    · exfalso
      have hU : -(c23 * Q2) - 1 ≠ 0 := by
        intro h0
        exact nQ2 (by linear_combination (-1 : ℝ) * h0)
      have h4 := ElevenE.fourth_bracket (U := -(c23 * Q2)) (V := -(c23 * Q1))
        (lam := -(c11 * P2)) (mu := -(c11 * P3)) (ce := c23 * c11 * e) hU
        (by linear_combination (-1 : ℝ) * Rb) (by linear_combination Rd)
        (by linear_combination Re)
      rw [hQ1, hP3] at h4
      have d := TypeCGauge.det_matching_gauge b.hFN b.hsym (hi := h2) (hj := h1) (xi := x2)
        (xj := x3) (κi := κ2) (κj := c11 * κ1) (μi := -μ2) (μj := c23 * μ3)
        (ε := c11 * c23 * e) hκ2 (by linear_combination (c11 ^ 2) * hκ1 + q11)
        (by linear_combination hμ2) (by linear_combination (c23 ^ 2) * hμ3 + q23)
        (by linear_combination (-1 : ℝ) * h22 - h) (by linear_combination c23 * h23 + q23)
        (by linear_combination (-c11) * h12 + q11) (by linear_combination (c11 * c23) * hE)
      have hz : (-μ2 * (c23 * μ3) * (x2 ⬝ᵥ (N *ᵥ x3)) + 1)
          * (κ2 * (c11 * κ1) * (h2 ⬝ᵥ (N *ᵥ h1)) + 1) - 2 * (1 - c11 * c23 * e) = 0 := by
        rw [sw h2 h1]
        linear_combination (-1 : ℝ) * h4
      have gTf : lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x2
          + atomMatrix x3 = lightTripleGap h3 x2 x3 := by
        simp only [lightTripleGap]
        abel
      rw [gTf, hz] at d
      rw [d] at hTf
      simp only [mul_zero] at hTf
      exact lt_irrefl _ hTf
    · exact h
  -- (5) the line of the weights after the sign changes of `κ₁` and `μ₃`
  have hL := TypeC.frame_line (P1 := P1) (P2 := -(c11 * P2)) (P3 := -(c11 * P3))
    (Q1 := c23 * Q1) (Q2 := c23 * Q2) (Q3 := Q3) (m := (1 - c11 * c23 * e) / 2)
    (κ1 := -c11 * κ1) (κ2 := κ2) (κ3 := κ3) (μ1 := μ1) (μ2 := μ2) (μ3 := c23 * μ3)
    b.hFN b.hsym hpars (by linear_combination (c11 ^ 2) * hκ1 + q11) hκ2 hκ3 hμ1 hμ2
    (by linear_combination (c23 ^ 2) * hμ3 + q23)
    (by linear_combination (-c11) * h11 - q11) (by linear_combination (-c11) * h12 + q11)
    (by linear_combination (-(c11 * c23)) * hE) h21 (h22.trans g22)
    (by linear_combination c23 * h23 + q23) h31 h32 (by linear_combination c23 * h33 - q23)
    (by rw [hP1]; ring) (by rw [hP2]; ring) (by rw [hP3]; ring) (by rw [hQ1]; ring)
    (by rw [hQ2]; ring) (by rw [hQ3]; ring)
  have hθ1 : 0 < 2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs1) (Frame.pos_of_scale hκ1))
  have hθ2 : 0 < 2 * ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs2) (Frame.pos_of_scale hκ2))
  have hθ3 : 0 < 2 * ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs3) (Frame.pos_of_scale hκ3))
  have hθ5 : 2 * (-r2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2))) < 0 := by
    have h := mul_pos hr2 (Frame.pos_of_scale hμ2)
    linarith only [h]
  have hθ6 : 2 * (-r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3))) < 0 := by
    have h := mul_pos hr3 (Frame.pos_of_scale hμ3)
    linarith only [h]
  obtain ⟨g11, g23⟩ := signs_of_line hL q11 q23 a1 a2 a3 b1 b2 b3 he hθ1 hθ2 hθ3 hθ5 hθ6
    (by linear_combination Rd) (by linear_combination Rb) (by linear_combination Re)
  refine ⟨g11, ?_, rfl, g22, g23, rfl, rfl, ?_⟩
  · rw [g11]
    norm_num
  · rw [g23]

/-! ## The canonical gauge of Theorem E11 and the theorem in the pivot form -/

/-- **THE CANONICAL GAUGE OF THEOREM E11 EXISTS (the open statement of LA20, report
`la20_report.txt` 7.4, the steps E11.1 to E11.4 of CF22).**  Three pivot atoms `h₁, h₂, h₃` and
three light atoms `x₁, x₂, x₃` have a Parseval identity with the weights `s₁, s₂, s₃ < 1` and
`r₂, r₃ > 0`, and no nonzero quadric is zero at the six atoms.  The eight triples of two pivot
atoms and one light atom other than `h₂ h₃ x₃` are tight, the matching triples
`Tb = h₂ x₁ x₃`, `Td = h₃ x₁ x₃`, `Te = h₂ x₂ x₃` are tight, and the gaps of `h₁ h₂ h₃`,
`h₂ h₃ x₃` and `Tf = h₃ x₂ x₃` are not positive semidefinite.  Then the readings exist, and
scale factors exist with the cross block `[[-1, 1, e], [1, -1, 1], [1, 1, -1]]` of the type C,
each scaled reading of a pair of one side below `-1`, and the square of the reading at the free
place above `β₁ τ₃`.

Two hypotheses are more than in the statement of LA20: the cross products `h₂ × h₃` and
`x₁ × x₂` are not zero.  The pair `x₁, x₂` is in no tight triple, so the second one does not
follow from the tight triples.  Real-only. -/
theorem exists_canonical_gauge {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hs2 : s2 < 1) (hs3 : s3 < 1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx1 : 1 < x1 ⬝ᵥ x1) (hx2 : 1 < x2 ⬝ᵥ x2)
    (hc23 : h2 ⨯₃ h3 ≠ 0) (hcx : x1 ⨯₃ x2 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t131 : IsTightGap (lightTripleGap h1 h3 x1))
    (t132 : IsTightGap (lightTripleGap h1 h3 x2)) (t133 : IsTightGap (lightTripleGap h1 h3 x3))
    (t231 : IsTightGap (lightTripleGap h2 h3 x1)) (t232 : IsTightGap (lightTripleGap h2 h3 x2))
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (td : IsTightGap (lightTripleGap h3 x1 x3))
    (te : IsTightGap (lightTripleGap h2 x2 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hfree : ¬ (lightTripleGap h2 h3 x3).PosSemidef)
    (hTf : ¬ (lightTripleGap h3 x2 x3).PosSemidef) :
    ∃ (N : Matrix (Fin 3) (Fin 3) ℝ) (κ1 κ2 κ3 μ1 μ2 μ3 : ℝ), TwinBase h1 h2 h3 x3 x1 x2 N
      ∧ κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1 ∧ κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1
      ∧ κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1 ∧ μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1
      ∧ μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1 ∧ μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1
      ∧ κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1 ∧ κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1
      ∧ κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1 ∧ κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1
      ∧ κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1 ∧ κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1
      ∧ κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1 ∧ κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1
      ∧ κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) < -1 ∧ κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) < -1
      ∧ κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) < -1 ∧ μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) < -1
      ∧ μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) < -1 ∧ μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) < -1
      ∧ (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) < (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 := by
  obtain ⟨N, b, hβ1, hτ1, hτ2, hτ3, hfree'⟩ := exists_scales hpars hr2.ne' hh1 hh2 hh3 hx1 hx2
    hc23 hcx hquad t121 t122 t123 t131 t132 t133 t231 t232 tb td te hH hfree
  obtain ⟨κ1, κ2, κ3, μ1, μ2, μ3, hκ1, hκ2, hκ3, hμ1, hμ2, hμ3, hl1, hl2, hl3, hk1, hk2, hk3⟩ :=
    exists_canonical_scales b hβ1 hτ1 hτ2 hτ3
  have hf : 1 < (κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3))) ^ 2 :=
    one_lt_sq_scaled hκ1 hμ3 (Frame.ne_zero_of_scale hκ1) (Frame.ne_zero_of_scale hμ3) hfree'
  have hTfdet : (lightTripleGap h3 x2 x3).det < 0 :=
    (not_posSemidef_iff_det_neg_of_covered
      (isTightGap_of_eq t132 (show lightTripleGap h1 h3 x2 = lightTripleGap h3 x2 h1 by
        simp only [lightTripleGap]; abel))
      (isTightGap_of_eq t133 (show lightTripleGap h1 h3 x3 = lightTripleGap h3 x3 h1 by
        simp only [lightTripleGap]; abel))
      (isTightGap_of_eq te (show lightTripleGap h2 x2 x3 = lightTripleGap x2 x3 h2 by
        simp only [lightTripleGap]; abel))).mp hTf
  rcases TenK.sq_cases hf with hneg | hpos
  · -- the free entry is negative: change the signs of the three light scale factors
    have nμ1 : -μ1 * -μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1 := by linear_combination hμ1
    have nμ2 : -μ2 * -μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1 := by linear_combination hμ2
    have nμ3 : -μ3 * -μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1 := by linear_combination hμ3
    have nk1 : -μ2 * -μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) < -1 := by linarith only [hk1]
    have nk2 : -μ1 * -μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) < -1 := by linarith only [hk2]
    have nk3 : -μ1 * -μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) < -1 := by linarith only [hk3]
    obtain ⟨c11, c12, c21, c22, c23, c31, c32, c33⟩ := signs_of_canonical hpars hs1 hs2 hs3 hr2
      hr3 hquad hc23 hcx b hκ1 hκ2 hκ3 nμ1 nμ2 nμ3 hl1 hl2 hl3 nk1 nk2 nk3
      (by linarith only [hneg]) tb td te t133.1 hTfdet
    exact ⟨N, κ1, κ2, κ3, -μ1, -μ2, -μ3, b, hκ1, hκ2, hκ3, nμ1, nμ2, nμ3, c11, c12, c21, c22,
      c23, c31, c32, c33, hl1, hl2, hl3, nk1, nk2, nk3, hfree'⟩
  · obtain ⟨c11, c12, c21, c22, c23, c31, c32, c33⟩ := signs_of_canonical hpars hs1 hs2 hs3 hr2
      hr3 hquad hc23 hcx b hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 hl1 hl2 hl3 hk1 hk2 hk3 hpos tb td te t133.1
      hTfdet
    exact ⟨N, κ1, κ2, κ3, μ1, μ2, μ3, b, hκ1, hκ2, hκ3, hμ1, hμ2, hμ3, c11, c12, c21, c22, c23,
      c31, c32, c33, hl1, hl2, hl3, hk1, hk2, hk3, hfree'⟩

/-- **THEOREM E11 IN THE PIVOT FORM (CF22, section 2.3).**  The hypotheses of
`exists_canonical_gauge`, and the gaps of the matching triples `Ta = h₁ x₂ x₃` and
`Tc = h₃ x₁ x₂` are not positive definite.  Then the weight sum is above one.  There is no
hypothesis on the light triple `x₁ x₂ x₃`.

The proof.  The canonical gauge (`exists_canonical_gauge`), then Theorem E11 after the gauge
(`Gtz.ElevenE.one_lt_sum_of_gauge`: the stratum, Theorem Q, the line of the weights).
Real-only. -/
theorem one_lt_sum_of_elevenE_pivot {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hs2 : s2 < 1) (hs3 : s3 < 1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx1 : 1 < x1 ⬝ᵥ x1) (hx2 : 1 < x2 ⬝ᵥ x2)
    (hc23 : h2 ⨯₃ h3 ≠ 0) (hcx : x1 ⨯₃ x2 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t131 : IsTightGap (lightTripleGap h1 h3 x1))
    (t132 : IsTightGap (lightTripleGap h1 h3 x2)) (t133 : IsTightGap (lightTripleGap h1 h3 x3))
    (t231 : IsTightGap (lightTripleGap h2 h3 x1)) (t232 : IsTightGap (lightTripleGap h2 h3 x2))
    (tb : IsTightGap (lightTripleGap h2 x1 x3)) (td : IsTightGap (lightTripleGap h3 x1 x3))
    (te : IsTightGap (lightTripleGap h2 x2 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hfree : ¬ (lightTripleGap h2 h3 x3).PosSemidef)
    (hTf : ¬ (lightTripleGap h3 x2 x3).PosSemidef)
    (ta : ¬ (lightTripleGap h1 x2 x3).PosDef) (tc : ¬ (lightTripleGap h3 x1 x2).PosDef) :
    1 < s1 + s2 + s3 + r1 + r2 + r3 := by
  obtain ⟨N, κ1, κ2, κ3, μ1, μ2, μ3, b, hκ1, hκ2, hκ3, hμ1, hμ2, hμ3, c11, c12, c21, c22, c23,
    c31, c32, c33, hl1, hl2, hl3, hk1, hk2, hk3, hfree'⟩ := exists_canonical_gauge hpars hs1 hs2
    hs3 hr2 hr3 hh1 hh2 hh3 hx1 hx2 hc23 hcx hquad t121 t122 t123 t131 t132 t133 t231 t232 tb
    td te hH hfree hTf
  exact ElevenE.one_lt_sum_of_gauge hpars hs1 b hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 c11 c12 c21 c22 c23 c31
    c32 c33 hl1 hl2 hl3 hk1 hk2 hk3 hfree' tb td te t231.1 ta tc

end ElevenESix

/-! ## Theorem E11 on six vectors -/

open ElevenESix Pivot Light9 LightAtom TightFour in
/-- **THEOREM E11 (CF22, section 2.3), the form with six labels.**  Six vectors `a 0, …, a 5` of
`ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1` with `s 5 < 1`, `s 0 < 1`, `s 1 < 1`,
`s 4 > 0` and `s 2 > 0`, each vector has a square norm above one, and the six atom matrices are
linearly independent.  The eleven triples `124 125 134 135 136 146 156 234 236 246 256` of the
labels `1 … 6` are tight (the vector `a i` has the label `i + 1`).  The gaps of the triples
`126`, `123` and `235` are not positive semidefinite, and the gaps of the triples `245` and
`356` are not positive definite.  Then the weight sum is above one.  There is no hypothesis on
the triple `345`, and no hypothesis on the weight `s 3`.  Real-only. -/
theorem one_lt_sum_of_elevenE {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs6 : s 5 < 1) (hs1 : s 0 < 1) (hs2 : s 1 < 1) (hs5 : 0 < s 4) (hs3 : 0 < s 2)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h125 : IsTightGap (lightTripleGap (a 0) (a 1) (a 4)))
    (h134 : IsTightGap (lightTripleGap (a 0) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h156 : IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (h234 : IsTightGap (lightTripleGap (a 1) (a 2) (a 3)))
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h246 : IsTightGap (lightTripleGap (a 1) (a 3) (a 5)))
    (h256 : IsTightGap (lightTripleGap (a 1) (a 4) (a 5)))
    (h126 : ¬ (lightTripleGap (a 0) (a 1) (a 5)).PosSemidef)
    (h123 : ¬ (lightTripleGap (a 0) (a 1) (a 2)).PosSemidef)
    (h235 : ¬ (lightTripleGap (a 1) (a 2) (a 4)).PosSemidef)
    (h245 : ¬ (lightTripleGap (a 1) (a 3) (a 4)).PosDef)
    (h356 : ¬ (lightTripleGap (a 2) (a 4) (a 5)).PosDef) : 1 < ∑ c, s c := by
  have hne : ∀ c, a c ≠ 0 := fun c h0 => by
    have h := hheavy c
    rw [h0, dotProduct_zero] at h
    linarith
  have hpars' : s 5 • atomMatrix (a 5) + s 0 • atomMatrix (a 0) + s 1 • atomMatrix (a 1)
      + s 3 • atomMatrix (a 3) + s 4 • atomMatrix (a 4) + s 2 • atomMatrix (a 2) = 1 := by
    rw [← hpars, Fin.sum_univ_six]
    abel
  have e126 : lightTripleGap (a 5) (a 0) (a 1) = lightTripleGap (a 0) (a 1) (a 5) := by
    simp only [lightTripleGap]
    abel
  have e235 : lightTripleGap (a 1) (a 4) (a 2) = lightTripleGap (a 1) (a 2) (a 4) := by
    simp only [lightTripleGap]
    abel
  have e356 : lightTripleGap (a 5) (a 4) (a 2) = lightTripleGap (a 2) (a 4) (a 5) := by
    simp only [lightTripleGap]
    abel
  have h := one_lt_sum_of_elevenE_pivot hpars' hs6 hs1 hs2 hs5 hs3 (hheavy 5) (hheavy 0)
    (hheavy 1) (hheavy 3) (hheavy 4)
    (cross_ne_zero_of_not_parallel (hne 0)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 0) (d := 1) (by decide) ρ))
    (cross_ne_zero_of_not_parallel (hne 3)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 3) (d := 4) (by decide) ρ))
    (fun S hS q5 q0 q1 q3 q4 q2 => no_common_quadric_of_linearIndependent hindep hS (fun c => by
      fin_cases c
      exacts [q0, q1, q2, q3, q4, q5]))
    (isTightGap_of_eq h146 (show lightTripleGap (a 0) (a 3) (a 5)
      = lightTripleGap (a 5) (a 0) (a 3) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h156 (show lightTripleGap (a 0) (a 4) (a 5)
      = lightTripleGap (a 5) (a 0) (a 4) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h136 (show lightTripleGap (a 0) (a 2) (a 5)
      = lightTripleGap (a 5) (a 0) (a 2) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h246 (show lightTripleGap (a 1) (a 3) (a 5)
      = lightTripleGap (a 5) (a 1) (a 3) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h256 (show lightTripleGap (a 1) (a 4) (a 5)
      = lightTripleGap (a 5) (a 1) (a 4) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h236 (show lightTripleGap (a 1) (a 2) (a 5)
      = lightTripleGap (a 5) (a 1) (a 2) by simp only [lightTripleGap]; abel))
    h124 h125
    (isTightGap_of_eq h134 (show lightTripleGap (a 0) (a 2) (a 3)
      = lightTripleGap (a 0) (a 3) (a 2) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h234 (show lightTripleGap (a 1) (a 2) (a 3)
      = lightTripleGap (a 1) (a 3) (a 2) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h135 (show lightTripleGap (a 0) (a 2) (a 4)
      = lightTripleGap (a 0) (a 4) (a 2) by simp only [lightTripleGap]; abel))
    (by rw [e126]; exact h126) h123 (by rw [e235]; exact h235) (by rw [e356]; exact h356) h245
  rw [Fin.sum_univ_six]
  linarith

/-! ## The crux form and the classes 15868 and 12.E -/

/-- A configuration of Theorem E11 in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the eleven triples `124 125 134 135 136 146 156 234 236 246 256` of the labels
in the family.  The pivot labels are `b₆, b₁, b₂`, and the label `b₃` is the partner of `b₆`.
The family can hold more triples. -/
def IsElevenEConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₄} ∈ family ∧ {b₁, b₂, b₅} ∈ family ∧ {b₁, b₃, b₄} ∈ family ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧
    {b₁, b₅, b₆} ∈ family ∧ {b₂, b₃, b₄} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₆} ∈ family ∧ {b₂, b₅, b₆} ∈ family

open Pivot Light9 LightAtom TightFour in
/-- **NO CRUX HAS A CONFIGURATION OF THEOREM E11 IN ITS ARGMAX FAMILY (THEOREM E11 of CF22, the
crux form).**  Six distinct labels `b₁, …, b₆` do not have the eleven triples
`124 125 134 135 136 146 156 234 236 246 256` in the argmax family of a crux.  The family can
hold more triples: this is a membership form.

The proof.  If the triple `126` is in the family, the labels `1, 2, 4, 6` are a tight four-set.
The triple `123` gives the tight four-set `1, 2, 3, 4`, and the triple `356` gives
`1, 3, 5, 6`, against `Gtz.SixThreeCrux.false_of_isTightFourSet`.  The triple `245` gives the
four completions of the pair `24`, against
`Gtz.SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily`.  The triple `235` gives the two-hub
pattern of Theorem M2 with the hubs `4, 5`, against
`Gtz.SixThreeCrux.false_of_twoHub_mem_chartArgmaxFamily`.  If none of the five triples is in
the family, `Gtz.one_lt_sum_of_elevenE` gives a weight sum above one.  But the weight sum of a
crux is `1 + 6 v < 1`.  Real-only. -/
theorem SixThreeCrux.false_of_elevenE_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsElevenEConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m124, m125, m134, m135, m136, m146, m156, m234, m236, m246, m256⟩ := hconfig
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  by_cases h126 : ({b₁, b₂, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d12, d14, d16, d24, d26, d46, m124, h126, m146, m246⟩
  by_cases h123 : ({b₁, b₂, b₃} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d12, d13, d14, d23, d24, d34, h123, m124, m134, m234⟩
  by_cases h356 : ({b₃, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d13, d15, d16, d35, d36, d56, m135, m136, m156, h356⟩
  by_cases h245 : ({b₂, b₄, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d24 d12.symm d23 d25 d26 d14.symm d34.symm d45 d46
        d13 d15 d16 d35 d36 d56) ?_ ?_ h245 m246
    · rw [triple_rot']
      exact m124
    · rw [triple_swap]
      exact m234
  by_cases h235 : ({b₂, b₃, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_twoHub_mem_chartArgmaxFamily (x := b₄) (y := b₅) (h := b₁) (h' := b₂)
      (q := b₃) (q' := b₆)
      ⟨RungFourteen.injective_of_distinct6 d45 d14.symm d24.symm d34.symm d46 d15.symm d25.symm
        d35.symm d56 d12 d13 d16 d23 d26 d36, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m236⟩
    · rw [triple_rot]
      exact m124
    · rw [triple_rot]
      exact m134
    · rw [Finset.insert_comm]
      exact m146
    · rw [triple_rot]
      exact m234
    · rw [Finset.insert_comm]
      exact m246
    · rw [triple_rot]
      exact m125
    · rw [triple_rot]
      exact m135
    · rw [Finset.insert_comm]
      exact m156
    · rw [triple_rot]
      exact h235
    · rw [Finset.insert_comm]
      exact m256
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
  have h := one_lt_sum_of_elevenE
    (a := fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i))
    (s := fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
      + chartObjective (chartPointOfDesign crux.design))
    (hlt b₆) (hlt b₁) (hlt b₂) (crux.weight_add_value_pos hdata b₅)
    (crux.weight_add_value_pos hdata b₃) hpars
    (fun i => crux.one_lt_cruxScaledAtom_dot _)
    (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj)
    (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
    (crux.isTightGap_cruxScaledAtom d12 d15 d25 m125)
    (crux.isTightGap_cruxScaledAtom d13 d14 d34 m134)
    (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
    (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136)
    (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146)
    (crux.isTightGap_cruxScaledAtom d15 d16 d56 m156)
    (crux.isTightGap_cruxScaledAtom d23 d24 d34 m234)
    (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
    (crux.isTightGap_cruxScaledAtom d24 d26 d46 m246)
    (crux.isTightGap_cruxScaledAtom d25 d26 d56 m256)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d12 d16 d26 h126)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d12 d13 d23 h123)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d23 d25 d35 h235)
    (fun hpd => crux.not_posSemidef_cruxScaledGap_of_notMem d24 d25 d45 h245 hpd.posSemidef)
    (fun hpd => crux.not_posSemidef_cruxScaledGap_of_notMem d35 d36 d56 h356 hpd.posSemidef)
  rw [Fin.sum_univ_six] at h
  have h' : 1 < 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
    rw [← hW]
    exact h
  linarith

/-- A configuration of the class with the mask 15868 in a family of triples of `Fin 6`, in the
labels of the list of the classes: six distinct labels `c₁, …, c₆` and the eleven triples
`125 126 134 135 136 145 146 234 235 236 245` of the labels in the family. -/
def IsClass15868Configuration (family : Finset (Finset (Fin 6)))
    (c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6) : Prop :=
  Function.Injective ![c₁, c₂, c₃, c₄, c₅, c₆] ∧
    {c₁, c₂, c₅} ∈ family ∧ {c₁, c₂, c₆} ∈ family ∧ {c₁, c₃, c₄} ∈ family ∧
    {c₁, c₃, c₅} ∈ family ∧ {c₁, c₃, c₆} ∈ family ∧ {c₁, c₄, c₅} ∈ family ∧
    {c₁, c₄, c₆} ∈ family ∧ {c₂, c₃, c₄} ∈ family ∧ {c₂, c₃, c₅} ∈ family ∧
    {c₂, c₃, c₆} ∈ family ∧ {c₂, c₄, c₅} ∈ family

open Pivot in
/-- The eleven triples of the class 15868 are a configuration of Theorem E11 with the labels
`c₁, c₂, c₄, c₅, c₆, c₃` (the map `1 → 1, 2 → 2, 3 → 4, 4 → 5, 5 → 6, 6 → 3` of the frame of
Theorem E11 to the labels of the class).  The kernel checks each of the eleven images. -/
theorem IsClass15868Configuration.isElevenE {family : Finset (Finset (Fin 6))}
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6} (h : IsClass15868Configuration family c₁ c₂ c₃ c₄ c₅ c₆) :
    IsElevenEConfiguration family c₁ c₂ c₄ c₅ c₆ c₃ := by
  obtain ⟨hinj, m125, m126, m134, m135, m136, m145, m146, m234, m235, m236, m245⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d12 d14 d15 d16 d13 d24 d25 d26 d23 d45 d46
    d34.symm d56 d35.symm d36.symm, m125, m126, m145, m146, ?_, ?_, ?_, m245, ?_, ?_, ?_⟩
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

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 15868 IN ITS ARGMAX FAMILY (Theorem E11 of CF22, the
crux form in the labels of the class).**  A membership form: the family can hold more
triples. -/
theorem SixThreeCrux.false_of_class15868_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6}
    (hconfig : IsClass15868Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      c₁ c₂ c₃ c₄ c₅ c₆) : False :=
  crux.false_of_elevenE_mem_chartArgmaxFamily hconfig.isElevenE

/-- A configuration of the class 12.E (the mask 120694) in a family of triples of `Fin 6`: the
eleven triples of Theorem E11 and the light triple `b₃ b₄ b₅`.  In the labels `1 … 6` the family
is `124 125 134 135 136 146 156 234 236 246 256 345`. -/
def IsClass12EConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  IsElevenEConfiguration family b₁ b₂ b₃ b₄ b₅ b₆ ∧ {b₃, b₄, b₅} ∈ family

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 12.E IN ITS ARGMAX FAMILY (Theorem E12 of CF12, the
crux form).**  The proof does not use the light triple `b₃ b₄ b₅`. -/
theorem SixThreeCrux.false_of_class12E_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsClass12EConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_elevenE_mem_chartArgmaxFamily hconfig.1

end Gtz
