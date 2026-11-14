/-
# The class 88702 of the size eleven: Theorem H11 (agent LA17)

## What this module does

Six vectors of `ℝ³` are three pivot atoms `h₁, h₂, h₃` and three light atoms `x₁, x₂, x₃`.
The light atom `xⱼ` is the partner of `hⱼ`.  Eleven triples are tight:

* the eight triples of two pivot atoms and one light atom other than `h₂ h₃ x₁`,
* the three matching triples `h₁ x₂ x₃`, `h₂ x₁ x₃`, `h₃ x₁ x₂`.

In the labels `1 … 6` this is the family `124 125 126 134 135 136 156 235 236 246 345` (the
class with the mask 88702 of the campaign reports: the class 12.H minus its light triple).
The module gives a kernel proof of Theorem H11 of agent CF13: no crux has this family in its
argmax family.  The proof has no inequality certificate.

## The contents

1. **A tight matching triple in a gauge** (`Gtz.Pivot.matching_relation`): the rank-four
   determinant of the kernel gives `(K + 1) (Λ + 1) = 2 (1 - ε)`.
2. **The type of two columns** (`Gtz.Pivot.same_type`): a tight matching triple gives two
   proportional columns of cross readings.
3. **The pivot atoms are a basis** (`Gtz.Pivot.false_of_coplanar`): one trace form with one
   term.  The weight of `x₁` is not zero.
4. **The twin case** (`Gtz.Pivot.false_of_twin`): two proportional rows of cross readings give
   a common quadric of the six atoms.  The weight of `h₁` is not one.
5. **The generalized corner law** (`Gtz.Pivot.gc_null`, `Gtz.Pivot.det_light_eq_zero`): the
   cross block `J - 2 diag(t)` and the three relations `Aₖ Bₖ = tᵢ tⱼ` give a null vector of the
   gap of the light atoms.
6. **Theorem H11** (`Gtz.Pivot.false_of_twinEleven_pivot`, `Gtz.false_of_twinEleven`) and the
   crux form (`Gtz.SixThreeCrux.false_of_twinEleven_mem_chartArgmaxFamily`).

## Field status

The statements are real-only: the proofs use the signs of the readings and the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.LightNineTheoremH
import Gtz.Wave.LightEightTwelve

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace Pivot

open LightAtom LinkConfig TightFour SpectralChain Light9

/-! ## Small tools -/

/-- Two vectors that are not parallel have a cross product that is not zero. -/
theorem cross_ne_zero_of_not_parallel {u v : Fin 3 → ℝ} (hu : u ≠ 0)
    (hpar : ∀ ρ : ℝ, v ≠ ρ • u) : u ⨯₃ v ≠ 0 := by
  intro h0
  have huu := dot_self_pos hu
  have e0 := congrFun h0 0
  have e1 := congrFun h0 1
  have e2 := congrFun h0 2
  simp only [cross_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons,
    Pi.zero_apply] at e0 e1 e2
  have k0 : v 0 * (u ⬝ᵥ u) = u ⬝ᵥ v * u 0 := by
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination (-(u 1)) * e2 + u 2 * e1
  have k1 : v 1 * (u ⬝ᵥ u) = u ⬝ᵥ v * u 1 := by
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination u 0 * e2 - u 2 * e0
  have k2 : v 2 * (u ⬝ᵥ u) = u ⬝ᵥ v * u 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination (-(u 0)) * e1 + u 1 * e0
  refine hpar ((u ⬝ᵥ v) / (u ⬝ᵥ u)) ?_
  funext i
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff huu.ne']
  fin_cases i
  · exact k0
  · exact k1
  · exact k2

/-- The reading of a vector `p` with a combination of six vectors. -/
theorem reading_comb (N : Matrix (Fin 3) (Fin 3) ℝ) (p v1 v2 v3 v4 v5 v6 : Fin 3 → ℝ)
    (c1 c2 c3 c4 c5 c6 : ℝ) :
    p ⬝ᵥ (N *ᵥ (c1 • v1 + c2 • v2 + c3 • v3 + c4 • v4 + c5 • v5 + c6 • v6))
      = c1 * (p ⬝ᵥ (N *ᵥ v1)) + c2 * (p ⬝ᵥ (N *ᵥ v2)) + c3 * (p ⬝ᵥ (N *ᵥ v3))
        + c4 * (p ⬝ᵥ (N *ᵥ v4)) + c5 * (p ⬝ᵥ (N *ᵥ v5)) + c6 * (p ⬝ᵥ (N *ᵥ v6)) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- The gap of three vectors at a vector. -/
theorem gap_mulVec (a b c v : Fin 3 → ℝ) :
    lightTripleGap a b c *ᵥ v = (a ⬝ᵥ v) • a + (b ⬝ᵥ v) • b + (c ⬝ᵥ v) • c - v := by
  rw [lightTripleGap, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, atomMatrix, atomMatrix,
    atomMatrix, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq]

/-- Three numbers `g₁, g₂, g₃` have a nonzero vector `r` with `Σ rᵢ = 0` and `Σ gᵢ rᵢ = 0`. -/
theorem exists_ne_zero_orthogonal (g1 g2 g3 : ℝ) :
    ∃ r1 r2 r3 : ℝ, (r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0) ∧ r1 + r2 + r3 = 0 ∧
      g1 * r1 + g2 * r2 + g3 * r3 = 0 := by
  by_cases h23 : g2 = g3
  · by_cases h31 : g3 = g1
    · refine ⟨1, -1, 0, Or.inl one_ne_zero, by ring, ?_⟩
      rw [h23, h31]
      ring
    · exact ⟨g2 - g3, g3 - g1, g1 - g2, Or.inr (Or.inl (sub_ne_zero.mpr h31)), by ring, by ring⟩
  · exact ⟨g2 - g3, g3 - g1, g1 - g2, Or.inl (sub_ne_zero.mpr h23), by ring, by ring⟩

/-! ## A tight matching triple in a gauge -/

/-- **A TIGHT MATCHING TRIPLE IN A GAUGE (CF6 2.5, CF13 step (0g), (0h)).**  The form `F` has
the symmetric inverse `N`.  Two pivot atoms `hᵢ, hⱼ` and two light atoms `xᵢ, xⱼ` have scale
factors with `κ² β = 1` and `μ² τ = 1`, and the scaled cross readings are `-1, 1, 1, ε`.  The
gap of the third pivot atom and the two light atoms has the determinant zero.  Then the two
scaled readings `Λ` and `K` of the pairs have squares above one, and
`(K + 1) (Λ + 1) = 2 (1 - ε)`.  The proof is one use of `Gtz.Light9.det_matching`. -/
theorem matching_relation {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det ≠ 0) {hi hj xi xj : Fin 3 → ℝ} {κi κj μi μj ε : ℝ}
    (hκi : κi * κi * (1 - hi ⬝ᵥ (N *ᵥ hi)) = 1) (hκj : κj * κj * (1 - hj ⬝ᵥ (N *ᵥ hj)) = 1)
    (hμi : μi * μi * (-1 - xi ⬝ᵥ (N *ᵥ xi)) = 1) (hμj : μj * μj * (-1 - xj ⬝ᵥ (N *ᵥ xj)) = 1)
    (e11 : κi * μi * (hi ⬝ᵥ (N *ᵥ xi)) = -1) (e12 : κi * μj * (hi ⬝ᵥ (N *ᵥ xj)) = 1)
    (e21 : κj * μi * (hj ⬝ᵥ (N *ᵥ xi)) = 1) (e22 : κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) = ε)
    (root : (1 - hi ⬝ᵥ (N *ᵥ hi)) * (1 - hj ⬝ᵥ (N *ᵥ hj)) < (hi ⬝ᵥ (N *ᵥ hj)) ^ 2)
    (rev : xi ⬝ᵥ (N *ᵥ xi) * (xj ⬝ᵥ (N *ᵥ xj)) ≤ (xi ⬝ᵥ (N *ᵥ xj)) ^ 2)
    (h0 : (F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj).det = 0) :
    1 < (κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) ^ 2 ∧ 1 < (μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) ^ 2 ∧
      (μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) + 1) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) + 1)
        = 2 * (1 - ε) := by
  have hβi := Frame.pos_of_scale hκi
  have hβj := Frame.pos_of_scale hκj
  have hτi := Frame.pos_of_scale hμi
  have hτj := Frame.pos_of_scale hμj
  have hl : 1 < (κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) ^ 2 :=
    one_lt_sq_scaled hκi hκj (Frame.ne_zero_of_scale hκi) (Frame.ne_zero_of_scale hκj) root
  have hk : 1 < (μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) ^ 2 :=
    one_lt_sq_scaled hμi hμj (Frame.ne_zero_of_scale hμi) (Frame.ne_zero_of_scale hμj)
      (prod_lt_of_rev rfl rfl hτi hτj rev)
  refine ⟨hl, hk, ?_⟩
  have d := det_matching hFN (ci := κi • hi) (cj := κj • hj) (wi := μi • xi) (wj := μj • xj)
    (βi := 1 - hi ⬝ᵥ (N *ᵥ hi)) (βj := 1 - hj ⬝ᵥ (N *ᵥ hj))
    (τi := -1 - xi ⬝ᵥ (N *ᵥ xi)) (τj := -1 - xj ⬝ᵥ (N *ᵥ xj))
    (l := κi * κj * (hi ⬝ᵥ (N *ᵥ hj))) (κ := μi * μj * (xi ⬝ᵥ (N *ᵥ xj))) (ε := ε)
    (by rw [smul_reading]; exact Frame.beta_lam hκi)
    (by rw [smul_reading]; exact Frame.beta_lam hκj)
    (by rw [smul_reading]; exact Frame.tau_nu hμi)
    (by rw [smul_reading]; exact Frame.tau_nu hμj)
    (by rw [smul_reading])
    (by rw [smul_reading, dot_mulVec_comm hsym hj hi]; ring)
    (by rw [smul_reading])
    (by rw [smul_reading, dot_mulVec_comm hsym xj xi]; ring)
    (by rw [smul_reading]; exact e11)
    (by rw [smul_reading, dot_mulVec_comm hsym xi hi]; linear_combination e11)
    (by rw [smul_reading]; exact e12)
    (by rw [smul_reading, dot_mulVec_comm hsym xj hi]; linear_combination e12)
    (by rw [smul_reading]; exact e21)
    (by rw [smul_reading, dot_mulVec_comm hsym xi hj]; linear_combination e21)
    (by rw [smul_reading]; exact e22)
    (by rw [smul_reading, dot_mulVec_comm hsym xj hj]; linear_combination e22)
  have c1 : -(1 - hi ⬝ᵥ (N *ᵥ hi)) * (κi * κi) = -1 := by linear_combination -hκi
  have c2 : -(1 - hj ⬝ᵥ (N *ᵥ hj)) * (κj * κj) = -1 := by linear_combination -hκj
  have c3 : (-1 - xi ⬝ᵥ (N *ᵥ xi)) * (μi * μi) = 1 := by linear_combination hμi
  have c4 : (-1 - xj ⬝ᵥ (N *ᵥ xj)) * (μj * μj) = 1 := by linear_combination hμj
  have em : F + (-(1 - hi ⬝ᵥ (N *ᵥ hi))) • atomMatrix (κi • hi)
        + (-(1 - hj ⬝ᵥ (N *ᵥ hj))) • atomMatrix (κj • hj)
        + (-1 - xi ⬝ᵥ (N *ᵥ xi)) • atomMatrix (μi • xi)
        + (-1 - xj ⬝ᵥ (N *ᵥ xj)) • atomMatrix (μj • xj)
      = F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj := by
    rw [Light9.atomMatrix_smul, Light9.atomMatrix_smul, Light9.atomMatrix_smul,
      Light9.atomMatrix_smul, smul_smul, smul_smul, smul_smul, smul_smul, c1, c2, c3, c4]
    simp only [neg_smul, one_smul]
    abel
  rw [em, h0] at d
  have hprod := (mul_eq_zero.mp d.symm).resolve_left hdet
  have hpos : 0 < (1 - hi ⬝ᵥ (N *ᵥ hi)) * (1 - hj ⬝ᵥ (N *ᵥ hj)) * (-1 - xi ⬝ᵥ (N *ᵥ xi))
      * (-1 - xj ⬝ᵥ (N *ᵥ xj)) := mul_pos (mul_pos (mul_pos hβi hβj) hτi) hτj
  have h2 := (mul_eq_zero.mp hprod).resolve_left hpos.ne'
  have hk1 : μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) - 1 ≠ 0 := by
    intro h
    have e : μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) = 1 := by linarith
    rw [e] at hk
    norm_num at hk
  have hl1 : κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) - 1 ≠ 0 := by
    intro h
    have e : κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) = 1 := by linarith
    rw [e] at hl
    norm_num at hl
  have h3 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk1 hl1)
  linarith

/-- **THE TYPE OF TWO COLUMNS (CF13, step 3).**  Two pivot atoms `hᵢ, hⱼ` with positive numbers
`β`, two light atoms `xᵢ, xⱼ` with positive numbers `τ`, the four squares `β τ` of the cross
readings, the root step of the pivot pair and the reverse Cauchy-Schwarz inequality of the
light pair.  The gap of the third pivot atom and the two light atoms has the determinant
zero.  Then the two columns of cross readings are proportional.  If the product of the four
signs is `-1`, the determinant is `det F β β τ τ (K² - 1) (Λ² - 1)`, and it is not zero. -/
theorem same_type {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det ≠ 0) {hi hj xi xj : Fin 3 → ℝ}
    (hβi : 0 < 1 - hi ⬝ᵥ (N *ᵥ hi)) (hβj : 0 < 1 - hj ⬝ᵥ (N *ᵥ hj))
    (hτi : 0 < -1 - xi ⬝ᵥ (N *ᵥ xi)) (hτj : 0 < -1 - xj ⬝ᵥ (N *ᵥ xj))
    (qii : (hi ⬝ᵥ (N *ᵥ xi)) ^ 2 = (1 - hi ⬝ᵥ (N *ᵥ hi)) * (-1 - xi ⬝ᵥ (N *ᵥ xi)))
    (qij : (hi ⬝ᵥ (N *ᵥ xj)) ^ 2 = (1 - hi ⬝ᵥ (N *ᵥ hi)) * (-1 - xj ⬝ᵥ (N *ᵥ xj)))
    (qji : (hj ⬝ᵥ (N *ᵥ xi)) ^ 2 = (1 - hj ⬝ᵥ (N *ᵥ hj)) * (-1 - xi ⬝ᵥ (N *ᵥ xi)))
    (qjj : (hj ⬝ᵥ (N *ᵥ xj)) ^ 2 = (1 - hj ⬝ᵥ (N *ᵥ hj)) * (-1 - xj ⬝ᵥ (N *ᵥ xj)))
    (root : (1 - hi ⬝ᵥ (N *ᵥ hi)) * (1 - hj ⬝ᵥ (N *ᵥ hj)) < (hi ⬝ᵥ (N *ᵥ hj)) ^ 2)
    (rev : xi ⬝ᵥ (N *ᵥ xi) * (xj ⬝ᵥ (N *ᵥ xj)) ≤ (xi ⬝ᵥ (N *ᵥ xj)) ^ 2)
    (h0 : (F - atomMatrix hi - atomMatrix hj + atomMatrix xi + atomMatrix xj).det = 0) :
    hi ⬝ᵥ (N *ᵥ xi) * (hj ⬝ᵥ (N *ᵥ xj)) = hi ⬝ᵥ (N *ᵥ xj) * (hj ⬝ᵥ (N *ᵥ xi)) := by
  obtain ⟨κi, κj, -, μi, μj, -, hκi, hκj, -, hμi, hμj, -, c11, c12, -, c21, -⟩ :=
    exists_gauge hβi hβj hβj hτi hτj hτj qii qij qij qji qji
  obtain ⟨hl, hk, hrel⟩ := matching_relation hFN hsym hdet hκi hκj hμi hμj c11 c12 c21 rfl
    root rev h0
  have hε : (κj * μj * (hj ⬝ᵥ (N *ᵥ xj))) ^ 2 = 1 := sq_cross_eq_one hκj hμj qjj
  have hεm : κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) = -1 := by
    have e : (κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) - 1) * (κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) + 1) = 0 := by
      linear_combination hε
    rcases mul_eq_zero.mp e with h | h
    · exfalso
      have h1 : κj * μj * (hj ⬝ᵥ (N *ᵥ xj)) = 1 := by linarith
      rw [h1] at hrel
      have hz : (μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) + 1) * (κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) + 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp hz with h' | h'
      · have e' : μi * μj * (xi ⬝ᵥ (N *ᵥ xj)) = -1 := by linarith
        rw [e'] at hk
        norm_num at hk
      · have e' : κi * κj * (hi ⬝ᵥ (N *ᵥ hj)) = -1 := by linarith
        rw [e'] at hl
        norm_num at hl
    · linarith
  have hne : κi * κj * μi * μj ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Frame.ne_zero_of_scale hκi)
      (Frame.ne_zero_of_scale hκj)) (Frame.ne_zero_of_scale hμi)) (Frame.ne_zero_of_scale hμj)
  have e : κi * κj * μi * μj * (hi ⬝ᵥ (N *ᵥ xi) * (hj ⬝ᵥ (N *ᵥ xj))
      - hi ⬝ᵥ (N *ᵥ xj) * (hj ⬝ᵥ (N *ᵥ xi))) = 0 := by
    linear_combination (κj * μj * (hj ⬝ᵥ (N *ᵥ xj))) * c11 - hεm
      - (κj * μi * (hj ⬝ᵥ (N *ᵥ xi))) * c12 - c21
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hne)

/-! ## The pivot atoms are a basis -/

/-- **THE PIVOT ATOMS ARE A BASIS (CF13, step 1).**  The pivot atoms are in one plane with the
normal `n = h₂ × h₃`, and the two columns of `x₂` and `x₃` are proportional in the rows two
and three.  Then a combination of `x₂` and `x₃` is a multiple of `n`, so the plane of `x₂`
and `x₃` holds `n`.  With the normal `l = x₂ × x₃` of this plane, the Parseval identity at
`n` and `l` has one term `r₁ (x₁ ⬝ n) (x₁ ⬝ l) = 0`.  The weight `r₁` is not zero, so the
quadric `n lᵀ + l nᵀ` is zero at the six atoms. -/
theorem false_of_coplanar {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 : ℝ} (hFN : lightTripleGap h1 h2 h3 * N = 1)
    (hNF : N * lightTripleGap h1 h2 h3 = 1) (hdep : h1 ⬝ᵥ (h2 ⨯₃ h3) = 0)
    (hc23 : h2 ⨯₃ h3 ≠ 0) (hcx : x2 ⨯₃ x3 ≠ 0)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) (hr1 : r1 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (n22 : h2 ⬝ᵥ (N *ᵥ x2) ≠ 0)
    (hsame : h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x3)) = h2 ⬝ᵥ (N *ᵥ x3) * (h3 ⬝ᵥ (N *ᵥ x2))) :
    False := by
  obtain ⟨hFn, -⟩ := coplanar_normal hNF hdep
  have hspan := coplanar_span hFN hFn hc23
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = h2 ⨯₃ h3 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin 3 → ℝ, l = x2 ⨯₃ x3 := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by rw [hn]; exact hc23
  have hl0 : l ≠ 0 := by rw [hl]; exact hcx
  have hn1 : h1 ⬝ᵥ n = 0 := by rw [hn]; exact hdep
  have hn2 : h2 ⬝ᵥ n = 0 := by rw [hn]; exact dot_self_cross h2 h3
  have hn3 : h3 ⬝ᵥ n = 0 := by rw [hn]; exact dot_cross_self h2 h3
  have hl2 : x2 ⬝ᵥ l = 0 := by rw [hl]; exact dot_self_cross x2 x3
  have hl3 : x3 ⬝ᵥ l = 0 := by rw [hl]; exact dot_cross_self x2 x3
  -- a combination of the two light atoms with zero readings at `h₂` and `h₃`
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℝ,
      z = (h2 ⬝ᵥ (N *ᵥ x3)) • x2 - (h2 ⬝ᵥ (N *ᵥ x2)) • x3 := ⟨_, rfl⟩
  have e2 : h2 ⬝ᵥ (N *ᵥ z) = 0 := by
    rw [hz, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have e3 : h3 ⬝ᵥ (N *ᵥ z) = 0 := by
    rw [hz, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -hsame
  obtain ⟨c, hc⟩ := hspan z e2 e3
  rw [← hn] at hc
  have hzl : z ⬝ᵥ l = 0 := by
    rw [hz, sub_dotProduct, smul_dotProduct, smul_dotProduct, hl2, hl3]
    simp
  have hcne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, hz] at hc
    have h := comb_eq_zero_of_cross_ne (a := h2 ⬝ᵥ (N *ᵥ x3)) (b := -(h2 ⬝ᵥ (N *ᵥ x2))) hcx
      (by rw [neg_smul, ← sub_eq_add_neg]; exact hc)
    exact n22 (neg_eq_zero.mp h.2)
  have hnl : n ⬝ᵥ l = 0 := by
    rw [hc, smul_dotProduct, smul_eq_mul] at hzl
    exact (mul_eq_zero.mp hzl).resolve_left hcne
  -- the Parseval identity at `n` and `l` has one term
  have P := parseval_dot hpars n l
  rw [hn1, hn2, hn3, hl2, hl3, hnl] at P
  have hx1 : (x1 ⬝ᵥ n) * (x1 ⬝ᵥ l) = 0 := by
    have e : r1 * ((x1 ⬝ᵥ n) * (x1 ⬝ᵥ l)) = 0 := by linear_combination P
    exact (mul_eq_zero.mp e).resolve_left hr1
  -- the common quadric
  have hS := hquad (vecMulVec n l + vecMulVec l n)
    (by rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm])
    (by rw [quad_rank_two, dotProduct_comm n h1, hn1]; ring)
    (by rw [quad_rank_two, dotProduct_comm n h2, hn2]; ring)
    (by rw [quad_rank_two, dotProduct_comm n h3, hn3]; ring)
    (by rw [quad_rank_two, dotProduct_comm n x1, dotProduct_comm l x1]
        linear_combination 2 * hx1)
    (by rw [quad_rank_two, dotProduct_comm l x2, hl2]; ring)
    (by rw [quad_rank_two, dotProduct_comm l x3, hl3]; ring)
  have q2 := quad_rank_two n l (n + l)
  rw [hS, zero_mulVec, dotProduct_zero, dotProduct_add, dotProduct_add, hnl,
    dotProduct_comm l n, hnl] at q2
  nlinarith [mul_pos (dot_self_pos hn0) (dot_self_pos hl0)]

/-! ## The twin case -/

/-- **THE TWIN CASE (CF13, step 4, the twin identity of CF10 1.4).**  A nonzero combination
`p = c₂ h₂ + c₃ h₃` has the reading zero at each light atom.  Put `u = N p` and `l = h₂ × h₃`.
Then `uᵀ F l = p ⬝ l = 0`, and the Parseval identity gives
`(1 - s₁) (h₁ ⬝ u) (h₁ ⬝ l) = 0`.  The weight `s₁` is not one, so the quadric `u lᵀ + l uᵀ` is
zero at the six atoms.  No basis hypothesis is necessary. -/
theorem false_of_twin {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 : ℝ} (hFN : lightTripleGap h1 h2 h3 * N = 1) (hsym : Nᵀ = N)
    (hc23 : h2 ⨯₃ h3 ≠ 0)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) (hs1 : s1 ≠ 1)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    {c2 c3 : ℝ} (hc : c2 ≠ 0 ∨ c3 ≠ 0)
    (e1 : c2 * (h2 ⬝ᵥ (N *ᵥ x1)) + c3 * (h3 ⬝ᵥ (N *ᵥ x1)) = 0)
    (e2 : c2 * (h2 ⬝ᵥ (N *ᵥ x2)) + c3 * (h3 ⬝ᵥ (N *ᵥ x2)) = 0)
    (e3 : c2 * (h2 ⬝ᵥ (N *ᵥ x3)) + c3 * (h3 ⬝ᵥ (N *ᵥ x3)) = 0) : False := by
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ, p = c2 • h2 + c3 • h3 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, u = N *ᵥ p := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin 3 → ℝ, l = h2 ⨯₃ h3 := ⟨_, rfl⟩
  have hl0 : l ≠ 0 := by rw [hl]; exact hc23
  have hp0 : p ≠ 0 := by
    intro h0
    rw [hp] at h0
    obtain ⟨z2, z3⟩ := comb_eq_zero_of_cross_ne hc23 h0
    rcases hc with h | h
    · exact h z2
    · exact h z3
  have hFu : lightTripleGap h1 h2 h3 *ᵥ u = p := by rw [hu, mulVec_mulVec, hFN, one_mulVec]
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hFu
    exact hp0 hFu.symm
  have hl2 : h2 ⬝ᵥ l = 0 := by rw [hl]; exact dot_self_cross h2 h3
  have hl3 : h3 ⬝ᵥ l = 0 := by rw [hl]; exact dot_cross_self h2 h3
  have hux : ∀ x : Fin 3 → ℝ, c2 * (h2 ⬝ᵥ (N *ᵥ x)) + c3 * (h3 ⬝ᵥ (N *ᵥ x)) = 0 →
      x ⬝ᵥ u = 0 := by
    intro x hx
    rw [hu, dot_mulVec_comm hsym x p, hp, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    exact hx
  have hu1 := hux x1 e1
  have hu2 := hux x2 e2
  have hu3 := hux x3 e3
  -- the twin identity
  have hpl : p ⬝ᵥ l = 0 := by
    rw [hp, add_dotProduct, smul_dotProduct, smul_dotProduct, hl2, hl3]
    simp
  have hF : l ⬝ᵥ (lightTripleGap h1 h2 h3 *ᵥ u)
      = (h1 ⬝ᵥ l) * (h1 ⬝ᵥ u) + (h2 ⬝ᵥ l) * (h2 ⬝ᵥ u) + (h3 ⬝ᵥ l) * (h3 ⬝ᵥ u) - l ⬝ᵥ u := by
    rw [lightTripleGap, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_add, dot_atomMatrix_mulVec, dot_atomMatrix_mulVec,
      dot_atomMatrix_mulVec]
  rw [hFu, dotProduct_comm l p, hpl, hl2, hl3] at hF
  have P := parseval_dot hpars l u
  rw [hl2, hl3, hu1, hu2, hu3] at P
  have hh1 : (h1 ⬝ᵥ l) * (h1 ⬝ᵥ u) = 0 := by
    have e : (1 - s1) * ((h1 ⬝ᵥ l) * (h1 ⬝ᵥ u)) = 0 := by linear_combination -hF - P
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hs1.symm)
  -- the common quadric
  have hS := hquad (vecMulVec u l + vecMulVec l u)
    (by rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm])
    (by rw [quad_rank_two, dotProduct_comm u h1, dotProduct_comm l h1]
        linear_combination 2 * hh1)
    (by rw [quad_rank_two, dotProduct_comm l h2, hl2]; ring)
    (by rw [quad_rank_two, dotProduct_comm l h3, hl3]; ring)
    (by rw [quad_rank_two, dotProduct_comm u x1, hu1]; ring)
    (by rw [quad_rank_two, dotProduct_comm u x2, hu2]; ring)
    (by rw [quad_rank_two, dotProduct_comm u x3, hu3]; ring)
  have q1 := quad_rank_two u l u
  have q2 := quad_rank_two u l (u + l)
  rw [hS, zero_mulVec, dotProduct_zero] at q1 q2
  have huu := dot_self_pos hu0
  have hll := dot_self_pos hl0
  have hlu : l ⬝ᵥ u = 0 := by
    rcases mul_eq_zero.mp q1.symm with h | h
    · linarith
    · exact h
  rw [dotProduct_add, dotProduct_add, dotProduct_comm u l, hlu] at q2
  nlinarith [mul_pos huu hll]

/-! ## The generalized corner law -/

/-- **THE GENERALIZED CORNER LAW, THE NULL VECTOR (CF13 Lemma GC, step (B4)).**  The matrix
`LL` of the pivot form has the diagonal `-1`, the entries `aₖ - 1` and `bₖ - 1` of the two
sides, and the cross block `J - 2 diag(t)`.  If `aₖ bₖ = 4 tᵢ tⱼ` for the three indices and no
`tᵢ` is zero, the matrix has a null vector `(u, w)` with `w ≠ 0`.  The six equations are the
six rows.  With `aₖ = -2 Aₖ` and `bₖ = -2 Bₖ` the hypothesis is `Aₖ Bₖ = tᵢ tⱼ`.

The null vector: `wᵢ = t₁ t₂ t₃ bᵢ rᵢ` and `uᵢ = -bⱼ bₖ tⱼ tₖ rᵢ / 2`, where `r ≠ 0` has
`Σ rᵢ = 0` and `Σ uᵢ = Σ wᵢ`. -/
theorem gc_null {a1 a2 a3 b1 b2 b3 t1 t2 t3 : ℝ} (h1 : a1 * b1 = 4 * t2 * t3)
    (h2 : a2 * b2 = 4 * t1 * t3) (h3 : a3 * b3 = 4 * t1 * t2) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0)
    (ht3 : t3 ≠ 0) :
    ∃ u1 u2 u3 w1 w2 w3 : ℝ, (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) ∧
      -(u1 + u2 + u3) + (w1 + w2 + w3) + a3 * u2 + a2 * u3 - 2 * t1 * w1 = 0 ∧
      -(u1 + u2 + u3) + (w1 + w2 + w3) + a3 * u1 + a1 * u3 - 2 * t2 * w2 = 0 ∧
      -(u1 + u2 + u3) + (w1 + w2 + w3) + a2 * u1 + a1 * u2 - 2 * t3 * w3 = 0 ∧
      (u1 + u2 + u3) - (w1 + w2 + w3) - 2 * t1 * u1 + b3 * w2 + b2 * w3 = 0 ∧
      (u1 + u2 + u3) - (w1 + w2 + w3) - 2 * t2 * u2 + b3 * w1 + b1 * w3 = 0 ∧
      (u1 + u2 + u3) - (w1 + w2 + w3) - 2 * t3 * u3 + b2 * w1 + b1 * w2 = 0 := by
  have hb1 : b1 ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    exact mul_ne_zero (mul_ne_zero (by norm_num) ht2) ht3 h1.symm
  have hb2 : b2 ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact mul_ne_zero (mul_ne_zero (by norm_num) ht1) ht3 h2.symm
  have hb3 : b3 ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h3
    exact mul_ne_zero (mul_ne_zero (by norm_num) ht1) ht2 h3.symm
  obtain ⟨r1, r2, r3, hr, hsum, hg⟩ := exists_ne_zero_orthogonal
    (b2 * b3 * t2 * t3 / 2 + t1 * t2 * t3 * b1) (b1 * b3 * t1 * t3 / 2 + t1 * t2 * t3 * b2)
    (b1 * b2 * t1 * t2 / 2 + t1 * t2 * t3 * b3)
  have hT : t1 * t2 * t3 ≠ 0 := mul_ne_zero (mul_ne_zero ht1 ht2) ht3
  refine ⟨-(b2 * b3 * t2 * t3 * r1) / 2, -(b1 * b3 * t1 * t3 * r2) / 2,
    -(b1 * b2 * t1 * t2 * r3) / 2, t1 * t2 * t3 * b1 * r1, t1 * t2 * t3 * b2 * r2,
    t1 * t2 * t3 * b3 * r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hr with h | h | h
    · exact Or.inl (mul_ne_zero (mul_ne_zero hT hb1) h)
    · exact Or.inr (Or.inl (mul_ne_zero (mul_ne_zero hT hb2) h))
    · exact Or.inr (Or.inr (mul_ne_zero (mul_ne_zero hT hb3) h))
  · linear_combination hg - 2 * t1 ^ 2 * t2 * t3 * b1 * hsum - (b1 * t1 * t3 * r2 / 2) * h3
      - (b1 * t1 * t2 * r3 / 2) * h2
  · linear_combination hg - 2 * t2 ^ 2 * t1 * t3 * b2 * hsum - (b2 * t2 * t3 * r1 / 2) * h3
      - (b2 * t2 * t1 * r3 / 2) * h1
  · linear_combination hg - 2 * t3 ^ 2 * t1 * t2 * b3 * hsum - (b3 * t3 * t2 * r1 / 2) * h2
      - (b3 * t3 * t1 * r2 / 2) * h1
  · linear_combination -hg + t1 * t2 * t3 * b2 * b3 * hsum
  · linear_combination -hg + t1 * t2 * t3 * b1 * b3 * hsum
  · linear_combination -hg + t1 * t2 * t3 * b1 * b2 * hsum

/-- **A NULL VECTOR OF THE GAP OF THE LIGHT ATOMS FROM SIX READINGS.**  The gap `F` of the
pivot atoms has the right inverse `N`.  A combination `z = Σ Uᵢ hᵢ + Σ Wⱼ xⱼ` has the readings
`hᵢᵀ N z = Uᵢ` and `xⱼᵀ N z = -Wⱼ`, and one `Wⱼ` is not zero.  Then `y = N z` is a nonzero
null vector of the gap of the light atoms: `F y = z` gives `y = -Σ Wⱼ xⱼ = Σ (xⱼ ⬝ y) xⱼ`. -/
theorem det_light_eq_zero_of_readings {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ}
    {N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : lightTripleGap h1 h2 h3 * N = 1)
    {U1 U2 U3 W1 W2 W3 : ℝ} (hW : W1 ≠ 0 ∨ W2 ≠ 0 ∨ W3 ≠ 0)
    (r1 : h1 ⬝ᵥ (N *ᵥ (U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3)) = U1)
    (r2 : h2 ⬝ᵥ (N *ᵥ (U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3)) = U2)
    (r3 : h3 ⬝ᵥ (N *ᵥ (U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3)) = U3)
    (c1 : x1 ⬝ᵥ (N *ᵥ (U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3)) = -W1)
    (c2 : x2 ⬝ᵥ (N *ᵥ (U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3)) = -W2)
    (c3 : x3 ⬝ᵥ (N *ᵥ (U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3)) = -W3) :
    (lightTripleGap x1 x2 x3).det = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → ℝ,
      y = N *ᵥ (U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3) := ⟨_, rfl⟩
  rw [← hy] at r1 r2 r3 c1 c2 c3
  have hFy : lightTripleGap h1 h2 h3 *ᵥ y
      = U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3 := by
    rw [hy, mulVec_mulVec, hFN, one_mulVec]
  rw [gap_mulVec, r1, r2, r3] at hFy
  have hyX : y = -(W1 • x1 + W2 • x2 + W3 • x3) := by
    calc y = U1 • h1 + U2 • h2 + U3 • h3 - (U1 • h1 + U2 • h2 + U3 • h3 - y) := by abel
      _ = U1 • h1 + U2 • h2 + U3 • h3
          - (U1 • h1 + U2 • h2 + U3 • h3 + W1 • x1 + W2 • x2 + W3 • x3) := by rw [hFy]
      _ = -(W1 • x1 + W2 • x2 + W3 • x3) := by abel
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at c1 c2 c3
    rcases hW with h | h | h
    · exact h (neg_eq_zero.mp c1.symm)
    · exact h (neg_eq_zero.mp c2.symm)
    · exact h (neg_eq_zero.mp c3.symm)
  have hzero : lightTripleGap x1 x2 x3 *ᵥ y = 0 := by
    rw [gap_mulVec, c1, c2, c3]
    nth_rewrite 1 [hyX]
    simp only [neg_smul]
    abel
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy0, hzero⟩

/-- **THE GENERALIZED CORNER LAW (CF13 Lemma GC).**  The gap `F` of the pivot atoms has the
symmetric right inverse `N`.  In a gauge with `κᵢ² βᵢ = 1` and `μⱼ² τⱼ = 1` the scaled cross
readings are the entries of `J - 2 diag(t₁, t₂, t₃)`, no `tᵢ` is zero, and the three pairs have
`(Λᵢⱼ + 1) (Kᵢⱼ + 1) = 4 tᵢ tⱼ` (that is `Aₖ Bₖ = tᵢ tⱼ`: the three matching triples are tight
on the first branch).  Then the gap of the light atoms has the determinant zero.  The proof
has no `6 × 6` determinant: `Gtz.Pivot.gc_null` gives a null vector of the matrix `LL`, and
`Gtz.Pivot.det_light_eq_zero_of_readings` moves it to the gap.  Blind to the field. -/
theorem det_light_eq_zero {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hFN : lightTripleGap h1 h2 h3 * N = 1) (hsym : Nᵀ = N)
    {κ1 κ2 κ3 μ1 μ2 μ3 t1 t2 t3 : ℝ}
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = 1 - 2 * t1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 1) (c21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1)
    (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = 1 - 2 * t2) (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1) (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = 1 - 2 * t3)
    (g1 : (κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) + 1) * (μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) + 1)
      = 4 * t2 * t3)
    (g2 : (κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) + 1) * (μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) + 1)
      = 4 * t1 * t3)
    (g3 : (κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) + 1) * (μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) + 1)
      = 4 * t1 * t2)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0) :
    (lightTripleGap x1 x2 x3).det = 0 := by
  obtain ⟨u1, u2, u3, w1, w2, w3, hw, E1, E2, E3, F1, F2, F3⟩ := gc_null g1 g2 g3 ht1 ht2 ht3
  have hκ1ne := Frame.ne_zero_of_scale hκ1
  have hκ2ne := Frame.ne_zero_of_scale hκ2
  have hκ3ne := Frame.ne_zero_of_scale hκ3
  have hμ1ne := Frame.ne_zero_of_scale hμ1
  have hμ2ne := Frame.ne_zero_of_scale hμ2
  have hμ3ne := Frame.ne_zero_of_scale hμ3
  -- the readings in the other sequence
  have s21 : h2 ⬝ᵥ (N *ᵥ h1) = h1 ⬝ᵥ (N *ᵥ h2) := dot_mulVec_comm hsym _ _
  have s31 : h3 ⬝ᵥ (N *ᵥ h1) = h1 ⬝ᵥ (N *ᵥ h3) := dot_mulVec_comm hsym _ _
  have s32 : h3 ⬝ᵥ (N *ᵥ h2) = h2 ⬝ᵥ (N *ᵥ h3) := dot_mulVec_comm hsym _ _
  have y21 : x2 ⬝ᵥ (N *ᵥ x1) = x1 ⬝ᵥ (N *ᵥ x2) := dot_mulVec_comm hsym _ _
  have y31 : x3 ⬝ᵥ (N *ᵥ x1) = x1 ⬝ᵥ (N *ᵥ x3) := dot_mulVec_comm hsym _ _
  have y32 : x3 ⬝ᵥ (N *ᵥ x2) = x2 ⬝ᵥ (N *ᵥ x3) := dot_mulVec_comm hsym _ _
  have z11 : x1 ⬝ᵥ (N *ᵥ h1) = h1 ⬝ᵥ (N *ᵥ x1) := dot_mulVec_comm hsym _ _
  have z12 : x1 ⬝ᵥ (N *ᵥ h2) = h2 ⬝ᵥ (N *ᵥ x1) := dot_mulVec_comm hsym _ _
  have z13 : x1 ⬝ᵥ (N *ᵥ h3) = h3 ⬝ᵥ (N *ᵥ x1) := dot_mulVec_comm hsym _ _
  have z21 : x2 ⬝ᵥ (N *ᵥ h1) = h1 ⬝ᵥ (N *ᵥ x2) := dot_mulVec_comm hsym _ _
  have z22 : x2 ⬝ᵥ (N *ᵥ h2) = h2 ⬝ᵥ (N *ᵥ x2) := dot_mulVec_comm hsym _ _
  have z23 : x2 ⬝ᵥ (N *ᵥ h3) = h3 ⬝ᵥ (N *ᵥ x2) := dot_mulVec_comm hsym _ _
  have z31 : x3 ⬝ᵥ (N *ᵥ h1) = h1 ⬝ᵥ (N *ᵥ x3) := dot_mulVec_comm hsym _ _
  have z32 : x3 ⬝ᵥ (N *ᵥ h2) = h2 ⬝ᵥ (N *ᵥ x3) := dot_mulVec_comm hsym _ _
  have z33 : x3 ⬝ᵥ (N *ᵥ h3) = h3 ⬝ᵥ (N *ᵥ x3) := dot_mulVec_comm hsym _ _
  refine det_light_eq_zero_of_readings hFN (U1 := κ1 * u1) (U2 := κ2 * u2) (U3 := κ3 * u3)
    (W1 := μ1 * w1) (W2 := μ2 * w2) (W3 := μ3 * w3) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hw with h | h | h
    · exact Or.inl (mul_ne_zero hμ1ne h)
    · exact Or.inr (Or.inl (mul_ne_zero hμ2ne h))
    · exact Or.inr (Or.inr (mul_ne_zero hμ3ne h))
  · rw [reading_comb]
    refine mul_left_cancel₀ hκ1ne ?_
    linear_combination (-u1) * hκ1 + w1 * c11 + w2 * c12 + w3 * c13 + E1
  · rw [reading_comb, s21]
    refine mul_left_cancel₀ hκ2ne ?_
    linear_combination (-u2) * hκ2 + w1 * c21 + w2 * c22 + w3 * c23 + E2
  · rw [reading_comb, s31, s32]
    refine mul_left_cancel₀ hκ3ne ?_
    linear_combination (-u3) * hκ3 + w1 * c31 + w2 * c32 + w3 * c33 + E3
  · rw [reading_comb, z11, z12, z13]
    refine mul_left_cancel₀ hμ1ne ?_
    linear_combination u1 * c11 + u2 * c21 + u3 * c31 - w1 * hμ1 + F1
  · rw [reading_comb, z21, z22, z23, y21]
    refine mul_left_cancel₀ hμ2ne ?_
    linear_combination u1 * c12 + u2 * c22 + u3 * c32 - w2 * hμ2 + F2
  · rw [reading_comb, z31, z32, z33, y31, y32]
    refine mul_left_cancel₀ hμ3ne ?_
    linear_combination u1 * c13 + u2 * c23 + u3 * c33 - w3 * hμ3 + F3

/-! ## Theorem H11 in the pivot form -/

/-- Two numbers with equal squares that are not equal are opposite. -/
theorem eq_neg_of_sq_eq_of_ne {p q : ℝ} (h : p ^ 2 = q ^ 2) (hne : p ≠ q) : p = -q := by
  have e : (p - q) * (p + q) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h' | h'
  · exact absurd (sub_eq_zero.mp h') hne
  · exact eq_neg_of_add_eq_zero_left h'

/-- Four cross readings have the squares `β τ`, `β' τ'`, `β' τ` and `β τ'`.  Then the two
products of opposite corners have equal squares. -/
theorem cross_sq_eq {a b c d β β' τ τ' : ℝ} (ha : a ^ 2 = β * τ) (hb : b ^ 2 = β' * τ')
    (hc : c ^ 2 = β' * τ) (hd : d ^ 2 = β * τ') : (a * b) ^ 2 = (c * d) ^ 2 := by
  linear_combination b ^ 2 * ha + β * τ * hb - d ^ 2 * hc - β' * τ * hd

/-- **THE ROW OF `h₁` IS NOT PROPORTIONAL (CF13, steps (B1), (B2)).**  The pivot atoms are a
basis, the light atoms `x₂, x₃` are not parallel, and their columns are proportional in the
rows two and three.  Then the columns are not proportional in the rows one and two.  If they
are, a nonzero combination of `x₂` and `x₃` has the reading zero at each pivot atom. -/
theorem row_not_proportional {h1 h2 h3 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hFN : lightTripleGap h1 h2 h3 * N = 1) (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0)
    (hcx : x2 ⨯₃ x3 ≠ 0) (n22 : h2 ⬝ᵥ (N *ᵥ x2) ≠ 0)
    (hsame : h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x3)) = h2 ⬝ᵥ (N *ᵥ x3) * (h3 ⬝ᵥ (N *ᵥ x2))) :
    h1 ⬝ᵥ (N *ᵥ x3) * (h2 ⬝ᵥ (N *ᵥ x2)) ≠ h1 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x3)) := by
  intro hE
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℝ,
      z = (h2 ⬝ᵥ (N *ᵥ x3)) • x2 - (h2 ⬝ᵥ (N *ᵥ x2)) • x3 := ⟨_, rfl⟩
  have r1 : h1 ⬝ᵥ (N *ᵥ z) = 0 := by
    rw [hz, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -hE
  have r2 : h2 ⬝ᵥ (N *ᵥ z) = 0 := by
    rw [hz, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have r3 : h3 ⬝ᵥ (N *ᵥ z) = 0 := by
    rw [hz, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -hsame
  have hNz : N *ᵥ z = 0 := eq_zero_of_orthogonal_frame hbasis
    (by rw [dotProduct_comm]; exact r1) (by rw [dotProduct_comm]; exact r2)
    (by rw [dotProduct_comm]; exact r3)
  have hz0 : z = 0 := by
    have h := congrArg (fun v => lightTripleGap h1 h2 h3 *ᵥ v) hNz
    simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h
    exact h
  rw [hz] at hz0
  have h := comb_eq_zero_of_cross_ne (a := h2 ⬝ᵥ (N *ᵥ x3)) (b := -(h2 ⬝ᵥ (N *ᵥ x2))) hcx
    (by rw [neg_smul, ← sub_eq_add_neg]; exact hz0)
  exact n22 (neg_eq_zero.mp h.2)

/-- **THE CORNER CASE OF THEOREM H11 (CF13, step 5).**  The readings of the six atoms have the
squares `βᵢ τⱼ` at each place other than `(1, 1)`, each `βᵢ` and each `τⱼ` is positive, and the
place `(1, 1)` does not have the square `β₁ τ₁`.  The columns of `x₂, x₃` are proportional in
the rows two and three (`R1`), and the two other relations have the sign `-1` (`R2`, `R3`).
The three matching triples have the determinant zero.  Then a gauge has the cross block
`[[e, 1, 1], [1, -1, 1], [1, 1, -1]]` with `e ≠ 1`, the three matching triples give
`(Λ₂₃ + 1) (K₂₃ + 1) = 4` and `(Λ₁ⱼ + 1) (K₁ⱼ + 1) = 2 (1 - e)`, and the generalized corner law
gives a gap of the light atoms with the determinant zero. -/
theorem det_light_eq_zero_of_twin_gauge {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ}
    {N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : lightTripleGap h1 h2 h3 * N = 1) (hsym : Nᵀ = N)
    (hdet : (lightTripleGap h1 h2 h3).det ≠ 0)
    (hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1)) (hβ2 : 0 < 1 - h2 ⬝ᵥ (N *ᵥ h2))
    (hβ3 : 0 < 1 - h3 ⬝ᵥ (N *ᵥ h3)) (hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1))
    (hτ2 : 0 < -1 - x2 ⬝ᵥ (N *ᵥ x2)) (hτ3 : 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3))
    (q12 : (h1 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2)))
    (q21 : (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)))
    (q22 : (h2 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2)))
    (q23 : (h2 ⬝ᵥ (N *ᵥ x3)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3)))
    (q32 : (h3 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2)))
    (hfree : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 ≠ (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)))
    (R1 : h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x3)) = h2 ⬝ᵥ (N *ᵥ x3) * (h3 ⬝ᵥ (N *ᵥ x2)))
    (R2 : h3 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x1)) = -(h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x1))))
    (R3 : h1 ⬝ᵥ (N *ᵥ x3) * (h2 ⬝ᵥ (N *ᵥ x2)) = -(h1 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x3))))
    (root23 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2)
    (root31 : (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (1 - h1 ⬝ᵥ (N *ᵥ h1)) < (h3 ⬝ᵥ (N *ᵥ h1)) ^ 2)
    (root21 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h1 ⬝ᵥ (N *ᵥ h1)) < (h2 ⬝ᵥ (N *ᵥ h1)) ^ 2)
    (rev23 : x2 ⬝ᵥ (N *ᵥ x2) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x2 ⬝ᵥ (N *ᵥ x3)) ^ 2)
    (rev31 : x3 ⬝ᵥ (N *ᵥ x3) * (x1 ⬝ᵥ (N *ᵥ x1)) ≤ (x3 ⬝ᵥ (N *ᵥ x1)) ^ 2)
    (rev21 : x2 ⬝ᵥ (N *ᵥ x2) * (x1 ⬝ᵥ (N *ᵥ x1)) ≤ (x2 ⬝ᵥ (N *ᵥ x1)) ^ 2)
    (d1 : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3).det = 0)
    (d2 : (lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x3
      + atomMatrix x1).det = 0)
    (d3 : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x1).det = 0) :
    (lightTripleGap x1 x2 x3).det = 0 := by
  -- the gauge: the cross block `[[e, 1, 1], [1, -1, 1], [1, 1, -1]]`
  obtain ⟨κ2, κ1, κ3, μ2, μ1, μ3, hκ2, hκ1, hκ3, hμ2, hμ1, hμ3, c22, c21, c23, c12, c32⟩ :=
    exists_gauge hβ2 hβ1 hβ3 hτ2 hτ1 hτ3 q22 q21 q23 q12 q32
  have c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1 := by
    linear_combination (-(κ2 * κ3 * μ2 * μ3)) * R1 + (κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3))) * c22
      - (κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2))) * c23 - c32
  have c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1 := by
    linear_combination (-(κ2 * κ3 * μ1 * μ2)) * R2 + (κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1))) * c32 + c21
      + (κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1))) * c22
  have c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 1 := by
    linear_combination (-(κ1 * κ2 * μ2 * μ3)) * R3 + (κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3))) * c22
      + (κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3))) * c12 + c23
  have he : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) ≠ 1 := by
    intro h
    apply hfree
    linear_combination ((1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1))
        * (κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) + 1)) * h
      - ((h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 * (μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)))) * hκ1
      - (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 * hμ1
  -- the three matching triples (step (B3))
  obtain ⟨-, -, g1⟩ := matching_relation hFN hsym hdet hκ2 hκ3 hμ2 hμ3 c22 c23 c32 c33
    root23 rev23 d1
  obtain ⟨-, -, g2⟩ := matching_relation hFN hsym hdet hκ3 hκ1 hμ3 hμ1 c33 c31 c13 rfl
    root31 rev31 d2
  obtain ⟨-, -, g3⟩ := matching_relation hFN hsym hdet hκ2 hκ1 hμ2 hμ1 c22 c21 c12 rfl
    root21 rev21 d3
  rw [dot_mulVec_comm hsym x3 x1, dot_mulVec_comm hsym h3 h1] at g2
  rw [dot_mulVec_comm hsym x2 x1, dot_mulVec_comm hsym h2 h1] at g3
  -- the generalized corner law (step (B4))
  exact det_light_eq_zero hFN hsym hκ1 hκ2 hκ3 hμ1 hμ2 hμ3
    (t1 := (1 - κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1))) / 2) (t2 := 1) (t3 := 1)
    (by ring) c12 c13 c21 (by linear_combination c22) c23 c31 c32 (by linear_combination c33)
    (by linear_combination g1) (by linear_combination g2) (by linear_combination g3)
    (fun h => he (by linear_combination (-2) * h)) one_ne_zero one_ne_zero

/-- **THE READINGS OF THE ELEVEN TRIPLES.**  The symmetric inverse `N` of the gap of the pivot
atoms, the positive numbers `β₂` and `β₃`, the root step of the three pivot pairs, the squares
`βᵢ τⱼ` of the eight cross readings other than the place `(1, 1)`, and the reverse
Cauchy-Schwarz inequality of the three light pairs. -/
structure TwinBase (h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  hFN : lightTripleGap h1 h2 h3 * N = 1
  hNF : N * lightTripleGap h1 h2 h3 = 1
  hsym : Nᵀ = N
  hdet : (lightTripleGap h1 h2 h3).det < 0
  hβ2 : 0 < 1 - h2 ⬝ᵥ (N *ᵥ h2)
  hβ3 : 0 < 1 - h3 ⬝ᵥ (N *ᵥ h3)
  root23 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2
  root31 : (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (1 - h1 ⬝ᵥ (N *ᵥ h1)) < (h3 ⬝ᵥ (N *ᵥ h1)) ^ 2
  root21 : (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (1 - h1 ⬝ᵥ (N *ᵥ h1)) < (h2 ⬝ᵥ (N *ᵥ h1)) ^ 2
  q12 : (h1 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2))
  q13 : (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 = (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3))
  q21 : (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1))
  q22 : (h2 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2))
  q23 : (h2 ⬝ᵥ (N *ᵥ x3)) ^ 2 = (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3))
  q31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1))
  q32 : (h3 ⬝ᵥ (N *ᵥ x2)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - x2 ⬝ᵥ (N *ᵥ x2))
  q33 : (h3 ⬝ᵥ (N *ᵥ x3)) ^ 2 = (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3))
  rev23 : x2 ⬝ᵥ (N *ᵥ x2) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x2 ⬝ᵥ (N *ᵥ x3)) ^ 2
  rev31 : x3 ⬝ᵥ (N *ᵥ x3) * (x1 ⬝ᵥ (N *ᵥ x1)) ≤ (x3 ⬝ᵥ (N *ᵥ x1)) ^ 2
  rev21 : x2 ⬝ᵥ (N *ᵥ x2) * (x1 ⬝ᵥ (N *ᵥ x1)) ≤ (x2 ⬝ᵥ (N *ᵥ x1)) ^ 2

/-- **The readings exist (CF13, step 0).**  The eight triples of two pivot atoms and one light
atom other than `h₂ h₃ x₁` are tight, the matching triple `h₁ x₂ x₃` is tight, each pivot atom
has a square norm above one, and the gap of the pivot atoms is not positive semidefinite.
The pair gaps of `h₁ h₂` and `h₁ h₃` are positive by `Gtz.Light9.pairGap_pos`: no weight is
necessary. -/
theorem exists_twinBase {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} (hh1 : 1 < h1 ⬝ᵥ h1)
    (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t131 : IsTightGap (lightTripleGap h1 h3 x1))
    (t132 : IsTightGap (lightTripleGap h1 h3 x2)) (t133 : IsTightGap (lightTripleGap h1 h3 x3))
    (t232 : IsTightGap (lightTripleGap h2 h3 x2)) (t233 : IsTightGap (lightTripleGap h2 h3 x3))
    (m1 : IsTightGap (lightTripleGap h1 x2 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ, TwinBase h1 h2 h3 x1 x2 x3 N := by
  obtain ⟨N, hFN, hNF, hsym, hdet, -⟩ := exists_inverse_gap t121 t131 t232 hH
  have Δ12 : 0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2 :=
    pairGap_pos hh1 t122 t123 m1.1
  have Δ13 : 0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2 :=
    pairGap_pos hh1 t132 t133 m1.1
  exact ⟨N, hFN, hNF, hsym, hdet,
    beta_pos_of hFN hdet (u := h1) (v := h3) (by simp only [lightTripleGap]; abel) Δ13,
    beta_pos_of hFN hdet (u := h1) (v := h2) (by simp only [lightTripleGap]; abel) Δ12,
    root_of hFN hsym hdet (g := h1) (by simp only [lightTripleGap]; abel) hh1,
    root_of hFN hsym hdet (g := h2) (by simp only [lightTripleGap]; abel) hh2,
    root_of hFN hsym hdet (g := h3) (by simp only [lightTripleGap]; abel) hh3,
    reading_sq_of hFN hsym hdet (by rw [gap_replace_first]; exact t232.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_first]; exact t233.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_second]; exact t131.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_second]; exact t132.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_second]; exact t133.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_third]; exact t121.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_third]; exact t122.2),
    reading_sq_of hFN hsym hdet (by rw [gap_replace_third]; exact t123.2),
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t122.1 x3),
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t123.1 x1),
    reading_sq_ge hFN hsym hdet (cross_form_nonneg t122.1 x1)⟩

/-- **The numbers `τ₂` and `τ₃` are positive (CF13, step 2).**  The proof has two cases: the
pivot atoms are in one plane, or they are a basis. -/
theorem TwinBase.tau_pos {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (b : TwinBase h1 h2 h3 x1 x2 x3 N) (hc23 : h2 ⨯₃ h3 ≠ 0) (hx2 : 1 < x2 ⬝ᵥ x2)
    (hx3 : 1 < x3 ⬝ᵥ x3) :
    0 < -1 - x2 ⬝ᵥ (N *ᵥ x2) ∧ 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3) := by
  by_cases hdep : h1 ⬝ᵥ (h2 ⨯₃ h3) = 0
  · obtain ⟨hFn, hNn⟩ := coplanar_normal b.hNF hdep
    have hspan := coplanar_span b.hFN hFn hc23
    exact ⟨coplanar_tau_pos hNn hspan hx2 b.hβ2 b.q22 b.q22 b.q32,
      coplanar_tau_pos hNn hspan hx3 b.hβ2 b.q23 b.q23 b.q33⟩
  · have hb : h2 ⬝ᵥ (h3 ⨯₃ h1) ≠ 0 := by
      rw [← triple_product_permutation]
      exact hdep
    have hx2ne : x2 ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hx2
      linarith
    have hx3ne : x3 ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hx3
      linarith
    exact ⟨tau_pos_of b.hFN hb hx2ne b.hβ2 b.q22 b.q32 b.q12,
      tau_pos_of b.hFN hb hx3ne b.hβ2 b.q23 b.q33 b.q13⟩

/-- **The free triple `h₂ h₃ x₁` is not tight (CF13, step (B2)).**  Its gap is not positive
semidefinite, and each pair of the triple is in a tight triple.  Then its determinant is
negative, and the reading at the place `(1, 1)` does not have the square `β₁ τ₁`. -/
theorem TwinBase.free_ne {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    (b : TwinBase h1 h2 h3 x1 x2 x3 N) (t121 : IsTightGap (lightTripleGap h1 h2 x1))
    (t131 : IsTightGap (lightTripleGap h1 h3 x1)) (t232 : IsTightGap (lightTripleGap h2 h3 x2))
    (hfree : ¬ (lightTripleGap h2 h3 x1).PosSemidef) :
    (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 ≠ (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) := by
  intro hE
  have hd := N1037.det_sub_add_atom b.hFN b.hsym h1 x1
  rw [gap_replace_first] at hd
  have hneg := (not_posSemidef_iff_det_neg_of_covered t232
    (isTightGap_of_eq t121 (show lightTripleGap h1 h2 x1 = lightTripleGap h2 x1 h1 by
      simp only [lightTripleGap]; abel))
    (isTightGap_of_eq t131 (show lightTripleGap h1 h3 x1 = lightTripleGap h3 x1 h1 by
      simp only [lightTripleGap]; abel))).mp hfree
  have e0 : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (1 + x1 ⬝ᵥ (N *ᵥ x1)) + (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = 0 := by
    linear_combination hE
  rw [hd, e0, mul_zero] at hneg
  exact lt_irrefl _ hneg

/-- **THEOREM H11 IN THE PIVOT FORM (CF13, section 3).**  Three pivot atoms `h₁, h₂, h₃` and
three light atoms `x₁, x₂, x₃` have a Parseval identity with a weight `s₁ ≠ 1` of `h₁` and a
weight `r₁ ≠ 0` of `x₁`, and no nonzero quadric is zero at the six atoms.  The eight triples of
two pivot atoms and one light atom other than `h₂ h₃ x₁` are tight, and the three matching
triples `h₁ x₂ x₃`, `h₂ x₁ x₃`, `h₃ x₁ x₂` are tight.  Then one of the gaps of `h₁ h₂ h₃`,
`h₂ h₃ x₁` and `x₁ x₂ x₃` is positive semidefinite.

The proof.  The readings of the inverse `N` of the gap of the pivot atoms have the squares
`βᵢ τⱼ`.  The matching triple `h₁ x₂ x₃` makes the columns of `x₂` and `x₃` proportional in the
rows two and three (`Gtz.Pivot.same_type`), and the pivot atoms are a basis
(`Gtz.Pivot.false_of_coplanar`).  If the column of `x₁` is proportional to them also, this is
the twin case (`Gtz.Pivot.false_of_twin`).  If not, the corner case
(`Gtz.Pivot.det_light_eq_zero_of_twin_gauge`) gives a gap of the light atoms with the
determinant zero.  Real-only. -/
theorem false_of_twinEleven_pivot {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) (hs1 : s1 ≠ 1) (hr1 : r1 ≠ 0)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx2 : 1 < x2 ⬝ᵥ x2) (hx3 : 1 < x3 ⬝ᵥ x3)
    (hc23 : h2 ⨯₃ h3 ≠ 0) (hcx : x2 ⨯₃ x3 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t131 : IsTightGap (lightTripleGap h1 h3 x1))
    (t132 : IsTightGap (lightTripleGap h1 h3 x2)) (t133 : IsTightGap (lightTripleGap h1 h3 x3))
    (t232 : IsTightGap (lightTripleGap h2 h3 x2)) (t233 : IsTightGap (lightTripleGap h2 h3 x3))
    (m1 : IsTightGap (lightTripleGap h1 x2 x3)) (m2 : IsTightGap (lightTripleGap h2 x1 x3))
    (m3 : IsTightGap (lightTripleGap h3 x1 x2))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hfree : ¬ (lightTripleGap h2 h3 x1).PosSemidef)
    (hX : ¬ (lightTripleGap x1 x2 x3).PosSemidef) : False := by
  obtain ⟨N, b⟩ := exists_twinBase (x1 := x1) hh1 hh2 hh3 t121 t122 t123 t131 t132 t133 t232
    t233 m1 hH
  obtain ⟨hτ2, hτ3⟩ := b.tau_pos hc23 hx2 hx3
  -- the determinants of the three matching triples as rank-four updates
  have d1 : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
    exact m1.2
  have d2 : (lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x3
      + atomMatrix x1).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x3
      + atomMatrix x1 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
    exact m2.2
  have d3 : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x1).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x1 = lightTripleGap h3 x1 x2 by simp only [lightTripleGap]; abel]
    exact m3.2
  -- step 3: the columns of `x₂` and `x₃` have one type
  have hsame := same_type b.hFN b.hsym b.hdet.ne b.hβ2 b.hβ3 hτ2 hτ3 b.q22 b.q23 b.q32 b.q33
    b.root23 b.rev23 d1
  have n22 : h2 ⬝ᵥ (N *ᵥ x2) ≠ 0 := by
    intro h
    have hp := mul_pos b.hβ2 hτ2
    rw [← b.q22, h] at hp
    norm_num at hp
  -- step 1: the pivot atoms are a basis
  have hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0 := fun hdep =>
    false_of_coplanar b.hFN b.hNF hdep hc23 hcx hpars hr1 hquad n22 hsame
  -- step 4: the twin case is not possible
  have hB : h3 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x1)) ≠ h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x1)) := by
    intro hA
    exact false_of_twin b.hFN b.hsym hc23 hpars hs1 hquad (c2 := h3 ⬝ᵥ (N *ᵥ x2))
      (c3 := -(h2 ⬝ᵥ (N *ᵥ x2))) (Or.inr (neg_ne_zero.mpr n22)) (by linear_combination hA)
      (by ring) (by linear_combination -hsame)
  -- step 5: the number `τ₁` is positive, and the column of `x₁` has the other type
  have hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1) := by
    rcases lt_trichotomy (-1 - x1 ⬝ᵥ (N *ᵥ x1)) 0 with h | h | h
    · exfalso
      have hp := mul_neg_of_pos_of_neg b.hβ2 h
      rw [← b.q21] at hp
      exact absurd hp (not_lt.mpr (sq_nonneg _))
    · exfalso
      have e2 := b.q21
      have e3 := b.q31
      rw [h, mul_zero] at e2 e3
      have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
      exact hB (by rw [z2, z3]; ring)
    · exact h
  have R2 : h3 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x1))
      = -(h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x1))) :=
    eq_neg_of_sq_eq_of_ne (cross_sq_eq b.q32 b.q21 b.q22 b.q31) hB
  -- the row of `h₁` has the other type in the columns of `x₂` and `x₃`
  have hne3 := row_not_proportional b.hFN hbasis hcx n22 hsame
  have hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) := by
    rcases lt_trichotomy (1 - h1 ⬝ᵥ (N *ᵥ h1)) 0 with h | h | h
    · exfalso
      have hp := mul_neg_of_neg_of_pos h hτ2
      rw [← b.q12] at hp
      exact absurd hp (not_lt.mpr (sq_nonneg _))
    · exfalso
      have e2 := b.q12
      have e3 := b.q13
      rw [h, zero_mul] at e2 e3
      have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
      exact hne3 (by rw [z2, z3]; ring)
    · exact h
  have R3 : h1 ⬝ᵥ (N *ᵥ x3) * (h2 ⬝ᵥ (N *ᵥ x2))
      = -(h1 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x3))) := by
    have h := eq_neg_of_sq_eq_of_ne (cross_sq_eq b.q13 b.q22 b.q23 b.q12)
      (fun h => hne3 (h.trans (mul_comm _ _)))
    linear_combination h
  -- the corner case and the end (step (B5))
  have hdet0 : (lightTripleGap x1 x2 x3).det = 0 :=
    det_light_eq_zero_of_twin_gauge b.hFN b.hsym b.hdet.ne hβ1 b.hβ2 b.hβ3 hτ1 hτ2 hτ3 b.q12
      b.q21 b.q22 b.q23 b.q32 (b.free_ne t121 t131 t232 hfree) hsame R2 R3 b.root23
      b.root31 b.root21 b.rev23 b.rev31 b.rev21 d1 d2 d3
  have hneg := (not_posSemidef_iff_det_neg_of_covered
    (isTightGap_of_eq m3 (show lightTripleGap h3 x1 x2 = lightTripleGap x1 x2 h3 by
      simp only [lightTripleGap]; abel))
    (isTightGap_of_eq m2 (show lightTripleGap h2 x1 x3 = lightTripleGap x1 x3 h2 by
      simp only [lightTripleGap]; abel))
    (isTightGap_of_eq m1 (show lightTripleGap h1 x2 x3 = lightTripleGap x2 x3 h1 by
      simp only [lightTripleGap]; abel))).mp hX
  rw [hdet0] at hneg
  exact lt_irrefl _ hneg

end Pivot

open Pivot Light9 LightAtom TightFour in
/-- **THEOREM H11 (CF13, section 3), the form with six labels.**  Six vectors `a 0, …, a 5` of
`ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1` with `s 0 ≠ 1` and `s 3 ≠ 0`, each vector
has a square norm above one, and the six atom matrices are linearly independent.  The eleven
triples `124 125 126 134 135 136 156 235 236 246 345` of the labels `1 … 6` are tight (the
vector `a i` has the label `i + 1`).  Then one of the gaps of the triples `123`, `234` and
`456` is positive semidefinite.  The proof has no inequality certificate.  Real-only. -/
theorem false_of_twinEleven {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs0 : s 0 ≠ 1) (hs3 : s 3 ≠ 0) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h125 : IsTightGap (lightTripleGap (a 0) (a 1) (a 4)))
    (h126 : IsTightGap (lightTripleGap (a 0) (a 1) (a 5)))
    (h134 : IsTightGap (lightTripleGap (a 0) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h156 : IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (h235 : IsTightGap (lightTripleGap (a 1) (a 2) (a 4)))
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h246 : IsTightGap (lightTripleGap (a 1) (a 3) (a 5)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h123 : ¬ (lightTripleGap (a 0) (a 1) (a 2)).PosSemidef)
    (h234 : ¬ (lightTripleGap (a 1) (a 2) (a 3)).PosSemidef)
    (h456 : ¬ (lightTripleGap (a 3) (a 4) (a 5)).PosSemidef) : False := by
  have hne : ∀ c, a c ≠ 0 := fun c h0 => by
    have h := hheavy c
    rw [h0, dotProduct_zero] at h
    linarith
  have hpars' : s 0 • atomMatrix (a 0) + s 1 • atomMatrix (a 1) + s 2 • atomMatrix (a 2)
      + s 3 • atomMatrix (a 3) + s 4 • atomMatrix (a 4) + s 5 • atomMatrix (a 5) = 1 := by
    rw [← hpars, Fin.sum_univ_six]
  exact false_of_twinEleven_pivot hpars' hs0 hs3 (hheavy 0) (hheavy 1) (hheavy 2) (hheavy 4)
    (hheavy 5)
    (cross_ne_zero_of_not_parallel (hne 1)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 1) (d := 2) (by decide) ρ))
    (cross_ne_zero_of_not_parallel (hne 4)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 4) (d := 5) (by decide) ρ))
    (fun S hS q0 q1 q2 q3 q4 q5 => no_common_quadric_of_linearIndependent hindep hS (fun c => by
      fin_cases c
      exacts [q0, q1, q2, q3, q4, q5]))
    h124 h125 h126 h134 h135 h136 h235 h236 h156 h246 h345 h123 h234 h456

/-! ## The crux form -/

/-- A configuration of the class with the mask 88702 in a family of triples of `Fin 6`: six
distinct labels `b₁, …, b₆` and the eleven triples
`124 125 126 134 135 136 156 235 236 246 345` of the labels in the family.  The pivot labels
are `b₁, b₂, b₃`, and the label `b₄` is the partner of `b₁`.  The triples `b₁ b₂ b₃`,
`b₂ b₃ b₄` and `b₄ b₅ b₆` are free. -/
def IsTwinElevenConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₄} ∈ family ∧ {b₁, b₂, b₅} ∈ family ∧ {b₁, b₂, b₆} ∈ family ∧
    {b₁, b₃, b₄} ∈ family ∧ {b₁, b₃, b₅} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧
    {b₁, b₅, b₆} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₆} ∈ family ∧ {b₃, b₄, b₅} ∈ family

namespace Pivot

/-- The triple of three labels with the last two labels in the other sequence. -/
theorem triple_swap (x y z : Fin 6) : ({x, z, y} : Finset (Fin 6)) = {x, y, z} := by
  rw [Finset.pair_comm z y]

/-- The triple of three labels after one cyclic shift. -/
theorem triple_rot (x y z : Fin 6) : ({z, x, y} : Finset (Fin 6)) = {x, y, z} := by
  rw [Finset.insert_comm z x, Finset.pair_comm z y]

/-- The triple of three labels after two cyclic shifts. -/
theorem triple_rot' (x y z : Fin 6) : ({y, z, x} : Finset (Fin 6)) = {x, y, z} := by
  rw [Finset.pair_comm z x, Finset.insert_comm y x]

/-- An injective vector of six labels has fifteen pairs of distinct labels. -/
theorem distinct_of_injective {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hinj : Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆]) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₁ ≠ b₅ ∧ b₁ ≠ b₆ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₂ ≠ b₅ ∧ b₂ ≠ b₆ ∧
      b₃ ≠ b₄ ∧ b₃ ≠ b₅ ∧ b₃ ≠ b₆ ∧ b₄ ≠ b₅ ∧ b₄ ≠ b₆ ∧ b₅ ≠ b₆ := by
  have d : ∀ i j : Fin 6, i ≠ j →
      (![b₁, b₂, b₃, b₄, b₅, b₆] : Fin 6 → Fin 6) i ≠ ![b₁, b₂, b₃, b₄, b₅, b₆] j :=
    fun i j h => hinj.ne h
  exact ⟨d 0 1 (by decide), d 0 2 (by decide), d 0 3 (by decide), d 0 4 (by decide),
    d 0 5 (by decide), d 1 2 (by decide), d 1 3 (by decide), d 1 4 (by decide),
    d 1 5 (by decide), d 2 3 (by decide), d 2 4 (by decide), d 2 5 (by decide),
    d 3 4 (by decide), d 3 5 (by decide), d 4 5 (by decide)⟩

end Pivot

open Pivot in
/-- The eleven triples of the class 88702 and the triple `b₂ b₃ b₄` are a LIGHT9 configuration
with the heavy labels `b₁, b₂, b₃`. -/
theorem IsTwinElevenConfiguration.isLight9 {family : Finset (Finset (Fin 6))}
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (h : IsTwinElevenConfiguration family b₁ b₂ b₃ b₄ b₅ b₆)
    (h234 : {b₂, b₃, b₄} ∈ family) : IsLight9Configuration family b₁ b₄ b₂ b₃ b₅ b₆ := by
  obtain ⟨hinj, m124, m125, m126, m134, m135, m136, -, m235, m236, -, -⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d14 d12 d13 d15 d16 d24.symm d34.symm d45 d46
    d23 d25 d26 d35 d36 d56, ?_, ?_, ?_, m125, m135, m235, m126, m136, m236⟩
  · rw [triple_swap]
    exact m124
  · rw [triple_swap]
    exact m134
  · rw [triple_rot]
    exact h234

open Pivot in
/-- The eleven triples of the class 88702 and the triple `b₄ b₅ b₆` are a configuration of the
class 12.H with the pivot labels `b₁, b₂, b₃`. -/
theorem IsTwinElevenConfiguration.isH12 {family : Finset (Finset (Fin 6))}
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (h : IsTwinElevenConfiguration family b₁ b₂ b₃ b₄ b₅ b₆)
    (h456 : {b₄, b₅, b₆} ∈ family) : IsH12Configuration family b₁ b₅ b₆ b₂ b₃ b₄ := by
  obtain ⟨hinj, m124, m125, m126, m134, m135, m136, m156, m235, m236, m246, m345⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d15 d16 d12 d13 d14 d56 d25.symm d35.symm
    d45.symm d26.symm d36.symm d46.symm d23 d24 d34, m156, ?_, ?_, ?_, ?_, m124, m134, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [triple_swap]
    exact m125
  · rw [triple_swap]
    exact m135
  · rw [triple_swap]
    exact m126
  · rw [triple_swap]
    exact m136
  · rw [triple_rot']
    exact h456
  · rw [triple_rot]
    exact m235
  · rw [triple_rot]
    exact m345
  · rw [triple_rot]
    exact m236
  · rw [triple_rot]
    exact m246

open Pivot Light9 LightAtom TightFour in
/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 88702 IN ITS ARGMAX FAMILY (THEOREM H11 of CF13,
the crux form).**  Six distinct labels `b₁, …, b₆` do not have the eleven triples
`124 125 126 134 135 136 156 235 236 246 345` in the argmax family of a crux.

The proof.  If the triple `b₁ b₂ b₃` is in the family, the labels `b₁, b₂, b₃, b₅` are a tight
four-set, against `Gtz.SixThreeCrux.false_of_isTightFourSet`.  If the triple `b₂ b₃ b₄` is in
the family, the labels `b₁, b₄, b₂, b₃, b₅, b₆` are a LIGHT9 configuration, against
`Gtz.SixThreeCrux.false_of_light9_mem_chartArgmaxFamily`.  If the triple `b₄ b₅ b₆` is in the
family, the labels `b₁, b₅, b₆, b₂, b₃, b₄` are a configuration of the class 12.H, against
`Gtz.SixThreeCrux.false_of_h12_mem_chartArgmaxFamily`.  If not, the gaps of the scaled atoms of
the three triples are not positive semidefinite, each weight `t_c + v` is in `(0, 1)`, and
`Gtz.false_of_twinEleven` closes the case.  Real-only. -/
theorem SixThreeCrux.false_of_twinEleven_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsTwinElevenConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  by_cases h234 : ({b₂, b₃, b₄} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_light9_mem_chartArgmaxFamily (hconfig.isLight9 h234)
  by_cases h456 : ({b₄, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_h12_mem_chartArgmaxFamily (hconfig.isH12 h456)
  obtain ⟨hinj, m124, m125, m126, m134, m135, m136, m156, m235, m236, m246, m345⟩ := hconfig
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  by_cases h123 : ({b₁, b₂, b₃} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d12, d13, d15, d23, d25, d35, h123, m125, m135, m235⟩
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hlt : crux.design.weight b₁ + chartObjective (chartPointOfDesign crux.design) < 1 := by
    have hvneg := crux.hasNegativeChartValue
    have h1 : crux.design.weight b₁ ≤ ∑ c', crux.design.weight c' :=
      Finset.single_le_sum (fun i _ => (crux.design.weight_pos i).le) (Finset.mem_univ b₁)
    rw [crux.design.weight_sum_one] at h1
    linarith
  have hP := crux.sum_smul_atomMatrix_cruxScaledAtom
  rw [sum_six_labels hinj] at hP
  have hpars : ∑ i : Fin 6,
      (fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
        + chartObjective (chartPointOfDesign crux.design)) i
      • atomMatrix ((fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i)) i)
      = 1 := by
    rw [Fin.sum_univ_six]
    exact hP
  exact false_of_twinEleven
    (a := fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i))
    (s := fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
      + chartObjective (chartPointOfDesign crux.design))
    hlt.ne (crux.weight_add_value_pos hdata b₄).ne' hpars
    (fun i => crux.one_lt_cruxScaledAtom_dot _)
    (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj)
    (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
    (crux.isTightGap_cruxScaledAtom d12 d15 d25 m125)
    (crux.isTightGap_cruxScaledAtom d12 d16 d26 m126)
    (crux.isTightGap_cruxScaledAtom d13 d14 d34 m134)
    (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
    (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136)
    (crux.isTightGap_cruxScaledAtom d15 d16 d56 m156)
    (crux.isTightGap_cruxScaledAtom d23 d25 d35 m235)
    (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
    (crux.isTightGap_cruxScaledAtom d24 d26 d46 m246)
    (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d12 d13 d23 h123)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d23 d24 d34 h234)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d45 d46 d56 h456)

end Gtz
