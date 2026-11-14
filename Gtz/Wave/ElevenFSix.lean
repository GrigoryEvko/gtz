/-
# Theorem F11 on six vectors, the crux form, the classes 79486, 16246 and 12.F (agent LA22)

## What this module does

Agent CF22 (report `cf22_report.txt`, section 3.2) gives Theorem F11: six vectors of `ℝ³` with
the eleven tight triples `123 124 135 136 145 146 156 234 236 246 345` and a Parseval identity
have a weight sum above one, if the gaps of six other triples are not above.  The module
`Gtz.Wave.ElevenF` has Theorem P and the two regions (a) and (+-) in the frame of the type C.
This module has the steps before (the pivot form, Lemma P34, the gauge, the relations, the
regions (c) and (++)), the theorem on six vectors, the crux form and the class forms.

## The labels

The type C labels: the pivot atoms `h₁, h₂, h₃` are the atoms `1, 3, 4`, the light atoms
`x₁, x₂, x₃` are the atoms `2, 5, 6`, and the free place is `(h₁, x₃)`.  The tight matching
triples are `Ta = h₁ x₂ x₃`, `Tb = h₂ x₁ x₃`, `Td = h₃ x₁ x₃`.  The outside triples are
`h₁ h₂ h₃` and `h₂ h₃ x₃` (not positive semidefinite), and `Tc = h₃ x₁ x₂`, `h₂ x₁ x₂`,
`Te = h₂ x₂ x₃`, `Tf = h₃ x₂ x₃` (not positive definite).

## The proof in steps

1. **The readings** (`Gtz.ElevenE.exists_base`): the base of Theorem E11 applies, because `Tb`
   and `Td` are tight.
2. **The numbers `τ`**: `Gtz.Pivot.TwinBase.tau_pos` for `x₁, x₂` and Lemma T
   (`Gtz.TypeCGauge.tau_free_pos`) for the free light atom `x₃`.
3. **The type of the columns `x₂, x₃`** (`Gtz.Pivot.same_type` with `Ta`) and **the twin step**
   (`Gtz.Pivot.false_of_twin`, the weight of `h₁` is not one): the column of `x₁` has the other
   type in the rows two and three.
4. **Lemma P34** (`beta_pos`, CF15 step (1e)): `β₁ > 0`.  The four determinants are
   `Gtz.TypeCGauge.det_gap_of_beta_zero`, the Parseval line is
   `Gtz.TypeCGauge.reading_of_frame`, and the signs are `p34_contra`.
5. **The gauge** (`Gtz.Light9.exists_gauge` at the place `(h₂, x₂)`): the cross block is
   `[[ζ', 1, e], [1, -1, 1], [1, 1, -1]]` with `ζ' = ±1`.  For `ζ' = -1` this is the type C.
   For `ζ' = 1` the type C holds at the pivot atoms in the sequence `h₁, h₃, h₂`.
6. **The relations** (`stratum_of_gauge`) and **the four regions** (`lt_four_of_relations`):
   the regions (a) and (+-) are `Gtz.ElevenF.lt_four_of_region_a` and
   `Gtz.ElevenF.false_of_region_pm`.  The regions (c) and (++) are CF15 step 5.

## Deviations from the hand text (no error found in the hand text)

* The step "the pivot atoms are a basis" (CF15 (1c)) is not in the Lean text.  No later step
  of the Lean text uses a basis: the numbers `τ` have a proof for a plane and for a basis
  (`Gtz.Pivot.TwinBase.tau_pos`), Lemma T uses a pair gap, and the line of the weights
  (`Gtz.TypeC.frame_line`) uses the inverse `N` only.
* The step (iii) of the gauge is the twin step of the kernel with the weight of `h₁`.  The
  hand text of CF22 F11.2 (iii) uses four atoms in one plane.  The Lean text has this step
  before Lemma P34, and Lemma P34 (ii) uses it in the place of the basis.
* The regions (c) and (++) are one case `Q₂ < -1`.  The proof uses `P₃² > 1` in the place of
  the form of `1 + A₃` of CF15 step 5.  The triangle rule of the pivot atoms is not used.
* The crux form is a membership form.  Each of the six outside triples in the family gives a
  tight four-set or a pair with four completions.

## Field status

Real-only: the proofs use the signs of the readings and the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.TypeCGauge
import Gtz.Wave.ElevenE
import Gtz.Wave.ElevenF
import Gtz.Wave.ComplementPatterns

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace ElevenFSix

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The four regions on real numbers -/

/-- Two numbers with squares above one and `(P - 1) (Q - 1) = 4` are above one. -/
theorem one_lt_of_matching {P Q : ℝ} (hP : 1 < P ^ 2) (hQ : 1 < Q ^ 2)
    (h : (P - 1) * (Q - 1) = 4) : 1 < P ∧ 1 < Q := by
  obtain ⟨h1, h2⟩ := lt_neg_one_of_matching (l := -P) (m := -Q) (by rw [neg_sq]; exact hP)
    (by rw [neg_sq]; exact hQ) (by linear_combination h)
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- **THE FOUR REGIONS OF THEOREM F11 (CF15 steps 3 and 5, CF22 steps F11.3 to F11.7).**  The
numbers `θ, σ` are on the line of the weights of the type C, and the three numbers `θ` of the
pivot atoms are positive.  The entries `Pₖ, Qₖ` have squares above one, `Q₁ Q₂ Q₃ > 0` (the cone
step), `(2 m - 1)² > 1`, the three relations of the tight matching triples `Ta, Tb, Td`, and the
three weak relations of the matching triples `Tc, Te, Tf`.  Then `Σ σ(h) - Σ σ(x) < 4`.

The proof.  The relation of `Ta` gives `P₁, Q₁ > 1`, and the cone step gives one sign for `Q₂`
and `Q₃`.  If `Q₂ < -1` (the regions (c) and (++)), the relation `a₁ θ(h₃) = a₃ θ(h₁)` gives
`Q₁ + Q₂ < 0`, and the triple `Tf` gives `Q₁ + Q₂ ≥ 0`.  If `Q₂ > 1` and `P₂ < -1` (the region
(+-)), `Gtz.ElevenF.false_of_region_pm` applies.  If `Q₂ > 1` and `P₂ > 1` (the region (a)),
`Gtz.ElevenF.lt_four_of_region_a` applies. -/
theorem lt_four_of_relations {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (h : TypeC.IsLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6)
    (hθ1 : 0 < θ1) (hθ2 : 0 < θ2) (hθ3 : 0 < θ3)
    (hP1 : 1 < P1 ^ 2) (hP2 : 1 < P2 ^ 2) (hP3 : 1 < P3 ^ 2) (hQ1 : 1 < Q1 ^ 2)
    (hQ2 : 1 < Q2 ^ 2) (hQ3 : 1 < Q3 ^ 2) (hcone : 0 < Q1 * Q2 * Q3)
    (hf : 1 < (2 * m - 1) ^ 2)
    (ha : (P1 - 1) * (Q1 - 1) = 4) (hb : (P2 - 1) * (Q2 - 1) = 4 * m)
    (hd : (P3 - 1) * (Q2 + 1) = 4 * (m - 1))
    (sc : 0 ≤ (Q3 + 1) * (P3 + 1) * ((P3 - 1) * (Q3 - 1) - 4))
    (se : 0 ≤ (Q1 + 1) * (P2 - 1) * ((Q1 - 1) * (P2 + 1) - 4 * (m - 1)))
    (sf : 0 ≤ (Q1 + 1) * (P3 + 1) * ((Q1 - 1) * (P3 - 1) + 4 * (m - 1))) :
    σ1 + σ2 + σ3 - σ4 - σ5 - σ6 < 4 := by
  obtain ⟨a1, b1⟩ := one_lt_of_matching hP1 hQ1 ha
  have hQ23 : 0 < Q2 * Q3 := by
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [b1] : (0 : ℝ) ≤ Q1) hc
    linarith only [hcone, h1]
  rcases TenK.sq_cases hQ2 with b2 | b2
  · -- the regions (c) and (++): `Q₂ < -1`
    exfalso
    have b3 : Q3 < -1 := by
      refine lt_neg_one_of_sq hQ3 ?_
      by_contra hc
      rw [not_lt] at hc
      have h1 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [b2] : Q2 ≤ 0) hc
      linarith only [hQ23, h1]
    have rel : θ1 * (m * (Q1 + Q2) * (P3 * Q3 - 1)) = θ3 * ((Q2 + Q3) * (P1 * Q1 - 1)) := by
      linear_combination ((Q1 + Q2) * h.heavy.r13a + (Q2 + Q3) * h.heavy.r13b) / 2
    have hg1 : 0 < P1 * Q1 - 1 := by linarith only [ha, a1, b1]
    have hneg : θ3 * ((Q2 + Q3) * (P1 * Q1 - 1)) < 0 :=
      mul_neg_of_pos_of_neg hθ3 (mul_neg_of_neg_of_pos (by linarith only [b2, b3]) hg1)
    rw [← rel] at hneg
    have hprod : m * (Q1 + Q2) * (P3 * Q3 - 1) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      exact absurd hneg (not_lt.mpr (mul_nonneg hθ1.le hc))
    have hmg : 0 < m * (P3 * Q3 - 1) := by
      rcases TenK.sq_cases hf with hm | hm
      · have hm0 : m < 0 := by linarith only [hm]
        have a3 : 1 < P3 := by
          by_contra hc
          rw [not_lt] at hc
          have h1 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc)
            (by linarith only [b2] : Q2 + 1 ≤ 0)
          linarith only [h1, hd, hm0]
        have h1 := mul_pos (sub_pos.mpr a3) (by linarith only [b3] : (0 : ℝ) < -Q3 - 1)
        exact mul_pos_of_neg_of_neg hm0 (by linarith only [h1, a3, b3])
      · have hm1 : 1 < m := by linarith only [hm]
        have a3 : P3 < -1 := by
          rcases TenK.sq_cases hP3 with h3 | h3
          · exact h3
          · exfalso
            have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr h3)
              (by linarith only [b2] : Q2 + 1 < 0)
            linarith only [h1, hd, hm1]
        have h1 := mul_pos (by linarith only [a3] : (0 : ℝ) < -P3 - 1)
          (by linarith only [b3] : (0 : ℝ) < -Q3 - 1)
        exact mul_pos (by linarith only [hm1]) (by linarith only [h1, a3, b3])
    have hQ12 : Q1 + Q2 < 0 := by
      by_contra hc
      rw [not_lt] at hc
      have e : m * (Q1 + Q2) * (P3 * Q3 - 1) = (Q1 + Q2) * (m * (P3 * Q3 - 1)) := by ring
      rw [e] at hprod
      exact absurd hprod (not_lt.mpr (mul_nonneg hc hmg.le))
    have e : (Q1 + 1) * (P3 + 1) * ((Q1 - 1) * (P3 - 1) + 4 * (m - 1))
        = (Q1 + 1) * (P3 ^ 2 - 1) * (Q1 + Q2) := by
      linear_combination (-((Q1 + 1) * (P3 + 1))) * hd
    rw [e] at sf
    have hpos : 0 < (Q1 + 1) * (P3 ^ 2 - 1) :=
      mul_pos (by linarith only [b1]) (by linarith only [hP3])
    exact absurd sf (not_le.mpr (mul_neg_of_pos_of_neg hpos hQ12))
  · -- `Q₂ > 1`
    have b3 : 1 < Q3 := by
      rcases TenK.sq_cases hQ3 with h3 | h3
      · exfalso
        have h1 := mul_neg_of_pos_of_neg (by linarith only [b2] : (0 : ℝ) < Q2)
          (by linarith only [h3] : Q3 < 0)
        linarith only [hQ23, h1]
      · exact h3
    rcases TenK.sq_cases hP2 with a2 | a2
    · -- the region (+-)
      exfalso
      have he : (Q1 - 1) * (P2 + 1) ≤ 4 * (m - 1) := by
        by_contra hc
        rw [not_le] at hc
        have hneg : (Q1 + 1) * (P2 - 1) < 0 :=
          mul_neg_of_pos_of_neg (by linarith only [b1]) (by linarith only [a2])
        have h1 := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hc)
        linarith only [se, h1]
      exact ElevenF.false_of_region_pm h.heavy hθ1 hθ2 b1 a2 b2 b3 ha hb he
    · -- the region (a)
      have hm0 : 0 < m := by
        linarith only [hb, mul_pos (sub_pos.mpr a2) (sub_pos.mpr b2)]
      have hm1 : 1 < m := by
        by_contra hcon
        rw [not_lt] at hcon
        linarith only [hf, mul_nonneg hm0.le (sub_nonneg.mpr hcon)]
      have he : 4 * (m - 1) ≤ (Q1 - 1) * (P2 + 1) := by
        have h1 := (mul_nonneg_iff_of_pos_left
          (mul_pos (by linarith only [b1]) (by linarith only [a2]) :
            (0 : ℝ) < (Q1 + 1) * (P2 - 1))).mp se
        linarith only [h1]
      have a3 : 1 < P3 := by
        by_contra hc
        rw [not_lt] at hc
        have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc)
          (by linarith only [b2] : (0 : ℝ) ≤ Q2 + 1)
        linarith only [h1, hd, hm1]
      have hc : 4 ≤ (P3 - 1) * (Q3 - 1) := by
        have h1 := (mul_nonneg_iff_of_pos_left
          (mul_pos (by linarith only [b3]) (by linarith only [a3]) :
            (0 : ℝ) < (Q3 + 1) * (P3 + 1))).mp sc
        linarith only [h1]
      exact ElevenF.lt_four_of_region_a h a2 b2 hm1 ha hb hd he hc hθ1

/-! ## The relations of the matching triples in a gauge -/

/-- **THE RELATIONS OF A GAUGE OF THE TYPE C WITH THE MATCHING TRIPLES OF THEOREM F11 (CF15 step 3,
CF22 step F11.3).**  The readings of the six atoms are known (the free place is `(h₁, x₃)`), and
the scale factors give the cross block `[[-1, 1, 2 m - 1], [1, -1, 1], [1, 1, -1]]`.  The
matching triples `Ta = h₁ x₂ x₃`, `Tb = h₂ x₁ x₃`, `Td = h₃ x₁ x₃` are tight, and the gaps of
`Tc = h₃ x₁ x₂`, `Te = h₂ x₂ x₃`, `Tf = h₃ x₂ x₃` are not positive definite.  Then each entry
`Pₖ, Qₖ` has a square above one, `(P₁ - 1) (Q₁ - 1) = 4`, `(P₂ - 1) (Q₂ - 1) = 4 m`,
`(P₃ - 1) (Q₂ + 1) = 4 (m - 1)`, and the three weak relations of `Tc`, `Te`, `Tf` hold.

Each relation is the rank-four determinant of the kernel (`Gtz.Pivot.matching_relation`,
`Gtz.TenK.matching_slack`) after sign changes of the scale factors. -/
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
    (ta : IsTightGap (lightTripleGap h1 x2 x3)) (tb : IsTightGap (lightTripleGap h2 x1 x3))
    (td : IsTightGap (lightTripleGap h3 x1 x3))
    (t122 : (lightTripleGap h1 h2 x2).PosSemidef) (t132 : (lightTripleGap h1 h3 x2).PosSemidef)
    (t231 : (lightTripleGap h2 h3 x1).PosSemidef)
    (tc : ¬ (lightTripleGap h3 x1 x2).PosDef) (te : ¬ (lightTripleGap h2 x2 x3).PosDef)
    (tf : ¬ (lightTripleGap h3 x2 x3).PosDef) :
    (1 < P1 ^ 2 ∧ 1 < P2 ^ 2 ∧ 1 < P3 ^ 2 ∧ 1 < Q1 ^ 2 ∧ 1 < Q2 ^ 2 ∧ 1 < Q3 ^ 2)
      ∧ (P1 - 1) * (Q1 - 1) = 4 ∧ (P2 - 1) * (Q2 - 1) = 4 * m
      ∧ (P3 - 1) * (Q2 + 1) = 4 * (m - 1)
      ∧ 0 ≤ (Q3 + 1) * (P3 + 1) * ((P3 - 1) * (Q3 - 1) - 4)
      ∧ 0 ≤ (Q1 + 1) * (P2 - 1) * ((Q1 - 1) * (P2 + 1) - 4 * (m - 1))
      ∧ 0 ≤ (Q1 + 1) * (P3 + 1) * ((Q1 - 1) * (P3 - 1) + 4 * (m - 1)) := by
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm b.hsym p q
  have nκ1 : -κ1 * -κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1 := by linear_combination hκ1
  have nκ2 : -κ2 * -κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1 := by linear_combination hκ2
  have nκ3 : -κ3 * -κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1 := by linear_combination hκ3
  have nμ3 : -μ3 * -μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1 := by linear_combination hμ3
  -- the triple `Ta`: the rows `h₂, h₃` and the columns `x₂, x₃`
  have da : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
    exact ta.2
  obtain ⟨hl1, hk1, ga⟩ := matching_relation b.hFN b.hsym b.hdet.ne hκ2 hκ3 hμ2 hμ3 c22 c23 c32
    c33 b.root23 b.rev31 da
  -- the triple `Tb`: the rows `h₃, h₁` and the columns `x₁, x₃`
  have db : (lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3 = lightTripleGap h2 x1 x3 by simp only [lightTripleGap]; abel]
    exact tb.2
  obtain ⟨hl2, hk2, gb⟩ := matching_relation b.hFN b.hsym b.hdet.ne nκ3 nκ1 hμ1 hμ3
    (by linear_combination -c31) (by linear_combination -c33) (by linear_combination -c11)
    (by linear_combination -c13 : -κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = -(2 * m - 1)) b.root31
    b.rev21 db
  rw [sw h3 h1] at gb hl2
  -- the triple `Td`: the rows `h₂, h₁` and the columns `x₁, x₃`
  have dd : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x1
      + atomMatrix x3 = lightTripleGap h3 x1 x3 by simp only [lightTripleGap]; abel]
    exact td.2
  obtain ⟨hl3, -, gd⟩ := matching_relation b.hFN b.hsym b.hdet.ne nκ2 nκ1 hμ1 nμ3
    (by linear_combination -c21) (by linear_combination c23) (by linear_combination -c11)
    (by linear_combination c13 : -κ1 * -μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 2 * m - 1) b.root21
    b.rev21 dd
  rw [sw h2 h1] at gd hl3
  -- the entry `Q₃`
  have hk3 : 1 < (μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2))) ^ 2 :=
    one_lt_sq_scaled hμ1 hμ2 (Frame.ne_zero_of_scale hμ1) (Frame.ne_zero_of_scale hμ2)
      (prod_lt_of_rev rfl rfl (Frame.pos_of_scale hμ1) (Frame.pos_of_scale hμ2) b.rev23)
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
  -- the triple `Te`: the rows `h₃, h₁` and the columns `x₂, x₃`
  have ge := TenK.matching_slack b.hFN b.hsym b.hdet (a := h1) nκ3 hκ1 hμ2 hμ3
    (by linear_combination -c32 : -κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = -1)
    (by linear_combination -c33 : -κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = 1) c12 c13
    (show lightTripleGap h1 h2 h3 - atomMatrix h3 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h2 x2 x3 by simp only [lightTripleGap]; abel)
    (gap_transpose h2 x2 x3)
    (by
      have e : lightTripleGap h2 x2 x3 + atomMatrix h1
          = lightTripleGap h1 h2 x2 + atomMatrix x3 := by
        simp only [lightTripleGap]
        abel
      rw [e]
      exact t122.add (posSemidef_atomMatrix x3))
    te
  rw [sw h3 h1] at ge
  -- the triple `Tf`: the rows `h₂, h₁` and the columns `x₂, x₃`
  have gf := TenK.matching_slack b.hFN b.hsym b.hdet (a := h1) hκ2 hκ1 hμ2 hμ3 c22 c23 c12 c13
    (show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h1 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h3 x2 x3 by simp only [lightTripleGap]; abel)
    (gap_transpose h3 x2 x3)
    (by
      have e : lightTripleGap h3 x2 x3 + atomMatrix h1
          = lightTripleGap h1 h3 x2 + atomMatrix x3 := by
        simp only [lightTripleGap]
        abel
      rw [e]
      exact t132.add (posSemidef_atomMatrix x3))
    tf
  rw [sw h2 h1] at gf
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : P1 ^ 2 = (κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3))) ^ 2 := by
      rw [hP1]
      ring
    rw [e]
    exact hl1
  · have e : P2 ^ 2 = (-κ3 * -κ1 * (h1 ⬝ᵥ (N *ᵥ h3))) ^ 2 := by
      rw [hP2]
      ring
    rw [e]
    exact hl2
  · have e : P3 ^ 2 = (-κ2 * -κ1 * (h1 ⬝ᵥ (N *ᵥ h2))) ^ 2 := by
      rw [hP3]
      ring
    rw [e]
    exact hl3
  · have e : Q1 ^ 2 = (μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3))) ^ 2 := by
      rw [hQ1]
      ring
    rw [e]
    exact hk1
  · have e : Q2 ^ 2 = (μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3))) ^ 2 := by
      rw [hQ2]
      ring
    rw [e]
    exact hk2
  · have e : Q3 ^ 2 = (μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2))) ^ 2 := by
      rw [hQ3]
      ring
    rw [e]
    exact hk3
  · rw [hP1, hQ1]
    linear_combination ga
  · rw [hP2, hQ2]
    linear_combination gb
  · rw [hP3, hQ2]
    linear_combination (-1 : ℝ) * gd
  · rw [hP3, hQ3]
    convert gc using 1
    ring
  · rw [hQ1, hP2]
    convert ge using 1
    ring
  · rw [hQ1, hP3]
    convert gf using 1
    ring

/-! ## Theorem F11 after the gauge -/

/-- **THEOREM F11 AFTER THE GAUGE (CF22, steps F11.3 to F11.7).**  The six atoms have a Parseval
identity with the weights `s₁, s₂, s₃ < 1` of the pivot atoms.  The readings are known (the free
place is `(h₁, x₃)`), and the scale factors give the cross block
`[[-1, 1, e], [1, -1, 1], [1, 1, -1]]`.  The reading at the free place has a square above
`β₁ τ₃`.  The matching triples `Ta, Tb, Td` are tight, and the gaps of `Tc, Te, Tf` are not
positive definite.  Then the weight sum is above one.  There is no hypothesis on the light
triple `x₁ x₂ x₃` and no hypothesis on the signs of the entries of the two sides.

The proof.  The relations (`stratum_of_gauge`), the cone step (`Gtz.Light9.light_cone`), the
line of the weights (`Gtz.TypeC.frame_line`) and the four regions (`lt_four_of_relations`).
Real-only. -/
theorem one_lt_sum_of_gauge {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hs2 : s2 < 1) (hs3 : s3 < 1) (b : TwinBase h1 h2 h3 x3 x1 x2 N)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1) (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1)
    (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1) (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1)
    (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1) (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (hfree : (1 - h1 ⬝ᵥ (N *ᵥ h1)) * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) < (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2)
    (ta : IsTightGap (lightTripleGap h1 x2 x3)) (tb : IsTightGap (lightTripleGap h2 x1 x3))
    (td : IsTightGap (lightTripleGap h3 x1 x3))
    (t122 : (lightTripleGap h1 h2 x2).PosSemidef) (t132 : (lightTripleGap h1 h3 x2).PosSemidef)
    (t231 : (lightTripleGap h2 h3 x1).PosSemidef)
    (tc : ¬ (lightTripleGap h3 x1 x2).PosDef) (te : ¬ (lightTripleGap h2 x2 x3).PosDef)
    (tf : ¬ (lightTripleGap h3 x2 x3).PosDef) :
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
  obtain ⟨⟨a1, a2, a3, b1, b2, b3⟩, ha, hb, hd, sc, se, sf⟩ := stratum_of_gauge b hκ1 hκ2 hκ3
    hμ1 hμ2 hμ3 c11 c12 c13 c21 c22 c23 c31 c32 c33 hP1 hP2 hP3 hQ1 hQ2 hQ3 ta tb td t122 t132
    t231 tc te tf
  -- the free place
  have hf : 1 < (2 * m - 1) ^ 2 := by
    rw [← c13]
    exact one_lt_sq_scaled hκ1 hμ3 (Frame.ne_zero_of_scale hκ1) (Frame.ne_zero_of_scale hμ3)
      hfree
  -- the cone step of the light atoms
  have hτ1 := Frame.pos_of_scale hμ1
  have hτ2 := Frame.pos_of_scale hμ2
  have hτ3 := Frame.pos_of_scale hμ3
  have hdetN : N.det < 0 := by
    have h := congrArg Matrix.det b.hFN
    rw [det_mul, det_one] at h
    by_contra hc
    rw [not_lt] at hc
    linarith only [h, mul_nonneg (neg_nonneg.mpr b.hdet.le) hc]
  have hcone := light_cone b.hsym hdetN (y1 := x1) (y2 := x2) (y3 := x3)
    (by linarith only [hτ1]) (by linarith only [hτ2]) (by linarith only [hτ3]) b.rev23 b.rev21
    b.rev31
  have hμ : μ1 * μ2 * μ3 ≠ 0 := mul_ne_zero (mul_ne_zero (Frame.ne_zero_of_scale hμ1)
    (Frame.ne_zero_of_scale hμ2)) (Frame.ne_zero_of_scale hμ3)
  have hQ : 0 < Q1 * Q2 * Q3 := by
    have e : Q1 * Q2 * Q3 = (μ1 * μ2 * μ3) * (μ1 * μ2 * μ3)
        * (-(x1 ⬝ᵥ (N *ᵥ x2) * (x1 ⬝ᵥ (N *ᵥ x3)) * (x2 ⬝ᵥ (N *ᵥ x3)))) := by
      rw [hQ1, hQ2, hQ3]
      ring
    rw [e]
    exact mul_pos (mul_self_pos.mpr hμ) (by linarith only [hcone])
  -- the line of the weights
  have hL := TypeC.frame_line (P1 := P1) (P2 := P2) (P3 := P3) (Q1 := Q1) (Q2 := Q2) (Q3 := Q3)
    b.hFN b.hsym hpars hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 c11 c12 c13 c21 c22 c23 c31 c32 c33
    (by rw [hP1]; ring) (by rw [hP2]; ring) (by rw [hP3]; ring) (by rw [hQ1]; ring)
    (by rw [hQ2]; ring) (by rw [hQ3]; ring)
  have hθ1 : 0 < 2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs1) (Frame.pos_of_scale hκ1))
  have hθ2 : 0 < 2 * ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs2) (Frame.pos_of_scale hκ2))
  have hθ3 : 0 < 2 * ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3))) :=
    mul_pos two_pos (mul_pos (sub_pos.mpr hs3) (Frame.pos_of_scale hκ3))
  have hlt := lt_four_of_relations hL hθ1 hθ2 hθ3 a1 a2 a3 b1 b2 b3 hQ hf ha hb hd sc se sf
  linarith only [hlt]

/-! ## Lemma P34: the number `β₁` is positive -/

/-- **THE SIGNS OF LEMMA P34 (CF15 step (1e), the lines (iv) and (v)).**  The scaled readings
`l₂, l₃` of `h₁` with `h₂, h₃` are not zero, `f` is the scaled reading of `h₁` with `x₃`, and
`K₁, K₂` are the scaled readings of `x₃` with `x₁, x₂`, with `K₁² > 1` and `K₂ < -1`.  The two
tight triples `Tb, Td` give `(1 + K₁) l₃ = 2 f` and `(1 - K₁) l₂ = -2 f`.  The two triples
`Te, Tf` that are not above give `K₂ ≤ K₁ ≤ -K₂`.  The Parseval lines of `x₁` and `x₂` with
positive numbers `p₂, p₃, q₃` give `4 p₃ = q₃ (1 + K₁) (K₁ + K₂)` and
`4 p₂ = q₃ (K₁ - 1) (K₁ - K₂)`.  This is not possible. -/
theorem p34_contra {l2 l3 f K1 K2 p2 p3 q3 : ℝ} (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0)
    (hK1 : 1 < K1 ^ 2) (hK2 : K2 < -1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hq3 : 0 < q3)
    (Eb : l3 * ((1 - K1 ^ 2) * l3 + 2 * f * (-1 + 1 * K1)) = 0)
    (Ed : l2 * ((1 - K1 ^ 2) * l2 + 2 * f * (1 + 1 * K1)) = 0)
    (Ie : l3 * ((1 - K2 ^ 2) * l3 + 2 * f * (-1 + 1 * K2)) ≤ 0)
    (If : l2 * ((1 - K2 ^ 2) * l2 + 2 * f * (1 + -1 * K2)) ≤ 0)
    (S1 : p2 * l2 + p3 * l3 = q3 * f * K1) (S2 : -(p2 * l2) + p3 * l3 = q3 * f * K2) :
    False := by
  have hK1cases := TenK.sq_cases hK1
  have hKm : 1 - K1 ≠ 0 := by
    rcases hK1cases with h | h
    · exact (by linarith only [h] : (0 : ℝ) < 1 - K1).ne'
    · exact (by linarith only [h] : 1 - K1 < 0).ne
  have hKp : 1 + K1 ≠ 0 := by
    rcases hK1cases with h | h
    · exact (by linarith only [h] : 1 + K1 < 0).ne
    · exact (by linarith only [h] : (0 : ℝ) < 1 + K1).ne'
  have eb : (1 + K1) * l3 = 2 * f := by
    have h0 := (mul_eq_zero.mp Eb).resolve_left hl3
    have h1 : (1 - K1) * ((1 + K1) * l3 - 2 * f) = 0 := by linear_combination h0
    have h2 := (mul_eq_zero.mp h1).resolve_left hKm
    linarith only [h2]
  have ed : (1 - K1) * l2 = -(2 * f) := by
    have h0 := (mul_eq_zero.mp Ed).resolve_left hl2
    have h1 : (1 + K1) * ((1 - K1) * l2 + 2 * f) = 0 := by linear_combination h0
    have h2 := (mul_eq_zero.mp h1).resolve_left hKp
    linarith only [h2]
  have hK2pos : 0 < 1 - K2 := by linarith only [hK2]
  have hle1 : K2 ≤ K1 := by
    have e : l3 * ((1 - K2 ^ 2) * l3 + 2 * f * (-1 + 1 * K2))
        = (1 - K2) * (l3 ^ 2 * (K2 - K1)) := by
      linear_combination ((1 - K2) * l3) * eb
    rw [e] at Ie
    by_contra hc
    rw [not_le] at hc
    have hsq : 0 < l3 ^ 2 := by
      have e2 : l3 ^ 2 = l3 * l3 := by ring
      rw [e2]
      exact mul_self_pos.mpr hl3
    exact absurd Ie (not_le.mpr (mul_pos hK2pos (mul_pos hsq (sub_pos.mpr hc))))
  have hle2 : K1 ≤ -K2 := by
    have e : l2 * ((1 - K2 ^ 2) * l2 + 2 * f * (1 + -1 * K2))
        = (1 - K2) * (l2 ^ 2 * (K2 + K1)) := by
      linear_combination ((1 - K2) * l2) * ed
    rw [e] at If
    by_contra hc
    rw [not_le] at hc
    have hsq : 0 < l2 ^ 2 := by
      have e2 : l2 ^ 2 = l2 * l2 := by ring
      rw [e2]
      exact mul_self_pos.mpr hl2
    exact absurd If (not_le.mpr (mul_pos hK2pos (mul_pos hsq (by linarith only [hc]))))
  have s3 : 4 * p3 = q3 * (1 + K1) * (K1 + K2) := by
    refine mul_left_cancel₀ hl3 ?_
    linear_combination 2 * S1 + 2 * S2 - (q3 * (K1 + K2)) * eb
  have s2 : 4 * p2 = q3 * (K1 - 1) * (K1 - K2) := by
    refine mul_left_cancel₀ hl2 ?_
    linear_combination 2 * S1 - 2 * S2 + (q3 * (K1 - K2)) * ed
  rcases hK1cases with h | h
  · have h1 := mul_nonneg (mul_nonneg hq3.le (by linarith only [h] : (0 : ℝ) ≤ 1 - K1))
      (by linarith only [hle1] : (0 : ℝ) ≤ K1 - K2)
    linarith only [s2, h1, hp2]
  · have h1 := mul_nonneg (mul_nonneg hq3.le (by linarith only [h] : (0 : ℝ) ≤ 1 + K1))
      (by linarith only [hle2] : (0 : ℝ) ≤ -(K1 + K2))
    linarith only [s3, h1, hp3]

/-- **LEMMA P34 (CF15 step (1e)): THE NUMBER `β₁` IS POSITIVE.**  The readings are known (the free
place is `(h₁, x₃)`), the three numbers `τ` are positive, the columns of `x₂, x₃` are
proportional in the rows two and three, and the column of `x₁` has the other type.  The
matching triples `Ta, Tb, Td` are tight, the gaps of `Te, Tf` are not positive definite, and
the weights have `s₂ < 1`, `s₃ < 1`, `r₃ > 0`.  Then `β₁ > 0`.

The proof.  `β₁ ≥ 0` because the reading of `h₁, x₁` has the square `β₁ τ₁`.  Let `β₁ = 0`.
Then the readings of `h₁` with `x₁` and `x₂` are zero.  A gauge of the rows `h₂, h₃` has the
cross block `[[1, -1, 1], [1, 1, -1]]`.  The triple `Ta` gives `K₂ < -1`.  The determinants of
`Tb, Td, Te, Tf` are `Gtz.TypeCGauge.det_gap_of_beta_zero`, and the Parseval lines of `x₁, x₂`
are `Gtz.TypeCGauge.reading_of_frame`.  The signs are `p34_contra`.  Real-only. -/
theorem beta_pos {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs2 : s2 < 1) (hs3 : s3 < 1) (hr3 : 0 < r3) (b : TwinBase h1 h2 h3 x3 x1 x2 N)
    (hτ1 : 0 < -1 - x1 ⬝ᵥ (N *ᵥ x1)) (hτ2 : 0 < -1 - x2 ⬝ᵥ (N *ᵥ x2))
    (hτ3 : 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3))
    (hsame : h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x3)) = h2 ⬝ᵥ (N *ᵥ x3) * (h3 ⬝ᵥ (N *ᵥ x2)))
    (R2 : h3 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x1)) = -(h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x1))))
    (ta : IsTightGap (lightTripleGap h1 x2 x3)) (tb : IsTightGap (lightTripleGap h2 x1 x3))
    (td : IsTightGap (lightTripleGap h3 x1 x3))
    (t122 : (lightTripleGap h1 h2 x2).PosSemidef) (t132 : (lightTripleGap h1 h3 x2).PosSemidef)
    (te : ¬ (lightTripleGap h2 x2 x3).PosDef) (tf : ¬ (lightTripleGap h3 x2 x3).PosDef) :
    0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) := by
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
    have hroot2 := b.root21
    have hroot3 := b.root31
    rw [h, zero_mul] at e1 e2
    rw [h, mul_zero] at hroot2 hroot3
    have z11 : h1 ⬝ᵥ (N *ᵥ x1) = 0 := pow_eq_zero_iff two_ne_zero |>.mp e1
    have z12 : h1 ⬝ᵥ (N *ᵥ x2) = 0 := pow_eq_zero_iff two_ne_zero |>.mp e2
    have a2ne : h1 ⬝ᵥ (N *ᵥ h2) ≠ 0 := by
      intro h0
      rw [sw h2 h1, h0] at hroot2
      norm_num at hroot2
    have a3ne : h1 ⬝ᵥ (N *ᵥ h3) ≠ 0 := by
      intro h0
      rw [sw h3 h1, h0] at hroot3
      norm_num at hroot3
    -- the gauge of the rows `h₂, h₃`
    obtain ⟨κ2, κ3, _, μ2, μ1, μ3, hκ2, hκ3, _, hμ2, hμ1, hμ3, c22, c21, c23, c32, _⟩ :=
      exists_gauge b.hβ2 b.hβ3 b.hβ3 hτ2 hτ1 hτ3 b.q23 b.q22 b.q21 b.q33 b.q33
    have hκ2ne := Frame.ne_zero_of_scale hκ2
    have hκ3ne := Frame.ne_zero_of_scale hκ3
    have hμ1ne := Frame.ne_zero_of_scale hμ1
    have hμ2ne := Frame.ne_zero_of_scale hμ2
    have hμ3ne := Frame.ne_zero_of_scale hμ3
    have c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1 := by
      linear_combination (-(κ2 * κ3 * μ2 * μ3)) * hsame + (κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3))) * c22
        - (κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2))) * c23 - c32
    have c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1 := by
      linear_combination (-(κ2 * κ3 * μ1 * μ2)) * R2 + (κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1))) * c32 + c21
        + (κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1))) * c22
    -- the triple `Ta`: `K₂ < -1`
    have da : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
        + atomMatrix x3).det = 0 := by
      rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
        + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
      exact ta.2
    obtain ⟨hl1, hk1, g1⟩ := matching_relation b.hFN b.hsym b.hdet.ne hκ2 hκ3 hμ2 hμ3 c22 c23
      c32 c33 b.root23 b.rev31 da
    obtain ⟨-, hKa⟩ := lt_neg_one_of_matching hl1 hk1 (by linear_combination g1)
    -- the scaled readings
    obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = μ3 * μ1 * (x3 ⬝ᵥ (N *ᵥ x1)) := ⟨_, rfl⟩
    obtain ⟨K2, hK2⟩ : ∃ K : ℝ, K = μ3 * μ2 * (x3 ⬝ᵥ (N *ᵥ x2)) := ⟨_, rfl⟩
    obtain ⟨l2, hl2⟩ : ∃ l : ℝ, l = κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) := ⟨_, rfl⟩
    obtain ⟨l3, hl3⟩ : ∃ l : ℝ, l = κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : ℝ, f = μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) := ⟨_, rfl⟩
    have hl2ne : l2 ≠ 0 := by
      rw [hl2]
      exact mul_ne_zero hκ2ne a2ne
    have hl3ne : l3 ≠ 0 := by
      rw [hl3]
      exact mul_ne_zero hκ3ne a3ne
    have hK2lt : K2 < -1 := by
      rw [hK2, sw x3 x2]
      linarith only [hKa]
    have hK1sq : 1 < K1 ^ 2 := by
      have rev : x3 ⬝ᵥ (N *ᵥ x3) * (x1 ⬝ᵥ (N *ᵥ x1)) ≤ (x3 ⬝ᵥ (N *ᵥ x1)) ^ 2 := by
        rw [sw x3 x1, mul_comm]
        exact b.rev21
      rw [hK1]
      exact one_lt_sq_scaled hμ3 hμ1 hμ3ne hμ1ne (prod_lt_of_rev rfl rfl hτ3 hτ1 rev)
    have hFsym := gap_transpose h1 h2 h3
    -- the triple `Tb`
    have Db := TypeCGauge.det_gap_of_beta_zero b.hFN b.hsym hFsym b.hdet.ne (p := h1) (hj := h3)
      (x := x3) (y := x1) hκ3 hμ3 hμ1 hN11 z11 c33 c31 (by norm_num)
    have gDb : lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h3 + atomMatrix x3
        + atomMatrix x1 = lightTripleGap h2 x1 x3 := by
      simp only [lightTripleGap]
      abel
    rw [gDb, tb.2, ← hl3, ← hf, ← hK1] at Db
    have Eb : l3 * ((1 - K1 ^ 2) * l3 + 2 * f * (-1 + 1 * K1)) = 0 := by
      have h1' := (mul_eq_zero.mp (neg_eq_zero.mp Db.symm)).resolve_left b.hdet.ne
      exact (mul_eq_zero.mp h1').resolve_left (mul_pos (mul_pos hτ1 b.hβ3) hτ3).ne'
    -- the triple `Td`
    have Dd := TypeCGauge.det_gap_of_beta_zero b.hFN b.hsym hFsym b.hdet.ne (p := h1) (hj := h2)
      (x := x3) (y := x1) hκ2 hμ3 hμ1 hN11 z11 c23 c21 (by norm_num)
    have gDd : lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x3
        + atomMatrix x1 = lightTripleGap h3 x1 x3 := by
      simp only [lightTripleGap]
      abel
    rw [gDd, td.2, ← hl2, ← hf, ← hK1] at Dd
    have Ed : l2 * ((1 - K1 ^ 2) * l2 + 2 * f * (1 + 1 * K1)) = 0 := by
      have h1' := (mul_eq_zero.mp (neg_eq_zero.mp Dd.symm)).resolve_left b.hdet.ne
      exact (mul_eq_zero.mp h1').resolve_left (mul_pos (mul_pos hτ1 b.hβ2) hτ3).ne'
    -- the triple `Te`
    have De := TypeCGauge.det_gap_of_beta_zero b.hFN b.hsym hFsym b.hdet.ne (p := h1) (hj := h3)
      (x := x3) (y := x2) hκ3 hμ3 hμ2 hN11 z12 c33 c32 (by norm_num)
    have gDe : lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h3 + atomMatrix x3
        + atomMatrix x2 = lightTripleGap h2 x2 x3 := by
      simp only [lightTripleGap]
      abel
    rw [gDe, ← hl3, ← hf, ← hK2] at De
    have Ie : l3 * ((1 - K2 ^ 2) * l3 + 2 * f * (-1 + 1 * K2)) ≤ 0 := by
      have hdet : (lightTripleGap h2 x2 x3).det ≤ 0 := by
        by_contra hc
        rw [not_le] at hc
        refine te (posDef_of_det_pos_of_add_atom (gap_transpose h2 x2 x3) (a := h1) ?_ hc)
        have e : lightTripleGap h2 x2 x3 + atomMatrix h1
            = lightTripleGap h1 h2 x2 + atomMatrix x3 := by
          simp only [lightTripleGap]
          abel
        rw [e]
        exact t122.add (posSemidef_atomMatrix x3)
      rw [De] at hdet
      have h1' := nonpos_of_neg_mul_nonneg b.hdet (neg_nonpos.mp hdet)
      by_contra hc
      rw [not_le] at hc
      linarith only [h1', mul_pos (mul_pos (mul_pos hτ2 b.hβ3) hτ3) hc]
    -- the triple `Tf`
    have Df := TypeCGauge.det_gap_of_beta_zero b.hFN b.hsym hFsym b.hdet.ne (p := h1) (hj := h2)
      (x := x3) (y := x2) hκ2 hμ3 hμ2 hN11 z12 c23 c22 (by norm_num)
    have gDf : lightTripleGap h1 h2 h3 - atomMatrix h1 - atomMatrix h2 + atomMatrix x3
        + atomMatrix x2 = lightTripleGap h3 x2 x3 := by
      simp only [lightTripleGap]
      abel
    rw [gDf, ← hl2, ← hf, ← hK2] at Df
    have If : l2 * ((1 - K2 ^ 2) * l2 + 2 * f * (1 + -1 * K2)) ≤ 0 := by
      have hdet : (lightTripleGap h3 x2 x3).det ≤ 0 := by
        by_contra hc
        rw [not_le] at hc
        refine tf (posDef_of_det_pos_of_add_atom (gap_transpose h3 x2 x3) (a := h1) ?_ hc)
        have e : lightTripleGap h3 x2 x3 + atomMatrix h1
            = lightTripleGap h1 h3 x2 + atomMatrix x3 := by
          simp only [lightTripleGap]
          abel
        rw [e]
        exact t132.add (posSemidef_atomMatrix x3)
      rw [Df] at hdet
      have h1' := nonpos_of_neg_mul_nonneg b.hdet (neg_nonpos.mp hdet)
      by_contra hc
      rw [not_le] at hc
      linarith only [h1', mul_pos (mul_pos (mul_pos hτ2 b.hβ2) hτ3) hc]
    -- the Parseval lines of `x₁` and `x₂`
    have hF : lightTripleGap h1 h2 h3 = (1 - s1) • atomMatrix h1
        + ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2))) • atomMatrix (κ2 • h2)
        + ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3))) • atomMatrix (κ3 • h3)
        + (-r1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1))) • atomMatrix (μ1 • x1)
        + (-r2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2))) • atomMatrix (μ2 • x2)
        + (-r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3))) • atomMatrix (μ3 • x3) := by
      rw [gap_eq_of_parseval hpars, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul,
        Frame.smul_atom_scale hκ2, Frame.smul_atom_scale hκ3, Frame.smul_atom_scale hμ1,
        Frame.smul_atom_scale hμ2, Frame.smul_atom_scale hμ3]
    have z11' : x1 ⬝ᵥ (N *ᵥ h1) = 0 := (sw x1 h1).trans z11
    have z12' : x2 ⬝ᵥ (N *ᵥ h1) = 0 := (sw x2 h1).trans z12
    have L1 := TypeCGauge.reading_of_frame b.hFN hF h1 (μ1 • x1)
    have L2 := TypeCGauge.reading_of_frame b.hFN hF h1 (μ2 • x2)
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at L1 L2
    rw [z11', z12', z11, sw h2 h1, sw h3 h1, sw x3 h1] at L1
    rw [z11', z12', z12, sw h2 h1, sw h3 h1, sw x3 h1] at L2
    have S1 : (1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) * l2 + (1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) * l3
        = r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) * f * K1 := by
      rw [hl2, hl3, hf, hK1]
      linear_combination L1
        - ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (κ2 * (h1 ⬝ᵥ (N *ᵥ h2)))) * c21
        - ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (κ3 * (h1 ⬝ᵥ (N *ᵥ h3)))) * c31
    have S2 : -((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) * l2)
        + (1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) * l3
        = r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) * f * K2 := by
      rw [hl2, hl3, hf, hK2]
      linear_combination L2
        - ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2)) * (κ2 * (h1 ⬝ᵥ (N *ᵥ h2)))) * c22
        - ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3)) * (κ3 * (h1 ⬝ᵥ (N *ᵥ h3)))) * c32
    exact p34_contra hl2ne hl3ne hK1sq hK2lt (mul_pos (sub_pos.mpr hs2) b.hβ2)
      (mul_pos (sub_pos.mpr hs3) b.hβ3) (mul_pos hr3 hτ3) Eb Ed Ie If S1 S2
  · exact h

/-! ## Theorem F11 in the pivot form -/

/-- **THEOREM F11 IN THE PIVOT FORM (CF22, section 3.2).**  Three pivot atoms `h₁, h₂, h₃` and
three light atoms `x₁, x₂, x₃` have a Parseval identity with the weights `s₁, s₂, s₃ < 1` of the
pivot atoms and `r₃ > 0` of `x₃`, and no nonzero quadric is zero at the six atoms.  The eight
triples of two pivot atoms and one light atom other than `h₂ h₃ x₃` are tight, and the three
matching triples `Ta = h₁ x₂ x₃`, `Tb = h₂ x₁ x₃`, `Td = h₃ x₁ x₃` are tight.  The gaps of
`h₁ h₂ h₃` and `h₂ h₃ x₃` are not positive semidefinite, and the gaps of
`h₃ x₁ x₂`, `h₂ x₁ x₂`, `h₂ x₂ x₃`, `h₃ x₂ x₃` are not positive definite.  Then the weight sum
is above one.  There is no hypothesis on the light triple `x₁ x₂ x₃`.

The proof is in the module docstring.  The hypotheses are symmetric in `h₂, h₃`: in the gauge
the reading of `h₁, x₁` is `-1` (the type C) or `1` (the type C at `h₁, h₃, h₂`).  Real-only. -/
theorem one_lt_sum_of_elevenF_pivot {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hs1 : s1 < 1) (hs2 : s2 < 1) (hs3 : s3 < 1) (hr3 : 0 < r3)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx1 : 1 < x1 ⬝ᵥ x1) (hx2 : 1 < x2 ⬝ᵥ x2)
    (hc23 : h2 ⨯₃ h3 ≠ 0)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → x1 ⬝ᵥ (S *ᵥ x1) = 0 →
      x2 ⬝ᵥ (S *ᵥ x2) = 0 → x3 ⬝ᵥ (S *ᵥ x3) = 0 → S = 0)
    (t121 : IsTightGap (lightTripleGap h1 h2 x1)) (t122 : IsTightGap (lightTripleGap h1 h2 x2))
    (t123 : IsTightGap (lightTripleGap h1 h2 x3)) (t131 : IsTightGap (lightTripleGap h1 h3 x1))
    (t132 : IsTightGap (lightTripleGap h1 h3 x2)) (t133 : IsTightGap (lightTripleGap h1 h3 x3))
    (t231 : IsTightGap (lightTripleGap h2 h3 x1)) (t232 : IsTightGap (lightTripleGap h2 h3 x2))
    (ta : IsTightGap (lightTripleGap h1 x2 x3)) (tb : IsTightGap (lightTripleGap h2 x1 x3))
    (td : IsTightGap (lightTripleGap h3 x1 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hfree : ¬ (lightTripleGap h2 h3 x3).PosSemidef)
    (tc3 : ¬ (lightTripleGap h3 x1 x2).PosDef) (tc2 : ¬ (lightTripleGap h2 x1 x2).PosDef)
    (te : ¬ (lightTripleGap h2 x2 x3).PosDef) (tf : ¬ (lightTripleGap h3 x2 x3).PosDef) :
    1 < s1 + s2 + s3 + r1 + r2 + r3 := by
  obtain ⟨N, b⟩ := ElevenE.exists_base hh1 hh2 hh3 t121 t122 t123 t131 t132 t133 t231 t232 tb td
    hH
  -- the numbers `τ`
  obtain ⟨hτ1, hτ2⟩ := b.tau_pos hc23 hx1 hx2
  have hτ3 : 0 < -1 - x3 ⬝ᵥ (N *ᵥ x3) :=
    TypeCGauge.tau_free_pos b hh1
      (isTightGap_of_eq t123 (show lightTripleGap h1 h2 x3 = lightTripleGap h1 x3 h2 by
        simp only [lightTripleGap]; abel))
      (isTightGap_of_eq ta (show lightTripleGap h1 x2 x3 = lightTripleGap h1 x3 x2 by
        simp only [lightTripleGap]; abel))
      t122.1
  -- the columns of `x₂` and `x₃` have one type
  have da : (lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3).det = 0 := by
    rw [show lightTripleGap h1 h2 h3 - atomMatrix h2 - atomMatrix h3 + atomMatrix x2
      + atomMatrix x3 = lightTripleGap h1 x2 x3 by simp only [lightTripleGap]; abel]
    exact ta.2
  have hsame := same_type b.hFN b.hsym b.hdet.ne b.hβ2 b.hβ3 hτ2 hτ3 b.q23 b.q21 b.q33 b.q31
    b.root23 b.rev31 da
  have n22 : h2 ⬝ᵥ (N *ᵥ x2) ≠ 0 := by
    intro h
    have hp := mul_pos b.hβ2 hτ2
    rw [← b.q23, h] at hp
    norm_num at hp
  -- the twin case is not possible: the column of `x₁` has the other type
  have hB : h3 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x1)) ≠ h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x1)) := by
    intro hA
    exact false_of_twin b.hFN b.hsym hc23 hpars hs1.ne hquad (c2 := h3 ⬝ᵥ (N *ᵥ x2))
      (c3 := -(h2 ⬝ᵥ (N *ᵥ x2))) (Or.inr (neg_ne_zero.mpr n22)) (by linear_combination hA)
      (by ring) (by linear_combination -hsame)
  have R2 : h3 ⬝ᵥ (N *ᵥ x2) * (h2 ⬝ᵥ (N *ᵥ x1))
      = -(h2 ⬝ᵥ (N *ᵥ x2) * (h3 ⬝ᵥ (N *ᵥ x1))) :=
    eq_neg_of_sq_eq_of_ne (cross_sq_eq b.q33 b.q22 b.q23 b.q32) hB
  -- Lemma P34
  have hβ1 : 0 < 1 - h1 ⬝ᵥ (N *ᵥ h1) :=
    beta_pos hpars hs2 hs3 hr3 b hτ1 hτ2 hτ3 hsame R2 ta tb td t122.1 t132.1 te tf
  -- the free place
  have hfree' := TypeCGauge.free_sq_lt b t123 t133 t231 hfree
  -- the gauge at the place `(h₂, x₂)`
  obtain ⟨κ2, κ1, κ3, μ2, μ1, μ3, hκ2, hκ1, hκ3, hμ2, hμ1, hμ3, c22, c21, c23, c12, c32⟩ :=
    exists_gauge b.hβ2 hβ1 b.hβ3 hτ2 hτ1 hτ3 b.q23 b.q22 b.q21 b.q13 b.q33
  have c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1 := by
    linear_combination (-(κ2 * κ3 * μ2 * μ3)) * hsame + (κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3))) * c22
      - (κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2))) * c23 - c32
  have c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1 := by
    linear_combination (-(κ2 * κ3 * μ1 * μ2)) * R2 + (κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1))) * c32 + c21
      + (κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1))) * c22
  have hsq : (κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1))) ^ 2 = 1 := sq_cross_eq_one hκ1 hμ1 b.q12
  have hcases : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1 ∨ κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = 1 := by
    have e : (κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) + 1) * (κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) - 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp e with h | h
    · left
      linarith only [h]
    · right
      linarith only [h]
  rcases hcases with c11 | c11
  · -- the type C at the pivot atoms `h₁, h₂, h₃`
    exact one_lt_sum_of_gauge hpars hs1 hs2 hs3 b hκ1 hκ2 hκ3 hμ1 hμ2 hμ3 c11 c12 c21 c22 c23
      c31 c32 c33 hfree' ta tb td t122.1 t132.1 t231.1 tc3 te tf
  · -- the type C at the pivot atoms `h₁, h₃, h₂`, with sign changes of `h₂`, `h₃`, `x₁`
    have hpars' : s1 • atomMatrix h1 + s3 • atomMatrix h3 + s2 • atomMatrix h2
        + r1 • atomMatrix x1 + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1 := by
      rw [← hpars]
      abel
    have key := one_lt_sum_of_gauge (κ1 := κ1) (κ2 := -κ3) (κ3 := -κ2) (μ1 := -μ1) (μ2 := μ2)
      (μ3 := μ3) hpars' hs1 hs3 hs2 (TypeCGauge.twinBase_swap b) hκ1
      (by linear_combination hκ3) (by linear_combination hκ2) (by linear_combination hμ1) hμ2
      hμ3 (by linear_combination -c11) c12 (by linear_combination c31)
      (by linear_combination -c32) (by linear_combination -c33) (by linear_combination c21)
      (by linear_combination -c22) (by linear_combination -c23) hfree' ta td tb t132.1 t122.1
      (by rw [gap_swap]; exact t231.1) tc2 tf te
    linarith only [key]

end ElevenFSix

/-! ## Theorem F11 on six vectors -/

open ElevenFSix Pivot Light9 LightAtom TightFour in
/-- **THEOREM F11 (CF22, section 3.2), the form with six labels.**  Six vectors `a 0, …, a 5` of
`ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1` with `s 0 < 1`, `s 2 < 1`, `s 3 < 1`,
and `s 5 > 0`, each vector has a square norm above one, and the six atom matrices are linearly
independent.  The eleven triples `123 124 135 136 145 146 156 234 236 246 345` of the
labels `1 … 6` are tight (the vector `a i` has the label `i + 1`).  The gaps of the triples
`134` and `346` are not positive semidefinite, and the gaps of the triples `235`, `245`, `356`,
`456` are not positive definite.  Then the weight sum is above one.  There is no hypothesis on
the triple `256`, and no hypothesis on the weights `s 1` and `s 4`.  Real-only. -/
theorem one_lt_sum_of_elevenF {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs1 : s 0 < 1) (hs3 : s 2 < 1) (hs4 : s 3 < 1) (hs6 : 0 < s 5)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (h123 : IsTightGap (lightTripleGap (a 0) (a 1) (a 2)))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h145 : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h156 : IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (h234 : IsTightGap (lightTripleGap (a 1) (a 2) (a 3)))
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h246 : IsTightGap (lightTripleGap (a 1) (a 3) (a 5)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h134 : ¬ (lightTripleGap (a 0) (a 2) (a 3)).PosSemidef)
    (h346 : ¬ (lightTripleGap (a 2) (a 3) (a 5)).PosSemidef)
    (h235 : ¬ (lightTripleGap (a 1) (a 2) (a 4)).PosDef)
    (h245 : ¬ (lightTripleGap (a 1) (a 3) (a 4)).PosDef)
    (h356 : ¬ (lightTripleGap (a 2) (a 4) (a 5)).PosDef)
    (h456 : ¬ (lightTripleGap (a 3) (a 4) (a 5)).PosDef) : 1 < ∑ c, s c := by
  have hne : ∀ c, a c ≠ 0 := fun c h0 => by
    have h := hheavy c
    rw [h0, dotProduct_zero] at h
    linarith
  have hpars' : s 0 • atomMatrix (a 0) + s 2 • atomMatrix (a 2) + s 3 • atomMatrix (a 3)
      + s 1 • atomMatrix (a 1) + s 4 • atomMatrix (a 4) + s 5 • atomMatrix (a 5) = 1 := by
    rw [← hpars, Fin.sum_univ_six]
    abel
  have tc3 : ¬ (lightTripleGap (a 3) (a 1) (a 4)).PosDef := by
    rw [show lightTripleGap (a 3) (a 1) (a 4) = lightTripleGap (a 1) (a 3) (a 4) by
      simp only [lightTripleGap]; abel]
    exact h245
  have tc2 : ¬ (lightTripleGap (a 2) (a 1) (a 4)).PosDef := by
    rw [show lightTripleGap (a 2) (a 1) (a 4) = lightTripleGap (a 1) (a 2) (a 4) by
      simp only [lightTripleGap]; abel]
    exact h235
  have h := one_lt_sum_of_elevenF_pivot hpars' hs1 hs3 hs4 hs6 (hheavy 0) (hheavy 2)
    (hheavy 3) (hheavy 1) (hheavy 4)
    (cross_ne_zero_of_not_parallel (hne 2)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 2) (d := 3) (by decide) ρ))
    (fun S hS q0 q2 q3 q1 q4 q5 => no_common_quadric_of_linearIndependent hindep hS (fun c => by
      fin_cases c
      exacts [q0, q1, q2, q3, q4, q5]))
    (isTightGap_of_eq h123 (show lightTripleGap (a 0) (a 1) (a 2)
      = lightTripleGap (a 0) (a 2) (a 1) by simp only [lightTripleGap]; abel))
    h135 h136
    (isTightGap_of_eq h124 (show lightTripleGap (a 0) (a 1) (a 3)
      = lightTripleGap (a 0) (a 3) (a 1) by simp only [lightTripleGap]; abel))
    h145 h146
    (isTightGap_of_eq h234 (show lightTripleGap (a 1) (a 2) (a 3)
      = lightTripleGap (a 2) (a 3) (a 1) by simp only [lightTripleGap]; abel))
    h345 h156
    (isTightGap_of_eq h236 (show lightTripleGap (a 1) (a 2) (a 5)
      = lightTripleGap (a 2) (a 1) (a 5) by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h246 (show lightTripleGap (a 1) (a 3) (a 5)
      = lightTripleGap (a 3) (a 1) (a 5) by simp only [lightTripleGap]; abel))
    h134 h346 tc3 tc2 h356 h456
  rw [Fin.sum_univ_six]
  linarith

/-! ## The crux form -/

/-- A configuration of Theorem F11 in a family of triples of `Fin 6`: six distinct labels
`b₁, …, b₆` and the eleven triples `123 124 135 136 145 146 156 234 236 246 345` of the labels
in the family.  The pivot labels are `b₁, b₃, b₄`, and the label `b₆` is the partner of `b₁`.
The family can hold more triples. -/
def IsElevenFConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₃} ∈ family ∧ {b₁, b₂, b₄} ∈ family ∧ {b₁, b₃, b₅} ∈ family ∧
    {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧
    {b₁, b₅, b₆} ∈ family ∧ {b₂, b₃, b₄} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₆} ∈ family ∧ {b₃, b₄, b₅} ∈ family

open Pivot Light9 LightAtom TightFour in
/-- **NO CRUX HAS A CONFIGURATION OF THEOREM F11 IN ITS ARGMAX FAMILY (THEOREM F11 of CF22, the
crux form).**  Six distinct labels `b₁, …, b₆` do not have the eleven triples
`123 124 135 136 145 146 156 234 236 246 345` in the argmax family of a crux.  The family can
hold more triples: this is a membership form.

The proof.  If the triple `134` is in the family, the labels `1, 3, 4, 5` are a tight four-set.
The triple `346` gives the tight four-set `2, 3, 4, 6`, the triple `356` gives `1, 3, 5, 6`, and
the triple `456` gives `1, 4, 5, 6`, against `Gtz.SixThreeCrux.false_of_isTightFourSet`.  The
triple `235` gives the four completions of the pair `23`, and the triple `245` gives the four
completions of the pair `24`, against
`Gtz.SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily`.  If none of the six triples is in
the family, the gaps of the scaled atoms of the six triples are not positive semidefinite, each
weight `t_c + v` is in `(0, 1)`, and `Gtz.one_lt_sum_of_elevenF` gives a weight sum above one.
But the weight sum of a crux is `1 + 6 v < 1`.  Real-only. -/
theorem SixThreeCrux.false_of_elevenF_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsElevenFConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m123, m124, m135, m136, m145, m146, m156, m234, m236, m246, m345⟩ := hconfig
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  by_cases h134 : ({b₁, b₃, b₄} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d13, d14, d15, d34, d35, d45, h134, m135, m145, m345⟩
  by_cases h346 : ({b₃, b₄, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d23, d24, d26, d34, d36, d46, m234, m236, m246, h346⟩
  by_cases h356 : ({b₃, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d13, d15, d16, d35, d36, d56, m135, m136, m156, h356⟩
  by_cases h456 : ({b₄, b₅, b₆} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d14, d15, d16, d45, d46, d56, m145, m146, m156, h456⟩
  by_cases h235 : ({b₂, b₃, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d23 d12.symm d24 d25 d26 d13.symm d34 d35 d36 d14 d15
        d16 d45 d46 d56) ?_ m234 h235 m236
    rw [triple_rot']
    exact m123
  by_cases h245 : ({b₂, b₄, b₅} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · refine crux.false_of_pairStar_mem_chartArgmaxFamily
      (RungFourteen.injective_of_distinct6 d24 d12.symm d23 d25 d26 d14.symm d34.symm d45 d46
        d13 d15 d16 d35 d36 d56) ?_ ?_ h245 m246
    · rw [triple_rot']
      exact m124
    · rw [triple_swap]
      exact m234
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
  have h := one_lt_sum_of_elevenF
    (a := fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i))
    (s := fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
      + chartObjective (chartPointOfDesign crux.design))
    (hlt b₁) (hlt b₃) (hlt b₄) (crux.weight_add_value_pos hdata b₆) hpars
    (fun i => crux.one_lt_cruxScaledAtom_dot _)
    (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj)
    (crux.isTightGap_cruxScaledAtom d12 d13 d23 m123)
    (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
    (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
    (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136)
    (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145)
    (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146)
    (crux.isTightGap_cruxScaledAtom d15 d16 d56 m156)
    (crux.isTightGap_cruxScaledAtom d23 d24 d34 m234)
    (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
    (crux.isTightGap_cruxScaledAtom d24 d26 d46 m246)
    (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d13 d14 d34 h134)
    (crux.not_posSemidef_cruxScaledGap_of_notMem d34 d36 d46 h346)
    (fun hpd => crux.not_posSemidef_cruxScaledGap_of_notMem d23 d25 d35 h235 hpd.posSemidef)
    (fun hpd => crux.not_posSemidef_cruxScaledGap_of_notMem d24 d25 d45 h245 hpd.posSemidef)
    (fun hpd => crux.not_posSemidef_cruxScaledGap_of_notMem d35 d36 d56 h356 hpd.posSemidef)
    (fun hpd => crux.not_posSemidef_cruxScaledGap_of_notMem d45 d46 d56 h456 hpd.posSemidef)
  rw [Fin.sum_univ_six] at h
  have h' : 1 < 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
    rw [← hW]
    exact h
  linarith

/-! ## The classes 79486, 12.F and 16246 -/

/-- A configuration of the class with the mask 79486 in a family of triples of `Fin 6`, in the
labels of the list of the classes: six distinct labels `c₁, …, c₆` and the eleven triples
`124 125 126 134 135 136 156 234 236 245 345` of the labels in the family. -/
def IsClass79486Configuration (family : Finset (Finset (Fin 6)))
    (c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6) : Prop :=
  Function.Injective ![c₁, c₂, c₃, c₄, c₅, c₆] ∧
    {c₁, c₂, c₄} ∈ family ∧ {c₁, c₂, c₅} ∈ family ∧ {c₁, c₂, c₆} ∈ family ∧
    {c₁, c₃, c₄} ∈ family ∧ {c₁, c₃, c₅} ∈ family ∧ {c₁, c₃, c₆} ∈ family ∧
    {c₁, c₅, c₆} ∈ family ∧ {c₂, c₃, c₄} ∈ family ∧ {c₂, c₃, c₆} ∈ family ∧
    {c₂, c₄, c₅} ∈ family ∧ {c₃, c₄, c₅} ∈ family

open Pivot in
/-- The eleven triples of the class 79486 are a configuration of Theorem F11 with the labels
`c₁, c₄, c₂, c₃, c₆, c₅` (the map `1 → 1, 2 → 4, 3 → 2, 4 → 3, 5 → 6, 6 → 5` of the frame of
Theorem F11 to the labels of the class).  The kernel checks each of the eleven images. -/
theorem IsClass79486Configuration.isElevenF {family : Finset (Finset (Fin 6))}
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6} (h : IsClass79486Configuration family c₁ c₂ c₃ c₄ c₅ c₆) :
    IsElevenFConfiguration family c₁ c₄ c₂ c₃ c₆ c₅ := by
  obtain ⟨hinj, m124, m125, m126, m134, m135, m136, m156, m234, m236, m245, m345⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d14 d12 d13 d16 d15 d24.symm d34.symm d46 d45 d23
    d26 d25 d36 d35 d56.symm, ?_, ?_, m126, m125, m136, m135, ?_, ?_, ?_, ?_, m236⟩
  · rw [triple_swap]
    exact m124
  · rw [triple_swap]
    exact m134
  · rw [triple_swap]
    exact m156
  · rw [triple_rot]
    exact m234
  · rw [Finset.insert_comm]
    exact m245
  · rw [Finset.insert_comm]
    exact m345

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 79486 IN ITS ARGMAX FAMILY (Theorem F11 of CF22, the
crux form in the labels of the class).**  A membership form: the family can hold more
triples. -/
theorem SixThreeCrux.false_of_class79486_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6}
    (hconfig : IsClass79486Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      c₁ c₂ c₃ c₄ c₅ c₆) : False :=
  crux.false_of_elevenF_mem_chartArgmaxFamily hconfig.isElevenF

/-- A configuration of the class 12.F (the mask 120803) in a family of triples of `Fin 6`: the
eleven triples of Theorem F11 and the light triple `b₂ b₅ b₆`.  In the labels `1 … 6` the family
is `123 124 135 136 145 146 156 234 236 246 256 345`. -/
def IsClass12FConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  IsElevenFConfiguration family b₁ b₂ b₃ b₄ b₅ b₆ ∧ {b₂, b₅, b₆} ∈ family

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 12.F IN ITS ARGMAX FAMILY (Theorem F12 of CF15, the
crux form).**  The proof does not use the light triple `b₂ b₅ b₆`. -/
theorem SixThreeCrux.false_of_class12F_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsClass12FConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_elevenF_mem_chartArgmaxFamily hconfig.1

/-- A configuration of the class with the mask 16246 in a family of triples of `Fin 6`, in the
labels of the list of the classes: six distinct labels `c₁, …, c₆` and the eleven triples
`124 125 134 135 136 146 156 234 235 236 245` of the labels in the family. -/
def IsClass16246Configuration (family : Finset (Finset (Fin 6)))
    (c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6) : Prop :=
  Function.Injective ![c₁, c₂, c₃, c₄, c₅, c₆] ∧
    {c₁, c₂, c₄} ∈ family ∧ {c₁, c₂, c₅} ∈ family ∧ {c₁, c₃, c₄} ∈ family ∧
    {c₁, c₃, c₅} ∈ family ∧ {c₁, c₃, c₆} ∈ family ∧ {c₁, c₄, c₆} ∈ family ∧
    {c₁, c₅, c₆} ∈ family ∧ {c₂, c₃, c₄} ∈ family ∧ {c₂, c₃, c₅} ∈ family ∧
    {c₂, c₃, c₆} ∈ family ∧ {c₂, c₄, c₅} ∈ family

open Pivot ComplementPattern in
/-- The complements of the eleven triples of the class 16246 are a configuration of Theorem F11
with the labels `c₆, c₂, c₄, c₅, c₁, c₃`.  The kernel checks each of the eleven complements. -/
theorem IsClass16246Configuration.isElevenF_compl {family : Finset (Finset (Fin 6))}
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6} (h : IsClass16246Configuration family c₁ c₂ c₃ c₄ c₅ c₆) :
    IsElevenFConfiguration (family.image fun T => Tᶜ) c₆ c₂ c₄ c₅ c₁ c₃ := by
  obtain ⟨hinj, m124, m125, m134, m135, m136, m146, m156, m234, m235, m236, m245⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  have e1 : ({c₆, c₂, c₄} : Finset (Fin 6))ᶜ = {c₁, c₃, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 1, 3, 0, 2, 4]) (by decide)
  have e2 : ({c₆, c₂, c₅} : Finset (Fin 6))ᶜ = {c₁, c₃, c₄} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 1, 4, 0, 2, 3]) (by decide)
  have e3 : ({c₆, c₄, c₁} : Finset (Fin 6))ᶜ = {c₂, c₃, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 3, 0, 1, 2, 4]) (by decide)
  have e4 : ({c₆, c₄, c₃} : Finset (Fin 6))ᶜ = {c₁, c₂, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 3, 2, 0, 1, 4]) (by decide)
  have e5 : ({c₆, c₅, c₁} : Finset (Fin 6))ᶜ = {c₂, c₃, c₄} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 4, 0, 1, 2, 3]) (by decide)
  have e6 : ({c₆, c₅, c₃} : Finset (Fin 6))ᶜ = {c₁, c₂, c₄} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 4, 2, 0, 1, 3]) (by decide)
  have e7 : ({c₆, c₁, c₃} : Finset (Fin 6))ᶜ = {c₂, c₄, c₅} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![5, 0, 2, 1, 3, 4]) (by decide)
  have e8 : ({c₂, c₄, c₅} : Finset (Fin 6))ᶜ = {c₁, c₃, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![1, 3, 4, 0, 2, 5]) (by decide)
  have e9 : ({c₂, c₄, c₃} : Finset (Fin 6))ᶜ = {c₁, c₅, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![1, 3, 2, 0, 4, 5]) (by decide)
  have e10 : ({c₂, c₅, c₃} : Finset (Fin 6))ᶜ = {c₁, c₄, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![1, 4, 2, 0, 3, 5]) (by decide)
  have e11 : ({c₄, c₅, c₁} : Finset (Fin 6))ᶜ = {c₂, c₃, c₆} :=
    compl_triple_comp (labels := ![c₁, c₂, c₃, c₄, c₅, c₆]) hinj
      (order := ![3, 4, 0, 1, 2, 5]) (by decide)
  exact ⟨RungFourteen.injective_of_distinct6 d26.symm d46.symm d56.symm d16.symm d36.symm d24
      d25 d12.symm d23 d45 d14.symm d34.symm d15.symm d35.symm d13,
    mem_image_compl_of_compl_eq e1 m135, mem_image_compl_of_compl_eq e2 m134,
    mem_image_compl_of_compl_eq e3 m235, mem_image_compl_of_compl_eq e4 m125,
    mem_image_compl_of_compl_eq e5 m234, mem_image_compl_of_compl_eq e6 m124,
    mem_image_compl_of_compl_eq e7 m245, mem_image_compl_of_compl_eq e8 m136,
    mem_image_compl_of_compl_eq e9 m156, mem_image_compl_of_compl_eq e10 m146,
    mem_image_compl_of_compl_eq e11 m236⟩

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 16246 IN ITS ARGMAX FAMILY (the flip partner of the
class 79486, CF22 section 3.2).**  The complement image of the family holds a configuration of
Theorem F11, and the level flip `Gtz.SixThreeCrux.false_of_pattern_compl` gives the result.  A
membership form: the family can hold more triples. -/
theorem SixThreeCrux.false_of_class16246_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {c₁ c₂ c₃ c₄ c₅ c₆ : Fin 6}
    (hconfig : IsClass16246Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      c₁ c₂ c₃ c₄ c₅ c₆) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsElevenFConfiguration family c₆ c₂ c₄ c₅ c₁ c₃)
    (fun other hother => other.false_of_elevenF_mem_chartArgmaxFamily hother)
    hconfig.isElevenF_compl

end Gtz
