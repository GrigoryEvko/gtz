import Gtz.Reduction.ShareBudgetLifting
import Gtz.Design.TripleGramSylvester
import Gtz.Wave.VeroneseWeightElimination
import Gtz.Wave.ShareWeightPackageFence
import Gtz.LinAlg.PsdKit
import Gtz.LinAlg.TwoByTwo
import Gtz.Design.MarginTransfer
import Gtz.LinAlg.SchurRankOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

/-!
# The share-weight coupler: the tie pays the law through a plane pair

`Gtz.ShareWeightLawSixThree` asks `s_c + t_c < 1` at each label of a primitive
`(6,3)` tie.  The fence `Gtz.shareWeightFenceDesign` proves that no pointwise
package forces the law: the missing input is the tie's refusal of strict
dominators.  This module builds the machine that consumes that refusal.

## The architecture

Fix a label `c` with `l_c > 1` and write `t = t_c`.  Parseval, read in the
plane orthogonal to `g_c`, makes the five other atoms an exact rank-two
Parseval design after the rescale by `1 - t` (`Gtz.boostedPlaneDesign` at the
natural weights `t_e / (1 - t)`).  The landed real theorem `Gtz.gtz_rank_two`
hands that design a dominating pair `{a, b}`.  The rescale converts the weak
rank-two domination into a STRICT plane surplus: the pair covers the plane
with margin `t / (1 - t)`, funded by exactly the weight of the label under
test.

The lift of the pair to the triple `{c, a, b}` is exact.  The two pivot
splits, `Gtz.pairGapMinor_pivot_split` and `Gtz.tripleGapDet_pivot_split`,
read the Sylvester data of the triple as the plane data of the pair MINUS a
transverse tax, a quadratic form in the two readings `g_c . g_a` and
`g_c . g_b`.  The scalar core `Gtz.pivot_tax_chain` is spectral and lossless:
a plane margin `S` in both diagonal directions and in the determinant beats
any tax of total reading budget below `S (l_c - 1)`.

## The theorems

* `Gtz.subsetSum_posDef_of_pivot_plane_margin` — THE PRODUCER.  A heavy pivot,
  a plane pair with margin `S`, and a reading budget below `S (l_c - 1)` give
  a strict dominator.  This is the exact lift criterion; nothing is lost to a
  norm bound.
* `Gtz.exists_pair_transverse_floor_of_no_posDef_triple` — THE FLOOR.  At any
  rank-three design with NO strictly dominating triple, every heavy label `c`
  carries a pair `{a, b}` away from it with

    `t_c l_c (l_c - 1)  <=  (1 - t_c) ((g_c . g_a)^2 + (g_c . g_b)^2)` .

  The pair is the `Gtz.gtz_rank_two` pair of the plane shadow.  The refusal of
  `{c, a, b}` forces the tax to eat the whole margin.  This consumes the tie's
  no-strict-dominator half, which the fence proved indispensable.
* `Gtz.one_le_atomShare_add_weight_iff_transverse_deficit` — THE LEDGER.  Law
  failure at `c` is EXACTLY the transverse deficit
  `sum_{e != c} t_e (g_e . g_c)^2 <= t_c l_c`, by Parseval at the probe `g_c`.
* `Gtz.shareWeightViolation_floor_sixThree` — the two laws combined at a tie.
  A law violation at a label of weight below `1/2` forces the floor
  `l_c (1 - 2 t_c) <= (1 - t_c) ((g_c . g_a)^2 + (g_c . g_b)^2)` on the
  produced pair, AND a light partner:
  `min(t_a, t_b) (1 - 2 t_c) <= t_c (1 - t_c)`.

## The fence, dissected exactly

At `Gtz.shareWeightFenceDesign` with `c = 0` (weight `52/165`, leverage
`9/4`): the readings of the five other atoms are `0, 0, 4, 4, 2`, the
transverse energy is `36/55 < 39/55 = t_0 l_0` (the deficit that IS the
violation `s_0 + t_0 = 169/165`), and the plane pair `{1, 2}` pays ZERO tax
while its margin `45/16` clears even the tie threshold `117/113`.  The
producer fires and re-derives the strict dominator `{0, 1, 2}`
(`Gtz.shareWeightFenceDesign_coupler_fires`).  Through the same pivot, every
pair from the light triad fails the lift: the tax of `{3, 4}` is `1080`
against a funded margin of `4725/64`, and `tripleGapDet = -795/4`
(`Gtz.shareWeightFenceDesign_lightPair_tripleGapDet`).  Of the ten pairs
through label `0`, exactly one completes, and it is the zero-tax plane pair —
not the pair of largest readings, which is the opposite selection.

## Honest scope

The floor is unconditional at ties, but it is not yet the law.  The produced
pair carries no weight control: a light member with a large reading satisfies
the floor without a contradiction, and the measured spike escape of the
anchored system lives exactly there (one label at `s + t` near `1.92` with
leverage near `1.04`).  The missing pigeonhole is a pair with SMALL tax
against its OWN margin among the ten, under the reading budget
`sum t_e (g_e . g_c)^2 <= t_c l_c` that law failure supplies.  Realness enters
through `Gtz.gtz_rank_two` alone, the same door as the share floor; over the
complex numbers rank two is false and the law fails at
`Gtz.complexHingeSixDesign`, so the chain breaks at the correct step.

On the anchored instance (the named missing real step): law failure at an
outside label `d` of a `K1` package yields this floor with no anchored input.
The anchored rows `Gtz.kOne_transverse_parseval`, `Gtz.kOne_outside_null_mass`
and `Gtz.kOne_outside_mixed_mass` constrain the readings of the pair
`(nu, w)`, while the coupler reads the probe `g_d`; the two probe systems
share no equation unless `g_d` falls in the span of the line pair, which
nothing forces.  The route "concentration plus the rows forces two outside
atoms onto the line pair" does not close, and the straddle cap
`Gtz.kOne_card_onPlane_outside_le_one` stays unconsumed by this lane.
-/

namespace Gtz

open Matrix

/-! ## Part 0 — the scalar core -/

/-- **The two-by-two form floor.**  A symmetric pair matrix with diagonal
margins `S` and a determinant margin reads every direction at `S` or more. -/
theorem pair_form_floor {P Q R S x y : ℝ} (hP : S ≤ P) (hQ : S ≤ Q)
    (hM : R ^ 2 ≤ (P - S) * (Q - S)) :
    S * (x ^ 2 + y ^ 2) ≤ P * x ^ 2 + 2 * R * (x * y) + Q * y ^ 2 := by
  rcases eq_or_lt_of_le hP with hPeq | hPlt
  · have hR2 : R ^ 2 ≤ 0 := by nlinarith [hM]
    have hR : R = 0 := by nlinarith [sq_nonneg R]
    rw [hR, ← hPeq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg y)]
  · nlinarith [sq_nonneg ((P - S) * x + R * y),
      mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg y), hPlt]

/-- **THE TAX CHAIN.**  A plane margin `S` beats every transverse tax whose
weighted reading budget stays below `S * E`:

  `w (x^2 Q - 2 x y R + y^2 P) < E (P Q - R^2)` .

The proof is the two-by-two spectral bound, run losslessly: the tax is the
adjugate form `(P + Q) I - X` of the pair matrix `X`, the form floor caps it
at `(P + Q - S)` per unit of budget, and the margin returns exactly
`(P - S)(Q - S) - R^2 >= 0` at the last step. -/
theorem pivot_tax_chain {P Q R S E w x y : ℝ} (hE : 0 < E) (hS : 0 < S)
    (hP : S ≤ P) (hQ : S ≤ Q) (hM : R ^ 2 ≤ (P - S) * (Q - S))
    (hw : 0 < w) (hbud : w * (x ^ 2 + y ^ 2) < S * E) :
    w * (x ^ 2 * Q - 2 * (x * y) * R + y ^ 2 * P) < E * (P * Q - R ^ 2) := by
  have hfloor := pair_form_floor (x := x) (y := y) hP hQ hM
  have htax : x ^ 2 * Q - 2 * (x * y) * R + y ^ 2 * P
      ≤ (P + Q - S) * (x ^ 2 + y ^ 2) := by nlinarith [hfloor]
  have hPQS : 0 < P + Q - S := by linarith
  have hchain : w * (x ^ 2 * Q - 2 * (x * y) * R + y ^ 2 * P)
      < (P + Q - S) * (S * E) := by
    calc w * (x ^ 2 * Q - 2 * (x * y) * R + y ^ 2 * P)
        ≤ w * ((P + Q - S) * (x ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left htax hw.le
      _ = (P + Q - S) * (w * (x ^ 2 + y ^ 2)) := by ring
      _ < (P + Q - S) * (S * E) := mul_lt_mul_of_pos_left hbud hPQS
  have hlast : (P + Q - S) * (S * E) ≤ E * (P * Q - R ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) hE.le]
  linarith

/-! ## Part 1 — the violation ledger -/

/-- **THE LEDGER.**  Law failure at a label is EXACTLY the transverse deficit:
the weighted energy of the other atoms along `g_c` at or below the share.
Parseval at the probe `g_c` is the whole proof. -/
theorem one_le_atomShare_add_weight_iff_transverse_deficit {m k : ℕ}
    (D : WeightedDesign m k) (c : Fin m) (hl : 0 < leverageOf (D.atom c)) :
    1 ≤ atomShare D c + D.weight c
      ↔ ∑ e ∈ Finset.univ.erase c,
            D.weight e * (D.atom e ⬝ᵥ D.atom c) ^ 2
          ≤ D.weight c * leverageOf (D.atom c) := by
  rw [← leverage_mul_one_sub_atomShare D c, atomShare]
  constructor
  · intro h
    nlinarith [hl, h]
  · intro h
    nlinarith [hl, h]

/-! ## Part 2 — the two pivot splits and the exact lift criterion -/

/-- **THE PAIR SPLIT AT THE PIVOT.**  The second Sylvester minor of a triple
through `c` is the plane norm excess of the second atom, priced by the pivot
excess, minus the squared transverse reading.  Here
`l_c l_a - (c . a)^2 - l_c` is `l_c` times the plane norm excess
`|h_a|^2 - 1` of the shadow `h_a` of `g_a` in the plane of `g_c`. -/
theorem pairGapMinor_pivot_split (c a : Fin 3 → ℝ) :
    leverageOf c * pairGapMinor c a
      = (leverageOf c - 1)
          * (leverageOf c * leverageOf a - (c ⬝ᵥ a) ^ 2 - leverageOf c)
        - (c ⬝ᵥ a) ^ 2 := by
  rw [pairGapMinor]
  ring

/-- **THE BRIDGE.**  The third Sylvester minor of a triple through `c` is the
plane pair determinant of the two shadows, priced by the pivot excess, minus
the transverse tax — the adjugate form of the plane pair matrix at the two
readings.  Every quantity is cleared by `l_c`:

  `A_a = l_c l_a - (c.a)^2` is `l_c |h_a|^2`, and
  `B = l_c (a.b) - (c.a)(c.b)` is `l_c <h_a, h_b>` . -/
theorem tripleGapDet_pivot_split (c a b : Fin 3 → ℝ) :
    leverageOf c ^ 2 * tripleGapDet c a b
      = (leverageOf c - 1)
          * ((leverageOf c * leverageOf a - (c ⬝ᵥ a) ^ 2 - leverageOf c)
              * (leverageOf c * leverageOf b - (c ⬝ᵥ b) ^ 2 - leverageOf c)
            - (leverageOf c * (a ⬝ᵥ b) - (c ⬝ᵥ a) * (c ⬝ᵥ b)) ^ 2)
        - ((c ⬝ᵥ a) ^ 2
              * (leverageOf c * leverageOf b - (c ⬝ᵥ b) ^ 2 - leverageOf c)
            - 2 * ((c ⬝ᵥ a) * (c ⬝ᵥ b))
              * (leverageOf c * (a ⬝ᵥ b) - (c ⬝ᵥ a) * (c ⬝ᵥ b))
            + (c ⬝ᵥ b) ^ 2
              * (leverageOf c * leverageOf a - (c ⬝ᵥ a) ^ 2 - leverageOf c)) := by
  rw [tripleGapDet]
  ring

/-- **THE PRODUCER: the exact lift criterion.**  A heavy pivot `c`, a plane
pair with margin `S` in the cleared currency, and a transverse reading budget
below `S (l_c - 1)` give a STRICT dominator `{c, a, b}`.  Routed through the
landed Sylvester vocabulary; the tax chain is spectral and lossless. -/
theorem subsetSum_posDef_of_pivot_plane_margin {m : ℕ} (D : WeightedDesign m 3)
    {c a b : Fin m} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hheavy : 1 < leverageOf (D.atom c)) {S : ℝ} (hS : 0 < S)
    (hP : S ≤ leverageOf (D.atom c) * leverageOf (D.atom a)
        - (D.atom c ⬝ᵥ D.atom a) ^ 2 - leverageOf (D.atom c))
    (hQ : S ≤ leverageOf (D.atom c) * leverageOf (D.atom b)
        - (D.atom c ⬝ᵥ D.atom b) ^ 2 - leverageOf (D.atom c))
    (hM : (leverageOf (D.atom c) * (D.atom a ⬝ᵥ D.atom b)
          - (D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b)) ^ 2
        ≤ (leverageOf (D.atom c) * leverageOf (D.atom a)
            - (D.atom c ⬝ᵥ D.atom a) ^ 2 - leverageOf (D.atom c) - S)
          * (leverageOf (D.atom c) * leverageOf (D.atom b)
            - (D.atom c ⬝ᵥ D.atom b) ^ 2 - leverageOf (D.atom c) - S))
    (hbud : (D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2
        < S * (leverageOf (D.atom c) - 1)) :
    (subsetSum D ({c, a, b} : Finset (Fin m)) - 1).PosDef := by
  rw [subsetSum_posDef_iff_pairVocabulary D c a b hca hcb hab]
  have hLpos : (0 : ℝ) < leverageOf (D.atom c) := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · -- the pair minor through the pivot
    have hsplit := pairGapMinor_pivot_split (D.atom c) (D.atom a)
    by_contra hle
    push Not at hle
    nlinarith [hsplit, hle, hbud, hP, hLpos, hheavy, sq_nonneg (D.atom c ⬝ᵥ D.atom b),
      mul_le_mul_of_nonneg_left hP (by linarith : (0:ℝ) ≤ leverageOf (D.atom c) - 1)]
  · -- the determinant through the bridge and the tax chain
    have hbridge := tripleGapDet_pivot_split (D.atom c) (D.atom a) (D.atom b)
    have hchain := pivot_tax_chain
      (P := leverageOf (D.atom c) * leverageOf (D.atom a)
        - (D.atom c ⬝ᵥ D.atom a) ^ 2 - leverageOf (D.atom c))
      (Q := leverageOf (D.atom c) * leverageOf (D.atom b)
        - (D.atom c ⬝ᵥ D.atom b) ^ 2 - leverageOf (D.atom c))
      (R := leverageOf (D.atom c) * (D.atom a ⬝ᵥ D.atom b)
        - (D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b))
      (S := S) (E := leverageOf (D.atom c) - 1) (w := 1)
      (x := D.atom c ⬝ᵥ D.atom a) (y := D.atom c ⬝ᵥ D.atom b)
      (by linarith) hS hP hQ hM one_pos (by rw [one_mul]; exact hbud)
    rw [one_mul] at hchain
    by_contra hle
    push Not at hle
    have hz : leverageOf (D.atom c) ^ 2
        * tripleGapDet (D.atom c) (D.atom a) (D.atom b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
    rw [hbridge] at hz
    nlinarith [hz, hchain]

/-! ## Part 3 — the plane shadow and the floor at a refusing design -/

/-- **THE SHADOW DOT PRODUCT.**  A coisometry that resolves the identity
against one rank-one atom preserves every dot product up to the readings of
that atom.  This is the exact form `Gtz.exists_pivot_deflation` supplies. -/
theorem deflator_pair_dotProduct {r n : ℕ}
    {deflator : Matrix (Fin r) (Fin n) ℝ} {u : Fin n → ℝ}
    (hsplit : deflatorᵀ * deflator + atomMatrix u = 1) (ga gb : Fin n → ℝ) :
    (deflator *ᵥ ga) ⬝ᵥ (deflator *ᵥ gb)
      = ga ⬝ᵥ gb - (u ⬝ᵥ ga) * (u ⬝ᵥ gb) := by
  have h := dotProduct_mulVec_transpose deflatorᵀ ga (deflator *ᵥ gb)
  rw [Matrix.transpose_transpose] at h
  rw [h, Matrix.mulVec_mulVec, eq_sub_of_add_eq hsplit, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub, atomMatrix_mulVec_eq_dot_smul,
    dotProduct_smul, smul_eq_mul, dotProduct_comm ga u]
  ring

/-- **THE MARGIN EXTRACTION.**  A rescaled plane pair whose atom sum weakly
dominates the identity carries the full Gram margin: both plane norms pass
`1 / tau`, and the pair determinant condition holds at that same level.  The
two rotated probes read the pair bracket, the Lagrange identity converts it,
and the matrix determinant supplies the two-directional clause. -/
theorem plane_pair_margin_of_posSemidef {τ : ℝ} (htau : 0 < τ)
    (H1 H2 : Fin 2 → ℝ)
    (hpsd : (τ • atomMatrix H1 + τ • atomMatrix H2 - 1).PosSemidef) :
    1 ≤ τ * (H1 ⬝ᵥ H1) ∧ 1 ≤ τ * (H2 ⬝ᵥ H2)
      ∧ τ ^ 2 * (H1 ⬝ᵥ H2) ^ 2
          ≤ (τ * (H1 ⬝ᵥ H1) - 1) * (τ * (H2 ⬝ᵥ H2) - 1) := by
  have hdot : ∀ u v : Fin 2 → ℝ, u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 := by
    intro u v
    simp [dotProduct, Fin.sum_univ_two]
  have hquad : ∀ v : Fin 2 → ℝ,
      0 ≤ τ * (H1 ⬝ᵥ v) ^ 2 + τ * (H2 ⬝ᵥ v) ^ 2 - v ⬝ᵥ v := by
    intro v
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
      dotProduct_smul, atom_form_eq_sq, atom_form_eq_sq, Matrix.one_mulVec,
      smul_eq_mul, smul_eq_mul] at h
    exact h
  have h1 := hquad ![-(H2 1), H2 0]
  have h2 := hquad ![-(H1 1), H1 0]
  have h3 := hquad ![1, 0]
  have h4 := hquad ![0, 1]
  simp only [hdot, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4
  have hdet0 := Matrix.PosSemidef.det_nonneg hpsd
  have hdetval : (τ • atomMatrix H1 + τ • atomMatrix H2 - 1).det
      = (τ * (H1 0 * H1 0 + H2 0 * H2 0) - 1)
          * (τ * (H1 1 * H1 1 + H2 1 * H2 1) - 1)
        - (τ * (H1 0 * H1 1 + H2 0 * H2 1)) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, atomMatrix, Matrix.vecMulVec_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  rw [hdetval] at hdet0
  -- neither shadow vanishes
  have hG1pos : 0 < H1 0 * H1 0 + H1 1 * H1 1 := by
    rcases lt_or_eq_of_le
      (add_nonneg (mul_self_nonneg (H1 0)) (mul_self_nonneg (H1 1))) with h | h
    · exact h
    · exfalso
      have ha0 : H1 0 = 0 := by nlinarith [mul_self_nonneg (H1 0), mul_self_nonneg (H1 1)]
      have ha1 : H1 1 = 0 := by nlinarith [mul_self_nonneg (H1 0), mul_self_nonneg (H1 1)]
      have hread1 : H1 0 * -H2 1 + H1 1 * H2 0 = 0 := by rw [ha0, ha1]; ring
      rw [hread1] at h1
      have hb0 : H2 0 = 0 := by
        nlinarith [h1, mul_self_nonneg (H2 0), mul_self_nonneg (H2 1)]
      have hb1 : H2 1 = 0 := by
        nlinarith [h1, mul_self_nonneg (H2 0), mul_self_nonneg (H2 1)]
      rw [ha0, ha1, hb0, hb1] at h3
      norm_num at h3
  have hG2pos : 0 < H2 0 * H2 0 + H2 1 * H2 1 := by
    rcases lt_or_eq_of_le
      (add_nonneg (mul_self_nonneg (H2 0)) (mul_self_nonneg (H2 1))) with h | h
    · exact h
    · exfalso
      have hb0 : H2 0 = 0 := by nlinarith [mul_self_nonneg (H2 0), mul_self_nonneg (H2 1)]
      have hb1 : H2 1 = 0 := by nlinarith [mul_self_nonneg (H2 0), mul_self_nonneg (H2 1)]
      have hread2 : H2 0 * -H1 1 + H2 1 * H1 0 = 0 := by rw [hb0, hb1]; ring
      rw [hread2] at h2
      have ha0 : H1 0 = 0 := by
        nlinarith [h2, mul_self_nonneg (H1 0), mul_self_nonneg (H1 1)]
      have ha1 : H1 1 = 0 := by
        nlinarith [h2, mul_self_nonneg (H1 0), mul_self_nonneg (H1 1)]
      rw [ha0, ha1, hb0, hb1] at h3
      norm_num at h3
  simp only [hdot]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [h1, hG2pos, mul_nonneg htau.le
      (sq_nonneg (H1 0 * H2 0 + H1 1 * H2 1))]
  · nlinarith [h2, hG1pos, mul_nonneg htau.le
      (sq_nonneg (H1 0 * H2 0 + H1 1 * H2 1))]
  · nlinarith [hdet0]

/-- **THE TRANSVERSE-TAX FLOOR.**  At any weighted rank-three design in which
NO triple strictly dominates, every heavy label `c` carries a pair `{a, b}`
away from it with

  `t_c l_c (l_c - 1)  <=  (1 - t_c) ((g_c . g_a)^2 + (g_c . g_b)^2)` .

The pair is the `Gtz.gtz_rank_two` dominating pair of the plane shadow of the
design at `c`, rescaled by `1 - t_c`.  The rescale makes the plane surplus
`t_c / (1 - t_c)`, the refusal of `{c, a, b}` denies the exact lift criterion,
and the tax chain converts the denial into the reading floor.  Realness enters
through `Gtz.gtz_rank_two` and nowhere else. -/
theorem exists_pair_transverse_floor_of_no_posDef_triple {m : ℕ}
    (D : WeightedDesign (m + 1) 3)
    (hrefuse : ∀ C : Finset (Fin (m + 1)), C.card = 3
      → ¬ (subsetSum D C - 1).PosDef)
    (c : Fin (m + 1)) (hheavy : 1 < leverageOf (D.atom c)) :
    ∃ a b : Fin (m + 1), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      D.weight c * leverageOf (D.atom c) * (leverageOf (D.atom c) - 1)
        ≤ (1 - D.weight c)
            * ((D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2) := by
  classical
  have hLpos : (0 : ℝ) < leverageOf (D.atom c) := by linarith
  have hm : 2 ≤ m := by
    have := rank_le_of_design D
    omega
  -- the weight of the pivot stays below one
  have hτpos : 0 < 1 - D.weight c := by
    have hsplit := Fin.sum_univ_succAbove (fun e => D.weight e) c
    rw [D.weight_sum_one] at hsplit
    have hpos : 0 < ∑ s : Fin m, D.weight (c.succAbove s) := by
      have hone : 0 < D.weight (c.succAbove ⟨0, by omega⟩) := D.weight_pos _
      exact lt_of_lt_of_le hone (Finset.single_le_sum
        (fun s _ => (D.weight_pos (c.succAbove s)).le) (Finset.mem_univ _))
    linarith
  have hτne : (1 : ℝ) - D.weight c ≠ 0 := ne_of_gt hτpos
  -- the deflation at the pivot
  have hcne : D.atom c ≠ 0 := by
    intro h0
    rw [h0] at hheavy
    have : leverageOf (0 : Fin 3 → ℝ) = 0 := by
      simp [leverageOf]
    rw [this] at hheavy
    linarith
  obtain ⟨scale, deflator, hscalePos, hco, hkill, hsplitP, hunit⟩ :=
    exists_pivot_deflation D c hcne
  -- the natural downstairs weights
  have hdownPos : ∀ s : Fin m,
      0 < D.weight (c.succAbove s) / (1 - D.weight c) :=
    fun s => div_pos (D.weight_pos _) hτpos
  have hdownSum : ∑ s : Fin m,
      D.weight (c.succAbove s) / (1 - D.weight c) = 1 := by
    rw [← Finset.sum_div]
    have hsplit := Fin.sum_univ_succAbove (fun e => D.weight e) c
    rw [D.weight_sum_one] at hsplit
    have hval : ∑ s : Fin m, D.weight (c.succAbove s) = 1 - D.weight c := by
      linarith
    rw [hval, div_self hτne]
  set DP := boostedPlaneDesign D c deflator hco hkill
    (fun e => D.weight e / (1 - D.weight c)) hdownPos hdownSum with hDPdef
  -- the rank-two theorem, downstairs
  obtain ⟨C2, hC2card, hC2dom⟩ := gtz_rank_two m DP
  obtain ⟨s1, s2, hs12, rfl⟩ := Finset.card_eq_two.mp hC2card
  refine ⟨c.succAbove s1, c.succAbove s2,
    fun h => hs12 (Fin.succAbove_right_injective h),
    Fin.succAbove_ne c s1, Fin.succAbove_ne c s2, ?_⟩
  set a := c.succAbove s1 with hadef
  set b := c.succAbove s2 with hbdef
  set H1 : Fin 2 → ℝ := deflator *ᵥ D.atom a with hH1def
  set H2 : Fin 2 → ℝ := deflator *ᵥ D.atom b with hH2def
  -- the downstairs atoms are the shadows at scale `sqrt (1 - t_c)`
  have hwa : D.weight a / (D.weight a / (1 - D.weight c)) = 1 - D.weight c := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc,
      div_self (ne_of_gt (D.weight_pos a)), mul_one]
  have hwb : D.weight b / (D.weight b / (1 - D.weight c)) = 1 - D.weight c := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc,
      div_self (ne_of_gt (D.weight_pos b)), mul_one]
  have hatom1 : DP.atom s1 = Real.sqrt (1 - D.weight c) • H1 := by
    have hbase : DP.atom s1
        = Real.sqrt (D.weight a / (D.weight a / (1 - D.weight c)))
            • (deflator *ᵥ D.atom a) := rfl
    rw [hbase, hwa, hH1def]
  have hatom2 : DP.atom s2 = Real.sqrt (1 - D.weight c) • H2 := by
    have hbase : DP.atom s2
        = Real.sqrt (D.weight b / (D.weight b / (1 - D.weight c)))
            • (deflator *ᵥ D.atom b) := rfl
    rw [hbase, hwb, hH2def]
  -- the weak downstairs domination, in rescaled plane form
  have hsum : subsetSum DP ({s1, s2} : Finset (Fin m))
      = (1 - D.weight c) • atomMatrix H1 + (1 - D.weight c) • atomMatrix H2 := by
    rw [subsetSum, Finset.sum_insert (Finset.notMem_singleton.mpr hs12),
      Finset.sum_singleton, hatom1, hatom2, atomMatrix_smul, atomMatrix_smul,
      Real.sq_sqrt hτpos.le]
  have hpsd : ((1 - D.weight c) • atomMatrix H1
      + (1 - D.weight c) • atomMatrix H2 - 1).PosSemidef := by
    have hdom : (subsetSum DP ({s1, s2} : Finset (Fin m)) - 1).PosSemidef :=
      hC2dom
    rwa [hsum] at hdom
  obtain ⟨hm1, hm2, hm3⟩ := plane_pair_margin_of_posSemidef hτpos H1 H2 hpsd
  -- the shadow dot products, upstairs
  have hunit' : scale * (scale * leverageOf (D.atom c)) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← leverageOf_eq_dotProduct] at hunit
    exact hunit
  have hLs : scale ^ 2 * leverageOf (D.atom c) = 1 := by
    linear_combination hunit'
  have hH11 : H1 ⬝ᵥ H1 = leverageOf (D.atom a)
      - scale ^ 2 * (D.atom c ⬝ᵥ D.atom a) ^ 2 := by
    rw [hH1def, deflator_pair_dotProduct hsplitP, smul_dotProduct, smul_eq_mul,
      ← leverageOf_eq_dotProduct]
    ring
  have hH22 : H2 ⬝ᵥ H2 = leverageOf (D.atom b)
      - scale ^ 2 * (D.atom c ⬝ᵥ D.atom b) ^ 2 := by
    rw [hH2def, deflator_pair_dotProduct hsplitP, smul_dotProduct, smul_eq_mul,
      ← leverageOf_eq_dotProduct]
    ring
  have hH12 : H1 ⬝ᵥ H2 = D.atom a ⬝ᵥ D.atom b
      - scale ^ 2 * ((D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b)) := by
    rw [hH1def, hH2def, deflator_pair_dotProduct hsplitP]
    simp only [smul_dotProduct, smul_eq_mul]
    ring
  have hH11L : leverageOf (D.atom c) * (H1 ⬝ᵥ H1)
      = leverageOf (D.atom c) * leverageOf (D.atom a)
        - (D.atom c ⬝ᵥ D.atom a) ^ 2 := by
    rw [hH11]
    linear_combination (-(D.atom c ⬝ᵥ D.atom a) ^ 2) * hLs
  have hH22L : leverageOf (D.atom c) * (H2 ⬝ᵥ H2)
      = leverageOf (D.atom c) * leverageOf (D.atom b)
        - (D.atom c ⬝ᵥ D.atom b) ^ 2 := by
    rw [hH22]
    linear_combination (-(D.atom c ⬝ᵥ D.atom b) ^ 2) * hLs
  have hH12L : leverageOf (D.atom c) * (H1 ⬝ᵥ H2)
      = leverageOf (D.atom c) * (D.atom a ⬝ᵥ D.atom b)
        - (D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b) := by
    rw [hH12]
    linear_combination (-((D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b))) * hLs
  -- the margin, in cleared upstairs currency
  have hP0 : leverageOf (D.atom c)
      ≤ (1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom a)
          - (D.atom c ⬝ᵥ D.atom a) ^ 2) := by
    calc leverageOf (D.atom c) = leverageOf (D.atom c) * 1 := (mul_one _).symm
      _ ≤ leverageOf (D.atom c) * ((1 - D.weight c) * (H1 ⬝ᵥ H1)) :=
          mul_le_mul_of_nonneg_left hm1 hLpos.le
      _ = (1 - D.weight c) * (leverageOf (D.atom c) * (H1 ⬝ᵥ H1)) := by ring
      _ = (1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom a)
            - (D.atom c ⬝ᵥ D.atom a) ^ 2) := by rw [hH11L]
  have hQ0 : leverageOf (D.atom c)
      ≤ (1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom b)
          - (D.atom c ⬝ᵥ D.atom b) ^ 2) := by
    calc leverageOf (D.atom c) = leverageOf (D.atom c) * 1 := (mul_one _).symm
      _ ≤ leverageOf (D.atom c) * ((1 - D.weight c) * (H2 ⬝ᵥ H2)) :=
          mul_le_mul_of_nonneg_left hm2 hLpos.le
      _ = (1 - D.weight c) * (leverageOf (D.atom c) * (H2 ⬝ᵥ H2)) := by ring
      _ = (1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom b)
            - (D.atom c ⬝ᵥ D.atom b) ^ 2) := by rw [hH22L]
  have hM0 : ((1 - D.weight c) * (leverageOf (D.atom c) * (D.atom a ⬝ᵥ D.atom b)
        - (D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b))) ^ 2
      ≤ ((1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom a)
            - (D.atom c ⬝ᵥ D.atom a) ^ 2) - leverageOf (D.atom c))
        * ((1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom b)
            - (D.atom c ⬝ᵥ D.atom b) ^ 2) - leverageOf (D.atom c)) := by
    rw [← hH11L, ← hH22L, ← hH12L]
    nlinarith [mul_le_mul_of_nonneg_left hm3
      (mul_nonneg hLpos.le hLpos.le), hLpos]
  -- the refusal of the lifted triple
  have hac : a ≠ c := Fin.succAbove_ne c s1
  have hbc : b ≠ c := Fin.succAbove_ne c s2
  have hab : a ≠ b := fun h => hs12 (Fin.succAbove_right_injective h)
  have hca : c ≠ a := hac.symm
  have hcb : c ≠ b := hbc.symm
  have hcab : c ∉ ({a, b} : Finset (Fin (m + 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hca, hcb⟩
  have hcard : ({c, a, b} : Finset (Fin (m + 1))).card = 3 := by
    rw [Finset.card_insert_of_notMem hcab,
      Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hab),
      Finset.card_singleton]
  have hrefusal := hrefuse ({c, a, b} : Finset (Fin (m + 1))) hcard
  rw [subsetSum_posDef_iff_pairVocabulary D c a b hca hcb hab] at hrefusal
  -- the floor, by contradiction against the refusal
  by_contra hcon
  push Not at hcon
  refine hrefusal ⟨by linarith, ?_, ?_⟩
  · -- the pair minor is positive
    by_contra hle
    push Not at hle
    have hLpm : leverageOf (D.atom c) * pairGapMinor (D.atom c) (D.atom a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hLpos.le hle
    have hsplit := pairGapMinor_pivot_split (D.atom c) (D.atom a)
    have hsplit' : (1 - D.weight c)
          * (leverageOf (D.atom c) * pairGapMinor (D.atom c) (D.atom a))
        = (1 - D.weight c) * ((leverageOf (D.atom c) - 1)
            * (leverageOf (D.atom c) * leverageOf (D.atom a)
              - (D.atom c ⬝ᵥ D.atom a) ^ 2 - leverageOf (D.atom c)))
          - (1 - D.weight c) * (D.atom c ⬝ᵥ D.atom a) ^ 2 := by
      linear_combination (1 - D.weight c) * hsplit
    have h2a : leverageOf (D.atom c) * D.weight c
        ≤ (1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom a)
            - (D.atom c ⬝ᵥ D.atom a) ^ 2 - leverageOf (D.atom c)) := by
      nlinarith [hP0]
    have h2 := mul_le_mul_of_nonneg_left h2a
      (by linarith : (0:ℝ) ≤ leverageOf (D.atom c) - 1)
    have h1 : (1 - D.weight c)
        * (leverageOf (D.atom c) * pairGapMinor (D.atom c) (D.atom a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτpos.le hLpm
    nlinarith [hsplit', h2, h1, hcon,
      mul_nonneg hτpos.le (sq_nonneg (D.atom c ⬝ᵥ D.atom b))]
  · -- the gap determinant is positive
    have hbridge := tripleGapDet_pivot_split (D.atom c) (D.atom a) (D.atom b)
    have hchain := pivot_tax_chain
      (P := (1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom a)
        - (D.atom c ⬝ᵥ D.atom a) ^ 2 - leverageOf (D.atom c)))
      (Q := (1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom b)
        - (D.atom c ⬝ᵥ D.atom b) ^ 2 - leverageOf (D.atom c)))
      (R := (1 - D.weight c) * (leverageOf (D.atom c) * (D.atom a ⬝ᵥ D.atom b)
        - (D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b)))
      (S := leverageOf (D.atom c) * D.weight c)
      (E := leverageOf (D.atom c) - 1) (w := 1 - D.weight c)
      (x := D.atom c ⬝ᵥ D.atom a) (y := D.atom c ⬝ᵥ D.atom b)
      (by linarith) (mul_pos hLpos (D.weight_pos c))
      (by nlinarith [hP0]) (by nlinarith [hQ0]) (by nlinarith [hM0])
      hτpos (by nlinarith [hcon])
    have hkey : (1 - D.weight c) ^ 2 * (leverageOf (D.atom c) ^ 2
          * tripleGapDet (D.atom c) (D.atom a) (D.atom b))
        = (leverageOf (D.atom c) - 1)
            * (((1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom a)
                  - (D.atom c ⬝ᵥ D.atom a) ^ 2 - leverageOf (D.atom c)))
              * ((1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom b)
                  - (D.atom c ⬝ᵥ D.atom b) ^ 2 - leverageOf (D.atom c)))
              - ((1 - D.weight c) * (leverageOf (D.atom c) * (D.atom a ⬝ᵥ D.atom b)
                  - (D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b))) ^ 2)
          - (1 - D.weight c) * ((D.atom c ⬝ᵥ D.atom a) ^ 2
              * ((1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom b)
                  - (D.atom c ⬝ᵥ D.atom b) ^ 2 - leverageOf (D.atom c)))
            - 2 * ((D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b))
              * ((1 - D.weight c) * (leverageOf (D.atom c) * (D.atom a ⬝ᵥ D.atom b)
                  - (D.atom c ⬝ᵥ D.atom a) * (D.atom c ⬝ᵥ D.atom b)))
            + (D.atom c ⬝ᵥ D.atom b) ^ 2
              * ((1 - D.weight c) * (leverageOf (D.atom c) * leverageOf (D.atom a)
                  - (D.atom c ⬝ᵥ D.atom a) ^ 2 - leverageOf (D.atom c)))) := by
      linear_combination (1 - D.weight c) ^ 2 * hbridge
    by_contra hle
    push Not at hle
    have hz : (1 - D.weight c) ^ 2 * (leverageOf (D.atom c) ^ 2
        * tripleGapDet (D.atom c) (D.atom a) (D.atom b)) ≤ 0 := by
      have hnn : (0:ℝ) ≤ (1 - D.weight c) ^ 2 * leverageOf (D.atom c) ^ 2 := by
        positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hnn hle]
    rw [hkey] at hz
    linarith [hchain, hz]

/-! ## Part 4 — the tie corollaries -/

/-- **THE FLOOR AT A `(6,3)` TIE.**  The tie's no-strict-dominator half feeds
the floor at every heavy label. -/
theorem exists_pair_transverse_floor_of_isTie_sixThree (D : WeightedDesign 6 3)
    (htie : IsTie D) (c : Fin 6) (hheavy : 1 < leverageOf (D.atom c)) :
    ∃ a b : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      D.weight c * leverageOf (D.atom c) * (leverageOf (D.atom c) - 1)
        ≤ (1 - D.weight c)
            * ((D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2) :=
  exists_pair_transverse_floor_of_no_posDef_triple (m := 5) D htie.2 c hheavy

/-- **LAW FAILURE MEETS THE FLOOR.**  At a `(6,3)` tie, a violation
`1 <= s_c + t_c` at a label of weight below `1/2` is heavy on its own, the
floor pair exists, and two consequences land at once:

* the reading floor `l_c (1 - 2 t_c) <= (1 - t_c) ((g_c.g_a)^2 + (g_c.g_b)^2)`
* the LIGHT PARTNER law `min(t_a, t_b) (1 - 2 t_c) <= t_c (1 - t_c)` —
  the pair cannot be heavy in weight, because the violation caps the whole
  weighted reading budget at `t_c l_c` while the floor demands large readings.

This is the exact shape of the measured spike escape: the violating label
carries a large weight, and its floor pair carries a light member. -/
theorem shareWeightViolation_floor_sixThree (D : WeightedDesign 6 3)
    (htie : IsTie D) {c : Fin 6}
    (hviol : 1 ≤ atomShare D c + D.weight c)
    (hlight : 2 * D.weight c < 1) :
    ∃ a b : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (leverageOf (D.atom c) * (1 - 2 * D.weight c)
        ≤ (1 - D.weight c)
            * ((D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2))
      ∧ min (D.weight a) (D.weight b) * (1 - 2 * D.weight c)
          ≤ D.weight c * (1 - D.weight c) := by
  have htc := D.weight_pos c
  rw [atomShare] at hviol
  have hheavy : 1 < leverageOf (D.atom c) := by nlinarith [hviol, htc, hlight]
  obtain ⟨a, b, hab, hac, hbc, hfloor⟩ :=
    exists_pair_transverse_floor_of_isTie_sixThree D htie c hheavy
  have hfloorA : leverageOf (D.atom c) * (1 - 2 * D.weight c)
      ≤ (1 - D.weight c)
          * ((D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2) := by
    nlinarith [hfloor, hviol, htc, hheavy]
  refine ⟨a, b, hab, hac, hbc, hfloorA, ?_⟩
  -- the weighted reading budget of the violation
  have hsub : ({a, b} : Finset (Fin 6)) ⊆ Finset.univ.erase c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]
      exact Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩
    · rw [Finset.mem_singleton.mp h]
      exact Finset.mem_erase.mpr ⟨hbc, Finset.mem_univ b⟩
  have hpairSum : D.weight a * (D.atom a ⬝ᵥ D.atom c) ^ 2
        + D.weight b * (D.atom b ⬝ᵥ D.atom c) ^ 2
      ≤ ∑ e ∈ Finset.univ.erase c,
          D.weight e * (D.atom e ⬝ᵥ D.atom c) ^ 2 := by
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun e => D.weight e * (D.atom e ⬝ᵥ D.atom c) ^ 2) hsub
      (fun e _ _ => mul_nonneg (D.weight_pos e).le (sq_nonneg _))
    rwa [Finset.sum_insert (Finset.notMem_singleton.mpr hab),
      Finset.sum_singleton] at hmono
  have hdef : ∑ e ∈ Finset.univ.erase c,
      D.weight e * (D.atom e ⬝ᵥ D.atom c) ^ 2
        ≤ D.weight c * leverageOf (D.atom c) := by
    rw [← leverage_mul_one_sub_atomShare D c, atomShare]
    nlinarith [hviol, hheavy]
  have hbudget : min (D.weight a) (D.weight b)
        * ((D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2)
      ≤ leverageOf (D.atom c) * D.weight c := by
    have hxa : min (D.weight a) (D.weight b) * (D.atom a ⬝ᵥ D.atom c) ^ 2
        ≤ D.weight a * (D.atom a ⬝ᵥ D.atom c) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hxb : min (D.weight a) (D.weight b) * (D.atom b ⬝ᵥ D.atom c) ^ 2
        ≤ D.weight b * (D.atom b ⬝ᵥ D.atom c) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hca : D.atom c ⬝ᵥ D.atom a = D.atom a ⬝ᵥ D.atom c := dotProduct_comm _ _
    have hcb : D.atom c ⬝ᵥ D.atom b = D.atom b ⬝ᵥ D.atom c := dotProduct_comm _ _
    rw [hca, hcb]
    nlinarith [hxa, hxb, hpairSum, hdef]
  have hβpos : 0 < (D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2 := by
    nlinarith [hfloorA, hheavy, hlight, htc]
  have hstep1 : min (D.weight a) (D.weight b)
        * ((D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2)
        * (1 - 2 * D.weight c)
      ≤ leverageOf (D.atom c) * D.weight c * (1 - 2 * D.weight c) :=
    mul_le_mul_of_nonneg_right hbudget (by linarith)
  have hstep2 : leverageOf (D.atom c) * (1 - 2 * D.weight c) * D.weight c
      ≤ (1 - D.weight c)
          * ((D.atom c ⬝ᵥ D.atom a) ^ 2 + (D.atom c ⬝ᵥ D.atom b) ^ 2)
          * D.weight c :=
    mul_le_mul_of_nonneg_right hfloorA htc.le
  nlinarith [hstep1, hstep2, hβpos]

/-! ## Part 5 — the fence, dissected -/

/-- **THE FENCE READING PROFILE AT LABEL `0`.**  The two other heavy-weight
atoms read `g_0` at ZERO, and the light triad reads it at `4, 4, 2`.  The
completion through label `0` is a zero-tax plane pair, not a large-reading
pair. -/
theorem shareWeightFenceDesign_reading_profile :
    (shareWeightFenceDesign.atom 1 ⬝ᵥ shareWeightFenceDesign.atom 0) = 0
    ∧ (shareWeightFenceDesign.atom 2 ⬝ᵥ shareWeightFenceDesign.atom 0) = 0
    ∧ (shareWeightFenceDesign.atom 3 ⬝ᵥ shareWeightFenceDesign.atom 0) = 4
    ∧ (shareWeightFenceDesign.atom 4 ⬝ᵥ shareWeightFenceDesign.atom 0) = 4
    ∧ (shareWeightFenceDesign.atom 5 ⬝ᵥ shareWeightFenceDesign.atom 0) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [shareWeightFenceDesign, shareWeightFenceAtom, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]

/-- **THE TRANSVERSE ENERGY AT THE FENCE IS `36/55`, EXACTLY.**  It is
`l_0 (1 - s_0) = (9/4)(16/55)` by the ledger. -/
theorem shareWeightFenceDesign_transverse_energy :
    ∑ e ∈ Finset.univ.erase 0,
        shareWeightFenceDesign.weight e
          * (shareWeightFenceDesign.atom e ⬝ᵥ shareWeightFenceDesign.atom 0) ^ 2
      = 36 / 55 := by
  rw [← leverage_mul_one_sub_atomShare shareWeightFenceDesign 0,
    shareWeightFenceDesign_leverage 0, shareWeightFenceDesign_atomShare 0]
  norm_num

/-- **THE DEFICIT IS THE VIOLATION.**  The transverse energy `36/55` sits
strictly below the share `t_0 l_0 = 39/55`.  By the ledger this deficit IS
the law failure `s_0 + t_0 = 169/165 > 1`, with the same margin `4/165` after
division by `l_0`. -/
theorem shareWeightFenceDesign_transverse_deficit :
    ∑ e ∈ Finset.univ.erase 0,
        shareWeightFenceDesign.weight e
          * (shareWeightFenceDesign.atom e ⬝ᵥ shareWeightFenceDesign.atom 0) ^ 2
      < shareWeightFenceDesign.weight 0
          * leverageOf (shareWeightFenceDesign.atom 0) := by
  rw [shareWeightFenceDesign_transverse_energy, shareWeightFenceDesign_weight,
    shareWeightFenceDesign_leverage 0]
  norm_num [shareWeightFenceWeight]

/-- **THE COUPLER FIRES AT THE FENCE.**  The producer, at pivot `0` with the
plane pair `{1, 2}` and the TIE-LEVEL margin `S = 117/113 = l_0 t_0/(1-t_0)`,
re-derives the strict dominator.  The tax is ZERO, the margin is `45/16`, and
the budget `0 < (117/113)(5/4)` holds with full slack: this is the exact
mechanism a tie would have to refuse, and the fence cannot. -/
theorem shareWeightFenceDesign_coupler_fires :
    (subsetSum shareWeightFenceDesign ({0, 1, 2} : Finset (Fin 6)) - 1).PosDef := by
  refine subsetSum_posDef_of_pivot_plane_margin shareWeightFenceDesign
    (c := 0) (a := 1) (b := 2) (S := 117 / 113)
    (by decide) (by decide) (by decide) ?_ (by norm_num) ?_ ?_ ?_ ?_ <;>
    norm_num [shareWeightFenceDesign, shareWeightFenceAtom, leverageOf,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]

/-- **THE LIGHT PAIR FAILS THE LIFT.**  Through the same pivot `0`, the pair
`{3, 4}` of largest readings has `tripleGapDet = -795/4`: its transverse tax
`1080` crushes its funded plane margin `4725/64`.  The completion selects the
zero-tax pair, the OPPOSITE of the largest-readings rule. -/
theorem shareWeightFenceDesign_lightPair_tripleGapDet :
    tripleGapDet (shareWeightFenceDesign.atom 0) (shareWeightFenceDesign.atom 3)
        (shareWeightFenceDesign.atom 4) = -(795 / 4) := by
  rw [tripleGapDet]
  norm_num [shareWeightFenceDesign, shareWeightFenceAtom, leverageOf,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]

end Gtz
