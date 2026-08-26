/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerVacuity
import Gtz.Wave.CornerAxisPairAdjugateLaw
import Gtz.Wave.CornerRefusalCensus
import Gtz.Wave.PairComplementBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The sparse triple of a corner, from one pair

`Gtz.CornerSparseTripleStrictSixThree` asks a corner of a primitive all-heavy
`(6,3)` design for a triple that meets the corner in at most one label and
dominates STRICTLY.  This module strips the meet clause off that residual, and
it discharges the rest in two regions, each named by one scalar sign.

## 1. The meet clause is free

The landed census `Gtz.strictDominator_inter_card_le_one` refuses every triple
that meets a corner in two labels or more, with no tie and no primitivity.  So a
corner that carries ANY strictly dominating triple carries a sparse one, and
`Gtz.exists_sparse_posDef_of_exists_posDef` is that step.
`Gtz.CornerStrictTripleSixThree` states the residual without the meet clause,
and the two residuals are proved equivalent.

Consequence for a producer: it never has to steer.  Any strict dominator it
finds is already sparse.

The same fact has a second, cheaper source when the producer starts from a pair
OUTSIDE the corner.  `Gtz.outsidePair_triple_inter_card_le_one` sees the meet
inside a singleton with no design and no corner equation at all.

## 2. Two scalar tests on one pair

Fix a pair `d`, `e` with `d` heavy and the pair admissible.  Write
`q = pairGapMinor g_d g_e` and `L = l_d + l_e - 2`.  Sylvester then reads strict
domination of `{d, e, c}` off ONE scalar, the third minor
`tripleGapDet g_d g_e (g_c)`.  Two landed aggregates of that minor over the
labels off the pair have independent provenance, and each names a label when it
is positive.

* **The pair budget**, from Parseval.  `Gtz.exists_tripleGapDet_pos_of_pairBudget_pos`
  gives the WEIGHTED total off the pair, positive exactly when
  `(l_d - 1)(1 - t_e) + (l_e - 1)(1 - t_d)` falls below `2 q (t_d + t_e)`.  It
  needs no corner, so it may be read at any of the fifteen pairs, and the census
  of part 1 makes its triple sparse.  `Gtz.corner_exists_sparse_posDef_of_pairBudget`
  is that producer.
* **The axis surplus**, from the corner.  `Gtz.corner_sum_tripleGapDet_outsidePair`
  gives the UNWEIGHTED total over the corner in closed form,
  `(lam - 2) * q - L + lam * tripleGapDet g_d g_e u`.  The corner supplies it
  because the inside triple is a tight frame stretched along the axis.  Here the
  pair must lie outside the corner, because the third label of the triple comes
  from inside it.  `Gtz.corner_exists_sparse_posDef_of_axisSurplus` is that
  producer.

The two totals are independent.  One is unweighted and reads the corner, the
other is weighted and reads Parseval.  Neither implies the other, and the corner
supplies only the unweighted one, because a corner pins the unweighted inside
moment `1 + lam u uᵀ` and pins no weighted inside moment at all.

## 3. What is left

`Gtz.CornerPairFiresSixThree` asks that ONE pair clear ONE of the two tests.
`Gtz.cornerSparseTripleStrictSixThree_of_cornerPairFires` closes the corner lane
from it and `Gtz.cornerStratumClosedSixThree_of_cornerPairFires` carries that to
the corner entry.

The reduction is ONE-WAY.  Both tests are sufficient and neither is necessary,
so the named clause is STRONGER than the residual it discharges.  It is not a
reformulation, and section 5 records that it is in fact FALSE as a universal
statement over corners.

`Gtz.corner_outsidePair_silence_of_isTie` is the tie side: the two inequalities a
corner tie pays at every heavy admissible pair of the complement.  That pair of
inequalities is the exact antecedent a counterexample search must satisfy.

## 4. Where the field would have to enter

Every step of this module is FIELD-BLIND.  The two producers spend only
Sylvester on a symmetric three by three, one polynomial identity, and Parseval,
and all three have Hermitian analogues.  A primitive all-heavy COMPLEX corner tie
exists (`Skeleton/Obligations.lean`, restated in
`Gtz/Complex/ComplexWitnessDominators.lean`), so no field-blind argument can
close the corner residual.  The field must therefore enter in
`Gtz.CornerPairFiresSixThree` itself, and not in the reduction to it.

## 5. Measured

[MEASURED 2026-08-26 in Julia at 256-bit `BigFloat` throughout, on an exact
eleven-parameter corner chart.  The chart writes the inside atoms as the rows of
`Q * diag(1, 1, sqrt(1+lam))` and the outside atoms as `L * o_j / sqrt(t_j)`
with `L Lᵀ = 1 - Aᵀ diag(t_C) A` and `O` orthogonal, so Parseval, the corner
equation and the unit weight sum hold IDENTICALLY.  Residuals at every sample:
Parseval `3e-77`, corner `1e-76`, weight sum `9e-78`, and all three inside pair
minors below `1e-73`.

The closed form of `Gtz.corner_sum_tripleGapDet_outsidePair` was reproduced to a
worst relative error of `6.6e-75` over 5400 (design, pair) cases at two weight
floors.  The axis surplus is positive in 27 of those 5400 cases, and in all 27
the pair is an outside pair.

Minimising the tie violation `max over the ten sparse triples of the smallest
gap eigenvalue` under a hard weight floor gives `+3.36e-2` at floor `0.05`,
`+1.46e-2` at `0.01` and `+3.19e-3` at `0.002`, at gap scales `11.8`, `39.7` and
`203.6`.  At all three optima the pair budget fires at a pair of the complement,
and the axis surplus fires at one of the three.

`Gtz.CornerPairFiresSixThree` is FALSE.  Minimising the same tie violation with
both tests forced silent at all fifteen pairs still finds corners, and the
corners it finds are primitive, all-heavy and carry a positive gap scale.  So a
silent corner exists at every weight floor tested.

But the silent corner is FAR from a tie, and it stays far.  The silent minimum
is `+6.33e-2` at floor `0.05`, `+4.83e-2` at `0.01` and `+3.90e-2` at `0.002`,
against `+3.36e-2`, `+1.46e-2` and `+3.19e-3` with no silence imposed.  The
unconstrained minimum falls by a factor of ten across those three floors.  THE
SILENT MINIMUM DOES NOT FALL.  The weight-boundary degeneration that makes this
lane hard therefore lies entirely inside the region where the pair budget
fires, and the silent region is a separate, slack region.]
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The meet clause of the residual is free -/

/-- **A TRIPLE THROUGH AN OUTSIDE PAIR MEETS THE CORNER IN AT MOST ONE LABEL.**
Two of its labels miss `C` outright, so the meet sits inside the singleton of the
third label.  No design, no corner equation, no positivity. -/
theorem outsidePair_triple_inter_card_le_one {C : Finset (Fin m)} {d e c : Fin m}
    (hd : d ∉ C) (he : e ∉ C) :
    ((({d, e, c} : Finset (Fin m)) ∩ C).card) ≤ 1 := by
  classical
  have hsub : ({d, e, c} : Finset (Fin m)) ∩ C ⊆ ({c} : Finset (Fin m)) := by
    intro x hx
    obtain ⟨hxT, hxC⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT ⊢
    rcases hxT with rfl | rfl | rfl
    · exact absurd hxC hd
    · exact absurd hxC he
    · rfl
  calc ((({d, e, c} : Finset (Fin m)) ∩ C).card) ≤ ({c} : Finset (Fin m)).card :=
        Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton c

/-- Three distinct labels make a triple. -/
theorem triple_card_eq_three {d e c : Fin m} (hde : d ≠ e) (hdc : d ≠ c) (hec : e ≠ c) :
    ({d, e, c} : Finset (Fin m)).card = 3 :=
  Finset.card_eq_three.mpr ⟨d, e, c, hde, hdc, hec, rfl⟩

/-- **A CORNER WITH A STRICT DOMINATOR HAS A SPARSE ONE.**  The landed census
refuses every triple that meets a corner in two labels or more, so any strict
dominator of a corner is already sparse.  A producer never has to steer. -/
theorem exists_sparse_posDef_of_exists_posDef (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hstrict : ∃ T : Finset (Fin m), T.card = 3 ∧ (subsetSum D T - 1).PosDef) :
    ∃ T : Finset (Fin m), T.card = 3 ∧ (T ∩ C).card ≤ 1
      ∧ (subsetSum D T - 1).PosDef := by
  obtain ⟨T, hT, hposDef⟩ := hstrict
  exact ⟨T, hT, strictDominator_inter_card_le_one D C hcard hgap T hT hposDef, hposDef⟩

/-- **THE PLAIN RESIDUAL.**  A corner of a primitive all-heavy `(6,3)` design
carries some strictly dominating triple.  The meet clause of
`Gtz.CornerSparseTripleStrictSixThree` is absent, and it is not missed. -/
def CornerStrictTripleSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → AllHeavy D →
    ∀ C : Finset (Fin 6), C.card = 3 → ∀ lam : ℝ, 0 < lam → ∀ u : Fin 3 → ℝ,
      u ⬝ᵥ u = 1 → subsetSum D C - 1 = lam • atomMatrix u →
        ∃ T : Finset (Fin 6), T.card = 3 ∧ (subsetSum D T - 1).PosDef

/-- **THE TWO RESIDUALS AGREE, ONE WAY.**  The meet clause costs nothing. -/
theorem cornerSparseTripleStrictSixThree_of_cornerStrictTriple
    (hplain : CornerStrictTripleSixThree) : CornerSparseTripleStrictSixThree := by
  intro D hprimitive hheavy C hcard lam hlam u hunit hgap
  exact exists_sparse_posDef_of_exists_posDef D C hcard hgap
    (hplain D hprimitive hheavy C hcard lam hlam u hunit hgap)

/-- **THE TWO RESIDUALS AGREE, THE OTHER WAY.**  A sparse strict dominator is a
strict dominator. -/
theorem cornerStrictTripleSixThree_of_cornerSparseTripleStrict
    (hsparse : CornerSparseTripleStrictSixThree) : CornerStrictTripleSixThree := by
  intro D hprimitive hheavy C hcard lam hlam u hunit hgap
  obtain ⟨T, hT, _hmeet, hposDef⟩ :=
    hsparse D hprimitive hheavy C hcard lam hlam u hunit hgap
  exact ⟨T, hT, hposDef⟩

/-! ## 2. The pair budget, at any pair

The budget reads Parseval alone.  It needs no corner, so it may be read at every
pair of the design, and the census of part 1 makes its triple sparse. -/

/-- **THE PAIR BUDGET PRODUCES A STRICT DOMINATOR.**  A heavy admissible pair
whose weighted budget is positive completes to a strictly dominating triple.

The budget is the weighted total of the third Sylvester minor over the labels off
the pair.  Parseval prices it with no corner and no tie. -/
theorem exists_posDef_triple_of_pairBudget (D : WeightedDesign m 3) {d e : Fin m}
    (hde : d ≠ e) (hheavy : 1 < leverageOf (D.atom d))
    (hadmissible : AdmissiblePair (D.atom d) (D.atom e))
    (hbudget : 0 < 2 * pairGapMinor (D.atom d) (D.atom e) * (D.weight d + D.weight e)
        - (leverageOf (D.atom d) - 1) * (1 - D.weight e)
        - (leverageOf (D.atom e) - 1) * (1 - D.weight d)) :
    ∃ T : Finset (Fin m), T.card = 3 ∧ (subsetSum D T - 1).PosDef := by
  obtain ⟨c, hcd, hce, hdet⟩ := exists_tripleGapDet_pos_of_pairBudget_pos D hde hbudget
  have hdc : d ≠ c := fun hcon => hcd hcon.symm
  have hec : e ≠ c := fun hcon => hce hcon.symm
  exact ⟨{d, e, c}, triple_card_eq_three hde hdc hec,
    (subsetSum_posDef_iff_pairVocabulary D d e c hde hdc hec).mpr
      ⟨by linarith, hadmissible, hdet⟩⟩

/-- **THE PAIR BUDGET PRODUCES A SPARSE STRICT DOMINATOR AT A CORNER.**  The
same triple, read against a corner.  The pair is unrestricted: it may meet the
corner, because the census supplies the meet clause. -/
theorem corner_exists_sparse_posDef_of_pairBudget (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {d e : Fin m}
    (hde : d ≠ e) (hheavy : 1 < leverageOf (D.atom d))
    (hadmissible : AdmissiblePair (D.atom d) (D.atom e))
    (hbudget : 0 < 2 * pairGapMinor (D.atom d) (D.atom e) * (D.weight d + D.weight e)
        - (leverageOf (D.atom d) - 1) * (1 - D.weight e)
        - (leverageOf (D.atom e) - 1) * (1 - D.weight d)) :
    ∃ T : Finset (Fin m), T.card = 3 ∧ (T ∩ C).card ≤ 1
      ∧ (subsetSum D T - 1).PosDef :=
  exists_sparse_posDef_of_exists_posDef D C hcard hgap
    (exists_posDef_triple_of_pairBudget D hde hheavy hadmissible hbudget)

/-! ## 3. The axis surplus, at a pair outside the corner

The landed `Gtz.not_isTie_of_corner_sum_pos` spends a positive corner total on a
CONTRADICTION with a tie.  The same total names a label with no tie in sight. -/

/-- **A POSITIVE CORNER TOTAL NAMES AN INSIDE LABEL.**  A sum of three terms is
positive only when one term is, so the closed form of
`Gtz.corner_sum_tripleGapDet_outsidePair` produces an inside label whose third
Sylvester minor through the pair is positive.

No tie, no heaviness, no admissibility, no sign on the gap scale. -/
theorem exists_mem_tripleGapDet_pos_of_corner_sum_pos (D : WeightedDesign m 3)
    {C : Finset (Fin m)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (d e : Fin m)
    (hfire : leverageOf (D.atom d) + leverageOf (D.atom e) - 2
      < (lam - 2) * pairGapMinor (D.atom d) (D.atom e)
        + lam * tripleGapDet (D.atom d) (D.atom e) u) :
    ∃ a ∈ C, 0 < tripleGapDet (D.atom d) (D.atom e) (D.atom a) := by
  classical
  by_contra hcon
  have hsum : ∑ a ∈ C, tripleGapDet (D.atom d) (D.atom e) (D.atom a) ≤ 0 := by
    refine Finset.sum_nonpos fun a ha => ?_
    by_contra hterm
    exact hcon ⟨a, ha, not_le.mp hterm⟩
  rw [corner_sum_tripleGapDet_outsidePair D hcard hgap d e] at hsum
  linarith

/-- **THE AXIS SURPLUS PRODUCES A ONE-INSIDE STRICT DOMINATOR.**  At a corner
priced against a heavy admissible pair outside it, a corner total above the
pair's leverage excess exhibits an INSIDE label whose triple with the pair
dominates STRICTLY.

The pair is admissible, so Sylvester reads strict domination off the third minor
alone, and the named label supplies exactly that sign. -/
theorem corner_exists_inside_posDef_of_axisSurplus (D : WeightedDesign m 3)
    {C : Finset (Fin m)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {d e : Fin m}
    (hde : d ≠ e) (hd : d ∉ C) (he : e ∉ C)
    (hheavy : 1 < leverageOf (D.atom d))
    (hadmissible : AdmissiblePair (D.atom d) (D.atom e))
    (hfire : leverageOf (D.atom d) + leverageOf (D.atom e) - 2
      < (lam - 2) * pairGapMinor (D.atom d) (D.atom e)
        + lam * tripleGapDet (D.atom d) (D.atom e) u) :
    ∃ a ∈ C, (subsetSum D ({d, e, a} : Finset (Fin m)) - 1).PosDef := by
  obtain ⟨a, haC, hdet⟩ :=
    exists_mem_tripleGapDet_pos_of_corner_sum_pos D hcard hgap d e hfire
  have hda : d ≠ a := fun hcon => hd (hcon ▸ haC)
  have hea : e ≠ a := fun hcon => he (hcon ▸ haC)
  exact ⟨a, haC, (subsetSum_posDef_iff_pairVocabulary D d e a hde hda hea).mpr
    ⟨by linarith, hadmissible, hdet⟩⟩

/-- **THE AXIS SURPLUS PRODUCES A SPARSE STRICT DOMINATOR.**  The same triple,
with its meet against the corner read off the singleton of part 1 and not off
the census. -/
theorem corner_exists_sparse_posDef_of_axisSurplus (D : WeightedDesign m 3)
    {C : Finset (Fin m)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {d e : Fin m}
    (hde : d ≠ e) (hd : d ∉ C) (he : e ∉ C)
    (hheavy : 1 < leverageOf (D.atom d))
    (hadmissible : AdmissiblePair (D.atom d) (D.atom e))
    (hfire : leverageOf (D.atom d) + leverageOf (D.atom e) - 2
      < (lam - 2) * pairGapMinor (D.atom d) (D.atom e)
        + lam * tripleGapDet (D.atom d) (D.atom e) u) :
    ∃ T : Finset (Fin m), T.card = 3 ∧ (T ∩ C).card ≤ 1
      ∧ (subsetSum D T - 1).PosDef := by
  obtain ⟨a, haC, hposDef⟩ := corner_exists_inside_posDef_of_axisSurplus D hcard hgap
    hde hd he hheavy hadmissible hfire
  have hda : d ≠ a := fun hcon => hd (hcon ▸ haC)
  have hea : e ≠ a := fun hcon => he (hcon ▸ haC)
  exact ⟨{d, e, a}, triple_card_eq_three hde hda hea,
    outsidePair_triple_inter_card_le_one hd he, hposDef⟩

/-! ## 4. The tie side: both tests are silent at every outside pair -/

/-- **A CORNER TIE SILENCES BOTH TESTS AT EVERY OUTSIDE PAIR.**  The two scalar
constraints a tie pays at each heavy admissible pair of the complement.

The first conjunct is the landed `Gtz.corner_axisPair_law_of_isTie`.  The second
is the pair budget read backwards.  Together they are the exact antecedent a
counterexample search must satisfy at all three pairs of the complement. -/
theorem corner_outsidePair_silence_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    {C : Finset (Fin m)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {d e : Fin m}
    (hde : d ≠ e) (hd : d ∉ C) (he : e ∉ C)
    (hheavy : 1 < leverageOf (D.atom d))
    (hadmissible : AdmissiblePair (D.atom d) (D.atom e)) :
    (lam - 2) * pairGapMinor (D.atom d) (D.atom e)
          + lam * tripleGapDet (D.atom d) (D.atom e) u
        ≤ leverageOf (D.atom d) + leverageOf (D.atom e) - 2
      ∧ 2 * pairGapMinor (D.atom d) (D.atom e) * (D.weight d + D.weight e)
          - (leverageOf (D.atom d) - 1) * (1 - D.weight e)
          - (leverageOf (D.atom e) - 1) * (1 - D.weight d) ≤ 0 := by
  refine ⟨corner_axisPair_law_of_isTie D htie hcard hgap hde hd he hheavy hadmissible, ?_⟩
  by_contra hbudget
  obtain ⟨T, hT, hposDef⟩ :=
    exists_posDef_triple_of_pairBudget D hde hheavy hadmissible (not_le.mp hbudget)
  exact htie.2 T hT hposDef

/-- **A CORNER TIE SILENCES THE BUDGET AT EVERY PAIR.**  The budget half of the
silence package, with the outside restriction dropped. -/
theorem corner_pairBudget_nonpos_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    {d e : Fin m} (hde : d ≠ e) (hheavy : 1 < leverageOf (D.atom d))
    (hadmissible : AdmissiblePair (D.atom d) (D.atom e)) :
    2 * pairGapMinor (D.atom d) (D.atom e) * (D.weight d + D.weight e)
        - (leverageOf (D.atom d) - 1) * (1 - D.weight e)
        - (leverageOf (D.atom e) - 1) * (1 - D.weight d) ≤ 0 := by
  by_contra hbudget
  obtain ⟨T, hT, hposDef⟩ :=
    exists_posDef_triple_of_pairBudget D hde hheavy hadmissible (not_le.mp hbudget)
  exact htie.2 T hT hposDef

/-- **THE SCALAR SYSTEM OF A `(6,3)` CORNER TIE.**  Everything this lane knows
about a primitive all-heavy `(6,3)` tie with a corner, as inequalities in the
design scalars alone.  Four clauses:

* the weighted pair budget is nonpositive at every heavy admissible pair,
* the corner axis law holds at every heavy admissible pair of the complement,
* the complement gap determinant is nonpositive,
* the inside share is capped by the gap scale.

A counterexample search must satisfy all four at once. -/
theorem corner_sixThree_scalar_system (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) (hheavy : AllHeavy D)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (∀ d e : Fin 6, d ≠ e → AdmissiblePair (D.atom d) (D.atom e) →
        2 * pairGapMinor (D.atom d) (D.atom e) * (D.weight d + D.weight e)
          - (leverageOf (D.atom d) - 1) * (1 - D.weight e)
          - (leverageOf (D.atom e) - 1) * (1 - D.weight d) ≤ 0)
      ∧ (∀ d e : Fin 6, d ≠ e → d ∉ C → e ∉ C →
          AdmissiblePair (D.atom d) (D.atom e) →
            (lam - 2) * pairGapMinor (D.atom d) (D.atom e)
                + lam * tripleGapDet (D.atom d) (D.atom e) u
              ≤ leverageOf (D.atom d) + leverageOf (D.atom e) - 2)
      ∧ (subsetSum D Cᶜ - 1).det ≤ 0
      ∧ (1 + lam) * ∑ c ∈ C, D.weight c * (leverageOf (D.atom c) - 1) ≤ lam := by
  refine ⟨fun d e hde hadmissible =>
      corner_pairBudget_nonpos_of_isTie D htie hde (hheavy d) hadmissible,
    fun d e hde hd he hadmissible =>
      corner_axisPair_law_of_isTie D htie hcard hgap hde hd he (hheavy d) hadmissible,
    corner_det_compl_nonpos_of_isPrimitiveDesign_of_isTie D hprimitive htie C hcard hgap,
    corner_insideShare_le D C hcard hlam hunit hgap⟩

/-! ## 5. What the corner lane has left -/

/-- **ONE PAIR FIRES.**  At every corner of a primitive all-heavy `(6,3)` design
some heavy admissible pair clears one of the two scalar tests: the weighted pair
budget at any pair, or the corner axis surplus at a pair of the complement.

Every quantity is a polynomial in the two leverages, the pairing, the two
weights, the gap scale and the two axis readings.  The clause is SUFFICIENT for
`Gtz.CornerSparseTripleStrictSixThree` and it is not necessary.  Section 5 of the
module header records that it is FALSE as a universal statement over corners, so
it is a named region and not a reformulation. -/
def CornerPairFiresSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → AllHeavy D →
    ∀ C : Finset (Fin 6), C.card = 3 → ∀ lam : ℝ, 0 < lam → ∀ u : Fin 3 → ℝ,
      u ⬝ᵥ u = 1 → subsetSum D C - 1 = lam • atomMatrix u →
        ∃ d e : Fin 6, d ≠ e ∧ AdmissiblePair (D.atom d) (D.atom e)
          ∧ ((d ∉ C ∧ e ∉ C
                ∧ leverageOf (D.atom d) + leverageOf (D.atom e) - 2
                    < (lam - 2) * pairGapMinor (D.atom d) (D.atom e)
                      + lam * tripleGapDet (D.atom d) (D.atom e) u)
              ∨ 0 < 2 * pairGapMinor (D.atom d) (D.atom e)
                    * (D.weight d + D.weight e)
                  - (leverageOf (D.atom d) - 1) * (1 - D.weight e)
                  - (leverageOf (D.atom e) - 1) * (1 - D.weight d))

/-- **THE SCALAR CLAUSE CLOSES THE SPARSE RESIDUAL.**  Either test produces the
sparse strict dominator, and heaviness supplies the one leverage both producers
ask for.  This is the only step of the corner lane that consumes `AllHeavy`. -/
theorem cornerSparseTripleStrictSixThree_of_cornerPairFires
    (hfires : CornerPairFiresSixThree) : CornerSparseTripleStrictSixThree := by
  intro D hprimitive hheavy C hcard lam hlam u hunit hgap
  obtain ⟨d, e, hde, hadmissible, hcase⟩ :=
    hfires D hprimitive hheavy C hcard lam hlam u hunit hgap
  rcases hcase with ⟨hd, he, haxis⟩ | hbudget
  · exact corner_exists_sparse_posDef_of_axisSurplus D hcard hgap hde hd he
      (hheavy d) hadmissible haxis
  · exact corner_exists_sparse_posDef_of_pairBudget D C hcard hgap hde
      (hheavy d) hadmissible hbudget

/-- **THE CORNER ENTRY FROM THE SCALAR CLAUSE.**  The whole corner lane, from one
sign test on one pair. -/
theorem cornerStratumClosedSixThree_of_cornerPairFires
    (hfires : CornerPairFiresSixThree) : CornerStratumClosedSixThree :=
  cornerStratumClosedSixThree_of_cornerSparseTripleStrict
    (cornerSparseTripleStrictSixThree_of_cornerPairFires hfires)

/-- **NO CORNER DOMINATOR FROM THE SCALAR CLAUSE.**  The refusal form. -/
theorem not_hasCornerDominator_of_cornerPairFires
    (hfires : CornerPairFiresSixThree) (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) (hheavy : AllHeavy D) :
    ¬ HasCornerDominator D :=
  not_hasCornerDominator_of_cornerSparseTripleStrict
    (cornerSparseTripleStrictSixThree_of_cornerPairFires hfires) D htie hprimitive hheavy

end Gtz
