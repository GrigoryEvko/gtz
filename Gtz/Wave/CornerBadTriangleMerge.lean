/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The bad triangle and the corner are one stratum, and one stratum entry can carry the hinge

The campaign carries two vocabularies for the same configuration.  The CORNER
vocabulary says that a dominating triple has a gap of the form `lam * u u^T`.
The BAD TRIANGLE vocabulary says that three labels carry three nonpositive
co-pair minors.  `Gtz.corner_badTriangle_nonpos` sends a corner to a bad
triangle, and `Gtz.exists_rankOne_outsideGap_of_badTriangle_of_dominates` sends a
bad triangle with a dominating complement back to a rank-one gap.  The return
trip stops one step short of `Gtz.HasCornerDominator`, because it delivers a
nonnegative scale and an axis of unspecified length.

## 1. All-heaviness closes the scale

`Gtz.corner_sum_leverage` reads the trace of the corner normal form: the three
inside leverages total `3 + lam`.  `Gtz.AllHeavy` puts each leverage above one,
so the total exceeds three and the scale is strictly positive.  The excluded
case is the three inside atoms forming an orthonormal basis, which is leverage
one at each of them.  `Gtz.gapScale_pos_of_allHeavy` is that one line, and it
holds at every size.

The tree closes the same gap from `Gtz.IsTie`
(`Gtz.corner_gapScale_pos_of_isTie`).  The all-heavy form needs no tie, no
primitivity, and no background positive definiteness.

## 2. The merge

`Gtz.hasCornerDominator_of_badTriangle_of_dominates_compl` completes the return
trip, and `Gtz.badTriangle_iff_cornerNormalForm_compl` states the two
vocabularies as one equivalence.

The merge does NOT close two lanes for the price of one.  The corner and the bad
triangle are the SAME stratum under two names.  What the merge buys is a second
vocabulary: a whitened co-pair statement is available to the corner lane, and a
raw normal-form statement is available to the bad-triangle lane.

## 3. One stratum entry, and a selector

`Gtz.hingeHoldsAtSize_six_three_of_strata` classifies THE dominating triple that
`Gtz.IsTie` happens to supply.  A tie has many dominating triples, so the
classification is a choice that no theorem makes.

`Gtz.HasGenericDominator` names the choice: SOME dominating triple has three
strictly positive inside pair minors.  If every primitive all-heavy `(6,3)` tie
carries one, then `Gtz.GenericStratumClosedSixThree` alone gives the hinge, and
the corner entry and the anchored entry become unnecessary.
`Gtz.GenericDominatorSelectorSixThree` names that hypothesis and
`Gtz.gtzWeighted_six_three_of_generic_of_selector` spends it.

The measured evidence is one-sided.  An exact census of twelve owned designs
found one hundred and forty-eight dominating triples, and every one of them is
generic.  The census covers the whole split-tetrahedron family, whose twelve
dominating triples each carry three inside pair minors of exactly `3`.  It also
covers the two primitive `(5,3)` ties, whose eight dominating triples are each
generic as well.  No pair of any of those designs has a vanishing pair minor.

## 4. What the selector costs

Section 4 states the price plainly.  The two stratum entries that the refinement
drops already imply the selector
(`Gtz.genericDominatorSelectorSixThree_of_strata`).  So the refinement replaces
two hypotheses by one that they jointly imply, and it pays only when that weaker
statement has a shorter proof of its own.

## 5. The null-reading handle

Section 5 gives that shorter proof a place to start.  A dominating triple away
from the corner is generic exactly when each of its three inside atoms reads the
unit null direction at a nonzero value
(`Gtz.genericTriple_iff_readings_ne_zero`).  A geometric argument about one null
direction therefore produces the selector directly.

## 6. The weight boundary

Section 6 records the sharper fact.  The weight-boundary witness of
`Gtz.cornerFloor_obstruction` carries a corner dominator and stops the corner
lane at the boundary of the weight simplex.  The same witness carries four
generic dominators, so it does not stop the selector.

## 7. The one real-only theorem, at a tie

`Gtz.exists_not_badTriangle_of_coReading_lt_one` needs every co-reading below
one, and `Gtz.totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree`
supplies exactly that at a primitive tie.
`Gtz.exists_not_badTriangle_of_isPrimitiveDesign_of_isTie` is the composition.

Read the conclusion carefully.  It gives the EXISTENCE of one triple that is not
a bad triangle of positive co-triple minor.  It does NOT give the ABSENCE of bad
triangles, and one bad triangle is all a corner needs.  So the theorem
constrains the corner stratum and does not close it.
-/
import Gtz.Wave.CornerStratumBridge
import Gtz.Wave.BadTriangleAdjugateLaw
import Gtz.Wave.CornerLambdaTwo
import Gtz.Wave.CardinalityLadder
import Gtz.Wave.KOneRealPredicate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. All-heaviness closes the scale -/

/-- **ALL-HEAVINESS EXCLUDES THE ZERO SCALE OF A CORNER.**  The trace of the
corner normal form puts the three inside leverages at `3 + lam`.  Each leverage
is above one, so the total is above three.

The excluded configuration is the three inside atoms forming an orthonormal
basis.  No tie and no primitivity are necessary, and the statement holds at
every size. -/
theorem gapScale_pos_of_allHeavy (D : WeightedDesign m 3) (hheavy : AllHeavy D)
    {C : Finset (Fin m)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    0 < lam := by
  have hsum : ∑ a ∈ C, leverageOf (D.atom a) = 3 + lam :=
    corner_sum_leverage D C hcard hu hgap
  have hne : C.Nonempty := Finset.card_pos.mp (by rw [hcard]; norm_num)
  have hlt : ∑ _a ∈ C, (1 : ℝ) < ∑ a ∈ C, leverageOf (D.atom a) :=
    Finset.sum_lt_sum_of_nonempty hne fun a _ => hheavy a
  have hconst : ∑ _a ∈ C, (1 : ℝ) = 3 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    norm_num
  rw [hconst, hsum] at hlt
  linarith

/-- **THE ALL-HEAVY CORNER PACKAGE.**  A dominating triple whose gap is a
nonnegative multiple of an atom matrix is a corner dominator, once the design is
all-heavy. -/
theorem hasCornerDominator_of_rankOneGap_of_allHeavy (D : WeightedDesign m 3)
    (hheavy : AllHeavy D) {C : Finset (Fin m)} (hcard : C.card = 3)
    (hdom : Dominates D C) {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    HasCornerDominator D :=
  ⟨C, lam, u, hcard, hdom, hu, gapScale_pos_of_allHeavy D hheavy hcard hu hgap, hgap⟩

/-! ## 2. The merge -/

/-- **A BAD TRIANGLE WITH A DOMINATING COMPLEMENT IS A CORNER DOMINATOR.**  This
is the return trip of `Gtz.corner_badTriangle_nonpos`, completed.

`Gtz.adjugate_outsideGap_eq_zero_of_badTriangle_of_dominates` kills the adjugate
of the complementary gap, `Gtz.minorVanishes_of_adjugate_eq_zero` reads that as
vanishing minors, and `Gtz.exists_unitAxis_of_posSemidef_of_minorVanishes`
normalizes the axis.  All-heaviness supplies the strict scale. -/
theorem hasCornerDominator_of_badTriangle_of_dominates_compl (D : WeightedDesign 6 3)
    (hheavy : AllHeavy D) {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D (({a, b, c} : Finset (Fin 6))ᶜ))
    (hone : coPairMinor D a b ≤ 0) (htwo : coPairMinor D a c ≤ 0)
    (hthree : coPairMinor D b c ≤ 0) :
    HasCornerDominator D := by
  have hcard : (({a, b, c} : Finset (Fin 6))ᶜ).card = 3 := compl_triple_card hab hac hbc
  obtain ⟨lam, u, _, hunit, hgap⟩ :=
    exists_unitAxis_of_posSemidef_of_minorVanishes hdom
      (minorVanishes_of_adjugate_eq_zero
        (adjugate_outsideGap_eq_zero_of_badTriangle_of_dominates D hab hac hbc hdom
          hone htwo hthree))
  exact hasCornerDominator_of_rankOneGap_of_allHeavy D hheavy hcard hdom hunit hgap

/-- **THE TWO VOCABULARIES ARE ONE STRATUM.**  At a dominating complementary
triple of an all-heavy `(6,3)` design, the bad triangle and the strict corner
normal form are the same condition. -/
theorem badTriangle_iff_cornerNormalForm_compl (D : WeightedDesign 6 3)
    (hheavy : AllHeavy D) {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D (({a, b, c} : Finset (Fin 6))ᶜ)) :
    (coPairMinor D a b ≤ 0 ∧ coPairMinor D a c ≤ 0 ∧ coPairMinor D b c ≤ 0)
      ↔ ∃ (lam : ℝ) (u : Fin 3 → ℝ), 0 < lam ∧ u ⬝ᵥ u = 1
          ∧ subsetSum D (({a, b, c} : Finset (Fin 6))ᶜ) - 1 = lam • atomMatrix u := by
  have hcard : (({a, b, c} : Finset (Fin 6))ᶜ).card = 3 := compl_triple_card hab hac hbc
  constructor
  · rintro ⟨hone, htwo, hthree⟩
    obtain ⟨lam, u, _, hunit, hgap⟩ :=
      exists_unitAxis_of_posSemidef_of_minorVanishes hdom
        (minorVanishes_of_adjugate_eq_zero
          (adjugate_outsideGap_eq_zero_of_badTriangle_of_dominates D hab hac hbc hdom
            hone htwo hthree))
    exact ⟨lam, u, gapScale_pos_of_allHeavy D hheavy hcard hunit hgap, hunit, hgap⟩
  · rintro ⟨lam, u, _, _, hgap⟩
    obtain ⟨hzeroAB, hzeroAC, hzeroBC⟩ := badTriangle_of_adjugate_outsideGap_eq_zero D hab hac hbc
      (adjugate_outsideGap_eq_zero_of_corner D hgap)
    exact ⟨le_of_eq hzeroAB, le_of_eq hzeroAC, le_of_eq hzeroBC⟩

/-! ## 3. The generic dominator, and the selector -/

/-- **A GENERIC DOMINATOR.**  A dominating triple whose three inside pair minors
are each strictly positive.  This is the hypothesis shape that
`Gtz.GenericStratumClosedSixThree` consumes. -/
def HasGenericDominator (D : WeightedDesign m 3) : Prop :=
  ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z
    ∧ Dominates D ({x, y, z} : Finset (Fin m))
    ∧ 0 < pairGapMinor (D.atom x) (D.atom y)
    ∧ 0 < pairGapMinor (D.atom x) (D.atom z)
    ∧ 0 < pairGapMinor (D.atom y) (D.atom z)

/-- **A DOMINATOR WITH NO VANISHING PAIR MINOR IS GENERIC.**  Each inside pair
minor of a dominating triple is nonnegative, so a nonzero one is positive.  This
is the form the fixture census of `Gtz/Wave/TieCorpusCensus.lean` proves. -/
theorem hasGenericDominator_of_pairGapMinor_ne_zero (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m)))
    (hXY : pairGapMinor (D.atom x) (D.atom y) ≠ 0)
    (hXZ : pairGapMinor (D.atom x) (D.atom z) ≠ 0)
    (hYZ : pairGapMinor (D.atom y) (D.atom z) ≠ 0) :
    HasGenericDominator D := by
  obtain ⟨hone, htwo, hthree⟩ := pairGapMinor_nonneg_triple D hxy hxz hyz hdom
  exact ⟨x, y, z, hxy, hxz, hyz, hdom, lt_of_le_of_ne hone (Ne.symm hXY),
    lt_of_le_of_ne htwo (Ne.symm hXZ), lt_of_le_of_ne hthree (Ne.symm hYZ)⟩

/-- **THE SELECTOR.**  Every primitive all-heavy `(6,3)` tie has a generic
dominator.

`Gtz.IsTie` supplies one dominating triple and no more, and a tie carries many.
This `Prop` says that the generic type is always among them.  It is the single
hypothesis that reduces the three stratum entries of
`Gtz.hingeHoldsAtSize_six_three_of_strata` to one. -/
def GenericDominatorSelectorSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    HasGenericDominator D

/-- **ONE STRATUM ENTRY CARRIES THE HINGE, WITH THE SELECTOR.**  The corner entry
and the anchored entry of `Gtz.hingeHoldsAtSize_six_three_of_strata` drop out.

The all-heavy funnel `Gtz.hingeHoldsAtSize_six_three_of_allHeavy_of_strata`
reduces the hinge to all-heavy ties.  At such a tie without a parallel pair the
design is primitive, the selector produces a generic dominating triple, and the
generic entry closes it. -/
theorem hingeHoldsAtSize_six_three_of_generic_of_selector
    (hselect : GenericDominatorSelectorSixThree)
    (hgeneric : GenericStratumClosedSixThree) :
    HingeHoldsAtSize 6 3 := by
  refine hingeHoldsAtSize_six_three_of_allHeavy_of_strata ?_
  intro D hheavy htie
  by_contra hpar
  have hprimitive : IsPrimitiveDesign D :=
    (isPrimitiveDesign_iff_not_hasParallelPair D).mpr hpar
  obtain ⟨x, y, z, hxy, hxz, hyz, hdom, hXY, hXZ, hYZ⟩ := hselect D htie hprimitive hheavy
  exact hpar (hgeneric D htie hprimitive hheavy x y z hxy hxz hyz hdom hXY hXZ hYZ)

/-- **THE CELL FROM ONE STRATUM ENTRY AND THE SELECTOR.**  This is the refinement
of `Gtz.gtzWeighted_six_three_of_strata`: two of its three inputs become
unnecessary once the selector holds. -/
theorem gtzWeighted_six_three_of_generic_of_selector
    (hselect : GenericDominatorSelectorSixThree)
    (hgeneric : GenericStratumClosedSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_hinge
    (hingeHoldsAtSize_six_three_of_generic_of_selector hselect hgeneric)

/-- **THE SELECTOR FOLLOWS FROM THE TWO OTHER STRATUM ENTRIES BEING VACUOUS.**  A
design whose dominating triple has no vanishing inside pair minor is generic, so
a proof that no primitive all-heavy tie has a vanishing inside pair minor at its
supplied dominating triple already gives the selector. -/
theorem genericDominatorSelectorSixThree_of_forall_pairGapMinor_ne_zero
    (hne : ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
      ∀ x y : Fin 6, x ≠ y → pairGapMinor (D.atom x) (D.atom y) ≠ 0) :
    GenericDominatorSelectorSixThree := by
  classical
  intro D htie hprimitive hheavy
  obtain ⟨C, hcard, hdom⟩ := htie.1
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard
  subst hset
  exact hasGenericDominator_of_pairGapMinor_ne_zero D hxy hxz hyz hdom
    (hne D htie hprimitive hheavy x y hxy) (hne D htie hprimitive hheavy x z hxz)
    (hne D htie hprimitive hheavy y z hyz)

/-! ## 4. The three dominator predicates, and what the selector costs -/

/-- **TWO POSITIVE INSIDE PAIR MINORS GIVE A GENERIC OR A `K1` DOMINATOR.**  The
third minor of a dominating triple is nonnegative.  A positive third minor makes
the triple generic, and a zero third minor makes it a `K1` dominator with the
first label erased. -/
theorem hasGenericDominator_or_hasKOneDominator_of_twoPositive (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m)))
    (hXY : 0 < pairGapMinor (D.atom x) (D.atom y))
    (hXZ : 0 < pairGapMinor (D.atom x) (D.atom z)) :
    HasGenericDominator D ∨ HasKOneDominator D := by
  obtain ⟨-, -, hYZ⟩ := pairGapMinor_nonneg_triple D hxy hxz hyz hdom
  rcases hYZ.lt_or_eq with hpos | hzero
  · exact Or.inl ⟨x, y, z, hxy, hxz, hyz, hdom, hXY, hXZ, hpos⟩
  · exact Or.inr ⟨x, y, z, hxy, hxz, hyz, hdom, hzero.symm, hXY, hXZ⟩

/-- **EVERY ALL-HEAVY `(6,3)` TIE CARRIES A DOMINATOR OF ONE OF THE THREE TYPES.**
This is `Gtz.tripleStratum_trichotomy` packaged over the three named predicates,
so that a stratum emptiness result reads directly on the supplied dominator. -/
theorem hasGenericDominator_or_hasKOneDominator_or_hasCornerDominator
    (D : WeightedDesign 6 3) (hheavy : AllHeavy D) (htie : IsTie D) :
    HasGenericDominator D ∨ HasKOneDominator D ∨ HasCornerDominator D := by
  classical
  obtain ⟨C, hcard, hdom⟩ := htie.1
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard
  subst hset
  have hrotate : ({z, x, y} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hswap : ({y, x, z} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases tripleStratum_trichotomy D hheavy hxy hxz hyz hdom with
    ⟨hXY, hXZ, hYZ⟩ | ⟨hXY, hXZ⟩ | ⟨hXY, hYZ⟩ | ⟨hXZ, hYZ⟩
  · exact Or.inr (Or.inr
      (hasCornerDominator_of_pairGapMinor_eq_zero D htie hxy hxz hyz hdom hXY hXZ hYZ))
  · exact (hasGenericDominator_or_hasKOneDominator_of_twoPositive D hxy hxz hyz hdom
      hXY hXZ).imp id Or.inl
  · refine (hasGenericDominator_or_hasKOneDominator_of_twoPositive D hxy.symm hyz hxz
      (by rw [hswap]; exact hdom) ?_ hYZ).imp id Or.inl
    rwa [pairGapMinor_comm]
  · refine (hasGenericDominator_or_hasKOneDominator_of_twoPositive D hxz.symm hyz.symm hxy
      (by rw [hrotate]; exact hdom) ?_ ?_).imp id Or.inl
    · rwa [pairGapMinor_comm]
    · rwa [pairGapMinor_comm]

/-- **NO `K1` DOMINATOR AND NO CORNER DOMINATOR GIVE A GENERIC ONE.** -/
theorem hasGenericDominator_of_not_kOne_of_not_corner (D : WeightedDesign 6 3)
    (hheavy : AllHeavy D) (htie : IsTie D) (hkOne : ¬ HasKOneDominator D)
    (hcorner : ¬ HasCornerDominator D) :
    HasGenericDominator D := by
  rcases hasGenericDominator_or_hasKOneDominator_or_hasCornerDominator D hheavy htie with
    hgen | hone | hcorn
  · exact hgen
  · exact absurd hone hkOne
  · exact absurd hcorn hcorner

/-- **THE SELECTOR IS THE EMPTINESS OF THE TWO OTHER STRATA.**  This is what the
selector costs, stated plainly: the two stratum entries that the refinement drops
already imply it.

So the refinement replaces two hypotheses by one that they jointly imply.  It is
a genuine reduction of the proof burden only when that weaker statement has a
shorter proof of its own — for example a direct argument about the null direction
of one dominating triple. -/
theorem genericDominatorSelectorSixThree_of_stratum_emptiness
    (hkOne : ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
      ¬ HasKOneDominator D)
    (hcorner : ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
      ¬ HasCornerDominator D) :
    GenericDominatorSelectorSixThree := fun D htie hprimitive hheavy =>
  hasGenericDominator_of_not_kOne_of_not_corner D hheavy htie
    (hkOne D htie hprimitive hheavy) (hcorner D htie hprimitive hheavy)

/-- **AND THE TWO DROPPED STRATUM ENTRIES SUPPLY THAT EMPTINESS.**  A primitive
design has no parallel pair, so each stratum entry reads as an emptiness
statement.  Together with `Gtz.genericDominatorSelectorSixThree_of_stratum_emptiness`
this shows that the selector is strictly weaker than the pair of entries it
replaces. -/
theorem genericDominatorSelectorSixThree_of_strata
    (hcorner : CornerStratumClosedSixThree) (hanchored : AnchoredStratumClosedSixThree) :
    GenericDominatorSelectorSixThree := by
  classical
  refine genericDominatorSelectorSixThree_of_stratum_emptiness ?_ ?_
  · rintro D htie hprimitive hheavy ⟨erased, liveLeft, liveRight, hel, her, hlr, hdom,
      hzero, hleft, hright⟩
    have hset : ({liveLeft, liveRight, erased} : Finset (Fin 6))
        = ({erased, liveLeft, liveRight} : Finset (Fin 6)) := by
      ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    refine (isPrimitiveDesign_iff_not_hasParallelPair D).mp hprimitive
      (hanchored D htie hprimitive hheavy liveLeft liveRight erased hlr (Ne.symm hel)
        (Ne.symm her) (by rw [hset]; exact hdom) hzero ?_ ?_)
    · rwa [pairGapMinor_comm]
    · rwa [pairGapMinor_comm]
  · intro D htie hprimitive hheavy hcorn
    exact (isPrimitiveDesign_iff_not_hasParallelPair D).mp hprimitive
      (hcorner D htie hprimitive hheavy hcorn)

/-! ## 5. The generic dominator, in null-reading vocabulary -/

/-- **THE GENERIC TYPE IS A READING CONDITION ON THE NULL DIRECTION.**  A
dominating triple away from the corner is generic exactly when each of its three
inside atoms reads the unit null direction at a nonzero value.

The adjugate law `Gtz.pairGapMinor_eq_pairMinorTotal_mul_reading_first` puts each
pair minor at the second invariant times the squared reading of the opposite
atom.  A positive second invariant makes the two conditions the same one.

The hypothesis `0 < pairMinorTotal` is the away-from-the-corner clause.  A corner
has a second invariant of zero and a two-dimensional null space, and inside that
plane a null direction with three nonzero readings still exists.  So the
equivalence fails at a corner, and the hypothesis is not decoration. -/
theorem genericTriple_iff_readings_ne_zero (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m)))
    (htotal : 0 < pairMinorTotal (D.atom x) (D.atom y) (D.atom z))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hnull : w ⬝ᵥ ((subsetSum D ({x, y, z} : Finset (Fin m)) - 1) *ᵥ w) = 0) :
    (0 < pairGapMinor (D.atom x) (D.atom y) ∧ 0 < pairGapMinor (D.atom x) (D.atom z)
        ∧ 0 < pairGapMinor (D.atom y) (D.atom z))
      ↔ (D.atom x ⬝ᵥ w ≠ 0 ∧ D.atom y ⬝ᵥ w ≠ 0 ∧ D.atom z ⬝ᵥ w ≠ 0) := by
  have hrep : (D.atom x ⬝ᵥ w) • D.atom x + (D.atom y ⬝ᵥ w) • D.atom y
      + (D.atom z ⬝ᵥ w) • D.atom z = w := by
    have hres := dominator_resolves_nullDir D hdom hnull
    rwa [sum_over_triple (fun c => (D.atom c ⬝ᵥ w) • D.atom c) hxy hxz hyz] at hres
  have hfirst := pairGapMinor_eq_pairMinorTotal_mul_reading_first
    (D.atom x) (D.atom y) (D.atom z) w hrep hunit
  have hsecond := pairGapMinor_eq_pairMinorTotal_mul_reading_second
    (D.atom x) (D.atom y) (D.atom z) w hrep hunit
  have hthird := pairGapMinor_eq_pairMinorTotal_mul_reading_third
    (D.atom x) (D.atom y) (D.atom z) w hrep hunit
  have hstep : ∀ (minor reading : ℝ), minor = pairMinorTotal (D.atom x) (D.atom y) (D.atom z)
      * reading ^ 2 → (0 < minor ↔ reading ≠ 0) := by
    intro minor reading hval
    constructor
    · intro hpos hzero
      rw [hzero] at hval
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hval
      exact absurd hval (ne_of_gt hpos)
    · intro hne
      rw [hval]
      exact mul_pos htotal (pow_pos (abs_pos.mpr hne) 2 |>.trans_le (le_of_eq (sq_abs reading)))
  constructor
  · rintro ⟨hXY, hXZ, hYZ⟩
    exact ⟨(hstep _ _ hfirst).mp hYZ, (hstep _ _ hsecond).mp hXZ, (hstep _ _ hthird).mp hXY⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨(hstep _ _ hthird).mpr hz, (hstep _ _ hsecond).mpr hy, (hstep _ _ hfirst).mpr hx⟩

/-- **A DOMINATING TRIPLE WITH THREE NONZERO NULL READINGS IS A GENERIC
DOMINATOR.**  This is the shape a geometric proof of the selector would produce:
find one dominating triple, and show that its null direction misses none of its
own atoms. -/
theorem hasGenericDominator_of_readings_ne_zero (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m)))
    (htotal : 0 < pairMinorTotal (D.atom x) (D.atom y) (D.atom z))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hnull : w ⬝ᵥ ((subsetSum D ({x, y, z} : Finset (Fin m)) - 1) *ᵥ w) = 0)
    (hx : D.atom x ⬝ᵥ w ≠ 0) (hy : D.atom y ⬝ᵥ w ≠ 0) (hz : D.atom z ⬝ᵥ w ≠ 0) :
    HasGenericDominator D := by
  obtain ⟨hXY, hXZ, hYZ⟩ :=
    (genericTriple_iff_readings_ne_zero D hxy hxz hyz hdom htotal hunit hnull).mpr ⟨hx, hy, hz⟩
  exact ⟨x, y, z, hxy, hxz, hyz, hdom, hXY, hXZ, hYZ⟩

/-! ## 6. The weight-boundary witness passes the selector -/

/-- The complement gap of the weight-boundary witness is positive semidefinite.
`Gtz.cornerFloorGap_345` reads it as the diagonal matrix with entries `5`, `5`
and `0`, whose quadratic form is a sum of two squares. -/
theorem cornerFloorGap_345_posSemidef : (cornerFloorGap {3, 4, 5}).PosSemidef := by
  have hEq : cornerFloorGap {3, 4, 5}
      = atomMatrix ![Real.sqrt 5, 0, 0] + atomMatrix ![0, Real.sqrt 5, 0] := by
    rw [cornerFloorGap_345]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atomMatrix]
  rw [hEq]
  exact (posSemidef_atomMatrix _).add (posSemidef_atomMatrix _)

/-- The three inside pair minors of the witness triple `{3, 4, 5}` are each
`25/3`.  Every one of the three atoms carries leverage `13/3` and every inside
pairing is `-5/3`, so each minor is `(10/3)^2 - (5/3)^2`. -/
theorem cornerFloor_pairGapMinor_345 :
    pairGapMinor (cornerFloorAtom 3) (cornerFloorAtom 4) = 25 / 3
      ∧ pairGapMinor (cornerFloorAtom 3) (cornerFloorAtom 5) = 25 / 3
      ∧ pairGapMinor (cornerFloorAtom 4) (cornerFloorAtom 5) = 25 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three, cornerFloorAtom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons] <;>
    nlinarith [rootThree_sq_eq, rootThree_pos]

/-- **THE WEIGHT-BOUNDARY WITNESS DOES NOT OBSTRUCT THE SELECTOR.**

`Gtz.cornerFloor_obstruction` carries every structural clause of a primitive
all-heavy `(6,3)` tie with a corner dominator, and only two zero weights keep it
outside the design space.  It is the standing obstruction to the unconditional
corner entry.

The same witness carries a DOMINATING triple `{3, 4, 5}` whose three inside pair
minors are each `25/3`, so that triple is GENERIC.  The witness therefore
satisfies `Gtz.HasGenericDominator` and refutes nothing about the selector.

This is the reason the selector is worth a separate lane.  The one object that
stops the corner lane at the weight boundary passes the selector at the same
point. -/
theorem cornerFloor_has_generic_dominator :
    (cornerFloorGap {3, 4, 5}).PosSemidef
      ∧ 0 < pairGapMinor (cornerFloorAtom 3) (cornerFloorAtom 4)
      ∧ 0 < pairGapMinor (cornerFloorAtom 3) (cornerFloorAtom 5)
      ∧ 0 < pairGapMinor (cornerFloorAtom 4) (cornerFloorAtom 5) := by
  obtain ⟨h34, h35, h45⟩ := cornerFloor_pairGapMinor_345
  exact ⟨cornerFloorGap_345_posSemidef, by rw [h34]; norm_num,
    by rw [h35]; norm_num, by rw [h45]; norm_num⟩

/-! ## 7. The one real-only theorem, at a tie -/

/-- **SOME TRIPLE OF A PRIMITIVE TIE IS NOT A BAD TRIANGLE OF POSITIVE CO-TRIPLE
MINOR.**  The composition of `Gtz.exists_not_badTriangle_of_coReading_lt_one`
with the co-reading bound of a primitive `(6,3)` tie.

The pigeonhole behind the co-reading theorem needs `k + 2 <= m`, which is
`5 <= 6` over the real numbers.  The Hermitian analogue needs `2k + 2 <= m`,
which is `8 > 6` and fails, so this is one of the few statements of the campaign
that does not complexify.

The conclusion gives the EXISTENCE of one good triple.  It does not give the
absence of bad ones, and a corner needs only one bad triangle.  So this
constrains the corner stratum and does not close it. -/
theorem exists_not_badTriangle_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
      ∧ ¬ (coPairMinor D a b ≤ 0 ∧ coPairMinor D a c ≤ 0 ∧ coPairMinor D b c ≤ 0
            ∧ 0 < coTripleMinor D a b c) :=
  exists_not_badTriangle_of_coReading_lt_one D
    (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie)

/-- **AND THAT TRIPLE'S COMPLEMENT IS NOT A CORNER DOMINATOR, WHEN IT DOMINATES
AND THE CO-TRIPLE MINOR IS POSITIVE.**  The merge of section 2 reads the good
triple back in the corner vocabulary. -/
theorem exists_not_hasCornerDominator_witness_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hheavy : AllHeavy D) :
    ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
      ∧ (Dominates D (({a, b, c} : Finset (Fin 6))ᶜ) → 0 < coTripleMinor D a b c →
          ¬ ∃ (lam : ℝ) (u : Fin 3 → ℝ), 0 < lam ∧ u ⬝ᵥ u = 1
              ∧ subsetSum D (({a, b, c} : Finset (Fin 6))ᶜ) - 1 = lam • atomMatrix u) := by
  obtain ⟨a, b, c, hab, hac, hbc, hnot⟩ :=
    exists_not_badTriangle_of_isPrimitiveDesign_of_isTie D hprimitive htie
  refine ⟨a, b, c, hab, hac, hbc, fun hdom hminor hcorner => hnot ?_⟩
  obtain ⟨hone, htwo, hthree⟩ :=
    (badTriangle_iff_cornerNormalForm_compl D hheavy hab hac hbc hdom).mpr hcorner
  exact ⟨hone, htwo, hthree, hminor⟩

end Gtz
