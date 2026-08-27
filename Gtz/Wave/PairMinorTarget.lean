/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The pair-minor target: fifteen strict positivities carry the `(6,3)` cell

Two independent lanes converged on one statement.  At a primitive `(6,3)` tie,
every `Gtz.pairGapMinor` is strictly positive.  The statement reads fifteen
pairs.  It reads no triple and no domination predicate.  This module makes the
statement the tree's official target, as `Gtz.PairMinorPositiveSixThree`.

## 1. The target and its two halves

`Gtz.PairMinorNonnegSixThree` is the weak half: no pair of a primitive tie has
a negative minor.  In the vocabulary of `Gtz.AdmissiblePair`, no pair of a
primitive tie is strictly inadmissible.  `Gtz.PairMinorNeZeroSixThree` is the
other half: no pair of a primitive tie sits on the discriminant, so no pair
anchors a unit direction (`Gtz.pairAnchor_wedge_eq`).  The split is
load-bearing.  The volume-support program aims at the first half.  The
boundary program aims at the second half.
`Gtz.pairMinorPositiveSixThree_iff_nonneg_and_neZero` is the decomposition.

## 2. The reduction chain

The nonzero half alone carries the whole reduction:

* `Gtz.anchoredPackageEmptySixThree_of_pairMinorNeZero` — the anchor equation
  of a package forces the anchored pair onto the discriminant
  (`Gtz.pairAnchor_wedge_eq`), and the nonzero half refuses that.  The
  emptiness carries an all-heavy clause and the target does not:
  `Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree` supplies it.
* `Gtz.genericDominatorSelectorSixThree_of_pairMinorNeZero` — the tie supplies
  a dominating triple, its inside minors are nonnegative, and the nonzero half
  makes them positive.  The landed wrapper
  `Gtz.genericDominatorSelectorSixThree_of_forall_pairGapMinor_ne_zero` does
  exactly this, through `Gtz.hasGenericDominator_of_pairGapMinor_ne_zero`.
* `Gtz.gtzWeighted_six_three_of_pairMinorNeZero_of_generic` — the cell.  The
  selector route is the shorter one: two landed hops, against three through
  `Gtz.gtzWeighted_six_three_of_anchoredPackageEmpty`.

## 3. The count lane: at most two dominators through an anchored pair

`Gtz.card_dominators_on_anchorPair_le_two` — at a primitive `(6,3)` tie, at
most TWO dominating triples contain a fixed vanishing-minor pair.  The pair
anchors a unit direction `w` (`Gtz.exists_unitAnchor_of_pairGapMinor_eq_zero`).
The anchored determinant law prices every completing atom
(`Gtz.pairAnchor_det_update`), positive semidefiniteness reads the sign, and
all-heaviness makes the rate strictly negative.  So every completing atom is
blind to `w`.  One completing atom then feeds the straddle cap
`Gtz.kOne_card_onPlane_outside_le_one`, and the cap prices the others.

The count buys a criterion.  With `Z` the set of vanishing-minor pairs,
`alpha + 3 * kappa <= 2 * |Z|` for the anchored and corner dominator counts
(`Gtz.anchoredCount_add_three_mul_cornerCount_le_two_mul_card`).  A design
with more dominating triples than `2 * |Z|` has a generic dominator
(`Gtz.hasGenericDominator_of_two_mul_card_vanishingMinorPairs_lt`).  The
implication does not reverse: a design can have a generic dominator and few
dominating triples at the same time.

## 4. The triple adjugate resolution

`Gtz.sum_adjugate_weightedTriple` — over all card-three subsets `T`,

  `sum_T adj( sum_{c in T} t_c g_c g_c' ) = (m - 2) * 1` .

The engine is the landed `Gtz.adjugate_sum_smul_atomMatrix`: the adjugate of a
weighted atom sum is the halved pair wedge total.  The diagonal wedge terms
vanish, each unordered pair sits in exactly `m - 2` triples, and Parseval
prices the full pair total at `2 * 1`.  The value is `4 * 1` at `(6,3)` and
`3 * 1` at `(5,3)`, which agrees with the measurement lane.

The resolution is a POSITIVE PARTITION: every term is positive semidefinite
(`Gtz.adjugate_weightedTriple_posSemidef`), so the twenty triple adjugates of a
`(6,3)` design resolve `4 * 1` the way the six weighted atoms resolve `1`.
The first spend is a covering pigeonhole
(`Gtz.exists_triple_adjugate_reading_ge_sixThree`): for EVERY direction, some
triple adjugate reads at least one fifth of its square.  No tie, no
primitivity, no heaviness — this holds at every `(6,3)` design.

## Fences

`Gtz.PairMinorPositiveSixThree` is REAL-ONLY.  The two complex ties refute the
complex analogue: `Gtz.complexHingeSixDesign` has vanishing pairs `{2,3}`,
`{2,4}` and `{3,4}`, and `Gtz.cornerDesign` has `{0,1}`, `{0,2}` and `{1,2}`.
The statement also needs strict weight positivity: the weight-boundary witness
built on `Gtz.cornerFloorAtom` is not a `Gtz.WeightedDesign` (two weights are
zero), and it carries three vanishing pairs and four non-parallel inadmissible
pairs.  The measured support is EIGHT real `(6,3)` ties and two `(5,3)` ties,
all with parallel pairs.  So primitivity is untested at `(6,3)`: a primitive
`(6,3)` tie is conjecturally nonexistent and provably unsampleable.  The
statement stays OPEN.  This module lands the reduction chain, not the target.
-/
import Gtz.Wave.AnchoredStratumAttack
import Gtz.Wave.SelectorAttack
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.PivotFourDominatingTriples
import Gtz.Wave.WedgeBalanceAdjugate
import Gtz.Wave.CornerFormBridge
import Gtz.Wave.ComplementPairDeterminantLaw
import Gtz.Wave.KOneAnchor
import Gtz.LinAlg.SchurRankOne
import Gtz.LinAlg.AdjugatePosSemidef

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

/-! ## 1. The target, and its two halves -/

/-- **THE PAIR-MINOR TARGET.**  At a primitive `(6,3)` tie, every pair minor is
strictly positive.  Fifteen pairs, no triple, no domination predicate.

REAL-ONLY: the complex analogue fails at `Gtz.complexHingeSixDesign` (vanishing
pairs `{2,3}`, `{2,4}`, `{3,4}`) and at `Gtz.cornerDesign` (vanishing pairs
`{0,1}`, `{0,2}`, `{1,2}`).  Strict weight positivity is necessary: the
boundary witness on `Gtz.cornerFloorAtom` has three vanishing pairs and four
non-parallel inadmissible pairs, and only two zero weights keep it out of the
design space.  The measured support is eight real `(6,3)` ties and two `(5,3)`
ties, all with parallel pairs, so primitivity is untested at `(6,3)`.  This
`Prop` is OPEN. -/
def PairMinorPositiveSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b)

/-- **THE NONNEGATIVE HALF.**  No pair of a primitive `(6,3)` tie has a negative
minor.  In the vocabulary of `Gtz.AdmissiblePair`, no pair is strictly
inadmissible.  The volume-support program aims at this half. -/
def PairMinorNonnegSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ a b : Fin 6, a ≠ b → 0 ≤ pairGapMinor (D.atom a) (D.atom b)

/-- **THE NONZERO HALF.**  No pair of a primitive `(6,3)` tie sits on the
discriminant.  By `Gtz.pairAnchor_wedge_eq`, no pair anchors a unit direction.
The boundary program aims at this half, and this half alone already carries the
whole reduction chain to the cell. -/
def PairMinorNeZeroSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ a b : Fin 6, a ≠ b → pairGapMinor (D.atom a) (D.atom b) ≠ 0

theorem pairMinorNonnegSixThree_of_positive (h : PairMinorPositiveSixThree) :
    PairMinorNonnegSixThree :=
  fun D htie hprimitive a b hab => (h D htie hprimitive a b hab).le

theorem pairMinorNeZeroSixThree_of_positive (h : PairMinorPositiveSixThree) :
    PairMinorNeZeroSixThree :=
  fun D htie hprimitive a b hab => (h D htie hprimitive a b hab).ne'

/-- **THE SPLIT IS EXACT.**  The target is the conjunction of its two halves.
The split is load-bearing: the two halves have different proof routes, and the
nonzero half alone reaches the cell. -/
theorem pairMinorPositiveSixThree_iff_nonneg_and_neZero :
    PairMinorPositiveSixThree ↔ PairMinorNonnegSixThree ∧ PairMinorNeZeroSixThree := by
  constructor
  · intro h
    exact ⟨pairMinorNonnegSixThree_of_positive h, pairMinorNeZeroSixThree_of_positive h⟩
  · rintro ⟨hnonneg, hne⟩ D htie hprimitive a b hab
    exact lt_of_le_of_ne (hnonneg D htie hprimitive a b hab)
      (Ne.symm (hne D htie hprimitive a b hab))

/-! ## 2. The reduction chain -/

/-- **THE NONZERO HALF EMPTIES THE ANCHORED PACKAGE.**  The anchor equation of a
package puts the anchored pair on the discriminant (`Gtz.pairAnchor_wedge_eq`),
which is a vanishing pair minor.  The emptiness quantifies over all-heavy ties
and the target does not: the heaviness clause is simply unused here, and
`Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree` shows it is free anyway. -/
theorem anchoredPackageEmptySixThree_of_pairMinorNeZero (h : PairMinorNeZeroSixThree) :
    AnchoredPackageEmptySixThree := by
  intro D htie hprimitive _hheavy x y z w _hxy _hxz hyz _hdom hunit _hax hanchor
  refine h D htie hprimitive y z hyz ?_
  rw [pairGapMinor]
  exact pairAnchor_wedge_eq hanchor hunit

theorem anchoredPackageEmptySixThree_of_pairMinorPositive (h : PairMinorPositiveSixThree) :
    AnchoredPackageEmptySixThree :=
  anchoredPackageEmptySixThree_of_pairMinorNeZero (pairMinorNeZeroSixThree_of_positive h)

/-- **THE NONZERO HALF GIVES THE SELECTOR.**  The tie supplies a dominating
triple, its inside pair minors are nonnegative, and the nonzero half makes them
positive.  The landed wrapper
`Gtz.genericDominatorSelectorSixThree_of_forall_pairGapMinor_ne_zero` fires
through `Gtz.hasGenericDominator_of_pairGapMinor_ne_zero`. -/
theorem genericDominatorSelectorSixThree_of_pairMinorNeZero (h : PairMinorNeZeroSixThree) :
    GenericDominatorSelectorSixThree :=
  genericDominatorSelectorSixThree_of_forall_pairGapMinor_ne_zero
    (fun D htie hprimitive _hheavy a b hab => h D htie hprimitive a b hab)

theorem genericDominatorSelectorSixThree_of_pairMinorPositive (h : PairMinorPositiveSixThree) :
    GenericDominatorSelectorSixThree :=
  genericDominatorSelectorSixThree_of_pairMinorNeZero (pairMinorNeZeroSixThree_of_positive h)

/-- **THE CELL, FROM THE NONZERO HALF AND THE GENERIC STRATUM.**  The selector
route is the shorter of the tree's two paths: two landed hops.  The alternative
through `Gtz.gtzWeighted_six_three_of_anchoredPackageEmpty` spends three. -/
theorem gtzWeighted_six_three_of_pairMinorNeZero_of_generic (h : PairMinorNeZeroSixThree)
    (hgeneric : GenericStratumClosedSixThree) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_generic_of_selector
    (genericDominatorSelectorSixThree_of_pairMinorNeZero h) hgeneric

/-- **THE CELL, FROM THE FULL TARGET AND THE GENERIC STRATUM.** -/
theorem gtzWeighted_six_three_of_pairMinorPositive_of_generic (h : PairMinorPositiveSixThree)
    (hgeneric : GenericStratumClosedSixThree) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_pairMinorNeZero_of_generic
    (pairMinorNeZeroSixThree_of_positive h) hgeneric

/-- **THE ANCHORED STRATUM ENTRY, FROM THE NONZERO HALF.**  The entry asks for a
parallel pair and the emptiness refuses the configuration outright. -/
theorem anchoredStratumClosedSixThree_of_pairMinorNeZero (h : PairMinorNeZeroSixThree) :
    AnchoredStratumClosedSixThree :=
  anchoredStratumClosedSixThree_of_anchoredPackageEmpty
    (anchoredPackageEmptySixThree_of_pairMinorNeZero h)

/-! ## 3. The anchor of a vanishing pair, and the blind completions -/

/-- **A VANISHING PAIR ANCHORS A UNIT DIRECTION.**  A non-parallel heavy pair on
the discriminant fixes a unit vector: `1` is an eigenvalue of the pair sum.  The
witness is `(g_y . g_z) g_y - (l_y - 1) g_z`, normalized.  This is the converse
of `Gtz.pairAnchor_wedge_eq`, at the cost of one heaviness and one
non-parallelism clause. -/
theorem exists_unitAnchor_of_pairGapMinor_eq_zero {gy gz : Fin 3 → ℝ}
    (hheavy : 1 < leverageOf gy) (hnpar : ∀ ratio : ℝ, gz ≠ ratio • gy)
    (hzero : pairGapMinor gy gz = 0) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ (atomMatrix gy + atomMatrix gz) *ᵥ w = w := by
  rw [pairGapMinor] at hzero
  set v : Fin 3 → ℝ := (gy ⬝ᵥ gz) • gy - (leverageOf gy - 1) • gz with hv
  have hyv : gy ⬝ᵥ v = gy ⬝ᵥ gz := by
    rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← leverageOf_eq_dotProduct]
    ring
  have hzv : gz ⬝ᵥ v = -(leverageOf gy - 1) := by
    rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← leverageOf_eq_dotProduct, dotProduct_comm gz gy]
    linear_combination -hzero
  have hanchorV : (atomMatrix gy + atomMatrix gz) *ᵥ v = v := by
    rw [Matrix.add_mulVec,
      show atomMatrix gy *ᵥ v = (gy ⬝ᵥ v) • gy from vecMulVec_mulVec_eq _ _ _,
      show atomMatrix gz *ᵥ v = (gz ⬝ᵥ v) • gz from vecMulVec_mulVec_eq _ _ _,
      hyv, hzv, neg_smul, ← sub_eq_add_neg, hv]
  have hvne : v ≠ 0 := by
    intro hzeroV
    have hexcess : leverageOf gy - 1 ≠ 0 := by linarith
    refine hnpar ((leverageOf gy - 1)⁻¹ * (gy ⬝ᵥ gz)) ?_
    have hgz : (leverageOf gy - 1) • gz = (gy ⬝ᵥ gz) • gy := by
      rw [hv] at hzeroV
      funext i
      have hcoord := congrFun hzeroV i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    funext i
    have hcoord := congrFun hgz i
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord ⊢
    rw [mul_assoc, ← hcoord, inv_mul_cancel_left₀ hexcess]
  refine ⟨normalizedDirection v, normalizedDirection_isUnit v hvne, ?_⟩
  rw [normalizedDirection, Matrix.mulVec_smul, hanchorV]

/-- **EVERY COMPLETING ATOM OF AN ANCHORED PAIR IS BLIND.**  A triple that holds
an anchored heavy pair and dominates reads the anchor direction at zero on its
third atom.  The anchored determinant law `Gtz.pairAnchor_det_update` prices the
gap determinant as `-(l_y + l_z - 2)` times the squared reading, positive
semidefiniteness makes the determinant nonnegative, and heaviness makes the
rate strictly negative. -/
theorem dotProduct_eq_zero_of_dominates_of_pairAnchor (D : WeightedDesign 6 3)
    {y z : Fin 6} (hyz : y ≠ z)
    (hheavyY : 1 < leverageOf (D.atom y)) (hheavyZ : 1 < leverageOf (D.atom z))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    {d : Fin 6} (hdy : d ≠ y) (hdz : d ≠ z)
    (hdom : Dominates D ({y, z, d} : Finset (Fin 6))) :
    D.atom d ⬝ᵥ w = 0 := by
  have hsum := subsetSum_triple_eq_add_atomMatrix D hyz hdy.symm hdz.symm
  have hpsd : (subsetSum D ({y, z, d} : Finset (Fin 6)) - 1).PosSemidef := hdom
  rw [hsum] at hpsd
  have hdet := hpsd.det_nonneg
  rw [pairAnchor_det_update (D.atom y) (D.atom z) (D.atom d) w hanchor hunit] at hdet
  have hrate : 0 < leverageOf (D.atom y) + leverageOf (D.atom z) - 2 := by linarith
  have hprod : (leverageOf (D.atom y) + leverageOf (D.atom z) - 2)
      * (D.atom d ⬝ᵥ w) ^ 2 = 0 := by
    refine le_antisymm ?_ (mul_nonneg hrate.le (sq_nonneg _))
    nlinarith [hdet]
  have hsq : (D.atom d ⬝ᵥ w) ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hrate)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq

open scoped Classical in
/-- **AT MOST TWO ATOMS COMPLETE AN ANCHORED PAIR TO A DOMINATOR.**  At a
primitive `(6,3)` tie, a vanishing-minor pair admits at most two completing
atoms whose triple dominates.

The derivation the count lane sketched, reconstructed.  The pair anchors a unit
direction (`Gtz.exists_unitAnchor_of_pairGapMinor_eq_zero`), every completing
atom is blind to it (`Gtz.dotProduct_eq_zero_of_dominates_of_pairAnchor`, which
absorbs the eigenstructure step through `Gtz.pairAnchor_det_update`),
all-heaviness is free (`Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree`,
which replaces `Gtz.kOne_two_lt_leverageSum`), and one completing atom feeds
the straddle cap `Gtz.kOne_card_onPlane_outside_le_one`, which prices the
remaining completions at one. -/
theorem card_anchorPair_completions_le_two (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) {y z : Fin 6} (hyz : y ≠ z)
    (hzero : pairGapMinor (D.atom y) (D.atom z) = 0) :
    (Finset.univ.filter fun d : Fin 6 =>
        d ≠ y ∧ d ≠ z ∧ Dominates D ({y, z, d} : Finset (Fin 6))).card ≤ 2 := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie
  set completions : Finset (Fin 6) := Finset.univ.filter fun d : Fin 6 =>
    d ≠ y ∧ d ≠ z ∧ Dominates D ({y, z, d} : Finset (Fin 6)) with hcompletions
  rcases Finset.eq_empty_or_nonempty completions with hempty | ⟨pivot, hpivot⟩
  · rw [hempty, Finset.card_empty]
    norm_num
  obtain ⟨w, hunit, hanchor⟩ :=
    exists_unitAnchor_of_pairGapMinor_eq_zero (hheavy y)
      (fun ratio => hprimitive y z ratio hyz) hzero
  have hblind : ∀ d ∈ completions, D.atom d ⬝ᵥ w = 0 := by
    intro d hd
    obtain ⟨hdy, hdz, hdom⟩ := (Finset.mem_filter.mp hd).2
    exact dotProduct_eq_zero_of_dominates_of_pairAnchor D hyz (hheavy y) (hheavy z)
      hunit hanchor hdy hdz hdom
  obtain ⟨hpy, hpz, _⟩ := (Finset.mem_filter.mp hpivot).2
  have hcap := kOne_card_onPlane_outside_le_one D hprimitive htie hpy hpz hyz hunit
    (hblind pivot hpivot) hanchor (by linarith [hheavy y, hheavy z])
  have hcount : (completions.erase pivot).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) hcap
    intro e he
    obtain ⟨hep, heS⟩ := Finset.mem_erase.mp he
    obtain ⟨hey, hez, -⟩ := (Finset.mem_filter.mp heS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ?_, ?_⟩
    · simp [hep, hey, hez]
    · rw [hblind e heS, mul_zero]
  have htotal := Finset.card_erase_add_one hpivot
  omega

/-! ## 4. The vanishing-minor pairs, as a finite set -/

open scoped Classical in
/-- The card-two label sets whose pair minor vanishes.  This is the set `Z` of
the counting criterion. -/
noncomputable def vanishingMinorPairs (D : WeightedDesign 6 3) : Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 2).filter fun P =>
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ pairGapMinor (D.atom a) (D.atom b) = 0

open scoped Classical in
/-- Membership of a named pair reads as one vanishing minor. -/
theorem pair_mem_vanishingMinorPairs_iff (D : WeightedDesign 6 3) {y z : Fin 6}
    (hyz : y ≠ z) :
    ({y, z} : Finset (Fin 6)) ∈ vanishingMinorPairs D
      ↔ pairGapMinor (D.atom y) (D.atom z) = 0 := by
  rw [vanishingMinorPairs, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨-, a, ha, b, hb, hab, hzero⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hzero
    · rw [pairGapMinor_comm]
      exact hzero
    · exact absurd rfl hab
  · intro hzero
    exact ⟨⟨Finset.subset_univ _, Finset.card_pair hyz⟩, y, by simp, z, by simp, hyz, hzero⟩

open scoped Classical in
/-- A member of the vanishing set is a named pair with a vanishing minor. -/
theorem exists_pair_of_mem_vanishingMinorPairs (D : WeightedDesign 6 3)
    {P : Finset (Fin 6)} (hP : P ∈ vanishingMinorPairs D) :
    ∃ y z : Fin 6, y ≠ z ∧ P = {y, z} ∧ pairGapMinor (D.atom y) (D.atom z) = 0 := by
  rw [vanishingMinorPairs, Finset.mem_filter] at hP
  obtain ⟨hPmem, a, ha, b, hb, hab, hzero⟩ := hP
  obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp hPmem
  refine ⟨a, b, hab, ?_, hzero⟩
  have hsub : ({a, b} : Finset (Fin 6)) ⊆ P := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ha
    · rw [Finset.mem_singleton.mp he]
      exact hb
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard, Finset.card_pair hab])).symm

open scoped Classical in
/-- **THE COUNT-LANE CAP, ON TRIPLES.**  At a primitive `(6,3)` tie, at most two
dominating triples contain a fixed vanishing-minor pair.  The triple form of
`Gtz.card_anchorPair_completions_le_two`, through the completion map. -/
theorem card_dominators_on_anchorPair_le_two (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {P : Finset (Fin 6)} (hP : P ∈ vanishingMinorPairs D) :
    ((dominatingFamily D 3).filter fun T => P ⊆ T).card ≤ 2 := by
  obtain ⟨y, z, hyz, rfl, hzero⟩ := exists_pair_of_mem_vanishingMinorPairs D hP
  have hatoms := card_anchorPair_completions_le_two D htie hprimitive hyz hzero
  have hsub : (dominatingFamily D 3).filter (fun T => ({y, z} : Finset (Fin 6)) ⊆ T)
      ⊆ (Finset.univ.filter fun d : Fin 6 =>
          d ≠ y ∧ d ≠ z ∧ Dominates D ({y, z, d} : Finset (Fin 6))).image
            (fun d => insert d ({y, z} : Finset (Fin 6))) := by
    intro T hT
    obtain ⟨hTmem, hpairsub⟩ := Finset.mem_filter.mp hT
    obtain ⟨hcard, hdom⟩ := (mem_dominatingFamily_iff D 3 T).mp hTmem
    have hcardPair : ({y, z} : Finset (Fin 6)).card = 2 := Finset.card_pair hyz
    have hsd : (T \ ({y, z} : Finset (Fin 6))).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpairsub, hcard, hcardPair]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hsd
    have hdmem : d ∈ T \ ({y, z} : Finset (Fin 6)) := by
      rw [hd]
      exact Finset.mem_singleton_self d
    have hdT : d ∈ T := (Finset.mem_sdiff.mp hdmem).1
    have hdpair : d ∉ ({y, z} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hdmem).2
    have hdy : d ≠ y := by
      intro h
      exact hdpair (by simp [h])
    have hdz : d ≠ z := by
      intro h
      exact hdpair (by simp [h])
    have hTeq : insert d ({y, z} : Finset (Fin 6)) = T :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hdT hpairsub)
        (by rw [hcard, Finset.card_insert_of_notMem hdpair, hcardPair])
    refine Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdy, hdz, ?_⟩,
      hTeq⟩
    have hset : ({y, z, d} : Finset (Fin 6)) = insert d ({y, z} : Finset (Fin 6)) := by
      ext probe
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset, hTeq]
    exact hdom
  exact le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le) hatoms

/-! ## 5. The three-way split, in counting vocabulary -/

/-- A pair inside a triple is one of the triple's three pairs. -/
theorem pair_subset_triple_cases {x y z a b : Fin 6} (hab : a ≠ b)
    (hsub : ({a, b} : Finset (Fin 6)) ⊆ ({x, y, z} : Finset (Fin 6))) :
    ({a, b} : Finset (Fin 6)) = {x, y} ∨ ({a, b} : Finset (Fin 6)) = {x, z}
      ∨ ({a, b} : Finset (Fin 6)) = {y, z} := by
  have ha := hsub (Finset.mem_insert_self a {b})
  have hb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rw [ha, hb] <;>
    first
      | exact absurd (ha.trans hb.symm) hab
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact Or.inl (Finset.pair_comm _ _)
      | exact Or.inr (Or.inl (Finset.pair_comm _ _))
      | exact Or.inr (Or.inr (Finset.pair_comm _ _))

open scoped Classical in
/-- **THE THREE-WAY SPLIT, COUNTED.**  A dominating triple of an all-heavy
design holds zero, one or three vanishing-minor pairs.  This is
`Gtz.tripleStratum_trichotomy` in the counting vocabulary: zero is the generic
type, one is the anchored (`K1`) type, three is the corner. -/
theorem card_vanishing_inside_eq_zero_or_one_or_three (D : WeightedDesign 6 3)
    (hheavy : AllHeavy D) {T : Finset (Fin 6)} (hT : T ∈ dominatingFamily D 3) :
    ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 0
      ∨ ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 1
      ∨ ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 3 := by
  obtain ⟨hcard, hdom⟩ := (mem_dominatingFamily_iff D 3 T).mp hT
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hd1 : ({x, y} : Finset (Fin 6)) ≠ {x, z} := by
    intro h
    have hzmem : z ∈ ({x, y} : Finset (Fin 6)) := by
      rw [h]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
    rcases hzmem with h' | h'
    · exact hxz h'.symm
    · exact hyz h'.symm
  have hd2 : ({x, y} : Finset (Fin 6)) ≠ {y, z} := by
    intro h
    have hxmem : x ∈ ({y, z} : Finset (Fin 6)) := by
      rw [← h]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with h' | h'
    · exact hxy h'
    · exact hxz h'
  have hd3 : ({x, z} : Finset (Fin 6)) ≠ {y, z} := by
    intro h
    have hxmem : x ∈ ({y, z} : Finset (Fin 6)) := by
      rw [← h]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with h' | h'
    · exact hxy h'
    · exact hxz h'
  have hfe : (vanishingMinorPairs D).filter (fun P => P ⊆ ({x, y, z} : Finset (Fin 6)))
      = ({ {x, y}, {x, z}, {y, z} } : Finset (Finset (Fin 6))).filter
          (fun P => P ∈ vanishingMinorPairs D) := by
    ext P
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hPv, hPsub⟩
      refine ⟨?_, hPv⟩
      obtain ⟨a, b, hab, rfl, -⟩ := exists_pair_of_mem_vanishingMinorPairs D hPv
      rcases pair_subset_triple_cases hab hPsub with h | h | h
      all_goals
        rw [h]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    · rintro ⟨hP3, hPv⟩
      refine ⟨hPv, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP3
      rcases hP3 with rfl | rfl | rfl
      all_goals
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
        tauto
  rw [hfe]
  rcases tripleStratum_trichotomy D hheavy hxy hxz hyz hdom with
    ⟨hXY, hXZ, hYZ⟩ | ⟨hXY, hXZ⟩ | ⟨hXY, hYZ⟩ | ⟨hXZ, hYZ⟩
  · -- the corner: all three pairs vanish
    refine Or.inr (Or.inr ?_)
    have hall : ∀ P ∈ ({ {x, y}, {x, z}, {y, z} } : Finset (Finset (Fin 6))),
        P ∈ vanishingMinorPairs D := by
      intro P hP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact (pair_mem_vanishingMinorPairs_iff D hxy).mpr hXY
      · exact (pair_mem_vanishingMinorPairs_iff D hxz).mpr hXZ
      · exact (pair_mem_vanishingMinorPairs_iff D hyz).mpr hYZ
    rw [Finset.filter_true_of_mem hall,
      Finset.card_insert_of_notMem (by simp [hd1, hd2]),
      Finset.card_insert_of_notMem (by simp [hd3]), Finset.card_singleton]
  · -- pairs {x,y} and {x,z} are positive; the third decides zero against one
    have hnotA : ({x, y} : Finset (Fin 6)) ∉ vanishingMinorPairs D :=
      fun hmem => hXY.ne' ((pair_mem_vanishingMinorPairs_iff D hxy).mp hmem)
    have hnotB : ({x, z} : Finset (Fin 6)) ∉ vanishingMinorPairs D :=
      fun hmem => hXZ.ne' ((pair_mem_vanishingMinorPairs_iff D hxz).mp hmem)
    obtain ⟨-, -, hYZnn⟩ := pairGapMinor_nonneg_triple D hxy hxz hyz hdom
    rcases hYZnn.lt_or_eq with hYZpos | hYZzero
    · refine Or.inl ?_
      rw [Finset.filter_insert, ite_eq_right hnotA, Finset.filter_insert, ite_eq_right hnotB,
        Finset.filter_singleton,
        ite_eq_right (fun hmem => hYZpos.ne' ((pair_mem_vanishingMinorPairs_iff D hyz).mp hmem)),
        Finset.card_empty]
    · refine Or.inr (Or.inl ?_)
      rw [Finset.filter_insert, ite_eq_right hnotA, Finset.filter_insert, ite_eq_right hnotB,
        Finset.filter_singleton,
        ite_eq_left ((pair_mem_vanishingMinorPairs_iff D hyz).mpr hYZzero.symm),
        Finset.card_singleton]
  · -- pairs {x,y} and {y,z} are positive; the middle pair decides
    have hnotA : ({x, y} : Finset (Fin 6)) ∉ vanishingMinorPairs D :=
      fun hmem => hXY.ne' ((pair_mem_vanishingMinorPairs_iff D hxy).mp hmem)
    have hnotC : ({y, z} : Finset (Fin 6)) ∉ vanishingMinorPairs D :=
      fun hmem => hYZ.ne' ((pair_mem_vanishingMinorPairs_iff D hyz).mp hmem)
    obtain ⟨-, hXZnn, -⟩ := pairGapMinor_nonneg_triple D hxy hxz hyz hdom
    rcases hXZnn.lt_or_eq with hXZpos | hXZzero
    · refine Or.inl ?_
      rw [Finset.filter_insert, ite_eq_right hnotA, Finset.filter_insert,
        ite_eq_right (fun hmem => hXZpos.ne' ((pair_mem_vanishingMinorPairs_iff D hxz).mp hmem)),
        Finset.filter_singleton, ite_eq_right hnotC, Finset.card_empty]
    · refine Or.inr (Or.inl ?_)
      rw [Finset.filter_insert, ite_eq_right hnotA, Finset.filter_insert,
        ite_eq_left ((pair_mem_vanishingMinorPairs_iff D hxz).mpr hXZzero.symm),
        Finset.filter_singleton, ite_eq_right hnotC]
      simp
  · -- pairs {x,z} and {y,z} are positive; the first pair decides
    have hnotB : ({x, z} : Finset (Fin 6)) ∉ vanishingMinorPairs D :=
      fun hmem => hXZ.ne' ((pair_mem_vanishingMinorPairs_iff D hxz).mp hmem)
    have hnotC : ({y, z} : Finset (Fin 6)) ∉ vanishingMinorPairs D :=
      fun hmem => hYZ.ne' ((pair_mem_vanishingMinorPairs_iff D hyz).mp hmem)
    obtain ⟨hXYnn, -, -⟩ := pairGapMinor_nonneg_triple D hxy hxz hyz hdom
    rcases hXYnn.lt_or_eq with hXYpos | hXYzero
    · refine Or.inl ?_
      rw [Finset.filter_insert,
        ite_eq_right (fun hmem => hXYpos.ne' ((pair_mem_vanishingMinorPairs_iff D hxy).mp hmem)),
        Finset.filter_insert, ite_eq_right hnotB, Finset.filter_singleton, ite_eq_right hnotC,
        Finset.card_empty]
    · refine Or.inr (Or.inl ?_)
      rw [Finset.filter_insert,
        ite_eq_left ((pair_mem_vanishingMinorPairs_iff D hxy).mpr hXYzero.symm),
        Finset.filter_insert, ite_eq_right hnotB, Finset.filter_singleton, ite_eq_right hnotC]
      simp

/-! ## 6. The counting criterion -/

open scoped Classical in
/-- The number of dominating triples that hold exactly one vanishing-minor pair.
At an all-heavy design this counts the anchored (`K1`) dominators, by
`Gtz.card_vanishing_inside_eq_zero_or_one_or_three`. -/
noncomputable def anchoredDominatorCount (D : WeightedDesign 6 3) : ℕ :=
  ((dominatingFamily D 3).filter fun T =>
    ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 1).card

open scoped Classical in
/-- The number of dominating triples that hold three vanishing-minor pairs.  At
an all-heavy design this counts the corner dominators. -/
noncomputable def cornerDominatorCount (D : WeightedDesign 6 3) : ℕ :=
  ((dominatingFamily D 3).filter fun T =>
    ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 3).card

open scoped Classical in
/-- **THE INCIDENCE BOUND.**  The vanishing-pair incidences of the dominating
family total at most twice the number of vanishing pairs.  Double counting over
the cap `Gtz.card_dominators_on_anchorPair_le_two`. -/
theorem sum_card_vanishing_inside_le_two_mul_card (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    ∑ T ∈ dominatingFamily D 3, ((vanishingMinorPairs D).filter fun P => P ⊆ T).card
      ≤ 2 * (vanishingMinorPairs D).card := by
  have hswap : ∑ T ∈ dominatingFamily D 3,
      ((vanishingMinorPairs D).filter fun P => P ⊆ T).card
      = ∑ P ∈ vanishingMinorPairs D,
          ((dominatingFamily D 3).filter fun T => P ⊆ T).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ P ∈ vanishingMinorPairs D, ((dominatingFamily D 3).filter fun T => P ⊆ T).card
      ≤ ∑ _P ∈ vanishingMinorPairs D, 2 :=
        Finset.sum_le_sum fun P hP => card_dominators_on_anchorPair_le_two D htie hprimitive hP
    _ = 2 * (vanishingMinorPairs D).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

open scoped Classical in
/-- **THE CRITERION, HALF ONE.**  `alpha + 3 * kappa <= 2 * |Z|`: the anchored
count plus three times the corner count is capped by twice the number of
vanishing pairs.  An anchored dominator holds one vanishing pair, a corner
holds three, and each vanishing pair sits inside at most two dominators.

Stated as an inequality only.  The reverse fails: the two sides count different
objects and touch only through the incidences. -/
theorem anchoredCount_add_three_mul_cornerCount_le_two_mul_card (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    anchoredDominatorCount D + 3 * cornerDominatorCount D
      ≤ 2 * (vanishingMinorPairs D).card := by
  classical
  have hdisj : Disjoint
      ((dominatingFamily D 3).filter fun T =>
        ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 1)
      ((dominatingFamily D 3).filter fun T =>
        ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 3) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT3
    have h1 := (Finset.mem_filter.mp hT1).2
    have h3 := (Finset.mem_filter.mp hT3).2
    omega
  have hsub : ((dominatingFamily D 3).filter fun T =>
        ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 1)
      ∪ ((dominatingFamily D 3).filter fun T =>
        ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 3)
      ⊆ dominatingFamily D 3 :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h1 : ∑ T ∈ (dominatingFamily D 3).filter (fun T =>
        ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 1),
        ((vanishingMinorPairs D).filter fun P => P ⊆ T).card
      = anchoredDominatorCount D := by
    rw [anchoredDominatorCount,
      Finset.sum_congr rfl fun T hT => (Finset.mem_filter.mp hT).2, Finset.sum_const,
      smul_eq_mul, mul_one]
  have h3 : ∑ T ∈ (dominatingFamily D 3).filter (fun T =>
        ((vanishingMinorPairs D).filter fun P => P ⊆ T).card = 3),
        ((vanishingMinorPairs D).filter fun P => P ⊆ T).card
      = 3 * cornerDominatorCount D := by
    rw [cornerDominatorCount,
      Finset.sum_congr rfl fun T hT => (Finset.mem_filter.mp hT).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hlow : anchoredDominatorCount D + 3 * cornerDominatorCount D
      ≤ ∑ T ∈ dominatingFamily D 3,
          ((vanishingMinorPairs D).filter fun P => P ⊆ T).card := by
    rw [← h1, ← h3, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  exact le_trans hlow (sum_card_vanishing_inside_le_two_mul_card D htie hprimitive)

open scoped Classical in
/-- **THE CRITERION, HALF TWO.**  A primitive `(6,3)` tie with more dominating
triples than twice its vanishing-pair count has a generic dominator.

Stated as an implication ONLY.  The converse is false: a design can carry a
generic dominator together with few dominating triples. -/
theorem hasGenericDominator_of_two_mul_card_vanishingMinorPairs_lt (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hcount : 2 * (vanishingMinorPairs D).card < (dominatingFamily D 3).card) :
    HasGenericDominator D := by
  have hcap : ((dominatingFamily D 3).filter fun T =>
      ∃ P ∈ vanishingMinorPairs D, P ⊆ T).card ≤ 2 * (vanishingMinorPairs D).card := by
    have hcover : (dominatingFamily D 3).filter (fun T => ∃ P ∈ vanishingMinorPairs D, P ⊆ T)
        ⊆ (vanishingMinorPairs D).biUnion
            (fun P => (dominatingFamily D 3).filter fun T => P ⊆ T) := by
      intro T hT
      obtain ⟨hTdom, P, hPZ, hPT⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_biUnion.mpr ⟨P, hPZ, Finset.mem_filter.mpr ⟨hTdom, hPT⟩⟩
    calc ((dominatingFamily D 3).filter fun T => ∃ P ∈ vanishingMinorPairs D, P ⊆ T).card
        ≤ ((vanishingMinorPairs D).biUnion
            (fun P => (dominatingFamily D 3).filter fun T => P ⊆ T)).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ P ∈ vanishingMinorPairs D,
            ((dominatingFamily D 3).filter fun T => P ⊆ T).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ vanishingMinorPairs D, 2 :=
          Finset.sum_le_sum fun P hP =>
            card_dominators_on_anchorPair_le_two D htie hprimitive hP
      _ = 2 * (vanishingMinorPairs D).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hexists : ∃ T ∈ dominatingFamily D 3, ¬ ∃ P ∈ vanishingMinorPairs D, P ⊆ T := by
    by_contra hall
    push Not at hall
    have hfull : (dominatingFamily D 3).filter
        (fun T => ∃ P ∈ vanishingMinorPairs D, P ⊆ T) = dominatingFamily D 3 :=
      Finset.filter_true_of_mem hall
    rw [hfull] at hcap
    omega
  obtain ⟨T, hTdom, hno⟩ := hexists
  obtain ⟨hcard, hdom⟩ := (mem_dominatingFamily_iff D 3 T).mp hTdom
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  push Not at hno
  have hsubXY : ({x, y} : Finset (Fin 6)) ⊆ ({x, y, z} : Finset (Fin 6)) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    tauto
  have hsubXZ : ({x, z} : Finset (Fin 6)) ⊆ ({x, y, z} : Finset (Fin 6)) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    tauto
  have hsubYZ : ({y, z} : Finset (Fin 6)) ⊆ ({x, y, z} : Finset (Fin 6)) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    tauto
  refine hasGenericDominator_of_pairGapMinor_ne_zero D hxy hxz hyz hdom ?_ ?_ ?_
  · intro hzero
    exact hno _ ((pair_mem_vanishingMinorPairs_iff D hxy).mpr hzero) hsubXY
  · intro hzero
    exact hno _ ((pair_mem_vanishingMinorPairs_iff D hxz).mpr hzero) hsubXZ
  · intro hzero
    exact hno _ ((pair_mem_vanishingMinorPairs_iff D hyz).mpr hzero) hsubYZ

open scoped Classical in
/-- **WHAT A SELECTOR COUNTEREXAMPLE MUST COUNT.**  The contrapositive of the
criterion: a primitive `(6,3)` tie with no generic dominator carries at most
`2 * |Z|` dominating triples.  So a counterexample to the selector is POOR in
dominators, at the rate of its own vanishing pairs. -/
theorem card_dominatingFamily_le_of_not_hasGenericDominator (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hno : ¬ HasGenericDominator D) :
    (dominatingFamily D 3).card ≤ 2 * (vanishingMinorPairs D).card := by
  by_contra hlt
  push Not at hlt
  exact hno
    (hasGenericDominator_of_two_mul_card_vanishingMinorPairs_lt D htie hprimitive hlt)

/-! ## 7. The triple adjugate resolution -/

/-- The wedge of a vector with itself vanishes. -/
theorem atomWedge_self (v : Fin 3 → ℝ) : atomWedge v v = 0 := by
  funext coordinate
  fin_cases coordinate <;> simp [atomWedge, mul_comm]

/-- A fixed pair of distinct labels sits in exactly `m - 2` of the card-three
subsets. -/
theorem card_powersetCard_three_filter_mem_pair {m : ℕ} {c d : Fin m} (hcd : c ≠ d) :
    (((Finset.univ : Finset (Fin m)).powersetCard 3).filter
      fun T => c ∈ T ∧ d ∈ T).card = m - 2 := by
  classical
  have himage : ((Finset.univ : Finset (Fin m)).powersetCard 3).filter
        (fun T => c ∈ T ∧ d ∈ T)
      = (({c, d} : Finset (Fin m))ᶜ).image
          (fun e => insert e ({c, d} : Finset (Fin m))) := by
    ext T
    constructor
    · intro hT
      have hTmem := (Finset.mem_filter.mp hT).1
      have hcT := (Finset.mem_filter.mp hT).2.1
      have hdT := (Finset.mem_filter.mp hT).2.2
      obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp hTmem
      have hpair : ({c, d} : Finset (Fin m)) ⊆ T := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hcT
        · rw [Finset.mem_singleton.mp ha]
          exact hdT
      have hsd : (T \ ({c, d} : Finset (Fin m))).card = 1 := by
        rw [Finset.card_sdiff_of_subset hpair, hcard, Finset.card_pair hcd]
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hsd
      have hemem : e ∈ T \ ({c, d} : Finset (Fin m)) := by
        rw [he]
        exact Finset.mem_singleton_self e
      have heT : e ∈ T := (Finset.mem_sdiff.mp hemem).1
      have hepair : e ∉ ({c, d} : Finset (Fin m)) := (Finset.mem_sdiff.mp hemem).2
      refine Finset.mem_image.mpr ⟨e, Finset.mem_compl.mpr hepair, ?_⟩
      exact Finset.eq_of_subset_of_card_le (Finset.insert_subset heT hpair)
        (by rw [hcard, Finset.card_insert_of_notMem hepair, Finset.card_pair hcd])
    · intro hT
      obtain ⟨e, hemem, rfl⟩ := Finset.mem_image.mp hT
      have hepair : e ∉ ({c, d} : Finset (Fin m)) := Finset.mem_compl.mp hemem
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hepair, Finset.card_pair hcd]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self c {d})
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have hinj : Set.InjOn (fun e => insert e ({c, d} : Finset (Fin m)))
      ((({c, d} : Finset (Fin m))ᶜ : Finset (Fin m)) : Set (Fin m)) := by
    intro a ha b hb hab
    have hab' : insert a ({c, d} : Finset (Fin m)) = insert b ({c, d} : Finset (Fin m)) := hab
    have hamem : a ∈ insert b ({c, d} : Finset (Fin m)) := by
      rw [← hab']
      exact Finset.mem_insert_self a _
    rcases Finset.mem_insert.mp hamem with h | h
    · exact h
    · exact absurd h (Finset.mem_compl.mp (Finset.mem_coe.mp ha))
  rw [himage, Finset.card_image_of_injOn hinj, Finset.card_compl, Finset.card_pair hcd,
    Fintype.card_fin]

/-- **THE PAIR RESOLUTION OF A TRIPLE SUM.**  For a diagonal-free symmetric
summand, the sum over all card-three subsets of the inside pair total is
`m - 2` times the full pair total.  Each unordered pair sits in exactly `m - 2`
triples, and the diagonal contributes nothing. -/
theorem sum_powersetCard_three_pairSum {m : ℕ}
    (F : Fin m → Fin m → Matrix (Fin 3) (Fin 3) ℝ) (hdiag : ∀ c, F c c = 0) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3, ∑ c ∈ T, ∑ d ∈ T, F c d
      = (m - 2) • ∑ c : Fin m, ∑ d : Fin m, F c d := by
  classical
  have houter : ∀ (g : Fin m → Matrix (Fin 3) (Fin 3) ℝ) (T : Finset (Fin m)),
      (∑ c : Fin m, if c ∈ T then g c else 0) = ∑ c ∈ T, g c := by
    intro g T
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => ite_eq_right hx)]
    exact Finset.sum_congr rfl fun c hc => ite_eq_left hc
  have hmem : ∀ T : Finset (Fin m), ∑ c ∈ T, ∑ d ∈ T, F c d
      = ∑ c : Fin m, ∑ d : Fin m, if c ∈ T ∧ d ∈ T then F c d else 0 := by
    intro T
    have hswap : ∀ c : Fin m, (∑ d : Fin m, if c ∈ T ∧ d ∈ T then F c d else 0)
        = if c ∈ T then ∑ d ∈ T, F c d else 0 := by
      intro c
      by_cases hc : c ∈ T
      · simp only [hc, true_and, ite_true]
        exact houter (fun d => F c d) T
      · simp [hc]
    rw [Finset.sum_congr rfl fun c _ => hswap c, houter]
  calc ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3, ∑ c ∈ T, ∑ d ∈ T, F c d
      = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          ∑ c : Fin m, ∑ d : Fin m, if c ∈ T ∧ d ∈ T then F c d else 0 :=
        Finset.sum_congr rfl fun T _ => hmem T
    _ = ∑ c : Fin m, ∑ d : Fin m,
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
            if c ∈ T ∧ d ∈ T then F c d else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c : Fin m, ∑ d : Fin m,
          ((((Finset.univ : Finset (Fin m)).powersetCard 3).filter
            fun T => c ∈ T ∧ d ∈ T).card) • F c d := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const]
    _ = ∑ c : Fin m, ∑ d : Fin m, (m - 2) • F c d := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rcases eq_or_ne c d with rfl | hcd
        · rw [hdiag c, smul_zero, smul_zero]
        · rw [card_powersetCard_three_filter_mem_pair hcd]
    _ = (m - 2) • ∑ c : Fin m, ∑ d : Fin m, F c d := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun c _ => (Finset.smul_sum).symm

/-- **THE TRIPLE ADJUGATE RESOLUTION.**  Over all card-three subsets, the
adjugates of the weighted subset sums total `(m - 2)` copies of the identity:

  `sum_T adj( sum_{c in T} t_c g_c g_c' ) = (m - 2) * 1` .

The engine is `Gtz.adjugate_sum_smul_atomMatrix`: each adjugate is the halved
inside pair wedge total.  The diagonal wedge vanishes, each pair sits in
`m - 2` triples, and Parseval prices the full pair total at `2 * 1`.  The
subtraction is natural, so the statement holds at every `m`: below three atoms
the left side is empty and the right side is zero. -/
theorem sum_adjugate_weightedTriple {m : ℕ} (D : WeightedDesign m 3) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        (∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate
      = (m - 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  classical
  have hdiag : ∀ c : Fin m, (D.weight c * D.weight c) •
      atomMatrix (atomWedge (D.atom c) (D.atom c)) = 0 := by
    intro c
    have hzeroAtom : atomMatrix (0 : Fin 3 → ℝ) = 0 := by
      ext row col
      simp [atomMatrix, Matrix.vecMulVec_apply]
    rw [atomWedge_self, hzeroAtom, smul_zero]
  have hfull : (∑ c : Fin m, ∑ d : Fin m, (D.weight c * D.weight d) •
        atomMatrix (atomWedge (D.atom c) (D.atom d)))
      = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hengine := adjugate_sum_smul_atomMatrix (Finset.univ : Finset (Fin m))
      D.weight D.atom
    rw [D.isParseval, Matrix.adjugate_one] at hengine
    calc (∑ c : Fin m, ∑ d : Fin m, (D.weight c * D.weight d) •
            atomMatrix (atomWedge (D.atom c) (D.atom d)))
        = (2 : ℝ) • ((2 : ℝ)⁻¹ • ∑ c : Fin m, ∑ d : Fin m,
            (D.weight c * D.weight d) • atomMatrix (atomWedge (D.atom c) (D.atom d))) := by
          rw [smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul]
      _ = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rw [← hengine]
  have hper : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      (∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate
        = (2 : ℝ)⁻¹ • ∑ c ∈ T, ∑ d ∈ T,
            (D.weight c * D.weight d) • atomMatrix (atomWedge (D.atom c) (D.atom d)) :=
    fun T _ => adjugate_sum_smul_atomMatrix T D.weight D.atom
  rw [Finset.sum_congr rfl hper, ← Finset.smul_sum,
    sum_powersetCard_three_pairSum _ hdiag, hfull,
    ← Nat.cast_smul_eq_nsmul (R := ℝ) (m - 2)
      ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)),
    ← Nat.cast_smul_eq_nsmul (R := ℝ) (m - 2) (1 : Matrix (Fin 3) (Fin 3) ℝ),
    smul_smul, smul_smul]
  congr 1
  ring

/-- The `(6,3)` value of the triple adjugate resolution: `4` copies of the
identity, which agrees with the measurement lane. -/
theorem sum_adjugate_weightedTriple_six_three (D : WeightedDesign 6 3) :
    ∑ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        (∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate
      = (4 : ℕ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  sum_adjugate_weightedTriple D

/-- The `(5,3)` value of the triple adjugate resolution: `3` copies of the
identity, which agrees with the measurement lane. -/
theorem sum_adjugate_weightedTriple_five_three (D : WeightedDesign 5 3) :
    ∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
        (∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate
      = (3 : ℕ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  sum_adjugate_weightedTriple D

/-- The real-scalar reading of the resolution, above two atoms. -/
theorem sum_adjugate_weightedTriple_eq_smul_one {m : ℕ} (hm : 2 ≤ m)
    (D : WeightedDesign m 3) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        (∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate
      = ((m : ℝ) - 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [sum_adjugate_weightedTriple D,
    ← Nat.cast_smul_eq_nsmul (R := ℝ) (m - 2) (1 : Matrix (Fin 3) (Fin 3) ℝ),
    Nat.cast_sub hm]
  norm_num

/-! ## 8. The resolution is a positive partition, and its covering pigeonhole -/

/-- **EVERY TERM OF THE RESOLUTION IS POSITIVE SEMIDEFINITE.**  A weighted
subsum of atoms is positive semidefinite, and the adjugate keeps the cone.  So
the triple adjugates form a POSITIVE partition of `(m - 2)` identities, the way
the weighted atoms themselves partition one. -/
theorem adjugate_weightedTriple_posSemidef {m : ℕ} (D : WeightedDesign m 3)
    (T : Finset (Fin m)) :
    ((∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate).PosSemidef :=
  posSemidef_adjugate (posSemidef_weightedSubsum D T)

/-- The quadratic reading of the resolution at one probe: the triple adjugate
readings total `(m - 2)` times the probe square. -/
theorem sum_dotProduct_adjugate_weightedTriple {m : ℕ} (hm : 2 ≤ m)
    (D : WeightedDesign m 3) (u : Fin 3 → ℝ) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        u ⬝ᵥ ((∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate *ᵥ u)
      = ((m : ℝ) - 2) * (u ⬝ᵥ u) := by
  classical
  have hread : u ⬝ᵥ ((∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        (∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate) *ᵥ u)
      = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          u ⬝ᵥ ((∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate *ᵥ u) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [← hread, sum_adjugate_weightedTriple_eq_smul_one hm D, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- **THE COVERING PIGEONHOLE OF THE RESOLUTION.**  For every direction, some
card-three subset has a weighted adjugate that reads at least the average
`(m - 2) / C(m, 3)` of the direction's square.  The average is exact, so no
better constant holds at every design. -/
theorem exists_triple_adjugate_reading_ge {m : ℕ} (hm : 3 ≤ m)
    (D : WeightedDesign m 3) (u : Fin 3 → ℝ) :
    ∃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      ((m : ℝ) - 2) * (u ⬝ᵥ u) / (Nat.choose m 3 : ℝ)
        ≤ u ⬝ᵥ ((∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate *ᵥ u) := by
  classical
  have hne : ((Finset.univ : Finset (Fin m)).powersetCard 3).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hm)
  have hcardT : ((Finset.univ : Finset (Fin m)).powersetCard 3).card = Nat.choose m 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoosePos : (0 : ℝ) < (Nat.choose m 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 ≤ m)
  refine Finset.exists_le_of_sum_le hne ?_
  rw [sum_dotProduct_adjugate_weightedTriple (by omega) D u, Finset.sum_const, hcardT,
    nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (ne_of_gt hchoosePos)]

/-- **THE ONE-FIFTH COVERING AT `(6,3)`.**  At every `(6,3)` design, every
direction is read at one fifth of its square or more by some triple's weighted
adjugate.  Twenty positive semidefinite terms share four identities, and the
average term carries exactly `1/5`.

No tie, no primitivity, no heaviness.  This is a law of the whole design
space, and it is the first quantitative output of the triple adjugate
resolution. -/
theorem exists_triple_adjugate_reading_ge_sixThree (D : WeightedDesign 6 3)
    (u : Fin 3 → ℝ) :
    ∃ T : Finset (Fin 6), T.card = 3
      ∧ (u ⬝ᵥ u) / 5
        ≤ u ⬝ᵥ ((∑ c ∈ T, D.weight c • atomMatrix (D.atom c)).adjugate *ᵥ u) := by
  obtain ⟨T, hT, hread⟩ := exists_triple_adjugate_reading_ge (by norm_num) D u
  obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp hT
  refine ⟨T, hcard, le_trans (le_of_eq ?_) hread⟩
  rw [show Nat.choose 6 3 = 20 from rfl]
  push_cast
  ring

end Gtz
