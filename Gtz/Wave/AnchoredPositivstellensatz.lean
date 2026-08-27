/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The anchored package is a CLOSED system, and its certificate obstruction

`Gtz.AnchoredPackageEmptySixThree` is the residual of the anchored lane, and
`Gtz.gtzWeighted_six_three_of_anchoredPackageEmpty` takes it to the cell.  This
module reads that residual as a semialgebraic system and settles which shape of
Positivstellensatz certificate can prove it.

## 1. The target has ONE strict generator, and the relaxation is exact

`Gtz.ClosedAnchoredPackageSixThree` is the anchored package with `0 < weight c`
replaced by `0 <= weight c`.  Nothing else changes.  All-heaviness stays strict,
primitivity stays strict, and the twenty refusals stay as they are.

`Gtz.anchoredPackageEmptySixThree_iff_weightVanishes` is an EQUIVALENCE:

  `AnchoredPackageEmptySixThree` holds exactly when every closed anchored package
  carries a weight equal to zero.

So the target is equivalent to a statement about a system with no strict
inequality on the weights at all.

## 2. THE CLOSED SYSTEM IS INHABITED, AND THE WITNESS IS ALREADY IN THE TREE

`Gtz.cornerFloorPackage` is a closed anchored package.  Its data is the landed
weight-boundary witness of `Gtz.cornerFloor_obstruction`, with the blind label
`0`, the live pair `1` and `2`, and the axis `![0, 1, 0]`.  Three lines of exact
arithmetic supply the anchor clauses:

* `Gtz.cornerFloorBlindAxis_unit`
* `Gtz.cornerFloor_blindReading`
* `Gtz.cornerFloor_anchor`, where the `rootTen` entries of the two live atom
  matrices cancel and leave a rational matrix.

Every other clause is a landed theorem of `Gtz.Wave.CornerLambdaTwo`.

`Gtz.closedAnchoredPackageSixThree_inhabited` is the consequence.  A closed basic
semialgebraic set that is inhabited has NO emptiness certificate of any kind.
This kills the whole Putinar half and the whole Schmuedgen half of the
Positivstellensatz for the anchored package, at EVERY degree, for every weight
class, polynomial or not.

## 3. WHICH GENERATOR A STENGLE CERTIFICATE MUST USE

What survives is the strict Stengle form.  Its multiplicative monoid part is a
product of the strict generators, and that product must vanish at every point of
the closed system.  At `Gtz.cornerFloorPackage` the strict generators split:

* every leverage excess is positive (`Gtz.cornerFloor_allHeavy`)
* every pair of atoms is not parallel (`Gtz.cornerFloor_not_parallel`)
* the weights of the blind label and of the three outside labels are positive
  (`Gtz.cornerFloorPackage_weight_pos_of_not_live`)
* the weights of the TWO LIVE LABELS are exactly zero.

`Gtz.stengleWeightSupport_meets_live` is the consequence: the weight support of
the monoid part must contain a live label.  A certificate that multiplies by the
blind weight, or by an outside weight, or by any leverage excess, or by any pair
separation, is vacuous at the witness.

`Gtz.anchoredPackageEmpty_of_liveWeightVanishes` gives the sharpened target the
obstruction points at:

  at every closed anchored package, one of the two LIVE weights is zero.

## Where the field enters

An ordered field is necessary for a Positivstellensatz identity.  Such an
identity cannot be stated over the complex numbers.  So a certificate of this
class is real-only by construction, and a separate complex fence is not
necessary.  This is the reason the
method was chosen: `Gtz.complexHingeSixDesign` and `Gtz.cornerDesign` refute the
conjecture over the complex numbers, and every currency the campaign has spent so
far turned out to be Parseval read at some vector, which is field-blind.

## Measured

[MEASURED 2026-08-27.  ALL arithmetic in Julia `BigFloat` at 256 bits, about 77
decimal digits, from the first operation to the last.  No `Float64` at any step.
Domination is decided by the three elementary symmetric functions of the gap, and
never by a floating determinant alone.

THE CHART.  A `(6,3)` anchored configuration has an exact normal form.  Put the
axis at `e3`.  Then the blind atom is `(p, 0)`, the live atoms are `(b u, a)` and
`(-a u, b)` with `a^2 + b^2 = 1`, and the outside atoms carry the Parseval residue
`R = 1 - t_x G_x - t_y G_y - t_z G_z`.  In this chart

  `leverageOf g_x = |p|^2`,  `leverageOf g_y + leverageOf g_z - 1 = |u|^2`,
  the bracket `[x y z] = p ^ u`,  the transverse direction `g_y x g_z = u^perp`,

and the triple `{x, y, z}` dominates exactly when
`(|p|^2 - 1)(|u|^2 - 1) >= (p . u)^2`.  All-heaviness at the live pair is exactly
`|u|^2 > 1`.

THE PARAMETER COUNT IS TWELVE, NOT ELEVEN.  An earlier lane record gave eleven
free parameters.  The docstring of `Gtz.Wave.AnchoredStratumAttack` records
twelve, with this derivation.  The ambient
space has 27 coordinates, 18 for the atoms, 6 for the weights and 3 for the axis.
The twelve defining equations are Parseval (6), the weight sum (1), the unit axis
(1), the blind reading (1) and the anchor (3).  The Jacobian of those twelve
equations at an all-heavy dominating anchored point has singular values
`6.52, 5.79, 2.98, 2.04, 2.01, 2.00, 1.81, 1.37, 1.07, 1.02, 0.85, 0.52`, so its
rank is twelve.  The solution manifold has dimension 15, and the `O(3)` gauge
removes three.  Twelve remain.

THE WITNESS SITS IN THE CHART.  `Gtz.cornerFloorPackage` has chart coordinates
`p = (sqrt 3 / 3, 2 / sqrt 3)`, `u = (sqrt 2, 0)`, `a = 4/5`, `b = 3/5` and
weights `(1/2, 0, 0, 1/6, 1/6, 1/6)`.  The chart returns the landed leverages
`5/3`, `34/25` and `41/25`, the wedge `|u|^2 = 2`, and a domination slack of
`2.6e-77`, which is zero at the working precision.  Of the twenty triples, none
dominates strictly and five dominate weakly: `{0,1,2}`, `{0,3,4}`, `{0,3,5}`,
`{0,4,5}` and `{3,4,5}`.  The largest of the twenty smallest gap eigenvalues is
`3.4e-77`.

WHICH WEIGHTS CARRY THE EMPTINESS.  Minimise `max_T lambda_min(S_T - 1)` over the
chart, under a leverage cap of 50 that blocks the erasure trap, with a weight
floor `tau = 1/100` placed on different label subsets.  The minimum is

  no floor, `1e-10` everywhere       `1.16e-10`
  the LIVE PAIR only                 `2.43e-3`
  the blind label only               `9.70e-11`
  the outside labels only            `1.12e-10`
  all six labels                     `6.90e-3`

The minimum collapses to the level of the residual floor exactly when the live
pair is free, and it stays at the order of `tau` when the live pair is floored.
A floor on the blind label alone, or on the three outside labels alone, buys
nothing.  Under the live-pair floor the minimum runs `9.9e-3`, `2.4e-3`, `1.3e-3`
and `1.4e-4` at `tau = 1e-1`, `1e-2`, `1e-3` and `1e-4`, so it is of the order of
`tau` and it degenerates linearly.

THE ESCAPE IS THE WITNESS FAMILY.  At each of the three collapsed cases the
minimiser has the two live weights at the floor, every other weight above `0.07`,
every leverage between `1.3` and `9.3`, and the SAME five weakly dominating
triples as `Gtz.cornerFloorPackage`.  So the escape is bounded, it is not the
erasure trap, and it is a positive-dimensional family through the witness.

THE ESCAPE IS A RIGID `(4,3)` TIE.  Five independent seeds, with no live-pair
floor.  At every one of the five the two live weights go to the residual floor,
and the FOUR triples of the blind label and the three outside labels all dominate
weakly.  The leverages differ from seed to seed, so the family is positive
dimensional, and its combinatorics do not change.  Each member is a rigid `(4,3)`
tie padded by the two weightless live atoms, which is the shape that the
docstring of `Gtz.cornerFloor_obstruction` records for its own witness.

ONE LIVE WEIGHT IS ENOUGH TO BLOCK THE FAMILY.  At `tau = 1/100`, with the other
five weights free at `1e-10`, the minimum is `1.35e-3` with only `t_y` floored,
`2.42e-3` with only `t_z` floored, and `9.09e-3` with both floored.  All three
stay at the order of `tau`.  The four atoms of the rigid tie carry the whole
weight, so the family has NO member with one live weight positive.

A minimisation gives an UPPER bound on a minimum.  These numbers are evidence
about where the emptiness lives, and they are not a proof of it.  An earlier and
weaker search of the one-sided case returned `1.01e-4`, which is a hundred times
under `tau`.  A stronger search replaced it with `1.35e-3`, so the low reading was
search noise and not a one-sided escape.  The inhabitation of the closed system is
not a measurement: it is exact, and it is Part 2.]
-/
import Gtz.Wave.AnchoredStratumAttack
import Gtz.Wave.CornerLambdaTwo
import Gtz.LinAlg.RankOneForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

/-! ## 1. The anchored package with the weights relaxed to nonnegative -/

/-- **THE ANCHORED PACKAGE AS A CLOSED SYSTEM.**  Every clause of
`Gtz.AnchoredPackageEmptySixThree`, with one change: the weights are only
NONNEGATIVE.

All-heaviness stays strict, primitivity stays strict, and the twenty refusals of
the tie stay as they are.  The single relaxed clause is `0 < weight c`, which is
the `weight_pos` field of `Gtz.WeightedDesign`. -/
structure ClosedAnchoredPackageSixThree where
  /-- The six atoms. -/
  atom : Fin 6 → (Fin 3 → ℝ)
  /-- The six weights. -/
  weight : Fin 6 → ℝ
  /-- The null direction of the dominating triple. -/
  axis : Fin 3 → ℝ
  /-- The label the axis is blind to. -/
  blind : Fin 6
  /-- The first live label of the anchored pair. -/
  liveFirst : Fin 6
  /-- The second live label of the anchored pair. -/
  liveSecond : Fin 6
  /-- THE RELAXED CLAUSE.  The weights are nonnegative, not positive. -/
  weight_nonneg : ∀ c, 0 ≤ weight c
  /-- The weights sum to one. -/
  weight_sum_one : ∑ c, weight c = 1
  /-- The weighted atoms resolve the identity. -/
  isParseval : ∑ c, weight c • atomMatrix (atom c) = 1
  /-- Every atom has leverage above one. -/
  allHeavy : ∀ c, 1 < leverageOf (atom c)
  /-- No two atoms are parallel. -/
  primitive : ∀ (keptLabel dropLabel : Fin 6) (ratio : ℝ),
    keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel
  /-- No triple dominates strictly. -/
  noStrictDominator : ∀ T : Finset (Fin 6), T.card = 3 →
    ¬ ((∑ c ∈ T, atomMatrix (atom c)) - 1).PosDef
  /-- The blind label differs from the first live label. -/
  blind_ne_first : blind ≠ liveFirst
  /-- The blind label differs from the second live label. -/
  blind_ne_second : blind ≠ liveSecond
  /-- The two live labels differ. -/
  live_ne : liveFirst ≠ liveSecond
  /-- The anchored triple dominates weakly. -/
  dominates : ((∑ c ∈ ({blind, liveFirst, liveSecond} : Finset (Fin 6)),
    atomMatrix (atom c)) - 1).PosSemidef
  /-- The axis is a unit vector. -/
  axis_unit : axis ⬝ᵥ axis = 1
  /-- The blind atom reads the axis as zero. -/
  blind_reading : atom blind ⬝ᵥ axis = 0
  /-- The live pair anchors the axis. -/
  anchor : (atomMatrix (atom liveFirst) + atomMatrix (atom liveSecond)) *ᵥ axis = axis

/-- The label set of the anchored triple has three elements. -/
theorem ClosedAnchoredPackageSixThree.triple_card
    (P : ClosedAnchoredPackageSixThree) :
    ({P.blind, P.liveFirst, P.liveSecond} : Finset (Fin 6)).card = 3 :=
  Finset.card_eq_three.mpr
    ⟨P.blind, P.liveFirst, P.liveSecond, P.blind_ne_first, P.blind_ne_second, P.live_ne, rfl⟩

/-! ## 2. The relaxation is exact -/

/-- **A VANISHING WEIGHT AT EVERY CLOSED PACKAGE GIVES THE EMPTINESS.**  A real
design carries strictly positive weights, so it cannot supply a closed package
with a vanishing weight. -/
theorem anchoredPackageEmpty_of_weightVanishes
    (hvanish : ∀ P : ClosedAnchoredPackageSixThree, ∃ c, P.weight c = 0) :
    AnchoredPackageEmptySixThree := by
  intro D htie hprimitive hheavy x y z w hxy hxz hyz hdominates hunit hax hanchor
  obtain ⟨c, hc⟩ := hvanish
    { atom := D.atom, weight := D.weight, axis := w, blind := x, liveFirst := y,
      liveSecond := z,
      weight_nonneg := fun c => (D.weight_pos c).le,
      weight_sum_one := D.weight_sum_one,
      isParseval := D.isParseval,
      allHeavy := hheavy,
      primitive := hprimitive,
      noStrictDominator := fun T hcard => htie.2 T hcard,
      blind_ne_first := hxy, blind_ne_second := hxz, live_ne := hyz,
      dominates := hdominates,
      axis_unit := hunit, blind_reading := hax, anchor := hanchor }
  exact absurd hc (ne_of_gt (D.weight_pos c))

/-- **A VANISHING LIVE WEIGHT AT EVERY CLOSED PACKAGE GIVES THE EMPTINESS.**  The
sharpened form, which asks for the vanishing at one of the two LIVE labels.  The
measured escape family satisfies exactly this. -/
theorem anchoredPackageEmpty_of_liveWeightVanishes
    (hvanish : ∀ P : ClosedAnchoredPackageSixThree,
      P.weight P.liveFirst = 0 ∨ P.weight P.liveSecond = 0) :
    AnchoredPackageEmptySixThree :=
  anchoredPackageEmpty_of_weightVanishes fun P =>
    (hvanish P).elim (fun h => ⟨P.liveFirst, h⟩) fun h => ⟨P.liveSecond, h⟩

/-- **THE EMPTINESS GIVES A VANISHING WEIGHT AT EVERY CLOSED PACKAGE.**  A closed
package with every weight nonzero is a design, and the emptiness refuses it. -/
theorem weightVanishes_of_anchoredPackageEmpty
    (hempty : AnchoredPackageEmptySixThree) (P : ClosedAnchoredPackageSixThree) :
    ∃ c, P.weight c = 0 := by
  by_contra hno
  push Not at hno
  have hpos : ∀ c, 0 < P.weight c := fun c =>
    lt_of_le_of_ne (P.weight_nonneg c) (Ne.symm (hno c))
  let D : WeightedDesign 6 3 :=
    { atom := P.atom, weight := P.weight, weight_pos := hpos,
      weight_sum_one := P.weight_sum_one, isParseval := P.isParseval }
  have htie : IsTie D :=
    ⟨⟨{P.blind, P.liveFirst, P.liveSecond}, P.triple_card, P.dominates⟩,
      fun T hcard => P.noStrictDominator T hcard⟩
  exact hempty D htie P.primitive P.allHeavy P.blind P.liveFirst P.liveSecond P.axis
    P.blind_ne_first P.blind_ne_second P.live_ne P.dominates P.axis_unit P.blind_reading
    P.anchor

/-- **THE TARGET IS A CLOSED STATEMENT.**  `Gtz.AnchoredPackageEmptySixThree` is
EQUIVALENT to a sentence about a system with no strict clause on the weights.

Every strict inequality of the target sits in the single word `weight_pos`.  This
is the presentation a Positivstellensatz certificate has to work with. -/
theorem anchoredPackageEmptySixThree_iff_weightVanishes :
    AnchoredPackageEmptySixThree ↔ ∀ P : ClosedAnchoredPackageSixThree, ∃ c, P.weight c = 0 :=
  ⟨fun hempty P => weightVanishes_of_anchoredPackageEmpty hempty P,
    anchoredPackageEmpty_of_weightVanishes⟩

/-! ## 3. The closed system is inhabited -/

/-- The axis of the anchored package that the weight-boundary witness carries. -/
noncomputable def cornerFloorBlindAxis : Fin 3 → ℝ := ![0, 1, 0]

/-- The axis of the witness package is a unit vector. -/
theorem cornerFloorBlindAxis_unit :
    cornerFloorBlindAxis ⬝ᵥ cornerFloorBlindAxis = 1 := by
  simp [cornerFloorBlindAxis, dotProduct, Fin.sum_univ_three]

/-- The blind atom of the witness reads the axis as zero. -/
theorem cornerFloor_blindReading : cornerFloorAtom 0 ⬝ᵥ cornerFloorBlindAxis = 0 := by
  simp [cornerFloorAtom, cornerFloorBlindAxis, dotProduct, Fin.sum_univ_three]

/-- **THE ANCHOR CLAUSE AT THE WITNESS.**  The two zero-weight atoms anchor the
axis.  The `rootTen` entries of the two live atom matrices cancel, and the sum is
the rational matrix `!![8/5, 0, 4/5; 0, 1, 0; 4/5, 0, 2/5]`. -/
theorem cornerFloor_anchor :
    (atomMatrix (cornerFloorAtom 1) + atomMatrix (cornerFloorAtom 2)) *ᵥ cornerFloorBlindAxis
      = cornerFloorBlindAxis := by
  rw [cornerFloorAtom_matrix_one, cornerFloorAtom_matrix_two]
  funext i
  fin_cases i <;>
    simp [cornerFloorBlindAxis, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.add_apply] <;>
    ring

/-- The anchored triple of the witness dominates weakly.  Its gap is a positive
multiple of an atom matrix, by `Gtz.cornerFloor_corner`. -/
theorem cornerFloor_dominates_triple :
    ((∑ c ∈ ({0, 1, 2} : Finset (Fin 6)), atomMatrix (cornerFloorAtom c)) - 1).PosSemidef := by
  have hgap : ((∑ c ∈ ({0, 1, 2} : Finset (Fin 6)), atomMatrix (cornerFloorAtom c)) - 1)
      = cornerFloorScale • atomMatrix cornerFloorAxis := cornerFloor_corner
  rw [hgap]
  exact posSemidef_smul_atomMatrix cornerFloorScale_pos.le _

/-- **THE WEIGHT-BOUNDARY WITNESS IS A CLOSED ANCHORED PACKAGE.**  The blind label
is `0`, the live pair is `1` and `2`, and the axis is `![0, 1, 0]`.  The live pair
is EXACTLY the pair of labels whose weight is zero. -/
noncomputable def cornerFloorPackage : ClosedAnchoredPackageSixThree where
  atom := cornerFloorAtom
  weight := cornerFloorWeight
  axis := cornerFloorBlindAxis
  blind := 0
  liveFirst := 1
  liveSecond := 2
  weight_nonneg := cornerFloorWeight_nonneg
  weight_sum_one := cornerFloorWeight_sum_one
  isParseval := cornerFloor_isParseval
  allHeavy := cornerFloor_allHeavy
  primitive := fun keptLabel dropLabel ratio hne =>
    cornerFloor_not_parallel keptLabel dropLabel hne ratio
  noStrictDominator := fun T hcard => cornerFloor_not_posDef T hcard
  blind_ne_first := by decide
  blind_ne_second := by decide
  live_ne := by decide
  dominates := cornerFloor_dominates_triple
  axis_unit := cornerFloorBlindAxis_unit
  blind_reading := cornerFloor_blindReading
  anchor := cornerFloor_anchor

/-- **THE CLOSED SYSTEM IS INHABITED.**  A closed basic semialgebraic set that is
inhabited has NO emptiness certificate of any kind.

This kills every Putinar certificate and every Schmuedgen certificate for
`Gtz.AnchoredPackageEmptySixThree`, at EVERY degree.  Such a certificate is an
identity `-1 = sos + (nonnegative combination of the closed generators) + ideal`.
At a point of the closed system every generator is nonnegative and every ideal
member is zero, so the identity reads `-1 >= 0`. -/
theorem closedAnchoredPackageSixThree_inhabited :
    Nonempty ClosedAnchoredPackageSixThree :=
  ⟨cornerFloorPackage⟩

/-! ## 4. Which strict generator a Stengle certificate must use -/

/-- The two live weights of the witness package are zero. -/
theorem cornerFloorPackage_liveWeight_eq_zero :
    cornerFloorPackage.weight cornerFloorPackage.liveFirst = 0 ∧
      cornerFloorPackage.weight cornerFloorPackage.liveSecond = 0 :=
  ⟨cornerFloorWeight_one, cornerFloorWeight_two⟩

/-- Every OTHER weight of the witness package is positive.  The blind label
carries `1/2` and the three outside labels carry `1/6` each. -/
theorem cornerFloorPackage_weight_pos_of_not_live (c : Fin 6) (hone : c ≠ 1) (htwo : c ≠ 2) :
    0 < cornerFloorPackage.weight c := by
  show 0 < cornerFloorWeight c
  fin_cases c <;> simp_all [cornerFloorWeight]

/-- Every leverage excess of the witness package is positive.  So no leverage
generator can be the vanishing factor of a Stengle monoid. -/
theorem cornerFloorPackage_leverageExcess_pos (c : Fin 6) :
    0 < leverageOf (cornerFloorPackage.atom c) - 1 :=
  sub_pos.mpr (cornerFloor_allHeavy c)

/-- Every pair of atoms of the witness package is not parallel.  So no primitivity
generator can be the vanishing factor of a Stengle monoid. -/
theorem cornerFloorPackage_not_parallel (c d : Fin 6) (hcd : c ≠ d) (ratio : ℝ) :
    cornerFloorPackage.atom d ≠ ratio • cornerFloorPackage.atom c :=
  cornerFloor_not_parallel c d hcd ratio

/-- **THE WEIGHT SUPPORT OF A STENGLE MONOID.**  A Stengle certificate for the
emptiness of the strict system carries a multiplicative monoid factor built from
the strict generators.  That factor vanishes at every point of the closed system.
The weight labels it uses form a support with this property. -/
def IsStengleWeightSupportSixThree (support : Finset (Fin 6)) : Prop :=
  ∀ P : ClosedAnchoredPackageSixThree, ∃ c ∈ support, P.weight c = 0

/-- **THE SUPPORT MUST MEET THE LIVE PAIR.**  At the witness package the only
vanishing weights sit at the two LIVE labels of its anchored pair.  So a
certificate that multiplies by the blind weight, or by an outside weight, is
vacuous there.

Together with `Gtz.cornerFloorPackage_leverageExcess_pos` and
`Gtz.cornerFloorPackage_not_parallel` this says the monoid factor cannot come from
all-heaviness or from primitivity either.  The live weights carry the whole
certificate. -/
theorem stengleWeightSupport_meets_live {support : Finset (Fin 6)}
    (hsupport : IsStengleWeightSupportSixThree support) :
    (1 : Fin 6) ∈ support ∨ (2 : Fin 6) ∈ support := by
  obtain ⟨c, hmem, hzero⟩ := hsupport cornerFloorPackage
  by_contra hno
  push Not at hno
  obtain ⟨hone, htwo⟩ := hno
  have hpos := cornerFloorPackage_weight_pos_of_not_live c (by rintro rfl; exact hone hmem)
    (by rintro rfl; exact htwo hmem)
  exact absurd hzero (ne_of_gt hpos)

/-- **NO SUPPORT AVOIDING THE LIVE PAIR WORKS.**  The blind label and the three
outside labels together are not a Stengle weight support. -/
theorem not_isStengleWeightSupport_of_avoids_live {support : Finset (Fin 6)}
    (hone : (1 : Fin 6) ∉ support) (htwo : (2 : Fin 6) ∉ support) :
    ¬ IsStengleWeightSupportSixThree support := fun hsupport =>
  (stengleWeightSupport_meets_live hsupport).elim (fun h => hone h) fun h => htwo h

end Gtz
