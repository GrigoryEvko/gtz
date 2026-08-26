/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The corner adjugate family, pointed at the hinge

Ten corner adjugate modules carry about a hundred declarations, and an audit
found that none of them reaches a target.  The reason was structural: the tree
carried no predicate that says a corner exists, so no theorem could consume a
proof that none does.  `Gtz/Wave/CornerStratumBridge.lean` supplies that
predicate and the chain to the cell.  This module points the adjugate family at
it.

## 1. The entry the corner lane proves against

Every closing theorem of the corner lane has the same shape: it takes the corner
package and returns `False`.  `Gtz.CornerDominatorAbsurdSixThree` is that shape,
named.  `Gtz.cornerStratumClosedSixThree_of_cornerDominatorAbsurd` turns it into
the stratum entry of the chain, and
`Gtz.hingeHoldsAtSize_six_three_of_cornerAbsurd` runs it to the hinge.

The split at the wall value two is also named.  The corner lane works in two
regions, and `Gtz.cornerDominatorAbsurd_of_regions` joins them.

## 2. A DEAD ROUTE, recorded

`Gtz.corner_leverage_weight_cap` prices one inside atom:
`l_x + (1 + lam) t_x <= 2 + lam`.  It holds on the whole corner stratum and asks
for no tie.  Summing it over the three inside atoms and substituting the trace
law `sum_C l = 3 + lam` cancels the leverage total and leaves the inside weight
total alone:

  `(1 + lam) (t_x + t_y + t_z) <= 3 + 2 lam`

**THIS SUMMED BOUND IS VACUOUS.**  The three weights are positive and the design
weights total one, so the inside weight total is at most one, and the left side
is then at most `1 + lam`, which is below `3 + 2 lam` at every nonnegative scale.
`Gtz.corner_inside_weight_total_cap_of_weightSimplex` proves the same inequality
from the weight simplex ALONE, with no corner, no gap equation and no axis.  So
the summed form carries no corner information at all.

The trace law is exactly what removes it: the leverage total that the cap prices
is the same quantity the trace law pins, so the two cancel.  The content of the
cap lives in its PER-ATOM form, which is what
`Gtz.two_lt_gapScale_of_heavy_slot` already spends.  No lane should sum this cap
over the inside triple again.

## 3. What is NOT claimed

Nothing in this module closes the corner.  It makes the corner closable: a proof
of `Gtz.CornerDominatorAbsurdSixThree` now buys the cell rather than one theorem
that nothing uses.  The weight-boundary object `Gtz.cornerFloor_obstruction`
carries weights `(1/2, 0, 0, 1/6, 1/6, 1/6)` and gap scale `5/3`, and any
certificate that holds there is too weak.
-/
import Gtz.Wave.CornerStratumBridge
import Gtz.Wave.CornerAdjugateWeightCap
import Gtz.Wave.CornerLambdaTwo

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The shape the corner lane proves -/

/-- **THE CORNER ENTRY, IN THE LANE'S OWN SHAPE.**  Every closing theorem of the
corner lane takes the corner package and returns `False`.  This predicate is that
shape.  It is equivalent to the stratum entry
`Gtz.CornerStratumClosedSixThree`, and it is the form a corner proof is written
in. -/
def CornerDominatorAbsurdSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ∀ (C : Finset (Fin 6)) (lam : ℝ) (u : Fin 3 → ℝ),
      C.card = 3 → Dominates D C → u ⬝ᵥ u = 1 → 0 < lam →
      subsetSum D C - 1 = lam • atomMatrix u → False

/-- The corner lane's shape gives the chain's stratum entry. -/
theorem cornerStratumClosedSixThree_of_cornerDominatorAbsurd
    (habsurd : CornerDominatorAbsurdSixThree) : CornerStratumClosedSixThree := by
  intro D htie hprimitive hheavy hcorner
  obtain ⟨C, lam, u, hcard, hdom, hunit, hpos, hgap⟩ := hcorner
  exact absurd (habsurd D htie hprimitive hheavy C lam u hcard hdom hunit hpos hgap)
    not_false

/-- The chain's stratum entry gives the corner lane's shape.  The two are the
same statement. -/
theorem cornerDominatorAbsurd_of_cornerStratumClosedSixThree
    (hclosed : CornerStratumClosedSixThree) : CornerDominatorAbsurdSixThree := by
  intro D htie hprimitive hheavy C lam u hcard hdom hunit hpos hgap
  exact (isPrimitiveDesign_iff_not_hasParallelPair D).mp hprimitive
    (hclosed D htie hprimitive hheavy ⟨C, lam, u, hcard, hdom, hunit, hpos, hgap⟩)

/-- **THE HINGE FROM THE CORNER LANE'S OWN SHAPE.**  A proof that no corner
dominator survives, written the way the corner lane writes one, now runs to the
hinge at `(6,3)` and from there to the cell. -/
theorem hingeHoldsAtSize_six_three_of_cornerAbsurd
    (habsurd : CornerDominatorAbsurdSixThree)
    (hanchored : AnchoredStratumClosedSixThree)
    (hgeneric : GenericStratumClosedSixThree) :
    HingeHoldsAtSize 6 3 :=
  hingeHoldsAtSize_six_three_of_strata
    (cornerStratumClosedSixThree_of_cornerDominatorAbsurd habsurd) hanchored hgeneric

/-- **THE CELL FROM THE CORNER LANE'S OWN SHAPE.** -/
theorem gtzWeighted_six_three_of_cornerAbsurd
    (habsurd : CornerDominatorAbsurdSixThree)
    (hanchored : AnchoredStratumClosedSixThree)
    (hgeneric : GenericStratumClosedSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_hinge
    (hingeHoldsAtSize_six_three_of_cornerAbsurd habsurd hanchored hgeneric)

/-! ## 2. The split at the wall value two -/

/-- The corner region above the wall value two. -/
def CornerDominatorAbsurdAboveTwo : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ∀ (C : Finset (Fin 6)) (lam : ℝ) (u : Fin 3 → ℝ),
      C.card = 3 → Dominates D C → u ⬝ᵥ u = 1 → 2 < lam →
      subsetSum D C - 1 = lam • atomMatrix u → False

/-- The corner region at or below the wall value two.  The scale is still
strictly positive, because a zero scale makes the atom sum the identity. -/
def CornerDominatorAbsurdAtMostTwo : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ∀ (C : Finset (Fin 6)) (lam : ℝ) (u : Fin 3 → ℝ),
      C.card = 3 → Dominates D C → u ⬝ᵥ u = 1 → 0 < lam → lam ≤ 2 →
      subsetSum D C - 1 = lam • atomMatrix u → False

/-- **THE TWO REGIONS JOIN.**  The corner lane may close the wall value two from
either side independently. -/
theorem cornerDominatorAbsurd_of_regions
    (habove : CornerDominatorAbsurdAboveTwo) (hbelow : CornerDominatorAbsurdAtMostTwo) :
    CornerDominatorAbsurdSixThree := by
  intro D htie hprimitive hheavy C lam u hcard hdom hunit hpos hgap
  rcases le_or_gt lam 2 with hle | hgt
  · exact hbelow D htie hprimitive hheavy C lam u hcard hdom hunit hpos hle hgap
  · exact habove D htie hprimitive hheavy C lam u hcard hdom hunit hgt hgap

/-! ## 3. The inside weight total of a corner -/

/-- **THE INSIDE WEIGHT TOTAL OF A CORNER, AND WHY IT IS NOTHING.**  Summing the
one-atom leverage and weight cap over the three inside atoms and substituting the
trace law leaves a bound on the inside weight total alone.

The derivation is correct and the bound is true.  It is also VACUOUS:
`Gtz.corner_inside_weight_total_cap_of_weightSimplex` proves the same inequality
from the weight simplex alone.  This declaration exists to record the route as
dead, not to supply a tool. -/
theorem corner_inside_weight_total_cap (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u) :
    (1 + lam) * (D.weight x + D.weight y + D.weight z) ≤ 3 + 2 * lam := by
  classical
  have hsetY : ({y, x, z} : Finset (Fin m)) = ({x, y, z} : Finset (Fin m)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hsetZ : ({z, x, y} : Finset (Fin m)) = ({x, y, z} : Finset (Fin m)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have capX := corner_leverage_weight_cap D hxy hxz hyz hlam hunit hgap
  have capY := corner_leverage_weight_cap D hxy.symm hyz hxz hlam hunit
    (by rw [hsetY]; exact hgap)
  have capZ := corner_leverage_weight_cap D hxz.symm hyz.symm hxy hlam hunit
    (by rw [hsetZ]; exact hgap)
  have hcard : ({x, y, z} : Finset (Fin m)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have htrace := corner_sum_leverage D ({x, y, z} : Finset (Fin m)) hcard hunit hgap
  have hexpand : ∑ a ∈ ({x, y, z} : Finset (Fin m)), leverageOf (D.atom a)
      = leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) := by
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [hexpand] at htrace
  have hlx : D.atom x ⬝ᵥ D.atom x = leverageOf (D.atom x) := (leverageOf_eq_dotProduct _).symm
  have hly : D.atom y ⬝ᵥ D.atom y = leverageOf (D.atom y) := (leverageOf_eq_dotProduct _).symm
  have hlz : D.atom z ⬝ᵥ D.atom z = leverageOf (D.atom z) := (leverageOf_eq_dotProduct _).symm
  rw [hlx] at capX
  rw [hly] at capY
  rw [hlz] at capZ
  nlinarith [capX, capY, capZ, htrace]

/-- **THE INSIDE WEIGHT TOTAL AT A CORNER DOMINATOR.**  The bound above, read at
the predicate the chain consumes. -/
theorem exists_inside_weight_total_cap_of_hasCornerDominator (D : WeightedDesign m 3)
    (hcorner : HasCornerDominator D) :
    ∃ (x y z : Fin m) (lam : ℝ), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ 0 < lam
      ∧ (1 + lam) * (D.weight x + D.weight y + D.weight z) ≤ 3 + 2 * lam := by
  classical
  obtain ⟨C, lam, u, hcard, hdom, hunit, hpos, hgap⟩ := hcorner
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard
  subst hset
  exact ⟨x, y, z, lam, hxy, hxz, hyz, hpos,
    corner_inside_weight_total_cap D hxy hxz hyz hpos.le hunit hgap⟩

/-- **THE SUMMED CAP IS THE WEIGHT SIMPLEX.**  The same inequality, with no
corner, no gap equation, no axis and no trace law.  The three weights are
positive and the design weights total one, so the inside weight total is at most
one, and the left side is then at most `1 + lam`.

This is the measurement that kills the summed route.  Compare
`Gtz.corner_inside_weight_total_cap`, which spends two corner laws to reach the
same place. -/
theorem corner_inside_weight_total_cap_of_weightSimplex (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam) * (D.weight x + D.weight y + D.weight z) ≤ 3 + 2 * lam := by
  classical
  have hsub : ({x, y, z} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  have hpartial : ∑ a ∈ ({x, y, z} : Finset (Fin m)), D.weight a
      ≤ ∑ a ∈ Finset.univ, D.weight a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun label _ _ => (D.weight_pos label).le
  have hexpand : ∑ a ∈ ({x, y, z} : Finset (Fin m)), D.weight a
      = D.weight x + D.weight y + D.weight z := by
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [hexpand, D.weight_sum_one] at hpartial
  nlinarith [hpartial, hlam]

/-! ## 4. The wall value two, read at the chain's predicate -/

/-- **THE WALL TEST AT A CORNER DOMINATOR.**  The gap scale of a corner dominator
clears two exactly when the inside leverage total clears five.  This is
`Gtz.two_lt_gapScale_iff_five_lt_sum_leverage`, read at the predicate. -/
theorem exists_wall_test_of_hasCornerDominator (D : WeightedDesign m 3)
    (hcorner : HasCornerDominator D) :
    ∃ (C : Finset (Fin m)) (lam : ℝ), C.card = 3 ∧ 0 < lam ∧ Dominates D C
      ∧ (2 < lam ↔ 5 < ∑ a ∈ C, leverageOf (D.atom a)) := by
  obtain ⟨C, lam, u, hcard, hdom, hunit, hpos, hgap⟩ := hcorner
  exact ⟨C, lam, hcard, hpos, hdom,
    two_lt_gapScale_iff_five_lt_sum_leverage D C hcard hunit hgap⟩

end Gtz
