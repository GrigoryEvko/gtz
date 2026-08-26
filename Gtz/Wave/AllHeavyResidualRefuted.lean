/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.AllHeavyWedgeCollapse
import Gtz.Wave.CorankStratumCollapse
import Gtz.Wave.CorankOneRigidity
import Gtz.Wave.RankTwoTieClassification
import Gtz.Design.DiamondLeverage

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The all-heavy hinge residual is FALSE, and the repair that carries the cell floor

`Gtz.AllHeavyHingeResidual` (Gtz/Wave/AllHeavyWedgeCollapse.lean:492) is a CLOSED
proposition.  It carries no cell guard.  It quantifies over every rank and over
every size of at least two.  This file refutes it.  It also records the three
vacuous consumers, and it lands the repair.

## The refutation

The `(5,3)` diamond `M(K4 - e)` is the witness.  Three landed theorems do the
whole work:

* `Gtz.diamondDesign_isTie` — the diamond is a boundary system
* `Gtz.diamondDesign_allHeavy` — every leverage is STRICTLY above one, and the
  residual asks only for the weak floor
* `Gtz.not_hasParallelPair_diamondDesign` — no two atoms are parallel.

`Gtz.not_allHeavyHingeResidual` puts the three together.

## What the refutation costs the registry

Three theorems in Gtz/Wave/AllHeavyWedgeCollapse.lean consume the residual, and
all three are VACUOUS:

* `Gtz.hasParallelPair_of_isTie_of_allHeavyHingeResidual` (:499)
* `Gtz.subThresholdBandHinge_of_allHeavyHingeResidual` (:516)
* `Gtz.thresholdCellHingeRankFourAndUp_of_allHeavyHingeResidual` (:529).

The last two produce `Skeleton.obligationSubThresholdBandHinge` and
`Skeleton.obligationThresholdCellHingeRankFourAndUp`.  Two of the seven registry
obligations lost a producer.  The tree keeps the three theorems, because a
removal deletes the record of the dead route.

## The repair, and why the diamond is outside it

The consolidation dropped the cell floor that both obligations carry.  Each of
the two obligations asks only for cells with `2 * rank <= size`.  The residual
asks for every cell with `2 <= size`.  The excess is what the diamond kills,
because `2 * 3 = 6` and the diamond has size five.

`Gtz.AllHeavyHingeResidualAboveFloor` carries the floor again, and this file
proves both obligation shapes from it.  The threshold cell clears the floor at
every rank of at least three, because `2 * rank <= rank * (rank + 1) / 2` holds
there.  `Gtz.diamondDesign_separates_allHeavyHingeResiduals` records the
separation.

The repair is NOT proved here.  `Skeleton.Obligations` records for each of the
two obligations that no refutation row in the census is at a cell with
`2 * rank <= size`.

## How strong the repair is

The repair is NOT a small residue.  Its `(6,3)` instance is the campaign's
central open conjecture.  The floor holds there, because `2 * 3 = 6`.  The
instance says that every all-heavy `(6,3)` boundary system carries a parallel
pair.  The all-heavy restriction is FREE at that cell, because
`Gtz.hingeHoldsAtSize_six_three_of_allHeavy_of_strata` discharges the light
branch on its own.  Section 4 lands the implication.

The all-heavy hypothesis is FREE at every cell where the predecessor cell is
granted, and both obligations grant it.  `Gtz.leverage_one_le_of_isTie` makes
every atom of a boundary system heavy from the predecessor alone.  So the repair
is EQUIVALENT to the hinge at every cell at or above the floor, and
`Gtz.allHeavyHingeResidualAboveFloor_iff_hingeAboveFloor` records that.  The
repair is not a residue of the two obligations.  It is the whole of both.

Two landed arrows carry it onward.  `Gtz.HingeHoldsAtSize 6 3` gives
`Gtz.GtzWeightedAll 3`, and it gives `Gtz.OnPathRegistryConjunction`.  Each arrow
is in `Gtz.onPathRegistryCollapse`.  A lane that aims at this repair aims at all
of rank three, and no lane must read the repair as a shortcut.

The floor is calibrated at rank two, and the calibration is exact.
`Gtz.hingeHoldsAtSize_rank_two` is a THEOREM for every size of at least four,
which is exactly the rank-two floor `2 * 2 = 4`.  Below that floor the rank-two
hinge is FALSE, by `Gtz.not_hingeHoldsAtSize_succ_rank'` at `(3,2)`.  So at rank
two the floor is the exact line between the true region and the false region.
-/

namespace Gtz

/-! ## 1. The refutation -/

/-- **THE ALL-HEAVY HINGE RESIDUAL IS FALSE.**  The `(5,3)` diamond is an
all-heavy boundary system with no parallel pair.  The residual carries no cell
guard, so it includes that cell.

The residual takes `rank` before `size`, so the instantiation is `3 5`. -/
theorem not_allHeavyHingeResidual : ¬ AllHeavyHingeResidual := fun hresidual =>
  not_hasParallelPair_diamondDesign
    (hresidual 3 5 (by norm_num) diamondDesign
      (fun label => (diamondDesign_allHeavy label).le) diamondDesign_isTie)

/-! ## 2. The repair, with the cell floor that both obligations carry -/

/-- **THE ALL-HEAVY HINGE RESIDUAL ABOVE THE NAIMARK FLOOR.**  The same statement
as `Gtz.AllHeavyHingeResidual`, with the two guards that both general-rank hinge
obligations already carry: a rank of at least one, and the cell floor
`2 * rank <= size`.  The `(5,3)` diamond is outside this region, because five is
less than six. -/
def AllHeavyHingeResidualAboveFloor : Prop :=
  ∀ rank size : ℕ, 1 ≤ rank → 2 * rank ≤ size → ∀ design : WeightedDesign size rank,
    (∀ label : Fin size, 1 ≤ leverageOf (design.atom label)) →
      IsTie design → HasParallelPair design

/-- The repair is weaker than the refuted proposition.  The two guards give
`2 <= size`, which is the guard of the refuted proposition. -/
theorem allHeavyHingeResidualAboveFloor_of_allHeavyHingeResidual
    (hresidual : AllHeavyHingeResidual) : AllHeavyHingeResidualAboveFloor :=
  fun rank size _hrank hfloor design hall htie =>
    hresidual rank size (by omega) design hall htie

/-- **THE HINGE, FROM THE REPAIRED RESIDUAL.**  The light branch goes to the
predecessor cell exactly as before.  The rank floor and the cell floor give the
size floor that the light branch asks for. -/
theorem hasParallelPair_of_isTie_of_allHeavyHingeResidualAboveFloor
    (hresidual : AllHeavyHingeResidualAboveFloor) {size rank : ℕ} (hrank : 1 ≤ rank)
    (hfloor : 2 * rank ≤ size) (hpredecessor : GtzWeighted (size - 1) rank)
    (design : WeightedDesign size rank) (htie : IsTie design) : HasParallelPair design := by
  have hsize : 2 ≤ size := by omega
  by_cases hall : ∀ label : Fin size, 1 ≤ leverageOf (design.atom label)
  · exact hresidual rank size hrank hfloor design hall htie
  · obtain ⟨lightLabel, hlabel⟩ : ∃ lightLabel : Fin size,
        leverageOf (design.atom lightLabel) < 1 := by
      by_contra hnone
      refine hall fun label => ?_
      by_contra hlt
      exact hnone ⟨label, not_le.mp hlt⟩
    exact hinge_of_predecessor_on_strictlyLightBranch hsize hpredecessor design
      ⟨lightLabel, hlabel⟩ htie

/-- **THE SUB-THRESHOLD BAND HINGE, FROM THE REPAIRED RESIDUAL.**  The obligation
carries the cell floor itself, so the repair adds no work to the producer. -/
theorem subThresholdBandHinge_of_allHeavyHingeResidualAboveFloor
    (hresidual : AllHeavyHingeResidualAboveFloor) :
    ∀ rank : ℕ, 3 ≤ rank →
      ∀ size : ℕ, 2 * rank ≤ size → size < rank * (rank + 1) / 2 →
        GtzWeighted (size - 1) rank →
          ∀ design : WeightedDesign size rank, IsTie design → HasParallelPair design := by
  intro rank hrank size hlow _hhigh hpredecessor design htie
  exact hasParallelPair_of_isTie_of_allHeavyHingeResidualAboveFloor hresidual (by omega)
    hlow hpredecessor design htie

/-- **THE THRESHOLD CELL CLEARS THE FLOOR FROM RANK THREE.**  The cell size
`rank * (rank + 1) / 2` is at least `2 * rank` exactly when `3 <= rank`. -/
theorem two_mul_le_thresholdCell (rank : ℕ) (hrank : 3 ≤ rank) :
    2 * rank ≤ rank * (rank + 1) / 2 := by
  refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
  calc 2 * rank * 2 = rank * 4 := by ring
    _ ≤ rank * (rank + 1) := Nat.mul_le_mul (le_refl rank) (by omega)

/-- **THE THRESHOLD CELL HINGE AT RANK FOUR AND UP, FROM THE REPAIRED
RESIDUAL.**  Written exactly as
`Skeleton.obligationThresholdCellHingeRankFourAndUp` carries it. -/
theorem thresholdCellHingeRankFourAndUp_of_allHeavyHingeResidualAboveFloor
    (hresidual : AllHeavyHingeResidualAboveFloor) :
    ∀ rank : ℕ, 4 ≤ rank →
      GtzWeighted (rank * (rank + 1) / 2 - 1) rank →
        ∀ design : WeightedDesign (rank * (rank + 1) / 2) rank,
          IsTie design → HasParallelPair design := by
  intro rank hrank hpredecessor design htie
  exact hasParallelPair_of_isTie_of_allHeavyHingeResidualAboveFloor hresidual (by omega)
    (two_mul_le_thresholdCell rank (by omega)) hpredecessor design htie

/-! ## 3. The separation -/

/-- **THE DISCRIMINATOR.**  The one witness that kills `Gtz.AllHeavyHingeResidual`
gives NO information about `Gtz.AllHeavyHingeResidualAboveFloor`.  The diamond is
an all-heavy boundary system with no parallel pair, and its size five is below
the rank-three floor six. -/
theorem diamondDesign_separates_allHeavyHingeResiduals :
    ¬ AllHeavyHingeResidual
      ∧ (∀ label : Fin 5, 1 ≤ leverageOf (diamondDesign.atom label))
      ∧ IsTie diamondDesign
      ∧ ¬ HasParallelPair diamondDesign
      ∧ 5 < 2 * 3 :=
  ⟨not_allHeavyHingeResidual, fun label => (diamondDesign_allHeavy label).le,
    diamondDesign_isTie, not_hasParallelPair_diamondDesign, by norm_num⟩

/-! ## 4. How strong the repair is -/

/-- **THE REPAIR IMPLIES THE WHOLE RANK-THREE HINGE AT SIZE SIX.**  The floor
`2 * 3 <= 6` holds at the `(6,3)` cell, so the repair applies there.  What it
gives is the all-heavy branch, and
`Gtz.hingeHoldsAtSize_six_three_of_allHeavy_of_strata` discharges the light
branch without any hypothesis.  `Gtz.AllHeavy` is the STRICT floor and the repair
asks only for the weak floor, so the strict form feeds the repair directly.

This is the map correction.  `Gtz.HingeHoldsAtSize 6 3` is the campaign's central
open conjecture, and `Gtz.onPathRegistryCollapse` sends it to
`Gtz.GtzWeightedAll 3` and to `Gtz.OnPathRegistryConjunction`.  The repair is at
least as strong as all of rank three.  It is NOT a shortcut for any lane. -/
theorem hingeHoldsAtSize_six_three_of_allHeavyHingeResidualAboveFloor
    (hresidual : AllHeavyHingeResidualAboveFloor) : HingeHoldsAtSize 6 3 :=
  hingeHoldsAtSize_six_three_of_allHeavy_of_strata fun design hall htie =>
    hresidual 3 6 (by norm_num) (by norm_num) design (fun label => (hall label).le) htie

/-- **THE REPAIR IMPLIES ALL OF WEIGHTED RANK THREE.**  One more step through the
landed collapse. -/
theorem gtzWeightedAll_three_of_allHeavyHingeResidualAboveFloor
    (hresidual : AllHeavyHingeResidualAboveFloor) : GtzWeightedAll 3 :=
  onPathRegistryCollapse.2.2.2.2.2
    (hingeHoldsAtSize_six_three_of_allHeavyHingeResidualAboveFloor hresidual)

/-- **THE REPAIR IMPLIES THE FIVE ON-PATH OBLIGATIONS.** -/
theorem onPathRegistryConjunction_of_allHeavyHingeResidualAboveFloor
    (hresidual : AllHeavyHingeResidualAboveFloor) : OnPathRegistryConjunction :=
  onPathRegistryCollapse.2.2.2.2.1
    (hingeHoldsAtSize_six_three_of_allHeavyHingeResidualAboveFloor hresidual)

/-- **THE REPAIR IS THE FULL HINGE ABOVE THE FLOOR, CELL BY CELL.**  The all-heavy
hypothesis costs NOTHING once the predecessor cell is granted, because
`Gtz.leverage_one_le_of_isTie` makes every atom of a boundary system heavy from
the predecessor alone.  Both obligations grant the predecessor already. -/
theorem hingeHoldsAtSize_of_allHeavyHingeResidualAboveFloor
    (hresidual : AllHeavyHingeResidualAboveFloor) {size rank : ℕ} (hrank : 1 ≤ rank)
    (hfloor : 2 * rank ≤ size) (hpredecessor : GtzWeighted (size - 1) rank) :
    HingeHoldsAtSize size rank := fun design htie =>
  hasParallelPair_of_isTie_of_allHeavyHingeResidualAboveFloor hresidual hrank hfloor
    hpredecessor design htie

/-- **AND THE HINGE ABOVE THE FLOOR GIVES THE REPAIR BACK.**  This direction needs
no predecessor, because it only drops a hypothesis. -/
theorem allHeavyHingeResidualAboveFloor_of_hingeAboveFloor
    (hhinge : ∀ rank size : ℕ, 1 ≤ rank → 2 * rank ≤ size → HingeHoldsAtSize size rank) :
    AllHeavyHingeResidualAboveFloor :=
  fun rank size hrank hfloor design _hall htie => hhinge rank size hrank hfloor design htie

/-- **THE EXACT STRENGTH OF THE REPAIR.**  Granted the predecessor at every cell at
or above the floor, the repair is EQUIVALENT to the hinge at every such cell.  It
is not a residue of the two obligations.  It is the whole of both of them, and at
`(6,3)` it is the campaign's central open conjecture. -/
theorem allHeavyHingeResidualAboveFloor_iff_hingeAboveFloor
    (hpredecessor : ∀ rank size : ℕ, 1 ≤ rank → 2 * rank ≤ size →
      GtzWeighted (size - 1) rank) :
    AllHeavyHingeResidualAboveFloor ↔
      ∀ rank size : ℕ, 1 ≤ rank → 2 * rank ≤ size → HingeHoldsAtSize size rank :=
  ⟨fun hresidual rank size hrank hfloor =>
      hingeHoldsAtSize_of_allHeavyHingeResidualAboveFloor hresidual hrank hfloor
        (hpredecessor rank size hrank hfloor),
    allHeavyHingeResidualAboveFloor_of_hingeAboveFloor⟩

/-- **THE REPAIR IS A THEOREM AT RANK ONE.**  At rank one every atom is a scalar,
so any two atoms are proportional.  The floor `2 * 1 <= size` gives the two labels
that the conclusion asks for, and no other hypothesis is used. -/
theorem hasParallelPair_rankOne {size : ℕ} (hsize : 2 ≤ size)
    (design : WeightedDesign size 1) : HasParallelPair design := by
  have hzero : (0 : ℕ) < size := by omega
  have hone : (1 : ℕ) < size := by omega
  set first : Fin size := ⟨0, hzero⟩ with hfirst
  set second : Fin size := ⟨1, hone⟩ with hsecond
  have hne : first ≠ second := by
    simp only [hfirst, hsecond, ne_eq, Fin.mk.injEq]
    omega
  by_cases hval : design.atom first 0 = 0
  · refine ⟨second, first, 0, hne.symm, ?_⟩
    funext index
    have hindex : index = 0 := Subsingleton.elim _ _
    rw [hindex]
    simpa using hval
  · refine ⟨first, second, design.atom second 0 / design.atom first 0, hne, ?_⟩
    funext index
    have hindex : index = 0 := Subsingleton.elim _ _
    rw [hindex]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

/-- **THE REPAIR IS A THEOREM AT RANK TWO**, at every size the floor admits.  The
all-heavy hypothesis is not used, because `Gtz.hingeHoldsAtSize_rank_two` needs
only the boundary system.  The rank-two floor `2 * 2 = 4` is exactly the size
floor that theorem carries. -/
theorem hasParallelPair_rankTwo {size : ℕ} (hfloor : 2 * 2 ≤ size)
    (design : WeightedDesign size 2) (htie : IsTie design) : HasParallelPair design :=
  hingeHoldsAtSize_rank_two size (by omega) design htie

/-- **WHAT IS LEFT OF THE REPAIR.**  Rank one and rank two are closed
unconditionally.  Every open instance of `Gtz.AllHeavyHingeResidualAboveFloor` has
rank at least three, and its smallest cell is `(6,3)`, which is the campaign's
central open conjecture. -/
theorem allHeavyHingeResidualAboveFloor_of_rankThreeAndUp
    (hresidual : ∀ rank size : ℕ, 3 ≤ rank → 2 * rank ≤ size →
      ∀ design : WeightedDesign size rank,
        (∀ label : Fin size, 1 ≤ leverageOf (design.atom label)) →
          IsTie design → HasParallelPair design) :
    AllHeavyHingeResidualAboveFloor := by
  intro rank size hrank hfloor design hall htie
  match rank, hrank, hfloor with
  | 1, _, hfloor => exact hasParallelPair_rankOne (by omega) design
  | 2, _, hfloor => exact hasParallelPair_rankTwo hfloor design htie
  | (n + 3), _, hfloor => exact hresidual (n + 3) size (by omega) hfloor design hall htie

/-- **THE RANK-TWO CALIBRATION OF THE FLOOR.**  At rank two the floor is exactly
the line between the true region and the false region of the hinge.  Above the
floor the hinge is a THEOREM at every size.  At the corank-one cell `(3,2)`,
which sits one below the floor, the hinge is FALSE.

This is why the floor is the correct repair and not an arbitrary guard. -/
theorem rankTwo_floor_is_exact :
    (∀ size : ℕ, 2 * 2 ≤ size → HingeHoldsAtSize size 2) ∧ ¬ HingeHoldsAtSize 3 2 :=
  ⟨fun size hsize => hingeHoldsAtSize_rank_two size (by omega),
    not_hingeHoldsAtSize_succ_rank' (rank := 2) (by norm_num)⟩

end Gtz
