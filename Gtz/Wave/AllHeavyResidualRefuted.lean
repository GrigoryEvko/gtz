/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.AllHeavyWedgeCollapse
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

end Gtz
