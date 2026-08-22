/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Reduction.SplitTransfer
import Gtz.Reduction.HingeFunnel
import Gtz.Quantitative.ValueLaneBandExclusion
import Gtz.Quantitative.SpreadFloorRegionSevenThree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The compact shell asks for more than it uses

`Gtz.gtzWeightedRankThree_of_compactBranches` splits a design four ways: a light
atom, an exactly parallel pair, the near-parallel corner, the dust branch, and
the compact region.  The first two branches are discharged.  The other three are
obligations.

Read the proof body.  Both OPEN branches are reached inside the positive side of
`by_cases hallHeavy : AllHeavy D`, and the dust branch is reached inside
`HasSpreadAtLeast D spread` as well.  Neither obligation records that.  So the
shell accepts strictly weaker hypotheses at no cost, and this module takes them.

The near-parallel weakening is a guard.  The dust weakening is larger: it drops
the light designs and the near-parallel designs from the obligation together.

`Gtz.DustDropCertificate` cannot be weakened in place.  It is shared with the
qualitative shell `Gtz.gtzWeighted_of_branches`, which reaches its dust branch
with no heaviness in scope, and two landed equivalences read it at full
strength.  So the weak form is a NEW definition, and it is rank three only,
because `Gtz.HasSpreadAtLeast` is stated at rank three.

Part 4 is the payoff, and it is not bookkeeping.  The right endpoint of the
spread window is FALSE for the strong obligation and TRUE for the weak one.
`Gtz.spread_le_four_fifths_of_hasSpreadAtLeast_sixThree` carries a positive
leverage hypothesis, which is not free — a design with a vanishing atom satisfies
the spread predicate well past four fifths.  All-heaviness discharges it.  The
weakening is what REPAIRS the endpoint.
-/

namespace Gtz

open Matrix Finset

/-! ## Part 1 — the two weakened obligations -/

/-- **The near-parallel corner, guarded by heaviness.**  The compact shell
reaches this branch only at an all-heavy design, so the guard is free. -/
def NearParallelCertificateHeavy (size : ℕ) (spread : ℝ) : Prop :=
  ∀ D : WeightedDesign size 3, AllHeavy D →
    ¬ HasSpreadAtLeast D spread → ¬ HasParallelPair D →
    ∃ C : Finset (Fin size), C.card = 3 ∧ Dominates D C

/-- **The dust branch, guarded by heaviness AND by spread.**  This is the larger
weakening: the obligation no longer speaks about light designs, and it no longer
speaks about near-parallel designs either.

It is a new definition rather than a weakening in place, because
`Gtz.DustDropCertificate` is shared with the qualitative shell, which has no
heaviness in scope. -/
def DustDropCertificateFlooredSpread (size : ℕ) (spread weightFloor : ℝ) : Prop :=
  ∀ D : WeightedDesign size 3, AllHeavy D → HasSpreadAtLeast D spread →
    ¬ HasWeightFloor D weightFloor →
    ∃ C : Finset (Fin size), C.card = 3 ∧ Dominates D C

/-! ## Part 2 — the strong obligations still supply the weak ones -/

/-- A near-parallel certificate supplies its guarded form. -/
theorem nearParallelCertificateHeavy_of_nearParallelCertificate {size : ℕ} {spread : ℝ}
    (hstrong : NearParallelCertificate size spread) :
    NearParallelCertificateHeavy size spread :=
  fun D _ hspread hpair => hstrong D hspread hpair

/-- A dust certificate supplies its guarded form. -/
theorem dustDropCertificateFlooredSpread_of_dustDropCertificate {size : ℕ}
    {spread weightFloor : ℝ} (hstrong : DustDropCertificate size 3 weightFloor) :
    DustDropCertificateFlooredSpread size spread weightFloor :=
  fun D _ _ hfloor =>
    hstrong D ((hasDustAtom_iff_not_hasWeightFloor D weightFloor).mpr hfloor)

/-! ## Part 3 — the shell, on the weaker obligations -/

/-- **THE COMPACT INDUCTION STEP, ON THE GUARDED OBLIGATIONS.**  The branch
structure is the one `Gtz.gtzWeightedRankThree_of_compactBranches` already uses.
Both open branches are reached with heaviness in hand, and the dust branch with
spread in hand as well, so the guards cost nothing. -/
theorem gtzWeightedRankThree_of_compactBranchesHeavy {baseSize : ℕ} {spread weightFloor : ℝ}
    (hbaseSizePos : 1 ≤ baseSize) (hrecursive : GtzWeighted baseSize 3)
    (hnearParallel : NearParallelCertificateHeavy (baseSize + 1) spread)
    (hdust : DustDropCertificateFlooredSpread (baseSize + 1) spread weightFloor)
    (hregion : FlooredSpreadDominationCertificate (baseSize + 1) spread weightFloor) :
    GtzWeighted (baseSize + 1) 3 := by
  classical
  intro D
  by_cases hallHeavy : AllHeavy D
  · by_cases hspreadAtLeast : HasSpreadAtLeast D spread
    · by_cases hweightFloor : HasWeightFloor D weightFloor
      · exact hregion D ⟨hallHeavy, hspreadAtLeast, hweightFloor⟩
      · exact hdust D hallHeavy hspreadAtLeast hweightFloor
    · by_cases hparallelPair : HasParallelPair D
      · obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ := hparallelPair
        exact dominating_of_parallel_pair D hrecursive hdistinct hparallel
      · exact hnearParallel D hallHeavy hspreadAtLeast hparallelPair
  · obtain ⟨lightLabel, hlightLabel⟩ := not_forall.mp hallHeavy
    exact dominating_of_light_atom D hbaseSizePos hrecursive lightLabel (not_lt.mp hlightLabel)

/-- **The compact step to size six, on the guarded obligations.** -/
theorem gtzWeightedSix_of_compactBranchesHeavy {spread weightFloor : ℝ}
    (hnearParallel : NearParallelCertificateHeavy 6 spread)
    (hdust : DustDropCertificateFlooredSpread 6 spread weightFloor)
    (hcovering : FlooredSpreadCovering spread weightFloor) :
    GtzWeighted 6 3 :=
  gtzWeightedRankThree_of_compactBranchesHeavy (by norm_num)
    (gtzWeighted_corank_two 3 (by norm_num)) hnearParallel hdust
    (flooredSpreadDominationCertificate_six_of_flooredSpreadCovering hcovering)

/-! ## Part 4 — the two endpoints of the spread window

Outside `(0, 4/5]` the near-parallel obligation says nothing or says everything.
The right endpoint is the one that needs the weakening.
-/

/-- **THE LEFT ENDPOINT.**  At a nonpositive spread every design already meets
the spread predicate, so the obligation is vacuous. -/
theorem nearParallelCertificateHeavy_of_spread_nonpos {size : ℕ} {spread : ℝ}
    (hspread : spread ≤ 0) : NearParallelCertificateHeavy size spread :=
  fun D _ hnotSpread _ =>
    absurd (hasSpreadAtLeast_mono hspread (hasSpreadAtLeast_zero D)) hnotSpread

/-- **THE RIGHT ENDPOINT, AND THE WEAKENING IS WHAT MAKES IT TRUE.**  Past the
Welch ceiling no all-heavy design meets the spread predicate, so the guarded
obligation is all of rank three on the heavy stratum.

The strong obligation admits no such statement.  Its designs need not be heavy,
and `Gtz.spread_le_four_fifths_of_hasSpreadAtLeast_sixThree` needs positive
leverages, which a design with a vanishing atom does not supply. -/
theorem nearParallelCertificateHeavy_six_iff_gtzWeightedHeavy_of_four_fifths_lt
    {spread : ℝ} (hspread : 4 / 5 < spread) :
    NearParallelCertificateHeavy 6 spread ↔ GtzWeightedHeavy 6 3 := by
  constructor
  · intro hcertificate D hheavy
    by_cases hparallelPair : HasParallelPair D
    · exact dominating_of_hasParallelPair_sixThree D hparallelPair
    · refine hcertificate D hheavy ?_ hparallelPair
      intro hspreadAtLeast
      have hleveragePos : ∀ atomIndex : Fin 6, 0 < leverageOf (D.atom atomIndex) :=
        fun atomIndex => lt_trans zero_lt_one (hheavy atomIndex)
      exact absurd
        (spread_le_four_fifths_of_hasSpreadAtLeast_sixThree D hleveragePos hspreadAtLeast)
        (not_le.mpr hspread)
  · intro hheavyGtz D hallHeavy _ _
    exact hheavyGtz D hallHeavy

end Gtz
