/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.PivotFourDominatingTriples
import Gtz.Ties.RankTwoTripleGapSplit
import Gtz.Ties.FiveThreeRankTwoDescent
import Gtz.Wave.ThirdOrderSelector

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The rank-two tie structure closes the two `(5,2)` residuals

`Gtz/Ties/RankTwoTripleGapSplit.lean` reduced `Gtz.FiveTwoTieTripleGapRegular`
to two named rank-two residuals. This module closes the two residuals. The
three-class law of `Gtz/Wave/PivotFourDominatingTriples.lean` carries almost
all of the load. One brick is new here: the per-atom leverage law.

## The new brick

At every rank-two tie, every atom `c` obeys one exact equation:

    2 * l_c * T = 1 + T

Here `T` is the weight of the parallel class of `c`. The proof splits the
landed master row at `c` into a class part and a cross part. The cross part
vanishes, because every cross-class pair gap form is zero
(`Gtz.pairGapForm_eq_zero_of_parallelClass_ne`). The class part collapses
through Lagrange, because a class pair has a zero bracket. The vanished class
defect then removes the class mass from the equation.

Two consequences follow at every size. Each atom of a rank-two tie has a
leverage STRICTLY above one, because a class weight is below one. And two
parallel atoms of a rank-two tie have the SAME leverage.

## The residual closures, and the harvest

* `Gtz.fiveTwoTieAllHeavy_holds` — RESIDUAL ONE CLOSES. Every atom of a
  `(5,2)` tie is heavy.
* `Gtz.crossPairGapFlatFiveTwo_holds` — RESIDUAL TWO CLOSES. Every
  non-parallel pair of a `(5,2)` tie has a vanished pair gap form.
* `Gtz.fiveTwoTieTripleGapRegular_holds` — the `(5,2)` regularity target is a
  THEOREM. Every triple of a `(5,2)` tie has a nonsingular gap.
* `Gtz.no_pairAnchor_of_isTie_fiveThree_unconditional` — NO `(5,3)` tie
  carries a pair anchor. No hypothesis remains.
* `Gtz.closedPackage_zero_pattern` — **THE ONE-ZERO STRATUM OF THE CLOSED
  ANCHORED PACKAGES CLOSES, UNCONDITIONALLY.** Every closed anchored `(6,3)`
  package has all weights positive, or a live weight at zero.
* `Gtz.supportLawFiveThree_holds` — **THE `(5,3)` SUPPORT LAW IS A THEOREM.**
  At a primitive `(5,3)` tie, every independent triple dominates. The pair
  family closes strictly (`Gtz.pairGapMinor_pos_of_isTie_fiveThree`), and the
  co-minor family closes with equality
  (`Gtz.fiveThree_gapDet_eq_zero_of_isTie`).

The two boundary-exclusion theorems of `Gtz/Wave/ThirdOrderSelector.lean` each
lose their regularity hypothesis. The sliver and collar residuals stay open
there, and they are the full remaining content of those two statements.

[MEASURED 2026-08-27, exact sympy, the split equilateral `(5,2)` tie with
class weights `(1/6, 1/6 | 1/9, 2/9 | 1/3)`: Parseval, the five master rows,
the sign law, cross flatness, the three vanished class defects, the per-atom
law `2 l T = 1 + T` at all five atoms, and the row-split identity of the Lean
proof all check exactly.]
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — cross flatness in bracket form, at every size -/

/-- A nonzero bracket separates the two parallel classes. -/
theorem parallelClass_ne_of_pairBracket_ne_zero (D : WeightedDesign m 2)
    {leftLabel rightLabel : Fin m}
    (hbracket : pairBracket D leftLabel rightLabel ≠ 0) :
    rankTwoParallelClass D leftLabel ≠ rankTwoParallelClass D rightLabel := by
  intro hclass
  refine hbracket ((mem_parallelClass_iff D leftLabel rightLabel).mp ?_)
  rw [hclass]
  exact self_mem_parallelClass D rightLabel

/-- **Cross flatness, in bracket form, at every size.**  At a rank-two tie,
every pair with a nonzero bracket has a vanished pair gap form.  This is the
open half of the flatness residual, and the landed three-class law supplies
it. -/
theorem pairGapForm_eq_zero_of_isTie_of_pairBracket_ne_zero (D : WeightedDesign m 2)
    (hm : 2 ≤ m) (htie : IsTie D) {leftLabel rightLabel : Fin m}
    (hbracket : pairBracket D leftLabel rightLabel ≠ 0) :
    pairGapForm D leftLabel rightLabel = 0 :=
  pairGapForm_eq_zero_of_parallelClass_ne D hm htie
    (parallelClass_ne_of_pairBracket_ne_zero D hbracket)

/-! ## Part 2 — the per-atom leverage law -/

/-- **THE PER-ATOM LEVERAGE LAW.**  At a rank-two tie, every atom obeys
`2 l T = 1 + T`, where `T` is the weight of its parallel class.  The master
row at the atom splits into a class part and a cross part.  Cross flatness
kills the cross part.  Lagrange collapses the class part, and the vanished
class defect removes the class mass. -/
theorem leverage_mul_classWeight_of_isTie_rankTwo (D : WeightedDesign m 2)
    (hm : 2 ≤ m) (htie : IsTie D) (c : Fin m) :
    2 * leverageOf (D.atom c) * classWeight D (rankTwoParallelClass D c)
      = 1 + classWeight D (rankTwoParallelClass D c) := by
  have hcX : c ∈ rankTwoParallelClass D c := self_mem_parallelClass D c
  -- the two filter pieces of the erased row
  have hclassSet : (Finset.univ.erase c).filter (· ∈ rankTwoParallelClass D c)
      = (rankTwoParallelClass D c).erase c := by
    ext d
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.mem_univ d⟩, h.2⟩⟩
  have hcrossSet : (Finset.univ.erase c).filter (· ∉ rankTwoParallelClass D c)
      = (rankTwoParallelClass D c)ᶜ := by
    ext d
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_compl]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, Finset.mem_univ d⟩, h⟩⟩
    intro hdc
    rw [hdc] at h
    exact h hcX
  -- the cross part vanishes through the landed flatness
  have hcrossZero : ∑ d ∈ (rankTwoParallelClass D c)ᶜ,
      D.weight d * pairGapForm D c d = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have hclassNe : rankTwoParallelClass D c ≠ rankTwoParallelClass D d := by
      intro hEq
      refine (Finset.mem_compl.mp hd) ?_
      rw [hEq]
      exact self_mem_parallelClass D d
    rw [pairGapForm_eq_zero_of_parallelClass_ne D hm htie hclassNe, mul_zero]
  -- the class part collapses through Lagrange
  have hclassVal : ∑ d ∈ (rankTwoParallelClass D c).erase c,
      D.weight d * pairGapForm D c d
      = (1 - leverageOf (D.atom c))
          * (classWeight D (rankTwoParallelClass D c) - D.weight c)
        - (classMass D (rankTwoParallelClass D c)
            - D.weight c * leverageOf (D.atom c)) := by
    have hterm : ∀ d ∈ (rankTwoParallelClass D c).erase c,
        D.weight d * pairGapForm D c d
          = (1 - leverageOf (D.atom c)) * D.weight d
            - D.weight d * leverageOf (D.atom d) := by
      intro d hd
      have hbr : pairBracket D c d = 0 :=
        (mem_parallelClass_iff D c d).mp (Finset.mem_of_mem_erase hd)
      rw [pairGapForm_eq_pairBracket_sq_sub, hbr]
      ring
    have hT : ∑ d ∈ (rankTwoParallelClass D c).erase c, D.weight d
        = classWeight D (rankTwoParallelClass D c) - D.weight c := by
      have := Finset.add_sum_erase (rankTwoParallelClass D c) D.weight hcX
      rw [classWeight]
      linarith
    have hM : ∑ d ∈ (rankTwoParallelClass D c).erase c,
        D.weight d * leverageOf (D.atom d)
        = classMass D (rankTwoParallelClass D c)
          - D.weight c * leverageOf (D.atom c) := by
      have := Finset.add_sum_erase (rankTwoParallelClass D c)
        (fun d => D.weight d * leverageOf (D.atom d)) hcX
      rw [classMass]
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hT, hM]
  -- assemble the split row
  have hrow := sum_erase_weight_mul_pairGapForm D c
  have hpartition := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase c)
    (· ∈ rankTwoParallelClass D c) (fun d => D.weight d * pairGapForm D c d)
  rw [hclassSet, hcrossSet, hclassVal, hcrossZero, hrow, add_zero] at hpartition
  -- the vanished class defect
  have hdefect := (card_parallelClasses_eq_three_and_classDefect_eq_zero D hm htie).2
    (rankTwoParallelClass D c) (parallelClass_mem_parallelClasses D c)
  rw [classDefect] at hdefect
  linear_combination (-2 : ℝ) * hpartition + hdefect

/-- **STRICT HEAVINESS AT EVERY RANK-TWO TIE.**  Each atom of a rank-two tie
has a leverage strictly above one.  The three-class law gives a second class,
so the class weight of the atom is below one, and the per-atom law converts
that into a strict leverage excess.  This closes the strict half that the
landed floor `Gtz.one_le_leverage_of_isTie_rankTwo` left open. -/
theorem one_lt_leverage_of_isTie_rankTwo (D : WeightedDesign m 2)
    (hm : 2 ≤ m) (htie : IsTie D) (c : Fin m) :
    1 < leverageOf (D.atom c) := by
  have hlive : ∀ label : Fin m, D.atom label 0 ≠ 0 ∨ D.atom label 1 ≠ 0 :=
    fun label => atom_coordinate_ne_zero_of_one_le_leverage D
      (one_le_leverage_of_isTie_rankTwo D hm htie label)
  have hlaw := leverage_mul_classWeight_of_isTie_rankTwo D hm htie c
  have hcX : c ∈ rankTwoParallelClass D c := self_mem_parallelClass D c
  have hTpos : 0 < classWeight D (rankTwoParallelClass D c) :=
    rankTwoClassWeight_pos D ⟨c, hcX⟩
  -- a second class exists, so some atom sits outside the class of `c`
  obtain ⟨hcard, -⟩ := card_parallelClasses_eq_three_and_classDefect_eq_zero D hm htie
  have hcardErase : ((parallelClasses D).erase (rankTwoParallelClass D c)).card = 2 := by
    rw [Finset.card_erase_of_mem (parallelClass_mem_parallelClasses D c), hcard]
  obtain ⟨otherBlock, hotherBlock⟩ :
      ∃ block, block ∈ (parallelClasses D).erase (rankTwoParallelClass D c) :=
    Finset.card_pos.mp (by rw [hcardErase]; norm_num)
  have hblockNe : otherBlock ≠ rankTwoParallelClass D c :=
    (Finset.mem_erase.mp hotherBlock).1
  have hblockMem : otherBlock ∈ parallelClasses D :=
    (Finset.mem_erase.mp hotherBlock).2
  obtain ⟨e, -, hePivot⟩ := Finset.mem_image.mp hblockMem
  have heOut : e ∉ rankTwoParallelClass D c := by
    intro heIn
    exact hblockNe (by rw [← hePivot, parallelClass_eq_of_mem D hlive heIn])
  -- the class weight stays below one
  have hTlt : classWeight D (rankTwoParallelClass D c) < 1 := by
    have hsub : rankTwoParallelClass D c ⊆ Finset.univ.erase e := by
      intro d hd
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ d⟩
      intro hde
      rw [hde] at hd
      exact heOut hd
    have hle : classWeight D (rankTwoParallelClass D c)
        ≤ ∑ d ∈ Finset.univ.erase e, D.weight d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => (D.weight_pos d).le
    have hcompl : D.weight e + ∑ d ∈ Finset.univ.erase e, D.weight d = 1 := by
      rw [Finset.add_sum_erase Finset.univ D.weight (Finset.mem_univ e)]
      exact D.weight_sum_one
    have := D.weight_pos e
    linarith
  by_contra hle
  push Not at hle
  have hprod : 0 ≤ (1 - leverageOf (D.atom c))
      * classWeight D (rankTwoParallelClass D c) :=
    mul_nonneg (by linarith) hTpos.le
  nlinarith [hlaw, hTpos, hTlt, hprod]

/-- **All-heavy at every rank-two tie**, in the tree's `Gtz.AllHeavy` shape. -/
theorem allHeavy_of_isTie_rankTwo (D : WeightedDesign m 2)
    (hm : 2 ≤ m) (htie : IsTie D) : AllHeavy D :=
  fun c => one_lt_leverage_of_isTie_rankTwo D hm htie c

/-- **Parallel atoms of a rank-two tie share their leverage.**  The two atoms
obey the per-atom law with the same class weight, and the class weight is
positive. -/
theorem leverage_eq_of_pairBracket_eq_zero_of_isTie (D : WeightedDesign m 2)
    (hm : 2 ≤ m) (htie : IsTie D) {leftLabel rightLabel : Fin m}
    (hbracket : pairBracket D leftLabel rightLabel = 0) :
    leverageOf (D.atom leftLabel) = leverageOf (D.atom rightLabel) := by
  have hlive : ∀ label : Fin m, D.atom label 0 ≠ 0 ∨ D.atom label 1 ≠ 0 :=
    fun label => atom_coordinate_ne_zero_of_one_le_leverage D
      (one_le_leverage_of_isTie_rankTwo D hm htie label)
  have hlawLeft := leverage_mul_classWeight_of_isTie_rankTwo D hm htie leftLabel
  have hlawRight := leverage_mul_classWeight_of_isTie_rankTwo D hm htie rightLabel
  have hclass : rankTwoParallelClass D rightLabel = rankTwoParallelClass D leftLabel :=
    parallelClass_eq_of_mem D hlive
      ((mem_parallelClass_iff D leftLabel rightLabel).mpr hbracket)
  rw [hclass] at hlawRight
  have hTpos : 0 < classWeight D (rankTwoParallelClass D leftLabel) :=
    rankTwoClassWeight_pos D ⟨leftLabel, self_mem_parallelClass D leftLabel⟩
  have hcancel : leverageOf (D.atom leftLabel)
      * (2 * classWeight D (rankTwoParallelClass D leftLabel))
      = leverageOf (D.atom rightLabel)
        * (2 * classWeight D (rankTwoParallelClass D leftLabel)) := by
    linarith
  exact mul_right_cancel₀ (by linarith) hcancel

/-! ## Part 3 — the two `(5,2)` residuals close -/

/-- **RESIDUAL ONE CLOSES.**  Every atom of a `(5,2)` tie is heavy. -/
theorem fiveTwoTieAllHeavy_holds : FiveTwoTieAllHeavy :=
  fun D htie => allHeavy_of_isTie_rankTwo D (by norm_num) htie

/-- **RESIDUAL TWO CLOSES.**  Every non-parallel pair of a `(5,2)` tie has a
vanished pair gap form.  The heaviness hypothesis of the residual is not
consumed: the three-class law carries the statement alone. -/
theorem crossPairGapFlatFiveTwo_holds : CrossPairGapFlatFiveTwo :=
  fun D htie _hall _a _b _hab hbracket =>
    pairGapForm_eq_zero_of_isTie_of_pairBracket_ne_zero D (by norm_num) htie hbracket

/-- **THE `(5,2)` REGULARITY TARGET IS A THEOREM.**  Every triple of a `(5,2)`
tie has a nonsingular gap.  The landed split composes the two residuals. -/
theorem fiveTwoTieTripleGapRegular_holds : FiveTwoTieTripleGapRegular :=
  fiveTwoTieTripleGapRegular_of_crossFlat_of_allHeavy
    fiveTwoTieAllHeavy_holds crossPairGapFlatFiveTwo_holds

/-- **The strict triple law at `(5,2)`.**  Every triple of a `(5,2)` tie that
is not fully parallel has a strictly POSITIVE gap determinant. -/
theorem fiveTwo_det_tripleGap_pos_of_isTie (D : WeightedDesign 5 2)
    (htie : IsTie D) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnot : ¬ (pairBracket D a b = 0 ∧ pairBracket D a c = 0
      ∧ pairBracket D b c = 0)) :
    0 < (subsetSum D ({a, b, c} : Finset (Fin 5)) - 1).det :=
  fiveTwo_det_tripleGap_pos_of_not_all_parallel crossPairGapFlatFiveTwo_holds
    D htie (fiveTwoTieAllHeavy_holds D htie) hab hac hbc hnot

/-! ## Part 4 — the `(5,3)` harvest through the sharp bridge -/

/-- **THE ANCHORED `(5,3)` KILL, UNCONDITIONAL.**  No `(5,3)` tie carries a
pair anchor.  The rank-two regularity theorem removes the last hypothesis of
the landed kill. -/
theorem no_pairAnchor_of_isTie_fiveThree_unconditional
    (D : WeightedDesign 5 3) (htie : IsTie D) {y z : Fin 5} (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) :
    (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w ≠ w :=
  no_pairAnchor_of_isTie_fiveThree fiveTwoTieTripleGapRegular_holds D htie hyz hunit

/-- **The pair family at `(5,3)`, strict and unconditional.**  At a primitive
`(5,3)` tie every pair gap minor is strictly positive. -/
theorem pairGapMinor_pos_of_isTie_fiveThree (D : WeightedDesign 5 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D) {y z : Fin 5} (hyz : y ≠ z) :
    0 < pairGapMinor (D.atom y) (D.atom z) :=
  pairGapMinor_pos_of_fiveTwoResiduals fiveTwoTieAllHeavy_holds
    crossPairGapFlatFiveTwo_holds D htie hprim hyz

/-- **The pair family `(I)₅₃` is a THEOREM.** -/
theorem pairMinorNonnegFiveThree_holds : PairMinorNonnegFiveThree :=
  pairMinorNonnegFiveThree_of_fiveTwoResiduals
    fiveTwoTieAllHeavy_holds crossPairGapFlatFiveTwo_holds

/-- **The co-minor quantity vanishes, unconditionally.**  At a `(5,3)` tie
every independent triple has a gap determinant EXACTLY zero, with no
primitivity hypothesis. -/
theorem fiveThree_gapDet_eq_zero_of_isTie (D : WeightedDesign 5 3)
    (htie : IsTie D) {x y z : Fin 5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbr : tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0) :
    (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det = 0 :=
  fiveThree_gapDet_eq_zero_of_fiveTwoResiduals fiveTwoTieAllHeavy_holds
    crossPairGapFlatFiveTwo_holds D htie hxy hxz hyz hbr

/-- **The co-minor family `(I′)₅₃` is a THEOREM.** -/
theorem coMinorNonnegFiveThree_holds : CoMinorNonnegFiveThree :=
  coMinorNonnegFiveThree_of_fiveTwoResiduals
    fiveTwoTieAllHeavy_holds crossPairGapFlatFiveTwo_holds

/-- **THE `(5,3)` SUPPORT LAW IS A THEOREM.**  At a primitive `(5,3)` tie,
every independent triple dominates.  The two minor families close through the
rank-two structure, and the landed Theorem D composes them.  The `(5,3)` cell
carries no open family statement after this point. -/
theorem supportLawFiveThree_holds : SupportLawFiveThree :=
  supportLawFiveThree_of_fiveTwoResiduals
    fiveTwoTieAllHeavy_holds crossPairGapFlatFiveTwo_holds

/-! ## Part 5 — the one-zero stratum of the closed anchored packages -/

/-- **The one-zero step, unconditional.**  A closed anchored `(6,3)` package
with a zero weight anywhere has a zero weight on the live pair. -/
theorem closedPackage_liveWeight_eq_zero_of_zero_weight_unconditional
    (P : ClosedAnchoredPackageSixThree) {e : Fin 6} (he : P.weight e = 0) :
    P.weight P.liveFirst = 0 ∨ P.weight P.liveSecond = 0 :=
  closedPackage_liveWeight_eq_zero_of_zero_weight
    fiveTwoTieTripleGapRegular_holds P he

/-- **THE ONE-ZERO STRATUM OF THE CLOSED ANCHORED PACKAGES CLOSES,
UNCONDITIONALLY.**  Every closed anchored `(6,3)` package has all weights
positive, or a live weight at zero.  The zero set of the anchored escape is
pinned to the live pair, which is exactly the shape
`Gtz.anchoredPackageEmpty_of_liveWeightVanishes` consumes.  The anchored
emptiness question now rests on the full-support packages alone. -/
theorem closedPackage_zero_pattern (P : ClosedAnchoredPackageSixThree) :
    (∀ c, 0 < P.weight c)
      ∨ P.weight P.liveFirst = 0 ∨ P.weight P.liveSecond = 0 :=
  closedPackage_zero_pattern_of_regular fiveTwoTieTripleGapRegular_holds P

/-! ## Part 6 — the boundary exclusions lose their regularity hypothesis -/

/-- **The corner boundary exclusion rests on the sliver alone.**  Near the
corner data, every closed anchored package has a live weight at zero, granted
only `Gtz.CornerSliverEmpty (1/90) 10912`. -/
theorem closedPackage_liveZero_near_cornerFloor_of_sliver
    (hsliver : CornerSliverEmpty (1 / 90) 10912)
    (Q : ClosedAnchoredPackageSixThree) {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |Q.atom c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |Q.weight c - cornerFloorWeight c| ≤ d) :
    Q.weight Q.liveFirst = 0 ∨ Q.weight Q.liveSecond = 0 :=
  closedPackage_liveZero_near_cornerFloor hsliver
    fiveTwoTieTripleGapRegular_holds Q hd0 hd90 hclose hwclose

/-- **The escape-family boundary exclusion rests on the collar and the sliver
alone.**  Near every escape member, every closed anchored package has a live
weight at zero, granted the collar and the family sliver. -/
theorem closedPackage_liveZero_near_escapeFamily_of_collar_of_sliver
    {d0 c0 : ℝ} (hcollar : EscapeCollarSixThree d0 c0)
    (hsliver : EscapeSliverEmpty d0 c0)
    (P : ClosedAnchoredPackageSixThree) (hmem : IsEscapeMember P)
    (Q : ClosedAnchoredPackageSixThree) {d : ℝ} (hd0 : 0 < d) (hdd0 : d ≤ d0)
    (hclose : ∀ c i, |Q.atom c i - P.atom c i| ≤ d)
    (hwclose : ∀ c, |Q.weight c - P.weight c| ≤ d) :
    Q.weight Q.liveFirst = 0 ∨ Q.weight Q.liveSecond = 0 :=
  closedPackage_liveZero_near_escapeFamily hcollar hsliver
    fiveTwoTieTripleGapRegular_holds P hmem Q hd0 hdd0 hclose hwclose

/-! ## Part 7 — the domination dictionary completes

The landed dictionary gives one direction: a cross-class pair of a rank-two
tie dominates.  The converse direction closes here.  A parallel pair never
dominates, at ANY rank-two design with a nonzero atom.  As a result, the
dominating pairs of a rank-two tie are EXACTLY the non-parallel pairs. -/

/-- **A parallel pair never dominates.**  The rotation of the first atom by a
right angle annihilates the two atoms of the pair and keeps a positive norm.
No tie hypothesis enters. -/
theorem not_dominates_pair_of_pairBracket_eq_zero (D : WeightedDesign m 2)
    {leftLabel rightLabel : Fin m} (hne : leftLabel ≠ rightLabel)
    (hatom : D.atom leftLabel ≠ 0)
    (hbracket : pairBracket D leftLabel rightLabel = 0) :
    ¬ Dominates D {leftLabel, rightLabel} := by
  refine not_dominates_pair_of_negativeDirection D hne
    ![-(D.atom leftLabel 1), D.atom leftLabel 0] ?_
  have hcoord : D.atom leftLabel 0 ≠ 0 ∨ D.atom leftLabel 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hatom (funext fun i => by fin_cases i <;> simp [hboth.1, hboth.2])
  have hleft : D.atom leftLabel ⬝ᵥ ![-(D.atom leftLabel 1), D.atom leftLabel 0] = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hright : D.atom rightLabel ⬝ᵥ ![-(D.atom leftLabel 1), D.atom leftLabel 0]
      = pairBracket D leftLabel rightLabel := by
    simp only [dotProduct, pairBracket, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hleft, hright, hbracket]
  have hnorm : 0 < D.atom leftLabel 1 * D.atom leftLabel 1
      + D.atom leftLabel 0 * D.atom leftLabel 0 := by
    rcases hcoord with h | h
    · nlinarith [mul_self_pos.mpr h, mul_self_nonneg (D.atom leftLabel 1)]
    · nlinarith [mul_self_pos.mpr h, mul_self_nonneg (D.atom leftLabel 0)]
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  nlinarith [hnorm]

/-- **THE DOMINATION DICTIONARY, IN BRACKET FORM.**  A pair of a rank-two tie
dominates exactly when its bracket does not vanish. -/
theorem dominates_pair_iff_pairBracket_ne_zero (D : WeightedDesign m 2)
    (hm : 2 ≤ m) (htie : IsTie D) {leftLabel rightLabel : Fin m}
    (hne : leftLabel ≠ rightLabel) :
    Dominates D {leftLabel, rightLabel} ↔ pairBracket D leftLabel rightLabel ≠ 0 := by
  constructor
  · intro hdom hbracket
    exact not_dominates_pair_of_pairBracket_eq_zero D hne
      (atom_ne_zero_of_one_lt_leverage D
        (one_lt_leverage_of_isTie_rankTwo D hm htie leftLabel))
      hbracket hdom
  · intro hbracket
    exact dominates_pair_of_parallelClass_ne D hm htie
      (parallelClass_ne_of_pairBracket_ne_zero D hbracket)

/-- **THE DOMINATION DICTIONARY, IN CLASS FORM.**  A pair of a rank-two tie
dominates exactly when its two atoms sit in different parallel classes. -/
theorem dominates_pair_iff_parallelClass_ne (D : WeightedDesign m 2)
    (hm : 2 ≤ m) (htie : IsTie D) {leftLabel rightLabel : Fin m}
    (hne : leftLabel ≠ rightLabel) :
    Dominates D {leftLabel, rightLabel}
      ↔ rankTwoParallelClass D leftLabel ≠ rankTwoParallelClass D rightLabel := by
  have hlive : ∀ label : Fin m, D.atom label 0 ≠ 0 ∨ D.atom label 1 ≠ 0 :=
    fun label => atom_coordinate_ne_zero_of_one_le_leverage D
      (one_le_leverage_of_isTie_rankTwo D hm htie label)
  rw [dominates_pair_iff_pairBracket_ne_zero D hm htie hne]
  constructor
  · exact fun hbracket => parallelClass_ne_of_pairBracket_ne_zero D hbracket
  · intro hclass hbracket
    exact hclass ((parallelClass_eq_of_mem D hlive
      ((mem_parallelClass_iff D leftLabel rightLabel).mpr hbracket)).symm)

end Gtz


