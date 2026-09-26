/-
# Class 23: the parallel wall, tie A at moved weights, and the family rule near tie A

The representative word `23` has one fully coherent edge, the edge `{0, 5}`
(`Gtz.isFullyCoherentEdge_representatives_iff`). The class-23 FAMILY is the set of the sixteen
triples that do not contain the fully coherent edge of the word. The FAMILY RULE at a design is
this statement: some dominating triple of the design has no fully coherent edge. It is the
conclusion of `Gtz.BlockedCoherentEdgeFreeDominatorOnClass` at one design. This module contains
a proof of the family rule at three types of class-23 designs.

## The parallel wall

`Gtz.coherentEdgeFreeDominator_of_parallel_of_class_twentyThree`: the family rule is true at
each class-23 design with fifteen nonzero pairings and a parallel pair. In the class `23` the
parallel pair is the fully coherent edge (`Gtz.parallel_pair_eq_coherentEdge_of_class_twentyThree`).
A design with a parallel pair has a dominating triple that does not contain the two atoms of the
pair (`Gtz.exists_dominating_not_both_of_parallel`).

## Tie A at moved weights

Tie A (`Gtz.splitTieADesign`) is a tie of the class `23`. Its atoms have the relation
`a_4 = -a_1`. The weighted Parseval identity contains the weights `t_1` and `t_4` only through
their sum. Domination is a property of the atoms only. The weights `1/6, s, 1/6, 1/6, 1/3 - s,
1/6` give a tie for each `s` in `(0, 1/3)` (`Gtz.tieAShareDesign_isTie`). The atoms, the link
word and the class of tie A do not change. At `s ≠ 1/6` the weights are not equal. The shares of
the atoms `1` and `4` change to `15 s / 7` and `15 (1/3 - s) / 7`. The family rule is true at
each of these ties by the parallel wall (`Gtz.tieAShareDesign_coherentEdgeFreeDominator`).

## The family rule near tie A, at the weight `1/6`

`Gtz.tieA_uniform_local_domination` shows that near tie A, at the weight `1/6` on each atom, some
triple dominates. Its proof selects the triple from the thirteen tight triples of tie A
(`Gtz.tieATight`), but its statement does not keep the triple.
`Gtz.tieA_uniform_local_domination_tight` keeps the triple. No tight triple contains the two
atoms of the parallel pair `{1, 4}` of tie A (`Gtz.tieATight_not_mem_coherentEdge`). Near tie A
some family triple dominates (`Gtz.tieA_uniform_local_familyRule`). Off the chart point of tie A,
the gap matrix of this triple is positive definite.
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Wave.SplitTieDesignsABD
import Gtz.Reduction.TieLocalTheorem

namespace Gtz

open Matrix

/-! ## 1. The class-23 family rule on the parallel wall -/

/-- Each subset of `Fin 6` with three elements is `{first, second, third}` for some
`first < second < third`. -/
private theorem exists_sorted_of_card_eq_three : ∀ C : Finset (Fin 6), C.card = 3 →
    ∃ first second third : Fin 6, first < second ∧ second < third ∧ C = {first, second, third} := by
  decide

/-- **THE CLASS-23 FAMILY RULE IS TRUE ON THE PARALLEL WALL.**  At a class-23 design with fifteen
nonzero pairings and a parallel pair, some dominating triple has no fully coherent edge.  This is
the conclusion of `Gtz.BlockedCoherentEdgeFreeDominatorOnClass` at the design.  The parallel pair
is the fully coherent edge.  A dominating triple does not contain the two atoms of a parallel
pair. -/
theorem coherentEdgeFreeDominator_of_parallel_of_class_twentyThree (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) (hclass : InLinkClass 23 D)
    {x y : Fin 6} (hxy : x ≠ y) {r : ℝ} (hpar : D.atom y = r • D.atom x) :
    ∃ first second third : Fin 6, first < second ∧ second < third
      ∧ Dominates D ({first, second, third} : Finset (Fin 6))
      ∧ ¬ (∀ other : Fin 6, other ≠ first → other ≠ second →
          tripleParity D first second other = 1)
      ∧ ¬ (∀ other : Fin 6, other ≠ first → other ≠ third →
          tripleParity D first third other = 1)
      ∧ ¬ (∀ other : Fin 6, other ≠ second → other ≠ third →
          tripleParity D second third other = 1) := by
  obtain ⟨relabel, hword⟩ := hclass
  obtain ⟨C, hcard, hdom, hnot⟩ := exists_dominating_not_both_of_parallel D hxy hpar
  obtain ⟨first, second, third, hfs, hst, rfl⟩ := exists_sorted_of_card_eq_three C hcard
  have hpair := parallel_pair_eq_coherentEdge_of_class_twentyThree D hnonzero relabel hword hxy hpar
  have hedge : ∀ u v : Fin 6, u ≠ v →
      (∀ other : Fin 6, other ≠ u → other ≠ v → tripleParity D u v other = 1) →
      ({u, v} : Finset (Fin 6)) = {x, y} := by
    intro u v huv hall
    have hfc := isFullyCoherentEdge_linkWordOf_of_tripleParity D huv hall
    have hrep : IsFullyCoherentEdge 23 (relabel.symm u) (relabel.symm v) := by
      rw [← hword, linkWordOf_relabelDesign,
        isFullyCoherentEdge_relabelLinkWord (linkWordOf_lt D), Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hfc
    rw [hpair]
    rcases (isFullyCoherentEdge_representatives_iff _ _).2.2.2.1.mp hrep with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hu, ← hv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [← hu, ← hv, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Finset.pair_comm]
  have hsub : ∀ u v : Fin 6, u ∈ ({first, second, third} : Finset (Fin 6)) →
      v ∈ ({first, second, third} : Finset (Fin 6)) → u ≠ v →
      ¬ (∀ other : Fin 6, other ≠ u → other ≠ v → tripleParity D u v other = 1) := by
    intro u v hu hv huv hall
    have hset := hedge u v huv hall
    have hx : x ∈ ({u, v} : Finset (Fin 6)) := by rw [hset]; simp
    have hy : y ∈ ({u, v} : Finset (Fin 6)) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    apply hnot
    constructor
    · rcases hx with h | h <;> rw [h] <;> assumption
    · rcases hy with h | h <;> rw [h] <;> assumption
  refine ⟨first, second, third, hfs, hst, hdom, ?_, ?_, ?_⟩
  · exact hsub first second (by simp) (by simp) (ne_of_lt hfs)
  · exact hsub first third (by simp) (by simp) (ne_of_lt (hfs.trans hst))
  · exact hsub second third (by simp) (by simp) (ne_of_lt hst)

/-! ## 2. Tie A at moved weights

The atom `4` of tie A is `-1` times the atom `1`.  The weighted Parseval identity contains the
weights `t_1` and `t_4` only through their sum.  Domination is a property of the atoms only.  The
weights `1/6, s, 1/6, 1/6, 1/3 - s, 1/6` give a tie for each `s` in `(0, 1/3)`, with the atoms,
the link word and the class of tie A.  At `s ≠ 1/6` the weights are not equal.  The shares of
the atoms `1` and `4` change to `15 s / 7` and `15 (1/3 - s) / 7`.  The family rule is true at
each of these ties by the parallel wall. -/

/-- The weights of tie A with the weight `s` on the atom `1` and the weight `1/3 - s` on the
atom `4`. -/
noncomputable def tieAShareWeight (share : ℝ) : Fin 6 → ℝ :=
  ![1 / 6, share, 1 / 6, 1 / 6, 1 / 3 - share, 1 / 6]

/-- **TIE A WITH A MOVED WEIGHT ON ITS PARALLEL PAIR.**  The design has the atoms of
`Gtz.splitTieADesign` and the weights `Gtz.tieAShareWeight s`. -/
noncomputable def tieAShareDesign (share : ℝ) (hlow : 0 < share) (hhigh : share < 1 / 3) :
    WeightedDesign 6 3 where
  atom := splitTieAAtom
  weight := tieAShareWeight share
  weight_pos := by
    intro c
    fin_cases c <;> simp [tieAShareWeight] <;> linarith
  weight_sum_one := by
    simp [Fin.sum_univ_six, tieAShareWeight]
    ring
  isParseval := by
    have hbase := splitTieADesign.isParseval
    have h41 : atomMatrix (splitTieAAtom 4) = atomMatrix (splitTieAAtom 1) := by
      rw [splitTieAAtom_4_eq_neg_1, atomMatrix_neg]
    simp only [Fin.sum_univ_six, splitTieADesign_weight, splitTieADesign_atom] at hbase
    have w0 : tieAShareWeight share 0 = 1 / 6 := rfl
    have w1 : tieAShareWeight share 1 = share := rfl
    have w2 : tieAShareWeight share 2 = 1 / 6 := rfl
    have w3 : tieAShareWeight share 3 = 1 / 6 := rfl
    have w4 : tieAShareWeight share 4 = 1 / 3 - share := rfl
    have w5 : tieAShareWeight share 5 = 1 / 6 := rfl
    rw [Fin.sum_univ_six, w0, w1, w2, w3, w4, w5, h41]
    rw [h41] at hbase
    rw [← hbase]
    module

/-- The atoms of the design are the atoms of tie A. -/
@[simp] theorem tieAShareDesign_atom (share : ℝ) (hlow : 0 < share) (hhigh : share < 1 / 3) :
    (tieAShareDesign share hlow hhigh).atom = splitTieAAtom := rfl

/-- The weights of the design are `Gtz.tieAShareWeight s`. -/
theorem tieAShareDesign_weight (share : ℝ) (hlow : 0 < share) (hhigh : share < 1 / 3) :
    (tieAShareDesign share hlow hhigh).weight = tieAShareWeight share := rfl

/-- Off `s = 1/6` the weights are not equal: the atom `1` has the weight `s` and the atom `0`
has the weight `1/6`. -/
theorem tieAShareDesign_weight_ne (share : ℝ) (hlow : 0 < share) (hhigh : share < 1 / 3)
    (hne : share ≠ 1 / 6) :
    (tieAShareDesign share hlow hhigh).weight 1 ≠ (tieAShareDesign share hlow hhigh).weight 0 := by
  rw [tieAShareDesign_weight]
  exact hne

/-- **THE DESIGN IS A TIE AT EACH `s` IN `(0, 1/3)`.**  Domination is a property of the atoms
only.  The atoms are the atoms of tie A.  Tie A is a tie. -/
theorem tieAShareDesign_isTie (share : ℝ) (hlow : 0 < share) (hhigh : share < 1 / 3) :
    IsTie (tieAShareDesign share hlow hhigh) := by
  obtain ⟨⟨C, hcard, hdom⟩, hno⟩ := splitTieADesign_isTie
  refine ⟨⟨C, hcard, ?_⟩, fun C' hcard' => ?_⟩
  · simpa only [Dominates, subsetSum, tieAShareDesign_atom, splitTieADesign_atom] using hdom
  · simpa only [subsetSum, tieAShareDesign_atom, splitTieADesign_atom] using hno C' hcard'

/-- The link word of the design is the link word of tie A. -/
theorem linkWordOf_tieAShareDesign (share : ℝ) (hlow : 0 < share) (hhigh : share < 1 / 3) :
    linkWordOf (tieAShareDesign share hlow hhigh) = linkWordOf splitTieADesign := rfl

/-- **THE DESIGN IS IN THE CLASS `23`** at each `s`. -/
theorem tieAShareDesign_inLinkClass_twentyThree (share : ℝ) (hlow : 0 < share)
    (hhigh : share < 1 / 3) : InLinkClass 23 (tieAShareDesign share hlow hhigh) := by
  obtain ⟨relabel, h⟩ := splitTieADesign_linkWord_class
  exact ⟨relabel, by rw [linkWordOf_relabelDesign, linkWordOf_tieAShareDesign]; exact h⟩

/-- The fifteen pairings of the design are not zero, at each `s`. -/
theorem tieAShareDesign_atomPairing_ne_zero (share : ℝ) (hlow : 0 < share)
    (hhigh : share < 1 / 3) :
    ∀ c d : Fin 6, c ≠ d → atomPairing (tieAShareDesign share hlow hhigh) c d ≠ 0 := by
  intro c d hcd
  show splitTieAAtom c ⬝ᵥ splitTieAAtom d ≠ 0
  rw [splitTieAAtom_dot]
  fin_cases c <;> fin_cases d <;> simp_all [splitTieAPairing]

/-- **THE FAMILY RULE IS TRUE AT EACH `s`**, by the parallel wall: the atom `4` is `-1` times the
atom `1`. -/
theorem tieAShareDesign_coherentEdgeFreeDominator (share : ℝ) (hlow : 0 < share)
    (hhigh : share < 1 / 3) :
    ∃ first second third : Fin 6, first < second ∧ second < third
      ∧ Dominates (tieAShareDesign share hlow hhigh) ({first, second, third} : Finset (Fin 6))
      ∧ ¬ (∀ other : Fin 6, other ≠ first → other ≠ second →
          tripleParity (tieAShareDesign share hlow hhigh) first second other = 1)
      ∧ ¬ (∀ other : Fin 6, other ≠ first → other ≠ third →
          tripleParity (tieAShareDesign share hlow hhigh) first third other = 1)
      ∧ ¬ (∀ other : Fin 6, other ≠ second → other ≠ third →
          tripleParity (tieAShareDesign share hlow hhigh) second third other = 1) := by
  have hpar : (tieAShareDesign share hlow hhigh).atom 4
      = (-1 : ℝ) • (tieAShareDesign share hlow hhigh).atom 1 := by
    rw [tieAShareDesign_atom, splitTieAAtom_4_eq_neg_1, neg_one_smul]
  exact coherentEdgeFreeDominator_of_parallel_of_class_twentyThree _
    (tieAShareDesign_atomPairing_ne_zero share hlow hhigh)
    (tieAShareDesign_inLinkClass_twentyThree share hlow hhigh) (by decide) hpar

/-! ## 3. The class-23 family rule near tie A, at the weight `1/6`

The proof of the local theorem `Gtz.tieA_uniform_local_domination` selects its dominating triple
from the thirteen tight triples of tie A, but its statement does not keep the triple.  The
theorems that follow keep it.  No tight triple contains the two atoms of the parallel pair
`{1, 4}`.  Near tie A, the dominating triple is a family triple. -/

/-- **THE TIGHT TRIPLES OF TIE A DOMINATE NEAR TIE A.**  At the weight `1/6` on each atom, near the
chart point of tie A, one of the thirteen tight triples of tie A dominates.  Off the chart point
of tie A, the gap matrix of this triple is positive definite. -/
theorem tieA_uniform_local_domination_tight :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
      IsUnit (frameMatrixOf D tieAScale tieAFrameAtom) →
      ‖frameChartOfDesign tieAScale tieAFrameAtom tieALightAtom D - tieAChartBase‖ < δ →
        ∃ k : Fin 13, Dominates D (tieATight k) ∧
          (frameChartOfDesign tieAScale tieAFrameAtom tieALightAtom D ≠ tieAChartBase →
            (subsetSum D (tieATight k) - 1).PosDef) := by
  obtain ⟨_c, _hc, δ, hδ, hlocal⟩ := tieA_chart_local_domination
  refine ⟨δ, hδ, fun D huniform hR hZ => ?_⟩
  set Z := frameChartOfDesign tieAScale tieAFrameAtom tieALightAtom D with hZdef
  have hatom := atom_eq_frameChartRow_of_isUnit tieAFrame tieASlot tieAScale tieAFrameAtom
    tieALightAtom tieAFrameAtom_slot tieALightAtom_slot tieAScale_ne_zero D hR
  obtain ⟨k, _hgrow, hpsd, hpd⟩ := hlocal (Z - tieAChartBase) hZ
  rw [add_sub_cancel] at hpsd hpd
  refine ⟨k, (dominates_iff_posSemidef_frameChartGap tieAFrame tieASlot tieACoef tieAScale
    tieAScale_sq D huniform _ hR Z hatom _).mpr hpsd, fun hne => ?_⟩
  exact (posDef_iff_posDef_frameChartGap tieAFrame tieASlot tieACoef tieAScale tieAScale_sq D
    huniform _ hR Z hatom _).mpr (hpd (sub_ne_zero.mpr hne))

/-- No tight triple of tie A contains the two atoms of the fully coherent edge `{1, 4}`. -/
theorem tieATight_not_mem_coherentEdge (k : Fin 13) :
    ¬ ((1 : Fin 6) ∈ tieATight k ∧ (4 : Fin 6) ∈ tieATight k) := by
  fin_cases k <;> decide

/-- **THE CLASS-23 FAMILY RULE NEAR TIE A, AT THE WEIGHT `1/6`.**  Near tie A, at the weight `1/6`
on each atom, a triple that does not contain the fully coherent edge `{1, 4}` of tie A dominates.
Off the chart point of tie A, the gap matrix of this triple is positive definite. -/
theorem tieA_uniform_local_familyRule :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
      IsUnit (frameMatrixOf D tieAScale tieAFrameAtom) →
      ‖frameChartOfDesign tieAScale tieAFrameAtom tieALightAtom D - tieAChartBase‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C
          ∧ ¬ ((1 : Fin 6) ∈ C ∧ (4 : Fin 6) ∈ C)
          ∧ (frameChartOfDesign tieAScale tieAFrameAtom tieALightAtom D ≠ tieAChartBase →
            (subsetSum D C - 1).PosDef) := by
  obtain ⟨δ, hδ, hlocal⟩ := tieA_uniform_local_domination_tight
  refine ⟨δ, hδ, fun D huniform hR hZ => ?_⟩
  obtain ⟨k, hdom, hstrict⟩ := hlocal D huniform hR hZ
  exact ⟨tieATight k, tieATight_card k, hdom, tieATight_not_mem_coherentEdge k, hstrict⟩

end Gtz
