/-
# The class `19`: tie C and its dominators

Tie C (`Gtz.splitTieCDesign`) is the split tie of type C at the equal weight `1/6`. It is a
design of the class of the link word `19`, the two-graph `Delta(K3)`. This module calculates the
link word of tie C. It also gives the relabelling that sends this word to the representative
`19`. The module `Gtz.Wave.SplitTieDesignsABD` gives the same data for the ties of the types A, B
and D.

## The word and the class

In the labels of `Gtz.splitTieCDesign`, the link word of tie C is `757`
(`Gtz.splitTieCDesign_linkWordOf`). The relabelling `(0 1)(3 4)` sends the word `757` to the
representative `19` (`Gtz.splitTieC_relabelLinkWord_representative`).
`Gtz.splitTieCDesign_inClassNineteen` gives the class of tie C as `Gtz.InLinkClass 19`.

## The incoherent triples

In the word `757` a triple is incoherent if and only if it contains a minimum of two of the heavy
atoms `0, 2, 4` (`Gtz.splitTieC_sectorIncoherent_iff`). The word `19` has the same rule for the
atoms `1, 2, 3` (`Gtz.sectorIncoherent_nineteen_iff`).

## The dominators of tie C

A triple of tie C dominates if and only if the two-graph of tie C reads it as incoherent
(`Gtz.splitTieCDesign_dominates_iff_sectorIncoherent`). The ten incoherent triples are the ten
tight triples of `Gtz.tieCTight`. Each of the ten coherent triples contains two of the three
light atoms. The light atoms are on one line. `Gtz.not_dominates_of_parallel` shows that such a
triple does not dominate. At tie C the incoherent family of
`Gtz.SectorIncoherentDominatorOnClass` is the full set of dominators
(`Gtz.splitTieCDesign_family_exact`).

## The parallel-light wall

The light atoms of the word `19` are the atoms `0, 4, 5`. The parallel-light wall is the set of
the designs with these three atoms on one line. Tie C is on the wall after the relabelling
`Gtz.splitTieCToRepresentative`. On the wall, some triple that contains two of the atoms `1, 2, 3`
dominates (`Gtz.exists_dominating_two_of_triangle_nineteen_of_parallel_lights`). At a design of
the wall with the link word `19`, this triple is incoherent
(`Gtz.exists_incoherent_dominator_of_word_nineteen_of_parallel_lights`).
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Reduction.TieLocalTheorem

namespace Gtz

open Matrix

/-! ## 1. The pairing signs and the link word of tie C -/

/-- This table gives the fifteen pairing signs of tie C. An entry is `true` where the pairing is
negative. The negative pairings are at `{0, 1}`, `{0, 4}`, `{1, 3}`, `{1, 4}`, `{1, 5}`, `{2, 3}`
and `{2, 5}`. -/
def splitTieCNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, true, false, false, true, false],
    ![true, false, false, true, true, true],
    ![false, false, false, true, false, true],
    ![false, true, true, false, false, false],
    ![true, true, false, false, false, false],
    ![false, true, true, false, false, false]]

/-- **The edge signs of tie C** agree with the table `Gtz.splitTieCNeg`. -/
theorem splitTieCDesign_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign splitTieCDesign atomFirst atomSecond
      = if splitTieCNeg atomFirst atomSecond then -1 else 1 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq := splitTieC_root_three_sq
  have h15sq := splitTieC_root_fifteen_sq
  have hprod : 0 < Real.sqrt 3 * Real.sqrt 15 := mul_pos h3 h15
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    first
      | (rw [edgeSign_eq_one_of_nonneg] <;>
          [(simp [splitTieCNeg]; done);
           (simp [atomPairing, dotProduct, Fin.sum_univ_three, splitTieCAtom]
            nlinarith [h3, h15, h3sq, h15sq, hprod])])
      | (rw [edgeSign_eq_neg_one_of_neg] <;>
          [(simp [splitTieCNeg]; done);
           (simp [atomPairing, dotProduct, Fin.sum_univ_three, splitTieCAtom] <;>
            nlinarith [h3, h15, h3sq, h15sq, hprod])])

/-- **The two-graph of tie C is the word `757`**, in the labels of `Gtz.splitTieCDesign`. -/
theorem splitTieCDesign_linkWordOf : linkWordOf splitTieCDesign = 757 := by
  rw [linkWordOf_eq_packTenBits_of_negTable splitTieCDesign splitTieCNeg
    splitTieCDesign_edgeSign]
  decide

/-! ## 2. The class of tie C -/

/-- This relabelling `(0 1)(3 4)` sends the word `757` to the representative `19`. It also sends
the heavy atoms `0, 2, 4` of tie C to the atoms `1, 2, 3` of the representative. -/
def splitTieCToRepresentative : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 1 * Equiv.swap (3 : Fin 6) 4

/-- **The class of tie C is `19`.** The relabelling `Gtz.splitTieCToRepresentative` sends the
word `757` to the word `19`. -/
theorem splitTieC_relabelLinkWord_representative :
    relabelLinkWord splitTieCToRepresentative 757 = 19 := by
  decide +kernel

/-- A relabelling sends the link word of tie C to the word `19`. -/
theorem splitTieCDesign_linkWord_class :
    ∃ relabel : Equiv.Perm (Fin 6), relabelLinkWord relabel (linkWordOf splitTieCDesign) = 19 :=
  ⟨splitTieCToRepresentative, by
    rw [splitTieCDesign_linkWordOf]; exact splitTieC_relabelLinkWord_representative⟩

/-- **Tie C is a design of the class `19`.** This fact is the class hypothesis of
`Gtz.ClassDominatorStatement 19` and of `Gtz.SectorIncoherentDominatorOnClass 19`. -/
theorem splitTieCDesign_inClassNineteen : InLinkClass 19 splitTieCDesign :=
  ⟨splitTieCToRepresentative, by
    rw [linkWordOf_relabelDesign, splitTieCDesign_linkWordOf]
    exact splitTieC_relabelLinkWord_representative⟩

/-! ## 3. The incoherent triples of the words `757` and `19` -/

/-- **The incoherent triples of the word `757`** are the triples that contain a minimum of two of
the heavy atoms `0, 2, 4`. One kernel decision examines the `216` ordered triples. -/
theorem splitTieC_sectorIncoherent_iff (first second third : Fin 6) :
    sectorIncoherent 757 first second third = true
      ↔ (first ≠ second ∧ first ≠ third ∧ second ≠ third
          ∧ 2 ≤ (({first, second, third} : Finset (Fin 6)) ∩ {0, 2, 4}).card) := by
  revert first second third
  decide +kernel

/-- **THE INCOHERENT FAMILY OF THE REPRESENTATIVE.** In the word `19` a triple is incoherent if
and only if it contains a minimum of two of the atoms `1, 2, 3`. These three atoms are the
triangle of `Delta(K3)`. The family is the union of the three stars of the pairs of the
triangle. The family contains the triangle and nine other triples, each with two atoms of the
triangle. -/
theorem sectorIncoherent_nineteen_iff (first second third : Fin 6) :
    sectorIncoherent 19 first second third = true
      ↔ (first ≠ second ∧ first ≠ third ∧ second ≠ third
          ∧ 2 ≤ (({first, second, third} : Finset (Fin 6)) ∩ {1, 2, 3}).card) := by
  revert first second third
  decide +kernel

/-! ## 4. The dominators of tie C -/

/-- Atom `5` of tie C is `1` times atom `3` (`Gtz.splitTieCAtom_three_eq_five`).
`Gtz.not_dominates_of_parallel` uses a parallel pair in this shape. -/
theorem splitTieCAtom_five_eq_one_smul_three :
    splitTieCAtom 5 = (1 : ℝ) • splitTieCAtom 3 := by
  rw [one_smul]; exact splitTieCAtom_three_eq_five.symm

/-- Atom `1` of tie C is `-1` times atom `3`. -/
theorem splitTieCAtom_one_eq_neg_smul_three :
    splitTieCAtom 1 = (-1 : ℝ) • splitTieCAtom 3 := by
  ext i
  fin_cases i <;> simp [splitTieCAtom]

/-- Atom `1` of tie C is `-1` times atom `5`. -/
theorem splitTieCAtom_one_eq_neg_smul_five :
    splitTieCAtom 1 = (-1 : ℝ) • splitTieCAtom 5 := by
  ext i
  fin_cases i <;> simp [splitTieCAtom]

/-- **A triple of tie C with two light atoms does not dominate.** The light atoms `1, 3, 5` are
on one line. Each pair of these atoms is a parallel pair. `Gtz.not_dominates_of_parallel` gives
the result. -/
theorem splitTieCDesign_not_dominates_of_two_lights (C : Finset (Fin 6)) (hcard : C.card = 3)
    {first second : Fin 6} (hfirst : first ∈ C) (hsecond : second ∈ C)
    (hne : first ≠ second) (hfirstLight : first = 1 ∨ first = 3 ∨ first = 5)
    (hsecondLight : second = 1 ∨ second = 3 ∨ second = 5) :
    ¬ Dominates splitTieCDesign C := by
  have h35 : splitTieCDesign.atom 5 = (1 : ℝ) • splitTieCDesign.atom 3 :=
    splitTieCAtom_five_eq_one_smul_three
  have h13 : splitTieCDesign.atom 1 = (-1 : ℝ) • splitTieCDesign.atom 3 :=
    splitTieCAtom_one_eq_neg_smul_three
  have h31 : splitTieCDesign.atom 3 = (-1 : ℝ) • splitTieCDesign.atom 1 := by
    rw [h13, smul_smul]; norm_num
  have h15 : splitTieCDesign.atom 1 = (-1 : ℝ) • splitTieCDesign.atom 5 :=
    splitTieCAtom_one_eq_neg_smul_five
  rcases hfirstLight with rfl | rfl | rfl <;> rcases hsecondLight with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | exact not_dominates_of_parallel splitTieCDesign C hcard hsecond hfirst (Ne.symm hne) h13
      | exact not_dominates_of_parallel splitTieCDesign C hcard hsecond hfirst (Ne.symm hne) h15
      | exact not_dominates_of_parallel splitTieCDesign C hcard hsecond hfirst (Ne.symm hne) h31
      | exact not_dominates_of_parallel splitTieCDesign C hcard hsecond hfirst (Ne.symm hne) h35

set_option maxHeartbeats 800000 in
/-- **THE DOMINATORS OF TIE C ARE ITS INCOHERENT TRIPLES.** For three labels with
`first < second < third`, the triple dominates if and only if the two-graph of tie C reads it as
incoherent. The ten incoherent triples are the ten tight triples `Gtz.tieCTight`. Each of the
ten coherent triples contains two of the three light atoms. These light atoms are on one line. -/
theorem splitTieCDesign_dominates_iff_sectorIncoherent (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third) :
    Dominates splitTieCDesign ({first, second, third} : Finset (Fin 6))
      ↔ sectorIncoherent (linkWordOf splitTieCDesign) first second third = true := by
  rw [splitTieCDesign_linkWordOf]
  have hc3 : ({first, second, third} : Finset (Fin 6)).card = 3 := by
    have h12 : first ≠ second := ne_of_lt hfirstSecond
    have h13 : first ≠ third := ne_of_lt (lt_trans hfirstSecond hsecondThird)
    have h23 : second ≠ third := ne_of_lt hsecondThird
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  fin_cases first <;> fin_cases second <;> fin_cases third <;>
    simp only [Fin.reduceFinMk] at hfirstSecond hsecondThird <;>
    first
      | omega
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 0⟩
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 1⟩
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 2⟩
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 3⟩
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 5⟩
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 6⟩
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 7⟩
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 8⟩
      | exact ⟨fun _ => by decide, fun _ => splitTieCDesign_dominates_tieCTight 9⟩
      | exact ⟨fun h => absurd h (splitTieCDesign_not_dominates_of_two_lights _ hc3
            (first := 1) (second := 3) (by decide) (by decide) (by decide) (by decide) (by decide)),
          fun h => absurd h (by decide)⟩
      | exact ⟨fun h => absurd h (splitTieCDesign_not_dominates_of_two_lights _ hc3
            (first := 1) (second := 5) (by decide) (by decide) (by decide) (by decide) (by decide)),
          fun h => absurd h (by decide)⟩
      | exact ⟨fun h => absurd h (splitTieCDesign_not_dominates_of_two_lights _ hc3
            (first := 3) (second := 5) (by decide) (by decide) (by decide) (by decide) (by decide)),
          fun h => absurd h (by decide)⟩

/-- **THE DOMINATORS OF TIE C, BY THE HEAVY ATOMS.** For three labels with
`first < second < third`, the triple dominates if and only if it contains a minimum of two of the
heavy atoms `0, 2, 4`. -/
theorem splitTieCDesign_dominates_iff_two_heavy (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third) :
    Dominates splitTieCDesign ({first, second, third} : Finset (Fin 6))
      ↔ 2 ≤ (({first, second, third} : Finset (Fin 6)) ∩ {0, 2, 4}).card := by
  rw [splitTieCDesign_dominates_iff_sectorIncoherent first second third hfirstSecond hsecondThird,
    splitTieCDesign_linkWordOf, splitTieC_sectorIncoherent_iff]
  have h12 : first ≠ second := ne_of_lt hfirstSecond
  have h13 : first ≠ third := ne_of_lt (lt_trans hfirstSecond hsecondThird)
  have h23 : second ≠ third := ne_of_lt hsecondThird
  exact ⟨fun h => h.2.2.2, fun h => ⟨h12, h13, h23, h⟩⟩

/-- **Tie C is all-heavy.** The leverages are `13/3` and `5/3`. -/
theorem splitTieCDesign_allHeavy : AllHeavy splitTieCDesign := by
  intro index
  rw [splitTieCDesign_atom, splitTieCAtom_leverage]
  split_ifs <;> norm_num

/-- **THE INCOHERENT FAMILY AT TIE C IS THE FULL SET OF DOMINATORS.** Tie C is an all-heavy
design of the class `19` (`Gtz.splitTieCDesign_inClassNineteen`). An incoherent triple
dominates, and each triple that dominates is incoherent. -/
theorem splitTieCDesign_family_exact :
    AllHeavy splitTieCDesign
      ∧ (∃ first second third : Fin 6, first ≠ second ∧ first ≠ third ∧ second ≠ third
          ∧ sectorIncoherent (linkWordOf splitTieCDesign) first second third = true
          ∧ Dominates splitTieCDesign ({first, second, third} : Finset (Fin 6)))
      ∧ ∀ first second third : Fin 6, first < second → second < third →
          Dominates splitTieCDesign ({first, second, third} : Finset (Fin 6)) →
            sectorIncoherent (linkWordOf splitTieCDesign) first second third = true :=
  ⟨splitTieCDesign_allHeavy,
    ⟨0, 1, 2, by decide, by decide, by decide,
      (splitTieCDesign_dominates_iff_sectorIncoherent 0 1 2 (by decide) (by decide)).mp
        (splitTieCDesign_dominates_tieCTight 0),
      splitTieCDesign_dominates_tieCTight 0⟩,
    fun first second third hfs hst hdom =>
      (splitTieCDesign_dominates_iff_sectorIncoherent first second third hfs hst).mp hdom⟩

/-! ## 5. The parallel-light wall

The light atoms of the representative word `19` are the atoms `0, 4, 5`. The parallel-light
wall is the set of the designs with these three atoms on one line. On the wall, a triple with two
of these atoms does not dominate. A parallel pair gives a dominator through the reduction to
`(5,3)` (`Gtz.dominating_of_hasParallelPair_sixThree`). This dominator contains two of the atoms
`1, 2, 3`. The word `19` reads such a triple as incoherent. -/

/-- A three-element subset of `Fin 6` contains two of `1, 2, 3` or one of the pairs of
`0, 4, 5`. -/
private theorem three_subset_two_of_triangle_or_two_lights (C : Finset (Fin 6))
    (hcard : C.card = 3) :
    2 ≤ (C ∩ {1, 2, 3}).card ∨ ((0 : Fin 6) ∈ C ∧ (4 : Fin 6) ∈ C)
      ∨ ((0 : Fin 6) ∈ C ∧ (5 : Fin 6) ∈ C) ∨ ((4 : Fin 6) ∈ C ∧ (5 : Fin 6) ∈ C) := by
  revert C
  decide

/-- **THE PARALLEL-LIGHT WALL OF THE WORD `19`.** If the atoms `4` and `5` are multiples of the
atom `0`, some triple that contains two of the atoms `1, 2, 3` dominates. The theorem uses no
class hypothesis. -/
theorem exists_dominating_two_of_triangle_nineteen_of_parallel_lights (D : WeightedDesign 6 3)
    {first second : ℝ} (hfour : D.atom 4 = first • D.atom 0)
    (hfive : D.atom 5 = second • D.atom 0) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧ 2 ≤ (C ∩ {1, 2, 3}).card := by
  obtain ⟨C, hcard, hdom, hnotBoth⟩ :=
    exists_dominating_not_both_of_parallel D (x := 0) (y := 4) (by decide) hfour
  refine ⟨C, hcard, hdom, ?_⟩
  rcases three_subset_two_of_triangle_or_two_lights C hcard with
    h | hzeroFour | ⟨h0, h5⟩ | ⟨h4, h5⟩
  · exact h
  · exact absurd hzeroFour hnotBoth
  · exact absurd hdom (not_dominates_of_parallel D C hcard h0 h5 (by decide) hfive)
  · by_cases hzero : first = 0
    · have hfourZero : D.atom 4 = (0 : ℝ) • D.atom 5 := by
        rw [hfour, hzero, zero_smul, zero_smul]
      exact absurd hdom (not_dominates_of_parallel D C hcard h5 h4 (by decide) hfourZero)
    · have hfiveFour : D.atom 5 = (second / first) • D.atom 4 := by
        rw [hfive, hfour, smul_smul, div_mul_cancel₀ second hzero]
      exact absurd hdom (not_dominates_of_parallel D C hcard h4 h5 (by decide) hfiveFour)

/-- **THE INCOHERENT FAMILY ON THE PARALLEL-LIGHT WALL.** At a design with the link word `19`
and with the light atoms `0, 4, 5` on one line, some incoherent triple of the word dominates. -/
theorem exists_incoherent_dominator_of_word_nineteen_of_parallel_lights (D : WeightedDesign 6 3)
    (hword : linkWordOf D = 19) {first second : ℝ}
    (hfour : D.atom 4 = first • D.atom 0) (hfive : D.atom 5 = second • D.atom 0) :
    ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
      ∧ sectorIncoherent (linkWordOf D) a b c = true
      ∧ Dominates D ({a, b, c} : Finset (Fin 6)) := by
  obtain ⟨C, hcard, hdom, htwo⟩ :=
    exists_dominating_two_of_triangle_nineteen_of_parallel_lights D hfour hfive
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  refine ⟨a, b, c, hab, hac, hbc, ?_, hdom⟩
  rw [hword, sectorIncoherent_nineteen_iff]
  exact ⟨hab, hac, hbc, htwo⟩

end Gtz
