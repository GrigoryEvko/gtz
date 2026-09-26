/-
# Class `20`: the poles, the rim pairs and the family rule

The representative word `20` of class `20` is `Delta(2K2)`. A triangle is incoherent in this word
if and only if it contains the edge `{1, 4}` or the edge `{2, 3}`
(`Gtz.sectorIncoherent_twenty_iff`). The word has one fully coherent edge, `{0, 5}`, and two fully
incoherent edges, `{1, 4}` and `{2, 3}`.

## The labels of a design of class `20`

A relabelling `σ` that sends the link word of a design to `20` sends each edge `{x, y}` of the word
to the edge `{σ x, σ y}` of the design (`Gtz.exists_classTwenty_labels`). The atoms `σ 0` and
`σ 5` are the POLES. The edges `{σ 1, σ 4}` and `{σ 2, σ 3}` are the RIM PAIRS. At a design of
class `20`, the edge of the poles is the only fully coherent edge
(`Gtz.classTwenty_fullyCoherent_iff`).

## Tie B

Tie B (`Gtz.uniformTieDesign`) is in class `20` (`Gtz.uniformTieDesign_isInLinkClass_twenty`).
Its fifteen pairings are nonzero (`Gtz.uniformTieDesign_atom_dotProduct_ne_zero`). Its poles are
the atoms `0` and `1`. These two atoms are parallel. No tight triple of tie B contains the two
poles (`Gtz.tieBTight_not_both_poles`).

## The family rule

`Gtz.ClassTwentyFamilyRule`: each blocked design of class `20` with fifteen nonzero pairings has a
dominating triple that does not contain the two poles. The rule gives the class statement at `20`
(`Gtz.classDominatorStatement_twenty_of_classTwentyFamilyRule`). The coherent-edge-free rule
`Gtz.BlockedCoherentEdgeFreeDominatorOnClass 20` gives the family rule
(`Gtz.classTwentyFamilyRule_of_blockedCoherentEdgeFreeDominatorOnClass`). No proof of the family
rule is known. This module does not prove it.

## The parallel wall

At fifteen nonzero pairings, a parallel pair is a fully coherent edge. In class `20` it is the
pair of poles (`Gtz.classTwenty_parallel_eq_poles`). A design with a parallel pair has a
dominating triple that does not contain the two atoms of the pair
(`Gtz.exists_dominating_not_both_of_parallel`). Each design of class `20` with fifteen nonzero
pairings and a parallel pair has a dominating triple that does not contain the two poles
(`Gtz.classTwentyFamily_of_parallel`). The tie-B manifold is on this wall. The family rule is
tight at the designs of this manifold.
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Wave.SplitTieDesignsABD
import Gtz.Wave.ClassTwentyOneBlockedKill
import Gtz.Reduction.TieLocalTheorem

namespace Gtz

open Matrix

/-! ## 1. Tie B is in class `20` -/

/-- Tie B is in class `20`. -/
theorem uniformTieDesign_isInLinkClass_twenty : InLinkClass 20 uniformTieDesign := by
  obtain ⟨relabel, hword⟩ := uniformTieDesign_linkWord_class
  exact ⟨relabel, (linkWordOf_relabelDesign uniformTieDesign relabel).trans hword⟩

/-- Each pairing of two different atoms of tie B is nonzero. -/
theorem uniformTieDesign_atom_dotProduct_ne_zero (c d : Fin 6) (hcd : c ≠ d) :
    uniformTieDesign.atom c ⬝ᵥ uniformTieDesign.atom d ≠ 0 := by
  rw [uniformTieDesign_atom_eq, splitTieBAtom_dot]
  fin_cases c <;> fin_cases d <;> simp [splitTieBPairing] at hcd ⊢

/-! ## 2. The labels of class `20`

The representative word `20` is `Delta(2K2)` with the two edges `{1, 4}` and `{2, 3}`. A triangle
is incoherent if and only if it contains one of these two edges. The fully coherent edge of the
word is `{0, 5}`. A relabelling that sends the word of a design to `20` sends these edges to edges
of the design. -/

/-- **THE INCOHERENT TRIANGLES OF THE WORD `20`.**  A triangle of three different atoms is
incoherent in the word `20` if and only if it contains `{1, 4}` or `{2, 3}`. -/
theorem sectorIncoherent_twenty_iff (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    sectorIncoherent 20 x y z = true ↔
      ((x = 1 ∨ y = 1 ∨ z = 1) ∧ (x = 4 ∨ y = 4 ∨ z = 4)) ∨
        ((x = 2 ∨ y = 2 ∨ z = 2) ∧ (x = 3 ∨ y = 3 ∨ z = 3)) := by
  revert x y z
  decide

/-- **THE LABELS OF A DESIGN OF CLASS `20`.**  A relabelling `σ` sends the labels of the
representative to the design. The triangle `{σ x, σ y, σ z}` is incoherent if and only if
`{x, y, z}` contains `{1, 4}` or `{2, 3}`. The atoms `σ 0` and `σ 5` are the POLES. The edges
`{σ 1, σ 4}` and `{σ 2, σ 3}` are the RIM PAIRS. -/
theorem exists_classTwenty_labels (D : WeightedDesign 6 3) (hclass : InLinkClass 20 D) :
    ∃ relabel : Equiv.Perm (Fin 6), ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      (tripleParity D (relabel x) (relabel y) (relabel z) = -1 ↔
        ((x = 1 ∨ y = 1 ∨ z = 1) ∧ (x = 4 ∨ y = 4 ∨ z = 4)) ∨
          ((x = 2 ∨ y = 2 ∨ z = 2) ∧ (x = 3 ∨ y = 3 ∨ z = 3))) := by
  obtain ⟨relabel, hword⟩ := hclass
  refine ⟨relabel, fun x y z hxy hxz hyz => ?_⟩
  have hdecode := sectorIncoherent_linkWordOf_relabelDesign D relabel x y z
  rw [hword, sectorIncoherent_linkWordOf] at hdecode
  rw [← sectorIncoherent_twenty_iff x y z hxy hxz hyz, hdecode, decide_eq_true_iff]

/-- **THE POLES GIVE THE ONLY FULLY COHERENT EDGE.**  At a design of class `20` with the labels
`σ`, the four triangles through the edge `{σ x, σ y}` are all coherent if and only if `{x, y}` is
`{0, 5}`. The row at `20` of `Gtz.isFullyCoherentEdge_representatives_iff` gives the fully
coherent edges of the word. -/
theorem classTwenty_fullyCoherent_iff (D : WeightedDesign 6 3) (relabel : Equiv.Perm (Fin 6))
    (hword : relabelLinkWord relabel (linkWordOf D) = 20) (x y : Fin 6) (hxy : x ≠ y) :
    (∀ z : Fin 6, z ≠ x → z ≠ y → tripleParity D (relabel x) (relabel y) (relabel z) = 1)
      ↔ (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) := by
  rw [← (isFullyCoherentEdge_representatives_iff x y).2.1, IsFullyCoherentEdge,
    and_iff_right hxy]
  refine forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have hdecode := sectorIncoherent_relabelLinkWord (linkWordOf_lt D) relabel x y z
  rw [hword, sectorIncoherent_linkWordOf] at hdecode
  rw [hdecode]
  rcases tripleParity_eq_one_or_neg_one D (relabel x) (relabel y) (relabel z) with hone | hone <;>
    simp [hone] <;> norm_num

/-! ## 3. The family rule -/

/-- **THE CLASS-20 FAMILY RULE.**  Each blocked design of class `20` with fifteen nonzero pairings
has a dominating triple that does not contain the two poles. With the labels `σ`, the poles are
`σ 0` and `σ 5`.

No proof of the rule is known. No computer test found a counterexample with real atoms. A
computer test found blocked Hermitian charts with no such triple. At these charts the real parts
of the pairings give a class-20 word that obeys the cocycle law. -/
def ClassTwentyFamilyRule : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c d : Fin 6, c ≠ d → D.atom c ⬝ᵥ D.atom d ≠ 0) →
    (∀ c : Fin 6, 3 * atomShare D c ≤ 2 + D.weight c) →
      ∀ relabel : Equiv.Perm (Fin 6), relabelLinkWord relabel (linkWordOf D) = 20 →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ ¬ (relabel 0 ∈ C ∧ relabel 5 ∈ C) ∧ Dominates D C

/-- The family rule gives the class statement at `20` on the blocked stratum. -/
theorem blockedLinkClassDominatorStatement_twenty_of_classTwentyFamilyRule
    (hrule : ClassTwentyFamilyRule) : BlockedClassDominatorStatement 20 := by
  intro D hblocked hnonzero hclass
  obtain ⟨relabel, hword⟩ := hclass
  obtain ⟨C, hcard, -, hdom⟩ :=
    hrule D hnonzero hblocked relabel ((linkWordOf_relabelDesign D relabel).symm.trans hword)
  exact ⟨C, hcard, hdom⟩

/-- **THE FAMILY RULE GIVES THE CLASS STATEMENT AT `20`.**  A design that is not blocked has a
dominating triple by the share budget law (`Gtz.classDominatorStatement_iff_blocked`). -/
theorem classDominatorStatement_twenty_of_classTwentyFamilyRule (hrule : ClassTwentyFamilyRule) :
    ClassDominatorStatement 20 :=
  (classDominatorStatement_iff_blocked 20).mpr
    (blockedLinkClassDominatorStatement_twenty_of_classTwentyFamilyRule hrule)

/-- **THE COHERENT-EDGE-FREE RULE AT CLASS `20` GIVES THE FAMILY RULE.**  A dominating triple with
no fully coherent edge does not contain the two poles, because the edge of the poles is fully
coherent. -/
theorem classTwentyFamilyRule_of_blockedCoherentEdgeFreeDominatorOnClass
    (hrule : BlockedCoherentEdgeFreeDominatorOnClass 20) : ClassTwentyFamilyRule := by
  intro D _ hblocked relabel hword
  have hclass : ∃ relabel' : Equiv.Perm (Fin 6), linkWordOf (relabelDesign D relabel') = 20 :=
    ⟨relabel, (linkWordOf_relabelDesign D relabel).trans hword⟩
  obtain ⟨first, second, third, hfs, hst, hdom, hedgeOne, hedgeTwo, hedgeThree⟩ :=
    hrule D hblocked hclass
  have hpoles : ∀ z : Fin 6, z ≠ 0 → z ≠ 5 →
      tripleParity D (relabel 0) (relabel 5) (relabel z) = 1 :=
    (classTwenty_fullyCoherent_iff D relabel hword 0 5 (by decide)).mpr (Or.inl ⟨rfl, rfl⟩)
  have hpolesAt : ∀ u v : Fin 6, relabel 0 = u → relabel 5 = v →
      ∀ other : Fin 6, other ≠ u → other ≠ v → tripleParity D u v other = 1 := by
    intro u v hu hv other hou hov
    subst hu hv
    have hz := hpoles (relabel.symm other) (fun h => hou (by rw [← h, Equiv.apply_symm_apply]))
      (fun h => hov (by rw [← h, Equiv.apply_symm_apply]))
    rwa [Equiv.apply_symm_apply] at hz
  have hflip : ∀ u v : Fin 6, (∀ other : Fin 6, other ≠ u → other ≠ v →
      tripleParity D u v other = 1) → (∀ other : Fin 6, other ≠ v → other ≠ u →
      tripleParity D v u other = 1) := by
    intro u v h other hov hou
    rw [tripleParity_comm_left]
    exact h other hou hov
  refine ⟨{first, second, third}, card_triple_eq_three (ne_of_lt hfs) (ne_of_lt (hfs.trans hst))
    (ne_of_lt hst), ?_, hdom⟩
  rintro ⟨hzero, hfive⟩
  have hne : relabel 0 ≠ relabel 5 := fun h => absurd (relabel.injective h) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzero hfive
  rcases hzero with h0 | h0 | h0 <;> rcases hfive with h5 | h5 | h5
  · exact hne (h0.trans h5.symm)
  · exact hedgeOne (hpolesAt _ _ h0 h5)
  · exact hedgeTwo (hpolesAt _ _ h0 h5)
  · exact hedgeOne (hflip _ _ (hpolesAt _ _ h0 h5))
  · exact hne (h0.trans h5.symm)
  · exact hedgeThree (hpolesAt _ _ h0 h5)
  · exact hedgeTwo (hflip _ _ (hpolesAt _ _ h0 h5))
  · exact hedgeThree (hflip _ _ (hpolesAt _ _ h0 h5))
  · exact hne (h0.trans h5.symm)

/-! ## 4. The family rule on the parallel wall

At fifteen nonzero pairings a parallel pair is a fully coherent edge of the link word
(`Gtz.isFullyCoherentEdge_linkWordOf_of_parallel`). In class `20` it is the pair of poles. A design
with a parallel pair has a dominating triple that does not contain the two atoms of the pair
(`Gtz.exists_dominating_not_both_of_parallel`). -/

/-- **IN CLASS `20` A PARALLEL PAIR IS THE PAIR OF POLES.**  At fifteen nonzero pairings a parallel
pair is a fully coherent edge. The edge of the poles is the only fully coherent edge of the
class. -/
theorem classTwenty_parallel_eq_poles (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → D.atom c ⬝ᵥ D.atom d ≠ 0) (relabel : Equiv.Perm (Fin 6))
    (hword : relabelLinkWord relabel (linkWordOf D) = 20) {keptLabel dropLabel : Fin 6}
    {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) :
    (keptLabel = relabel 0 ∧ dropLabel = relabel 5)
      ∨ (keptLabel = relabel 5 ∧ dropLabel = relabel 0) := by
  have hedge := (isFullyCoherentEdge_representatives_iff (relabel.symm keptLabel)
      (relabel.symm dropLabel)).2.1.mp
    (isFullyCoherentEdge_representative_of_parallel D hnonzero relabel
      ((linkWordOf_relabelDesign D relabel).trans hword) hdistinct hparallel)
  rcases hedge with ⟨hkept, hdrop⟩ | ⟨hkept, hdrop⟩
  · exact Or.inl ⟨by rw [← hkept, Equiv.apply_symm_apply],
      by rw [← hdrop, Equiv.apply_symm_apply]⟩
  · exact Or.inr ⟨by rw [← hkept, Equiv.apply_symm_apply],
      by rw [← hdrop, Equiv.apply_symm_apply]⟩

/-- **THE CLASS-20 FAMILY RULE ON THE PARALLEL WALL.**  A design of class `20` with fifteen
nonzero pairings and a parallel pair has a dominating triple that does not contain the two poles.
The tie-B manifold is on this wall. The family rule is tight at the designs of this manifold. -/
theorem classTwentyFamily_of_parallel (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → D.atom c ⬝ᵥ D.atom d ≠ 0) (relabel : Equiv.Perm (Fin 6))
    (hword : relabelLinkWord relabel (linkWordOf D) = 20) {keptLabel dropLabel : Fin 6}
    {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ ¬ (relabel 0 ∈ C ∧ relabel 5 ∈ C) ∧ Dominates D C := by
  obtain ⟨C, hcard, hdom, hnotBoth⟩ := exists_dominating_not_both_of_parallel D hdistinct hparallel
  refine ⟨C, hcard, fun ⟨h0, h5⟩ => hnotBoth ?_, hdom⟩
  rcases classTwenty_parallel_eq_poles D hnonzero relabel hword hdistinct hparallel with
    ⟨hk, hd⟩ | ⟨hk, hd⟩
  · exact ⟨hk ▸ h0, hd ▸ h5⟩
  · exact ⟨hk ▸ h5, hd ▸ h0⟩

/-- **NO TIGHT TRIPLE OF TIE B CONTAINS THE TWO POLES.**  The poles of `Gtz.uniformTieDesign` are
the atoms `0` and `1`. The local domination of `Gtz.Reduction.TieLocalTheorem` at tie B always
gives one of these twelve triples. That local domination is a local form of the class-20 family
rule. -/
theorem tieBTight_not_both_poles (k : Fin 12) :
    ¬ ((0 : Fin 6) ∈ tieBTight k ∧ (1 : Fin 6) ∈ tieBTight k) := by
  fin_cases k <;> decide

end Gtz
