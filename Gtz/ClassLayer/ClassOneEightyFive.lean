/-
# The class of the link word `185`

The representative word `185` is the two-graph `Delta(P4 + K2)`. In a sign gauge, the negative
pairings are the path `0 - 2 - 5 - 1` and the edge `3 - 4`. The word has twelve incoherent
triangles and the fully incoherent edge `{3, 4}`. It has no fully coherent edge
(`Gtz.isFullyCoherentEdge_representatives_iff`).

## The class statement

The class statement is `Gtz.ClassDominatorStatement 185`. The statement on the blocked stratum
is `Gtz.BlockedClassDominatorStatement 185`. The statement about the pinned ties is
`Gtz.NoPrimitivePinnedTieOnClass 185`. The module `Gtz.ClassLayer.LinkClassReduction` gives the
reductions between these statements. A design of the class with fifteen nonzero pairings has no
parallel pair (`Gtz.isPrimitiveDesign_of_inLinkClass_185`).

## The ties of the class

`Gtz.NoTieOnClassOneEightyFive` is the statement that no tie with fifteen nonzero pairings is in
the class. At `185` the class hinge `Gtz.HingeOnClass 185` is equivalent to this statement
(`Gtz.hingeOnClass_oneEightyFive_iff_noTieOnClassOneEightyFive`). The hinge at `(6,3)` gives
this statement (`Gtz.noTieOnClassOneEightyFive_of_hinge`).

## The fully incoherent edge

`Gtz.one_lt_atomShare_add_atomShare_of_classOneEightyFive`: the two atoms of the fully
incoherent edge have a share sum that is more than one.
`Gtz.one_lt_leverage_of_classOneEightyFive`: one of these two atoms is heavy.

## The uniform weight and the class `21`

The complement of the two-graph of `185` is in the class of `21`. The chart dual
(`Gtz.IsChartDual`, the complement chart `1 - P` with the same weights) changes the sign of each
pairing (`Gtz.atomPairing_chartDual`). As a result, at fifteen nonzero pairings, the two-graph of
the chart dual is the complement of the two-graph of the design. At uniform weight, a triple
dominates a design if and only if the complement triple dominates the chart dual
(`Gtz.dominates_iff_dominates_chartDual_compl_of_uniformWeight_sixThree`).
`Gtz.uniformLinkClassDominator_oneEightyFive_iff_twentyOne`: at uniform weight, the statements of
the classes `185` and `21` are equivalent. At a general weight, this equivalence of triples is not
correct (`Gtz.not_forall_dominates_chartDual_compl`). This module does not give an equivalence of
the two class statements at a general weight.
-/
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Quantitative.SelfDualInvolution

namespace Gtz

/-! ## 1. The ties of the class -/

/-- **NO TIE IN THE CLASS OF `185`.**  No tie with fifteen nonzero pairings is in the class of
`185`. -/
def NoTieOnClassOneEightyFive : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    ¬ InLinkClass 185 D

/-- **AT `185` THE CLASS HINGE IS THE STATEMENT THAT THE CLASS HAS NO TIE.**  A design of the
class with fifteen nonzero pairings is primitive (`Gtz.isPrimitiveDesign_of_inLinkClass_185`).
The class hinge `Gtz.HingeOnClass 185` tells that no tie of the class is primitive. -/
theorem hingeOnClass_oneEightyFive_iff_noTieOnClassOneEightyFive :
    HingeOnClass 185 ↔ NoTieOnClassOneEightyFive :=
  ⟨fun hhinge D htie hnonzero hin =>
      hhinge D htie hnonzero hin (isPrimitiveDesign_of_inLinkClass_185 D hnonzero hin),
    fun hnone D htie hnonzero hin _ => hnone D htie hnonzero hin⟩

/-- The statement that the class has no tie gives the statement
`Gtz.NoPrimitivePinnedTieOnClass 185` about the pinned ties. -/
theorem noPinnedTieOnClassOneEightyFive_of_noTie (hnone : NoTieOnClassOneEightyFive) :
    NoPrimitivePinnedTieOnClass 185 :=
  fun D htie _ hnonzero hin _ _ => hnone D htie hnonzero hin

/-- **IF THE HINGE IS CORRECT, THE CLASS HAS NO TIE.**  The hinge at `(6,3)` gives each tie a
parallel pair. A design of the class with fifteen nonzero pairings has no parallel pair. -/
theorem noTieOnClassOneEightyFive_of_hinge (hhinge : HingeHoldsAtSize 6 3) :
    NoTieOnClassOneEightyFive :=
  hingeOnClass_oneEightyFive_iff_noTieOnClassOneEightyFive.mp fun D htie _ _ hprim => by
    obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ := hhinge D htie
    exact hprim keptLabel dropLabel ratio hdistinct hparallel

/-! ## 2. The fully incoherent edge -/

/-- **THE FULLY INCOHERENT EDGE HAS A SHARE SUM THAT IS MORE THAN ONE.**  When the relabeling
`relabel` gives the link word `185`, the edge `{3, 4}` of the relabeled design is in four
incoherent triangles. The edge law `Gtz.one_lt_atomShare_add_atomShare_of_incoherentEdge` then
gives `s_(relabel 3) + s_(relabel 4) > 1`. -/
theorem one_lt_atomShare_add_atomShare_of_classOneEightyFive (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0)
    (relabel : Equiv.Perm (Fin 6)) (hword : linkWordOf (relabelDesign D relabel) = 185) :
    1 < atomShare D (relabel 3) + atomShare D (relabel 4) := by
  have hedge : IsFullyIncoherentEdge 185 3 4 :=
    (isFullyIncoherentEdge_representatives_iff 3 4).2.2.2.2.2.2.1.mpr (Or.inl ⟨rfl, rfl⟩)
  refine one_lt_atomShare_add_atomShare_of_incoherentEdge D hnonzero
    (relabel.injective.ne hedge.1) fun other hotherThree hotherFour => ?_
  have hotherThree' : relabel.symm other ≠ 3 := fun h =>
    hotherThree (by rw [← h, Equiv.apply_symm_apply])
  have hotherFour' : relabel.symm other ≠ 4 := fun h =>
    hotherFour (by rw [← h, Equiv.apply_symm_apply])
  have hread := sectorIncoherent_linkWordOf_relabelDesign D relabel 3 4 (relabel.symm other)
  rw [hword, hedge.2 _ hotherThree' hotherFour', Equiv.apply_symm_apply,
    sectorIncoherent_linkWordOf] at hread
  exact of_decide_eq_true hread.symm

/-- **ONE ATOM OF THE FULLY INCOHERENT EDGE IS HEAVY.**  The two shares have a sum that is more
than one. The two weights have a sum that is not more than one. As a result, one of the two
leverages is more than one. -/
theorem one_lt_leverage_of_classOneEightyFive (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0)
    (relabel : Equiv.Perm (Fin 6)) (hword : linkWordOf (relabelDesign D relabel) = 185) :
    1 < leverageOf (D.atom (relabel 3)) ∨ 1 < leverageOf (D.atom (relabel 4)) := by
  have hshare := one_lt_atomShare_add_atomShare_of_classOneEightyFive D hnonzero relabel hword
  by_contra hboth
  push Not at hboth
  obtain ⟨hthree, hfour⟩ := hboth
  have hne : relabel 3 ≠ relabel 4 := fun h => absurd (relabel.injective h) (by decide)
  have hweightThree := D.weight_pos (relabel 3)
  have hweightFour := D.weight_pos (relabel 4)
  have hpair : D.weight (relabel 3) + D.weight (relabel 4) ≤ 1 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({relabel 3, relabel 4} : Finset (Fin 6)))
      (fun i _ _ => (D.weight_pos i).le)
    rw [Finset.sum_pair hne, D.weight_sum_one] at hsub
    exact hsub
  rw [atomShare, atomShare] at hshare
  nlinarith [mul_le_mul_of_nonneg_left hthree hweightThree.le,
    mul_le_mul_of_nonneg_left hfour hweightFour.le]

/-! ## 3. The uniform weight and the class `21` -/

/-- **THE CLASS STATEMENT AT UNIFORM WEIGHT.**  Each design in the class of `representative` at
the uniform weight `1/6` with fifteen nonzero pairings has a dominating triple. -/
def UniformLinkClassDominator (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = (6 : ℝ)⁻¹) →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D → HasDominatingSubset D

/-- At a triple through the atom `0`, the incoherence bit of the chart dual is the negation of the
bit of the design. -/
private theorem decide_tripleParity_chartDual_base {design dual : WeightedDesign 6 3}
    (hdual : IsChartDual design dual)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing design c d ≠ 0)
    {second third : Fin 6} (hzeroSecond : (0 : Fin 6) ≠ second)
    (hzeroThird : (0 : Fin 6) ≠ third) (hsecondThird : second ≠ third) :
    decide (tripleParity dual 0 second third = -1)
      = !decide (tripleParity design 0 second third = -1) := by
  rw [tripleParity_chartDual hdual hzeroSecond hzeroThird hsecondThird
    (hnonzero 0 second hzeroSecond) (hnonzero 0 third hzeroThird)
    (hnonzero second third hsecondThird)]
  rcases tripleParity_eq_one_or_neg_one design 0 second third with hone | hneg
  · rw [hone]; norm_num
  · rw [hneg]; norm_num

/-- **THE CHART DUAL HAS THE COMPLEMENT WORD.**  Each of the ten base bits changes. -/
private theorem linkWordOf_chartDual_eq_complementBits {design dual : WeightedDesign 6 3}
    (hdual : IsChartDual design dual)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing design c d ≠ 0) :
    linkWordOf dual = packTenBits
      (!decide (tripleParity design 0 1 2 = -1)) (!decide (tripleParity design 0 1 3 = -1))
      (!decide (tripleParity design 0 1 4 = -1)) (!decide (tripleParity design 0 1 5 = -1))
      (!decide (tripleParity design 0 2 3 = -1)) (!decide (tripleParity design 0 2 4 = -1))
      (!decide (tripleParity design 0 2 5 = -1)) (!decide (tripleParity design 0 3 4 = -1))
      (!decide (tripleParity design 0 3 5 = -1)) (!decide (tripleParity design 0 4 5 = -1)) := by
  rw [linkWordOf
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 1) (third := 2)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 1) (third := 3)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 1) (third := 4)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 1) (third := 5)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 2) (third := 3)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 2) (third := 4)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 2) (third := 5)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 3) (third := 4)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 3) (third := 5)
      (by decide) (by decide) (by decide)
    , decide_tripleParity_chartDual_base hdual hnonzero (second := 4) (third := 5)
      (by decide) (by decide) (by decide)]

/-- **THE UNIFORM TRANSFER.**  If a relabeling changes the complement of the word `source` into
`target`, the uniform statement of `target` gives the uniform statement of `source`. The proof
uses the chart dual of a relabeled design. The uniform statement of `target` gives a dominating
triple of the dual. The complement of this triple dominates the relabeled design. -/
private theorem uniformLinkClassDominator_of_complement_relabel {source target complementWord : ℕ}
    (relabelToTarget : Equiv.Perm (Fin 6))
    (hbits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      packTenBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = source →
        packTenBits (!b0) (!b1) (!b2) (!b3) (!b4) (!b5) (!b6) (!b7) (!b8) (!b9)
          = complementWord)
    (hrelabel : relabelLinkWord relabelToTarget complementWord = target)
    (htarget : UniformLinkClassDominator target) : UniformLinkClassDominator source := by
  classical
  intro D huniform hnonzero hclass
  obtain ⟨relabel, hword⟩ := hclass
  set relabelled := relabelDesign D relabel with hrelabelled
  have huniformRelabelled : ∀ c, relabelled.weight c = (6 : ℝ)⁻¹ :=
    fun c => huniform (relabel c)
  have hnonzeroRelabelled : ∀ c d : Fin 6, c ≠ d → atomPairing relabelled c d ≠ 0 :=
    fun c d hne => hnonzero (relabel c) (relabel d) (fun h => hne (relabel.injective h))
  obtain ⟨dual, hdual⟩ := exists_isChartDual_sixThree relabelled
  have huniformDual : ∀ c, dual.weight c = (6 : ℝ)⁻¹ := by
    intro c
    rw [hdual.weight_eq]
    exact huniformRelabelled c
  have hnonzeroDual : ∀ c d : Fin 6, c ≠ d → atomPairing dual c d ≠ 0 := by
    intro c d hne
    rw [atomPairing_chartDual hdual hne]
    exact neg_ne_zero.mpr (hnonzeroRelabelled c d hne)
  have hwordDual : linkWordOf dual = complementWord := by
    rw [linkWordOf_chartDual_eq_complementBits hdual hnonzeroRelabelled]
    apply hbits
    rw [linkWordOf] at hword
    exact hword
  obtain ⟨C, hcard, hdomDual⟩ := htarget dual huniformDual hnonzeroDual
    ⟨relabelToTarget, by rw [linkWordOf_relabelDesign, hwordDual, hrelabel]⟩
  have hcardCompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  have hdomRelabelled : Dominates relabelled Cᶜ :=
    (dominates_iff_dominates_chartDual_compl_of_uniformWeight_sixThree hdual
      huniformRelabelled Cᶜ hcardCompl).mpr (by rw [compl_compl]; exact hdomDual)
  refine ⟨Cᶜ.map relabel.toEmbedding, by rw [Finset.card_map, hcardCompl], ?_⟩
  exact (dominates_relabelDesign_iff D relabel Cᶜ).mp hdomRelabelled

/-- The relabeling that changes the complement word `838` of `185` into the representative
`21`. -/
private def complementRelabelToTwentyOne : Equiv.Perm (Fin 6) :=
  ⟨![3, 0, 1, 2, 5, 4], ![1, 2, 3, 0, 5, 4], by decide, by decide⟩

/-- The relabeling that changes the complement word `1002` of `21` into the representative
`185`. -/
private def complementRelabelToOneEightyFive : Equiv.Perm (Fin 6) :=
  ⟨![1, 2, 3, 0, 5, 4], ![3, 0, 1, 2, 5, 4], by decide, by decide⟩

/-- **AT UNIFORM WEIGHT THE CLASSES `185` AND `21` HAVE ONE STATEMENT.**  The complement of the
two-graph of each word is in the class of the other word. The chart dual gives each of the two
uniform statements from the other. -/
theorem uniformLinkClassDominator_oneEightyFive_iff_twentyOne :
    UniformLinkClassDominator 185 ↔ UniformLinkClassDominator 21 := by
  constructor
  · exact uniformLinkClassDominator_of_complement_relabel (complementWord := 1002)
      complementRelabelToOneEightyFive (by decide) (by decide)
  · exact uniformLinkClassDominator_of_complement_relabel (complementWord := 838)
      complementRelabelToTwentyOne (by decide) (by decide)

/-- The class statement of `185` gives its statement at uniform weight. -/
theorem uniformLinkClassDominator_oneEightyFive_of_classOneEightyFiveDominator
    (hclass : ClassDominatorStatement 185) : UniformLinkClassDominator 185 :=
  fun D _ hnonzero hin => hclass D hnonzero hin

end Gtz
