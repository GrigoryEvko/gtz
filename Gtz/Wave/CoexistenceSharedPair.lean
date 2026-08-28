/-
# The coexistence formulation: a zero-determinant dominator against a failing triple

Lane F of the wave session.  The campaign's open surface is the two weak minor
families at a primitive `(6,3)` tie.  This module makes the COEXISTENCE
reduction kernel-official.  Under strict pair minors and heavy atoms, the
landed sign law reads a tie as one determinant statement: every triple gap
determinant is at most zero, and some triple gap determinant is exactly zero.
The enemy of the co-minor family is an independent triple with a negative gap
determinant.  At a tie that enemy must COEXIST with a dominator whose gap
determinant is exactly zero.  The two triples intersect in two, one, or zero
labels.  Three emptiness Props name the three cases, and the consumer theorem
turns the three Props into the co-minor family at one design.

Every conclusion below was searched in the tree before any proof was written.
These citations carry the heavy steps, in place of proofs:

* `Gtz.gapDet_nonpos_of_pairGapMinor_pos` and
  `Gtz.dominates_of_gapDet_eq_zero_of_pairGapMinor_pos` (`Gtz/Wave/TieSignLaw.lean`)
  carry the two halves of the tie equivalence.
* `Gtz.gapDet_eq_zero_of_dominates_of_isTie` (`Gtz/Wave/WeightedDetCapture.lean`)
  pins the dominator determinant to zero.
* `Gtz.tripleBracket_ne_zero_of_dominates` and `Gtz.det_subsetSum_triple`
  (`Gtz/Wave/DependencyAtomCap.lean`) make the dominator independent and
  transport independence between labelings of one set.
* `Gtz.card_inter_lt_of_card_eq_of_ne` and
  `Gtz.eq_compl_of_card_inter_eq_zero_sixThree`
  (`Gtz/Quantitative/ActiveOverlapPatternsSixThree.lean`) give the overlap cap
  and the complement identity of the disjoint case.
* `Gtz.tripleGapDet_eq_pairGapMinor_mul_sub_pairAdjugateForm`
  (`Gtz/Wave/CapturedPlaneFrame.lean`) is the criticality engine of the
  shared-pair frame.
* `Gtz.nullProbe_reproduction_triple`, `Gtz.nullProbe_readings_resolve`,
  `Gtz.nullProbe_row_first/second/third`, `Gtz.adjugate_cross_first/second`
  (`Gtz/Wave/NullProbeAdjugateLaw.lean`) carry the null-probe calculus.
* `Gtz.det_add_atomMatrix_fin_three` and `Gtz.insertGap_eq_gap_add_atomMatrix`
  (`Gtz/Design/PlaneBranchComplementSelector.lean`) carry the rank-one
  determinant update.
* `Gtz.dominates_insert_of_dominates` (`Gtz/Wave/FourSetResolventCap.lean`)
  makes every superset of a dominator a dominator.
* `Gtz.forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie`
  (`Gtz/Wave/PrimitiveTieSharpTransport.lean`) is the five-set clause that the
  complement-reading law consumes.

With the landed chain through
`Gtz.supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg` and the
captured-plane assembly, the three coexistence Props together with the strict
pair family close the campaign.  This module does not land that composition.
The composition is family-level assembly, and the coordinator owns it.
-/
import Gtz.Wave.TieSignLaw
import Gtz.Wave.NullProbeFourSetLaw
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.CapturedPlaneFrame
import Gtz.Wave.ComplementPairDeterminantLaw
import Gtz.Wave.DependencyAtomCap
import Gtz.Wave.FourSetResolventCap
import Gtz.Wave.RefusalDirectionSelector
import Gtz.Quantitative.ActiveOverlapPatternsSixThree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The tie is one determinant statement

At a design with heavy atoms and strict pair minors, the twenty gap
determinants decide the tie.  The forward half spends the landed sign law and
the landed dominator zero.  The backward half spends the landed equality
companion and the positive determinant of a positive definite gap. -/

/-- **THE TIE EQUIVALENCE.**  At a heavy strict-minor design, a tie says
exactly: every card-three gap determinant is at most zero, and some card-three
gap determinant is exactly zero.  At a primitive `(6,3)` tie the landed
all-heavy package discharges the heaviness hypothesis. -/
theorem isTie_iff_forall_gapDet_nonpos_and_exists_gapDet_zero
    (D : WeightedDesign m 3)
    (hheavy : ∀ c, 1 < leverageOf (D.atom c))
    (hstrict : ∀ a b : Fin m, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b)) :
    IsTie D
      ↔ (∀ T : Finset (Fin m), T.card = 3 → (subsetSum D T - 1).det ≤ 0)
        ∧ (∃ T : Finset (Fin m), T.card = 3 ∧ (subsetSum D T - 1).det = 0) := by
  constructor
  · intro htie
    refine ⟨fun T hcard => ?_, ?_⟩
    · obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hcard
      subst hTeq
      exact gapDet_nonpos_of_pairGapMinor_pos D htie.2 hxy hxz hyz
        (hstrict x y hxy) (hheavy x) (hheavy y)
    · obtain ⟨C, hcard, hdom⟩ := htie.1
      exact ⟨C, hcard, gapDet_eq_zero_of_dominates_of_isTie D htie hcard hdom⟩
  · rintro ⟨hall, T, hcard, hzero⟩
    constructor
    · obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hcard
      subst hTeq
      exact ⟨_, hcard, dominates_of_gapDet_eq_zero_of_pairGapMinor_pos D hxy hxz hyz
        (hstrict x y hxy) (hheavy x) hzero⟩
    · intro C hcardC hpd
      exact absurd (hall C hcardC) (not_le.mpr hpd.det_pos)

/-! ## 2. The coexistence extraction

A tie owns a dominator.  The dominator has gap determinant exactly zero and a
nonzero bracket.  Next to a failing triple the dominator is a different set. -/

/-- **A TIE OWNS AN INDEPENDENT ZERO-DETERMINANT DOMINATOR.**  The labels come
from the card-three clause of the tie.  The determinant zero is the landed
capture, and the independence is the landed bracket law of a dominator. -/
theorem exists_zeroDet_dominator_labels_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) :
    ∃ p q r : Fin m, p ≠ q ∧ p ≠ r ∧ q ≠ r
      ∧ Dominates D ({p, q, r} : Finset (Fin m))
      ∧ (subsetSum D ({p, q, r} : Finset (Fin m)) - 1).det = 0
      ∧ tripleBracket (D.atom p) (D.atom q) (D.atom r) ≠ 0 := by
  obtain ⟨C, hcard, hdom⟩ := htie.1
  obtain ⟨p, q, r, hpq, hpr, hqr, hCeq⟩ := Finset.card_eq_three.mp hcard
  subst hCeq
  exact ⟨p, q, r, hpq, hpr, hqr, hdom,
    gapDet_eq_zero_of_dominates_of_isTie D htie hcard hdom,
    tripleBracket_ne_zero_of_dominates D hpq hpr hqr hdom⟩

/-- **THE COEXISTENCE.**  A triple with a negative gap determinant at a tie
forces a coexistent dominator: a DIFFERENT card-three set with determinant
exactly zero, weak domination, and a nonzero bracket.  The two sets differ
because their determinants differ. -/
theorem coexistence_of_isTie_of_gapDet_neg (D : WeightedDesign m 3)
    (htie : IsTie D) {x y z : Fin m}
    (hneg : (subsetSum D ({x, y, z} : Finset (Fin m)) - 1).det < 0) :
    ∃ p q r : Fin m, p ≠ q ∧ p ≠ r ∧ q ≠ r
      ∧ Dominates D ({p, q, r} : Finset (Fin m))
      ∧ (subsetSum D ({p, q, r} : Finset (Fin m)) - 1).det = 0
      ∧ tripleBracket (D.atom p) (D.atom q) (D.atom r) ≠ 0
      ∧ ({p, q, r} : Finset (Fin m)) ≠ ({x, y, z} : Finset (Fin m)) := by
  obtain ⟨p, q, r, hpq, hpr, hqr, hdom, hzero, hbr⟩ :=
    exists_zeroDet_dominator_labels_of_isTie D htie
  refine ⟨p, q, r, hpq, hpr, hqr, hdom, hzero, hbr, fun heq => ?_⟩
  rw [heq] at hzero
  exact absurd hzero (ne_of_lt hneg)

/-! ## 3. The overlap glue

Two distinct card-three sets intersect in at most two labels.  The two
positive overlap counts have canonical label forms.  The zero overlap is the
landed complement identity. -/

/-- **THE SHARED-PAIR LABELS.**  Two card-three sets with a card-two
intersection are `{a, b, e}` and `{a, b, w}` with four distinct labels. -/
theorem exists_sharedPair_labels_of_inter_card_two {α : Type*} [DecidableEq α]
    {S T : Finset α} (hS : S.card = 3) (hT : T.card = 3)
    (hinter : (S ∩ T).card = 2) :
    ∃ a b e w : α, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ a ≠ w ∧ b ≠ w ∧ e ≠ w
      ∧ S = {a, b, e} ∧ T = {a, b, w} := by
  obtain ⟨a, b, hab, hI⟩ := Finset.card_eq_two.mp hinter
  have hsubS : S ∩ T ⊆ S := Finset.inter_subset_left
  have hsubT : S ∩ T ⊆ T := Finset.inter_subset_right
  have hcardS : (S \ (S ∩ T)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsubS, hS, hinter]
  have hcardT : (T \ (S ∩ T)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsubT, hT, hinter]
  obtain ⟨e, hE⟩ := Finset.card_eq_one.mp hcardS
  obtain ⟨w, hW⟩ := Finset.card_eq_one.mp hcardT
  have he_mem : e ∈ S \ (S ∩ T) := by rw [hE]; exact Finset.mem_singleton_self e
  have hw_mem : w ∈ T \ (S ∩ T) := by rw [hW]; exact Finset.mem_singleton_self w
  obtain ⟨heS, heI⟩ := Finset.mem_sdiff.mp he_mem
  obtain ⟨hwT, hwI⟩ := Finset.mem_sdiff.mp hw_mem
  have haI : a ∈ S ∩ T := by rw [hI]; simp
  have hbI : b ∈ S ∩ T := by rw [hI]; simp
  have haS : a ∈ S := (Finset.mem_inter.mp haI).1
  have hbS : b ∈ S := (Finset.mem_inter.mp hbI).1
  have haT : a ∈ T := (Finset.mem_inter.mp haI).2
  have hbT : b ∈ T := (Finset.mem_inter.mp hbI).2
  have hwS : w ∉ S := fun hwS => hwI (Finset.mem_inter.mpr ⟨hwS, hwT⟩)
  have hae : a ≠ e := fun h => heI (h ▸ haI)
  have hbe : b ≠ e := fun h => heI (h ▸ hbI)
  have haw : a ≠ w := fun h => hwI (h ▸ haI)
  have hbw : b ≠ w := fun h => hwI (h ▸ hbI)
  have hew : e ≠ w := fun h => hwS (h ▸ heS)
  have hcardABE : ({a, b, e} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hae]),
      Finset.card_insert_of_notMem (by simp [hbe]), Finset.card_singleton]
  have hcardABW : ({a, b, w} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, haw]),
      Finset.card_insert_of_notMem (by simp [hbw]), Finset.card_singleton]
  have hSeq : S = ({a, b, e} : Finset α) := by
    refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact haS
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hbS
      rw [Finset.mem_singleton.mp ht]
      exact heS
    · exact le_of_eq (hS.trans hcardABE.symm)
  have hTeq : T = ({a, b, w} : Finset α) := by
    refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact haT
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hbT
      rw [Finset.mem_singleton.mp ht]
      exact hwT
    · exact le_of_eq (hT.trans hcardABW.symm)
  exact ⟨a, b, e, w, hab, hae, hbe, haw, hbw, hew, hSeq, hTeq⟩

/-- **THE SHARED-ATOM LABELS.**  Two card-three sets with a card-one
intersection are `{a, e1, e2}` and `{a, w1, w2}` with five distinct labels. -/
theorem exists_sharedAtom_labels_of_inter_card_one {α : Type*} [DecidableEq α]
    {S T : Finset α} (hS : S.card = 3) (hT : T.card = 3)
    (hinter : (S ∩ T).card = 1) :
    ∃ a e1 e2 w1 w2 : α,
      a ≠ e1 ∧ a ≠ e2 ∧ e1 ≠ e2 ∧ a ≠ w1 ∧ a ≠ w2 ∧ w1 ≠ w2
      ∧ e1 ≠ w1 ∧ e1 ≠ w2 ∧ e2 ≠ w1 ∧ e2 ≠ w2
      ∧ S = {a, e1, e2} ∧ T = {a, w1, w2} := by
  obtain ⟨a, hI⟩ := Finset.card_eq_one.mp hinter
  have hsubS : S ∩ T ⊆ S := Finset.inter_subset_left
  have hsubT : S ∩ T ⊆ T := Finset.inter_subset_right
  have hcardS : (S \ (S ∩ T)).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsubS, hS, hinter]
  have hcardT : (T \ (S ∩ T)).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsubT, hT, hinter]
  obtain ⟨e1, e2, he12, hE⟩ := Finset.card_eq_two.mp hcardS
  obtain ⟨w1, w2, hw12, hW⟩ := Finset.card_eq_two.mp hcardT
  have haI : a ∈ S ∩ T := by rw [hI]; exact Finset.mem_singleton_self a
  have haS : a ∈ S := (Finset.mem_inter.mp haI).1
  have haT : a ∈ T := (Finset.mem_inter.mp haI).2
  have he1_mem : e1 ∈ S \ (S ∩ T) := by rw [hE]; simp
  have he2_mem : e2 ∈ S \ (S ∩ T) := by rw [hE]; simp
  have hw1_mem : w1 ∈ T \ (S ∩ T) := by rw [hW]; simp
  have hw2_mem : w2 ∈ T \ (S ∩ T) := by rw [hW]; simp
  obtain ⟨he1S, he1I⟩ := Finset.mem_sdiff.mp he1_mem
  obtain ⟨he2S, he2I⟩ := Finset.mem_sdiff.mp he2_mem
  obtain ⟨hw1T, hw1I⟩ := Finset.mem_sdiff.mp hw1_mem
  obtain ⟨hw2T, hw2I⟩ := Finset.mem_sdiff.mp hw2_mem
  have hw1S : w1 ∉ S := fun hmem => hw1I (Finset.mem_inter.mpr ⟨hmem, hw1T⟩)
  have hw2S : w2 ∉ S := fun hmem => hw2I (Finset.mem_inter.mpr ⟨hmem, hw2T⟩)
  have hae1 : a ≠ e1 := fun h => he1I (h ▸ haI)
  have hae2 : a ≠ e2 := fun h => he2I (h ▸ haI)
  have haw1 : a ≠ w1 := fun h => hw1I (h ▸ haI)
  have haw2 : a ≠ w2 := fun h => hw2I (h ▸ haI)
  have he1w1 : e1 ≠ w1 := fun h => hw1S (h ▸ he1S)
  have he1w2 : e1 ≠ w2 := fun h => hw2S (h ▸ he1S)
  have he2w1 : e2 ≠ w1 := fun h => hw1S (h ▸ he2S)
  have he2w2 : e2 ≠ w2 := fun h => hw2S (h ▸ he2S)
  have hcardE : ({a, e1, e2} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hae1, hae2]),
      Finset.card_insert_of_notMem (by simp [he12]), Finset.card_singleton]
  have hcardW : ({a, w1, w2} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [haw1, haw2]),
      Finset.card_insert_of_notMem (by simp [hw12]), Finset.card_singleton]
  have hSeq : S = ({a, e1, e2} : Finset α) := by
    refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact haS
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact he1S
      rw [Finset.mem_singleton.mp ht]
      exact he2S
    · exact le_of_eq (hS.trans hcardE.symm)
  have hTeq : T = ({a, w1, w2} : Finset α) := by
    refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact haT
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hw1T
      rw [Finset.mem_singleton.mp ht]
      exact hw2T
    · exact le_of_eq (hT.trans hcardW.symm)
  exact ⟨a, e1, e2, w1, w2, hae1, hae2, he12, haw1, haw2, hw12,
    he1w1, he1w2, he2w1, he2w2, hSeq, hTeq⟩

/-! ## 4. The three coexistence Props

Each Prop refuses one overlap case of the coexistence.  The labels are
canonical for the case.  Each Prop is OPEN.  Together with the strict pair
family, the three Props give the co-minor family at one design through the
consumer below. -/

/-- **THE SHARED-PAIR CASE IS EMPTY** (OPEN).  At a primitive `(6,3)` tie with
strict pair minors, no independent triple `{a, b, e}` with a negative gap
determinant coexists with a dominator `{a, b, w}` on the same pair. -/
def SharedPairCoexistenceEmptySixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    (∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b)) →
    ∀ a b e w : Fin 6, a ≠ b → a ≠ e → b ≠ e → a ≠ w → b ≠ w → e ≠ w →
      tripleBracket (D.atom a) (D.atom b) (D.atom e) ≠ 0 →
      (subsetSum D ({a, b, e} : Finset (Fin 6)) - 1).det < 0 →
      Dominates D ({a, b, w} : Finset (Fin 6)) → False

/-- **THE SHARED-ATOM CASE IS EMPTY** (OPEN).  At a primitive `(6,3)` tie with
strict pair minors, no independent triple `{a, e1, e2}` with a negative gap
determinant coexists with a dominator `{a, w1, w2}` on the same single atom. -/
def SharedAtomCoexistenceEmptySixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    (∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b)) →
    ∀ a e1 e2 w1 w2 : Fin 6,
      a ≠ e1 → a ≠ e2 → e1 ≠ e2 → a ≠ w1 → a ≠ w2 → w1 ≠ w2 →
      e1 ≠ w1 → e1 ≠ w2 → e2 ≠ w1 → e2 ≠ w2 →
      tripleBracket (D.atom a) (D.atom e1) (D.atom e2) ≠ 0 →
      (subsetSum D ({a, e1, e2} : Finset (Fin 6)) - 1).det < 0 →
      Dominates D ({a, w1, w2} : Finset (Fin 6)) → False

/-- **THE DISJOINT CASE IS EMPTY** (OPEN).  At a primitive `(6,3)` tie with
strict pair minors, no independent triple `{x, y, z}` with a negative gap
determinant coexists with a dominator on its exact complement.  Two disjoint
card-three sets of `Fin 6` are complements, so the complement form carries the
whole case. -/
def DisjointCoexistenceEmptySixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    (∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b)) →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
      (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det < 0 →
      Dominates D (({x, y, z} : Finset (Fin 6))ᶜ) → False

/-! ## 5. The consumer: the three Props give the co-minor family at one design -/

/-- **THE CONSUMER.**  The three coexistence Props, at a primitive `(6,3)` tie
with strict pair minors, give the co-minor family at that design: every
independent triple has a nonnegative gap determinant.  The conclusion is the
per-design body of `Gtz.CoMinorNonnegSixThree`.  A negative determinant would
force a coexistent zero-determinant dominator, the overlap trichotomy sends
the pair of triples to one of the three cases, and the case Prop refuses it.

The `(6,3)` fence `Gtz.shareWeightFenceDesign` is a negative control: it
carries a strict dominator, so `Gtz.IsTie` fails there and every statement of
this module is silent on it. -/
theorem coMinorNonnegAt_of_coexistenceEmpty
    (hshared2 : SharedPairCoexistenceEmptySixThree)
    (hshared1 : SharedAtomCoexistenceEmptySixThree)
    (hshared0 : DisjointCoexistenceEmptySixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b)) :
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
      0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det := by
  intro x y z hxy hxz hyz hbr
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨p, q, r, hpq, hpr, hqr, hdom, hzero, hbrT, hne⟩ :=
    coexistence_of_isTie_of_gapDet_neg D htie hcon
  have hlt : ((({x, y, z} : Finset (Fin 6)) ∩ {p, q, r}).card) < 3 :=
    card_inter_lt_of_card_eq_of_ne (card_triple_eq hxy hxz hyz)
      (card_triple_eq hpq hpr hqr) (Ne.symm hne)
  rcases (by omega : (({x, y, z} : Finset (Fin 6)) ∩ {p, q, r}).card = 0
      ∨ (({x, y, z} : Finset (Fin 6)) ∩ {p, q, r}).card = 1
      ∨ (({x, y, z} : Finset (Fin 6)) ∩ {p, q, r}).card = 2) with c0 | c1 | c2
  · have hcompl : ({p, q, r} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6))ᶜ :=
      eq_compl_of_card_inter_eq_zero_sixThree (card_triple_eq hxy hxz hyz)
        (card_triple_eq hpq hpr hqr) c0
    have hdomC : Dominates D (({x, y, z} : Finset (Fin 6))ᶜ) := by
      rw [← hcompl]; exact hdom
    exact hshared0 D htie hprim hstrict x y z hxy hxz hyz hbr hcon hdomC
  · obtain ⟨a, e1, e2, w1, w2, hae1, hae2, he12, haw1, haw2, hw12,
      he1w1, he1w2, he2w1, he2w2, hSeq, hTeq⟩ :=
      exists_sharedAtom_labels_of_inter_card_one (card_triple_eq hxy hxz hyz)
        (card_triple_eq hpq hpr hqr) c1
    have hdetS : (subsetSum D ({a, e1, e2} : Finset (Fin 6)) - 1).det < 0 := by
      rw [← hSeq]; exact hcon
    have hbrS : tripleBracket (D.atom a) (D.atom e1) (D.atom e2) ≠ 0 := by
      intro h0
      apply hbr
      have hdet1 := det_subsetSum_triple D hxy hxz hyz
      have hdet2 := det_subsetSum_triple D hae1 hae2 he12
      rw [← hSeq] at hdet2
      rw [hdet2, h0] at hdet1
      have hz : tripleBracket (D.atom x) (D.atom y) (D.atom z) ^ 2 = 0 := by
        rw [← hdet1]; ring
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
    have hdomT : Dominates D ({a, w1, w2} : Finset (Fin 6)) := by
      rw [← hTeq]; exact hdom
    exact hshared1 D htie hprim hstrict a e1 e2 w1 w2 hae1 hae2 he12 haw1 haw2
      hw12 he1w1 he1w2 he2w1 he2w2 hbrS hdetS hdomT
  · obtain ⟨a, b, e, w, hab, hae, hbe, haw, hbw, hew, hSeq, hTeq⟩ :=
      exists_sharedPair_labels_of_inter_card_two (card_triple_eq hxy hxz hyz)
        (card_triple_eq hpq hpr hqr) c2
    have hdetS : (subsetSum D ({a, b, e} : Finset (Fin 6)) - 1).det < 0 := by
      rw [← hSeq]; exact hcon
    have hbrS : tripleBracket (D.atom a) (D.atom b) (D.atom e) ≠ 0 := by
      intro h0
      apply hbr
      have hdet1 := det_subsetSum_triple D hxy hxz hyz
      have hdet2 := det_subsetSum_triple D hab hae hbe
      rw [← hSeq] at hdet2
      rw [hdet2, h0] at hdet1
      have hz : tripleBracket (D.atom x) (D.atom y) (D.atom z) ^ 2 = 0 := by
        rw [← hdet1]; ring
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
    have hdomT : Dominates D ({a, b, w} : Finset (Fin 6)) := by
      rw [← hTeq]; exact hdom
    exact hshared2 D htie hprim hstrict a b e w hab hae hbe haw hbw hew
      hbrS hdetS hdomT

/-! ## 6. The shared-pair frame: the criticality equations

Fix the pair `{a, b}`, the enemy `{a, b, e}` and the dominator `{a, b, w}`.
The landed engine reads every completion determinant through one quadratic,
the pair adjugate form.  The dominator sits exactly at criticality.  The
enemy reads the form above criticality by exactly its determinant deficit. -/

/-- **THE ADJUGATE FORM IS THE DETERMINANT, REARRANGED.**  The pair adjugate
form at a third atom is the third excess times the pair minor, minus the gap
determinant of the triple.  Unconditional. -/
theorem pairAdjugateForm_eq_excess_mul_pairGapMinor_sub_gapDet
    (D : WeightedDesign m 3)
    {a b e : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    pairAdjugateForm D a b (D.atom e)
      = (leverageOf (D.atom e) - 1) * pairGapMinor (D.atom a) (D.atom b)
        - (subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det := by
  rw [subsetSum_gapDet_eq_tripleGapDet D a b e hab hae hbe,
    tripleGapDet_eq_pairGapMinor_mul_sub_pairAdjugateForm D a b e]
  ring

/-- **THE DOMINATOR IS CRITICAL.**  A zero gap determinant puts the third atom
exactly at the criticality value of the pair adjugate form. -/
theorem pairAdjugateForm_critical_of_gapDet_zero (D : WeightedDesign m 3)
    {a b w : Fin m} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (hzero : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1).det = 0) :
    pairAdjugateForm D a b (D.atom w)
      = (leverageOf (D.atom w) - 1) * pairGapMinor (D.atom a) (D.atom b) := by
  have h := pairAdjugateForm_eq_excess_mul_pairGapMinor_sub_gapDet D hab haw hbw
  rw [hzero] at h
  linarith

/-- **THE ENEMY READS ABOVE CRITICALITY.**  A negative gap determinant puts
the third atom strictly above the criticality value, and the excess is exactly
the determinant deficit. -/
theorem excess_mul_pairGapMinor_lt_pairAdjugateForm_of_gapDet_neg
    (D : WeightedDesign m 3)
    {a b e : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hneg : (subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det < 0) :
    (leverageOf (D.atom e) - 1) * pairGapMinor (D.atom a) (D.atom b)
      < pairAdjugateForm D a b (D.atom e) := by
  have h := pairAdjugateForm_eq_excess_mul_pairGapMinor_sub_gapDet D hab hae hbe
  linarith

/-- **THE INTERACTION IDENTITY.**  The enemy and the dominator read the SAME
pair adjugate form.  The difference of the two readings is the leverage
difference times the pair minor, plus the determinant difference.
Unconditional. -/
theorem pairAdjugateForm_sharedPair_difference (D : WeightedDesign m 3)
    {a b e w : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) :
    pairAdjugateForm D a b (D.atom e) - pairAdjugateForm D a b (D.atom w)
      = (leverageOf (D.atom e) - leverageOf (D.atom w))
          * pairGapMinor (D.atom a) (D.atom b)
        + ((subsetSum D ({a, b, w} : Finset (Fin m)) - 1).det
            - (subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det) := by
  have h1 := pairAdjugateForm_eq_excess_mul_pairGapMinor_sub_gapDet D hab hae hbe
  have h2 := pairAdjugateForm_eq_excess_mul_pairGapMinor_sub_gapDet D hab haw hbw
  rw [h1, h2]
  ring

/-- The interaction identity at the coexistence data: the dominator term is
zero, and the determinant difference becomes the deficit `-det`. -/
theorem pairAdjugateForm_difference_of_coexistence (D : WeightedDesign m 3)
    {a b e w : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    (hzero : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1).det = 0) :
    pairAdjugateForm D a b (D.atom e) - pairAdjugateForm D a b (D.atom w)
      = (leverageOf (D.atom e) - leverageOf (D.atom w))
          * pairGapMinor (D.atom a) (D.atom b)
        + -((subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det) := by
  have h := pairAdjugateForm_sharedPair_difference D hab hae hbe haw hbw
  rw [hzero] at h
  linarith

/-! ## 7. The null probe of a dominator at a tie

At a tie, a dominator's gap determinant is zero, so the gap has a nonzero
kernel vector.  The landed reproduction and resolution laws then read the
probe through the three atoms.  The near-relative
`Gtz.subsetSum_mulVec_eq_self_of_tight` asks for domination and a zero form
value.  The lemma here starts from the kernel equation alone. -/

/-- **A DOMINATOR AT A TIE HAS A NULL PROBE.**  The determinant is zero by the
landed capture, and a zero determinant over a field is a nonzero kernel
vector. -/
theorem exists_nullProbe_of_dominates_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) {T : Finset (Fin m)} (hcard : T.card = 3)
    (hdom : Dominates D T) :
    ∃ u : Fin 3 → ℝ, u ≠ 0 ∧ (subsetSum D T - 1) *ᵥ u = 0 := by
  have hdet := gapDet_eq_zero_of_dominates_of_isTie D htie hcard hdom
  obtain ⟨u, hu, hnull⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact ⟨u, hu, hnull⟩

/-- A kernel vector of the gap is a fixed vector of the subset sum. -/
theorem subsetSum_mulVec_eq_self_of_gap_mulVec_zero (D : WeightedDesign m 3)
    {T : Finset (Fin m)} {u : Fin 3 → ℝ}
    (hnull : (subsetSum D T - 1) *ᵥ u = 0) :
    subsetSum D T *ᵥ u = u := by
  have h := hnull
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
  exact h

/-- **THE NULL-PROBE PACKAGE OF A DOMINATOR AT A TIE.**  One probe carries the
reproduction identity and the resolution of its square into the three squared
readings.  The reproduction is the landed
`Gtz.nullProbe_reproduction_triple`, and the resolution is the landed
`Gtz.nullProbe_readings_resolve`. -/
theorem nullProbe_package_of_dominates_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) {a b w : Fin m} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (hdom : Dominates D ({a, b, w} : Finset (Fin m))) :
    ∃ u : Fin 3 → ℝ, u ≠ 0
      ∧ (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ u = 0
      ∧ (D.atom a ⬝ᵥ u) • D.atom a + (D.atom b ⬝ᵥ u) • D.atom b
          + (D.atom w ⬝ᵥ u) • D.atom w = u
      ∧ (D.atom a ⬝ᵥ u) ^ 2 + (D.atom b ⬝ᵥ u) ^ 2 + (D.atom w ⬝ᵥ u) ^ 2
          = u ⬝ᵥ u := by
  obtain ⟨u, hu, hnull⟩ := exists_nullProbe_of_dominates_of_isTie D htie
    (card_triple_eq hab haw hbw) hdom
  have hfix := subsetSum_mulVec_eq_self_of_gap_mulVec_zero D hnull
  have hrep := nullProbe_reproduction_triple D hab haw hbw hfix
  exact ⟨u, hu, hnull, hrep, nullProbe_readings_resolve _ _ _ u hrep⟩

/-! ## 8. Strict pair minors make every reading of the probe nonzero

The landed cross identities of the adjugate law are scale-free.  With the
three pair minors of the triple strictly positive, one vanished reading kills
the other two, and the reproduction then kills the probe. -/

/-- **ALL THREE READINGS ARE NONZERO.**  A nonzero probe that the triple
reproduces has three nonzero readings when the three pair minors of the
triple are strictly positive.  Scale-free: no unit normalization enters. -/
theorem readings_ne_zero_of_nullProbe_of_pairGapMinor_pos (D : WeightedDesign m 3)
    {a b w : Fin m}
    (hqab : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hqaw : 0 < pairGapMinor (D.atom a) (D.atom w))
    (hqbw : 0 < pairGapMinor (D.atom b) (D.atom w))
    {u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hrep : (D.atom a ⬝ᵥ u) • D.atom a + (D.atom b ⬝ᵥ u) • D.atom b
        + (D.atom w ⬝ᵥ u) • D.atom w = u) :
    D.atom a ⬝ᵥ u ≠ 0 ∧ D.atom b ⬝ᵥ u ≠ 0 ∧ D.atom w ⬝ᵥ u ≠ 0 := by
  have hrow1 := nullProbe_row_first (D.atom a) (D.atom b) (D.atom w) u hrep
  have hrow2 := nullProbe_row_second (D.atom a) (D.atom b) (D.atom w) u hrep
  have hrow3 := nullProbe_row_third (D.atom a) (D.atom b) (D.atom w) u hrep
  have hc1 := adjugate_cross_first (leverageOf (D.atom a) - 1)
    (leverageOf (D.atom b) - 1) (leverageOf (D.atom w) - 1)
    (D.atom a ⬝ᵥ D.atom b) (D.atom a ⬝ᵥ D.atom w) (D.atom b ⬝ᵥ D.atom w)
    (D.atom a ⬝ᵥ u) (D.atom b ⬝ᵥ u) (D.atom w ⬝ᵥ u) hrow1 hrow2 hrow3
  have hc2 := adjugate_cross_second (leverageOf (D.atom a) - 1)
    (leverageOf (D.atom b) - 1) (leverageOf (D.atom w) - 1)
    (D.atom a ⬝ᵥ D.atom b) (D.atom a ⬝ᵥ D.atom w) (D.atom b ⬝ᵥ D.atom w)
    (D.atom a ⬝ᵥ u) (D.atom b ⬝ᵥ u) (D.atom w ⬝ᵥ u) hrow1 hrow2 hrow3
  have hkey1 : pairGapMinor (D.atom b) (D.atom w) * (D.atom b ⬝ᵥ u) ^ 2
      = pairGapMinor (D.atom a) (D.atom w) * (D.atom a ⬝ᵥ u) ^ 2 := by
    simp only [pairGapMinor]
    linear_combination hc1
  have hkey2 : pairGapMinor (D.atom b) (D.atom w) * (D.atom w ⬝ᵥ u) ^ 2
      = pairGapMinor (D.atom a) (D.atom b) * (D.atom a ⬝ᵥ u) ^ 2 := by
    simp only [pairGapMinor]
    linear_combination hc2
  have hra : D.atom a ⬝ᵥ u ≠ 0 := by
    intro h0
    have hb0 : D.atom b ⬝ᵥ u = 0 := by
      have hzero : pairGapMinor (D.atom b) (D.atom w) * (D.atom b ⬝ᵥ u) ^ 2 = 0 := by
        rw [hkey1, h0]; ring
      have hsq := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hqbw)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    have hw0 : D.atom w ⬝ᵥ u = 0 := by
      have hzero : pairGapMinor (D.atom b) (D.atom w) * (D.atom w ⬝ᵥ u) ^ 2 = 0 := by
        rw [hkey2, h0]; ring
      have hsq := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hqbw)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    apply hu
    have hzero := hrep
    rw [h0, hb0, hw0] at hzero
    simpa using hzero.symm
  refine ⟨hra, ?_, ?_⟩
  · intro h0
    apply hra
    have hzero : pairGapMinor (D.atom a) (D.atom w) * (D.atom a ⬝ᵥ u) ^ 2 = 0 := by
      rw [← hkey1, h0]; ring
    have hsq := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hqaw)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  · intro h0
    apply hra
    have hzero : pairGapMinor (D.atom a) (D.atom b) * (D.atom a ⬝ᵥ u) ^ 2 = 0 := by
      rw [← hkey2, h0]; ring
    have hsq := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hqab)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq

/-- **THE KERNEL IS A LINE.**  Two kernel vectors of one strict-minor triple
gap are proportional.  The difference combination that kills the first
reading is a kernel vector with a zero reading, and the readings law forces
it to vanish.  The landed `Gtz.eq_div_smul_of_smul_eq_smul` divides out the
nonzero coefficient. -/
theorem nullSpace_line_of_pairGapMinor_pos (D : WeightedDesign m 3)
    {a b w : Fin m} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (hqab : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hqaw : 0 < pairGapMinor (D.atom a) (D.atom w))
    (hqbw : 0 < pairGapMinor (D.atom b) (D.atom w))
    {u v : Fin 3 → ℝ} (hu : u ≠ 0)
    (hnullu : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ u = 0)
    (hnullv : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ v = 0) :
    ∃ c : ℝ, v = c • u := by
  have hfixu := subsetSum_mulVec_eq_self_of_gap_mulVec_zero D hnullu
  have hrepu := nullProbe_reproduction_triple D hab haw hbw hfixu
  obtain ⟨hra, -, -⟩ := readings_ne_zero_of_nullProbe_of_pairGapMinor_pos D
    hqab hqaw hqbw hu hrepu
  have hnullp : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1)
      *ᵥ ((D.atom a ⬝ᵥ u) • v - (D.atom a ⬝ᵥ v) • u) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hnullu, hnullv,
      smul_zero, smul_zero, sub_zero]
  have hap : D.atom a ⬝ᵥ ((D.atom a ⬝ᵥ u) • v - (D.atom a ⬝ᵥ v) • u) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hp0 : (D.atom a ⬝ᵥ u) • v - (D.atom a ⬝ᵥ v) • u = 0 := by
    by_contra hpne
    have hfixp := subsetSum_mulVec_eq_self_of_gap_mulVec_zero D hnullp
    have hrepp := nullProbe_reproduction_triple D hab haw hbw hfixp
    obtain ⟨hpa, -, -⟩ := readings_ne_zero_of_nullProbe_of_pairGapMinor_pos D
      hqab hqaw hqbw hpne hrepp
    exact hpa hap
  have hcombo : (D.atom a ⬝ᵥ u) • v = (D.atom a ⬝ᵥ v) • u := sub_eq_zero.mp hp0
  exact ⟨D.atom a ⬝ᵥ v / (D.atom a ⬝ᵥ u),
    eq_div_smul_of_smul_eq_smul hra hcombo⟩

/-! ## 9. The complement reads the probe away from every erasure

The five-set clause of a primitive tie is strictly positive definite.  Read
at a dominator null probe, the five-set form is exactly the complement
readings.  So the complement reads the probe even after one erasure: no two
complement atoms are blind together.  The landed
`Gtz.exists_compl_dotProduct_ne_zero_of_nullDirection` gives one complement
reading with no tie.  The erasure form here is strictly stronger and consumes
the five-set clause. -/

/-- **THE GAP FORM SPLITS OVER A SUBSET.**  The form of a larger selection is
the form of the smaller one plus the squared readings of the difference. -/
theorem quadForm_gap_split_of_subset (D : WeightedDesign m 3)
    {T A : Finset (Fin m)} (hTA : T ⊆ A) (u : Fin 3 → ℝ) :
    u ⬝ᵥ ((subsetSum D A - 1) *ᵥ u)
      = u ⬝ᵥ ((subsetSum D T - 1) *ᵥ u)
        + ∑ f ∈ A \ T, (D.atom f ⬝ᵥ u) ^ 2 := by
  have hsum : subsetSum D T + ∑ f ∈ A \ T, atomMatrix (D.atom f)
      = subsetSum D A := by
    rw [subsetSum, subsetSum, add_comm]
    exact Finset.sum_sdiff hTA
  have hgap : subsetSum D A - 1
      = (subsetSum D T - 1) + ∑ f ∈ A \ T, atomMatrix (D.atom f) := by
    rw [← hsum]; abel
  rw [hgap, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [show atomMatrix (D.atom f) = Matrix.vecMulVec (D.atom f) (D.atom f) from rfl,
    quadForm_atomMatrix]

/-- **THE COMPLEMENT READS THE PROBE TWICE.**  At a primitive `(6,3)` tie,
erase any atom outside a selection whose gap kills a nonzero probe.  The
remaining outside atoms still read the probe: their squared readings have a
strictly positive total.  The five-set clause pays the strict sign. -/
theorem complement_reads_nullProbe_of_erase (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {T : Finset (Fin 6)} {u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hnull : (subsetSum D T - 1) *ᵥ u = 0)
    {e : Fin 6} (he : e ∉ T) :
    0 < ∑ f ∈ (Finset.univ.erase e) \ T, (D.atom f ⬝ᵥ u) ^ 2 := by
  have hTA : T ⊆ Finset.univ.erase e :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ T, he⟩
  have hpd := forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie D hprim htie e
  have hpos : 0 < u ⬝ᵥ ((subsetSum D (Finset.univ.erase e) - 1) *ᵥ u) := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hu
    rwa [star_trivial] at h
  have hsplit := quadForm_gap_split_of_subset D hTA u
  rw [hnull, dotProduct_zero, zero_add] at hsplit
  rw [hsplit] at hpos
  exact hpos

/-- **A SECOND READER ALWAYS EXISTS.**  For every erasure outside the
selection, some other outside atom reads the probe.  So at most one atom of
the complement of a dominator is blind to its null probe. -/
theorem exists_second_complement_reading_of_nullProbe (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {T : Finset (Fin 6)} {u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hnull : (subsetSum D T - 1) *ᵥ u = 0)
    {e : Fin 6} (he : e ∉ T) :
    ∃ f : Fin 6, f ∉ T ∧ f ≠ e ∧ D.atom f ⬝ᵥ u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hzero : ∑ f ∈ (Finset.univ.erase e) \ T, (D.atom f ⬝ᵥ u) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    obtain ⟨hfE, hfT⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨hfe, -⟩ := Finset.mem_erase.mp hfE
    rw [hcon f hfT hfe]
    ring
  have hpos := complement_reads_nullProbe_of_erase D htie hprim hu hnull he
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-! ## 10. The repair obligations of the shared-pair case

The enemy gap has a negative direction.  Every four-set that completes the
enemy must repair that direction, and the repair is one squared reading.  For
the shared four-set the repair is free, because the four-set contains the
dominator.  For the other two completions the repair is Lane H's four-set
law, taken here as an explicit hypothesis. -/

/-- **THE REPAIR READING, INSERT FORM.**  A dominating completion pays every
direction of the smaller gap: the added atom's squared reading is at least
the deficit of the form.  Lane H's headline
`dominates_fourSet_of_pairMinorNonneg_of_strictMinors` discharges the
domination hypothesis at every four-set of a primitive strict-minor tie. -/
theorem sq_reading_ge_neg_gapForm_of_dominates_insert (D : WeightedDesign m 3)
    {T : Finset (Fin m)} {w : Fin m} (hw : w ∉ T)
    (hfour : Dominates D (insert w T)) (v : Fin 3 → ℝ) :
    -(v ⬝ᵥ ((subsetSum D T - 1) *ᵥ v)) ≤ (D.atom w ⬝ᵥ v) ^ 2 := by
  have hpsd : 0 ≤ v ⬝ᵥ ((subsetSum D (insert w T) - 1) *ᵥ v) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hfour).2 v
    rwa [star_trivial] at h
  rw [insertGap_eq_gap_add_atomMatrix D hw, Matrix.add_mulVec, dotProduct_add,
    show atomMatrix (D.atom w) = Matrix.vecMulVec (D.atom w) (D.atom w) from rfl,
    quadForm_atomMatrix] at hpsd
  linarith

/-- **THE DOMINATOR ATOM REPAIRS THE ENEMY FOR FREE.**  The four-set on the
shared pair contains the dominator, so its domination costs nothing: the
dominator atom reads every negative direction of the enemy gap. -/
theorem sq_reading_ge_neg_gapForm_of_dominates_sharedPair (D : WeightedDesign m 3)
    {a b e w : Fin m} (_hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) (hew : e ≠ w)
    (hdom : Dominates D ({a, b, w} : Finset (Fin m))) (v : Fin 3 → ℝ) :
    -(v ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin m)) - 1) *ᵥ v))
      ≤ (D.atom w ⬝ᵥ v) ^ 2 := by
  have he' : e ∉ ({a, b, w} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm hae, Ne.symm hbe, hew⟩
  have hw' : w ∉ ({a, b, e} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm haw, Ne.symm hbw, Ne.symm hew⟩
  have hfour : Dominates D (insert e ({a, b, w} : Finset (Fin m))) :=
    dominates_insert_of_dominates D hdom he'
  have hsets : insert e ({a, b, w} : Finset (Fin m))
      = insert w ({a, b, e} : Finset (Fin m)) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hsets] at hfour
  exact sq_reading_ge_neg_gapForm_of_dominates_insert D hw' hfour v

/-- **THE ADJUGATE EXCHANGE.**  The two rank-one updates that build the shared
four-set gap agree: enemy determinant plus the dominator atom's adjugate
reading equals dominator determinant plus the enemy atom's adjugate reading.
Unconditional.  The landed `Gtz.det_add_atomMatrix_fin_three` reads both
updates. -/
theorem sharedPair_adjugate_exchange (D : WeightedDesign m 3)
    {a b e w : Fin m} (_hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) (hew : e ≠ w) :
    (subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det
        + D.atom w ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin m)) - 1).adjugate
            *ᵥ D.atom w)
      = (subsetSum D ({a, b, w} : Finset (Fin m)) - 1).det
        + D.atom e ⬝ᵥ ((subsetSum D ({a, b, w} : Finset (Fin m)) - 1).adjugate
            *ᵥ D.atom e) := by
  have hw' : w ∉ ({a, b, e} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm haw, Ne.symm hbw, Ne.symm hew⟩
  have he' : e ∉ ({a, b, w} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm hae, Ne.symm hbe, hew⟩
  have hmat : (subsetSum D ({a, b, e} : Finset (Fin m)) - 1) + atomMatrix (D.atom w)
      = (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) + atomMatrix (D.atom e) := by
    rw [← insertGap_eq_gap_add_atomMatrix D hw', ← insertGap_eq_gap_add_atomMatrix D he']
    have hsets : insert w ({a, b, e} : Finset (Fin m))
        = insert e ({a, b, w} : Finset (Fin m)) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hsets]
  have h1 := det_add_atomMatrix_fin_three
    (subsetSum D ({a, b, e} : Finset (Fin m)) - 1) (D.atom w)
  have h2 := det_add_atomMatrix_fin_three
    (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) (D.atom e)
  rw [hmat, h2] at h1
  linarith

/-- **THE ADJUGATE OF A ZERO-DETERMINANT DOMINATOR HAS NO NEGATIVE READING.**
The rank-one update of the gap stays positive semidefinite, its determinant
is the adjugate reading, and a determinant of a positive semidefinite matrix
is nonnegative. -/
theorem adjugateReading_nonneg_of_dominates_of_gapDet_zero (D : WeightedDesign m 3)
    {T : Finset (Fin m)} (hdom : Dominates D T)
    (hzero : (subsetSum D T - 1).det = 0) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ v) := by
  have hpsd : ((subsetSum D T - 1) + atomMatrix v).PosSemidef :=
    Matrix.PosSemidef.add hdom (posSemidef_atomMatrix v)
  have hdet := hpsd.det_nonneg
  rw [det_add_atomMatrix_fin_three, hzero, zero_add] at hdet
  exact hdet

/-- **THE DEFICIT FLOOR, UNCONDITIONAL.**  The dominator atom's adjugate
reading of the enemy gap is at least the enemy's determinant deficit.  No
four-set hypothesis enters: the shared four-set dominates because it contains
the dominator, and its determinant is the reading minus the deficit. -/
theorem neg_gapDet_le_adjugateReading_of_dominates_sharedPair (D : WeightedDesign m 3)
    {a b e w : Fin m} (_hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) (hew : e ≠ w)
    (hdom : Dominates D ({a, b, w} : Finset (Fin m))) :
    -((subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det)
      ≤ D.atom w ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin m)) - 1).adjugate
          *ᵥ D.atom w) := by
  have he' : e ∉ ({a, b, w} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm hae, Ne.symm hbe, hew⟩
  have hw' : w ∉ ({a, b, e} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm haw, Ne.symm hbw, Ne.symm hew⟩
  have hfour : Dominates D (insert e ({a, b, w} : Finset (Fin m))) :=
    dominates_insert_of_dominates D hdom he'
  have hsets : insert e ({a, b, w} : Finset (Fin m))
      = insert w ({a, b, e} : Finset (Fin m)) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hsets] at hfour
  have hdet4 : 0 ≤ (subsetSum D (insert w ({a, b, e} : Finset (Fin m))) - 1).det :=
    Matrix.PosSemidef.det_nonneg hfour
  rw [insertGap_eq_gap_add_atomMatrix D hw', det_add_atomMatrix_fin_three] at hdet4
  linarith

/-- **THE EXACT DEFICIT LAW AT THE COEXISTENCE DATA.**  With the dominator
determinant zero, the dominator atom's adjugate reading of the enemy gap is
exactly the deficit plus the enemy atom's adjugate reading of the dominator
gap.  The second term is nonnegative by
`Gtz.adjugateReading_nonneg_of_dominates_of_gapDet_zero`. -/
theorem adjugateReading_eq_neg_gapDet_add_of_coexistence (D : WeightedDesign m 3)
    {a b e w : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) (hew : e ≠ w)
    (hzero : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1).det = 0) :
    D.atom w ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin m)) - 1).adjugate
        *ᵥ D.atom w)
      = -((subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det)
        + D.atom e ⬝ᵥ ((subsetSum D ({a, b, w} : Finset (Fin m)) - 1).adjugate
            *ᵥ D.atom e) := by
  have h := sharedPair_adjugate_exchange D hab hae hbe haw hbw hew
  rw [hzero] at h
  linarith

/-! ## 11. The kill attempt, and the honest residual

The target was `Gtz.SharedPairCoexistenceEmptySixThree`.  It did not fall.
This section lands what the attempt proved, and the last docstring names the
obstruction exactly.

What closed.  The dominator probe reads the enemy gap as one difference of
squared readings.  The probe has three nonzero readings under strict minors,
so the difference has a nonzero subtrahend.  That gives a sharp dichotomy:
the enemy atom reads the probe, or the probe is a strict negative direction
of the enemy gap.  In the first branch the kernel-line law upgrades the
shared four-set to STRICT domination.  In the second branch the enemy's
negative direction is EXPLICIT: the probe itself.

What resisted.  Neither branch contradicts a tie.  A tie forbids strict
domination only at card three, and the four-set of the first branch has card
four.  The second branch balances the landed budget identity
`Gtz.nullDirection_budget_identity` with no sign clash: the two atoms outside
the shared four-set repair the probe, and no landed law caps their readings.
The obstruction, named: no floor under the enemy reading
`(D.atom e ⬝ᵥ u) ^ 2` exists, and no cap on the two outside readings exists.
A floor of the shape `deficit ≤ pairMinorTotal * (D.atom e ⬝ᵥ u) ^ 2` with a
unit probe would refute the second branch through the exact deficit law of
section 10.  That floor is the open quantity of the shared-pair case.

Sanity anchors.  At `(5,3)` the support law is a theorem, so the coexistence
antecedent is empty there and every identity of sections 6 thru 11 stays
consistent with the diamond data.  The `(6,3)` fence
`Gtz.shareWeightFenceDesign` has a strict dominator, so `Gtz.IsTie` fails
there and no statement below applies to it. -/

/-- **THE PROBE READS THE ENEMY GAP AS ONE DIFFERENCE.**  At a null probe of
the dominator gap, the enemy form value is the enemy reading squared minus
the dominator reading squared.  The shared pair drops out. -/
theorem gapForm_at_nullProbe_eq_sq_reading_sub (D : WeightedDesign m 3)
    {a b e w : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    {u : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ u = 0) :
    u ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin m)) - 1) *ᵥ u)
      = (D.atom e ⬝ᵥ u) ^ 2 - (D.atom w ⬝ᵥ u) ^ 2 := by
  have hmat : subsetSum D ({a, b, e} : Finset (Fin m)) - 1
      = ((subsetSum D ({a, b, w} : Finset (Fin m)) - 1)
          + atomMatrix (D.atom e)) - atomMatrix (D.atom w) := by
    rw [subsetSum, subsetSum, Finset.sum_insert (by simp [hab, hae]),
      Finset.sum_insert (by simp [hbe]), Finset.sum_singleton,
      Finset.sum_insert (by simp [hab, haw]), Finset.sum_insert (by simp [hbw]),
      Finset.sum_singleton]
    abel
  rw [hmat, Matrix.sub_mulVec, Matrix.add_mulVec, hnull, zero_add,
    atomMatrix_mulVec_eq_smul, atomMatrix_mulVec_eq_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm u (D.atom e), dotProduct_comm u (D.atom w)]
  ring

/-- **THE BRANCH DICHOTOMY.**  With the dominator reading nonzero, the enemy
atom reads the probe, or the probe is a strict negative direction of the
enemy gap. -/
theorem enemy_reads_probe_or_gapForm_neg (D : WeightedDesign m 3)
    {a b e w : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    {u : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ u = 0)
    (hrw : D.atom w ⬝ᵥ u ≠ 0) :
    D.atom e ⬝ᵥ u ≠ 0
      ∨ u ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin m)) - 1) *ᵥ u) < 0 := by
  by_cases hre : D.atom e ⬝ᵥ u = 0
  · right
    rw [gapForm_at_nullProbe_eq_sq_reading_sub D hab hae hbe haw hbw hnull, hre]
    have hsq : 0 < (D.atom w ⬝ᵥ u) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hrw))
    nlinarith [hsq]
  · exact Or.inl hre

/-- **THE READ BRANCH UPGRADES THE FOUR-SET TO STRICT.**  If the enemy atom
reads the dominator probe, the shared four-set gap is positive definite.  The
kernel of the four-set gap sits inside the kernel line of the dominator gap,
and the enemy reading refuses the line. -/
theorem fourSet_posDef_of_enemy_reading_ne_zero (D : WeightedDesign m 3)
    {a b e w : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) (hew : e ≠ w)
    (hqab : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hqaw : 0 < pairGapMinor (D.atom a) (D.atom w))
    (hqbw : 0 < pairGapMinor (D.atom b) (D.atom w))
    (hdom : Dominates D ({a, b, w} : Finset (Fin m)))
    {u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ u = 0)
    (hre : D.atom e ⬝ᵥ u ≠ 0) :
    (subsetSum D (insert e ({a, b, w} : Finset (Fin m))) - 1).PosDef := by
  have he' : e ∉ ({a, b, w} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm hae, Ne.symm hbe, hew⟩
  have hfour : Dominates D (insert e ({a, b, w} : Finset (Fin m))) :=
    dominates_insert_of_dominates D hdom he'
  refine (Matrix.PosSemidef.posDef_iff_det_ne_zero hfour).mpr ?_
  intro hdet0
  obtain ⟨v, hv, hYv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hform : v ⬝ᵥ ((subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ v)
      + (D.atom e ⬝ᵥ v) ^ 2 = 0 := by
    have h0 : v ⬝ᵥ ((subsetSum D (insert e ({a, b, w} : Finset (Fin m))) - 1)
        *ᵥ v) = 0 := by
      rw [hYv, dotProduct_zero]
    rw [insertGap_eq_gap_add_atomMatrix D he', Matrix.add_mulVec, dotProduct_add,
      show atomMatrix (D.atom e) = Matrix.vecMulVec (D.atom e) (D.atom e) from rfl,
      quadForm_atomMatrix] at h0
    exact h0
  have hXv_nonneg : 0 ≤ v ⬝ᵥ ((subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ v) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 v
    rwa [star_trivial] at h
  have hXv : v ⬝ᵥ ((subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ v) = 0 := by
    nlinarith [sq_nonneg (D.atom e ⬝ᵥ v)]
  have hev : D.atom e ⬝ᵥ v = 0 := by
    have hsq : (D.atom e ⬝ᵥ v) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hnullv : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ v = 0 :=
    mulVec_eq_zero_of_form_eq_zero hdom
      (subsetSum_sub_one_transpose D ({a, b, w} : Finset (Fin m))) hXv
  obtain ⟨c, hc⟩ := nullSpace_line_of_pairGapMinor_pos D hab haw hbw hqab hqaw hqbw
    hu hnull hnullv
  have hcne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact hv hc
  apply hre
  have hread : D.atom e ⬝ᵥ v = c * (D.atom e ⬝ᵥ u) := by
    rw [hc, dotProduct_smul, smul_eq_mul]
  rw [hread] at hev
  exact (mul_eq_zero.mp hev).resolve_left hcne

/-- **THE SHARP DICHOTOMY AT A TIE.**  At a tie with strict pair minors,
every dominator on a shared pair splits the coexistence into two named
branches: the shared four-set dominates STRICTLY, or the dominator's null
probe is a strict negative direction of the enemy gap.  A tie forbids strict
domination only at card three, so neither branch is refuted here.  The Prop
`Gtz.SharedPairCoexistenceEmptySixThree` is exactly the claim that both
branches die against the enemy determinant. -/
theorem sharedPair_fourSet_posDef_or_probe_negative (D : WeightedDesign 6 3)
    (htie : IsTie D)
    (hstrict : ∀ c d : Fin 6, c ≠ d → 0 < pairGapMinor (D.atom c) (D.atom d))
    {a b e w : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) (hew : e ≠ w)
    (hdom : Dominates D ({a, b, w} : Finset (Fin 6))) :
    (subsetSum D (insert e ({a, b, w} : Finset (Fin 6))) - 1).PosDef
      ∨ ∃ u : Fin 3 → ℝ, u ≠ 0
          ∧ (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ u = 0
          ∧ u ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin 6)) - 1) *ᵥ u) < 0 := by
  obtain ⟨u, hu, hnull⟩ := exists_nullProbe_of_dominates_of_isTie D htie
    (card_triple_eq hab haw hbw) hdom
  by_cases hre : D.atom e ⬝ᵥ u = 0
  · right
    refine ⟨u, hu, hnull, ?_⟩
    rw [gapForm_at_nullProbe_eq_sq_reading_sub D hab hae hbe haw hbw hnull, hre]
    have hfix := subsetSum_mulVec_eq_self_of_gap_mulVec_zero D hnull
    have hrep := nullProbe_reproduction_triple D hab haw hbw hfix
    obtain ⟨-, -, hrw⟩ := readings_ne_zero_of_nullProbe_of_pairGapMinor_pos D
      (hstrict a b hab) (hstrict a w haw) (hstrict b w hbw) hu hrep
    have hsq : 0 < (D.atom w ⬝ᵥ u) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hrw))
    nlinarith [hsq]
  · left
    exact fourSet_posDef_of_enemy_reading_ne_zero D hab hae hbe haw hbw hew
      (hstrict a b hab) (hstrict a w haw) (hstrict b w hbw) hdom hu hnull hre

/-- **THE BLIND BRANCH FORCES A COMPLEMENT FLOOR.**  If the enemy atom is
blind to the probe, every atom whose four-set completion of the enemy
dominates reads the probe at least as strongly as the dominator atom.  Lane
H's headline `dominates_fourSet_of_pairMinorNonneg_of_strictMinors`
discharges the four-set hypothesis at every four-set of a primitive
strict-minor tie. -/
theorem blind_enemy_forces_complement_floor (D : WeightedDesign m 3)
    {a b e w f : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    (hf : f ∉ ({a, b, e} : Finset (Fin m)))
    (hfourF : Dominates D (insert f ({a, b, e} : Finset (Fin m))))
    {u : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin m)) - 1) *ᵥ u = 0)
    (hre : D.atom e ⬝ᵥ u = 0) :
    (D.atom w ⬝ᵥ u) ^ 2 ≤ (D.atom f ⬝ᵥ u) ^ 2 := by
  have hform := gapForm_at_nullProbe_eq_sq_reading_sub D hab hae hbe haw hbw hnull
  rw [hre] at hform
  have hrepair := sq_reading_ge_neg_gapForm_of_dominates_insert D hf hfourF u
  rw [hform] at hrepair
  nlinarith [hrepair]

/-- **THE FULL SHARED-PAIR STRUCTURE PACKAGE.**  One probe of the dominator
carries every landed constraint of the coexistence configuration at once: the
kernel equation, three nonzero readings, the difference form of the enemy
reading, and the branch dichotomy. -/
theorem sharedPair_probe_structure (D : WeightedDesign 6 3)
    (htie : IsTie D)
    (hstrict : ∀ c d : Fin 6, c ≠ d → 0 < pairGapMinor (D.atom c) (D.atom d))
    {a b e w : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    (hdom : Dominates D ({a, b, w} : Finset (Fin 6))) :
    ∃ u : Fin 3 → ℝ, u ≠ 0
      ∧ (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ u = 0
      ∧ D.atom a ⬝ᵥ u ≠ 0 ∧ D.atom b ⬝ᵥ u ≠ 0 ∧ D.atom w ⬝ᵥ u ≠ 0
      ∧ u ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin 6)) - 1) *ᵥ u)
          = (D.atom e ⬝ᵥ u) ^ 2 - (D.atom w ⬝ᵥ u) ^ 2
      ∧ (D.atom e ⬝ᵥ u ≠ 0
          ∨ u ⬝ᵥ ((subsetSum D ({a, b, e} : Finset (Fin 6)) - 1) *ᵥ u) < 0) := by
  obtain ⟨u, hu, hnull, hrep, -⟩ :=
    nullProbe_package_of_dominates_of_isTie D htie hab haw hbw hdom
  obtain ⟨hra, hrb, hrw⟩ := readings_ne_zero_of_nullProbe_of_pairGapMinor_pos D
    (hstrict a b hab) (hstrict a w haw) (hstrict b w hbw) hu hrep
  exact ⟨u, hu, hnull, hra, hrb, hrw,
    gapForm_at_nullProbe_eq_sq_reading_sub D hab hae hbe haw hbw hnull,
    enemy_reads_probe_or_gapForm_neg D hab hae hbe haw hbw hnull hrw⟩

end Gtz
