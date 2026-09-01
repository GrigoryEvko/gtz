/-
# The tie branch at a pole of a primitive tie: two coplanar pairs

At a primitive `(6,3)` tie no plane holds four atoms
(`Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie`).  So a parallel
class of the planar design at a long pole has at most two atoms: three atoms
in one class would lie, with the pole, on one plane.  Five atoms in three
classes of size at most two split as `(2, 2, 1)`.  The tie branch at a pole of
a primitive tie is therefore exactly two coplanar pairs through the pole,
disjoint from each other, and one atom alone
(`Gtz.two_coplanar_pairs_of_polarPlanarDesignAt_isTie`).
-/
import Gtz.Wave.PolarPlanarTieStructure
import Gtz.Wave.TieStratumClassification
import Gtz.Design.PrimitiveTightClassification
import Gtz.Wave.KOneWedgeCeiling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- **A CLASS HOLDS AT MOST TWO ATOMS.**  Three atoms in one parallel class of
the planar design would lie with the pole on one plane, against the cap of
three coplanar atoms at a primitive tie. -/
theorem parallelClass_card_le_two_of_polarPlanarDesignAt_isTie (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D) {pole : Fin 6}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) (a : Fin 5) :
    (rankTwoParallelClass (polarPlanarDesignAt D hlong) a).card ≤ 2 := by
  classical
  set E := polarPlanarDesignAt D hlong with hE
  have hlive : ∀ label : Fin 5, E.atom label 0 ≠ 0 ∨ E.atom label 1 ≠ 0 :=
    fun label => atom_coordinate_ne_zero_of_one_le_leverage E
      (one_le_leverage_of_isTie_rankTwo E (by norm_num) htieE label)
  by_contra hbig
  push Not at hbig
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hbig
  -- every two atoms of the class are coplanar with the pole
  have hclassx : rankTwoParallelClass E x = rankTwoParallelClass E a :=
    parallelClass_eq_of_mem E hlive hx
  have hxy' : tripleBracket (D.atom pole) (D.atom (pole.succAbove x))
      (D.atom (pole.succAbove y)) = 0 :=
    (mem_parallelClass_polarPlanarDesignAt_iff D hlong x y).mp (by rw [hclassx]; exact hy)
  have hxz' : tripleBracket (D.atom pole) (D.atom (pole.succAbove x))
      (D.atom (pole.succAbove z)) = 0 :=
    (mem_parallelClass_polarPlanarDesignAt_iff D hlong x z).mp (by rw [hclassx]; exact hz)
  -- the common normal
  have hpoleNe : D.atom pole ≠ 0 := atom_ne_zero_of_one_lt_selfDotProduct D hlong
  have hxpole : pole.succAbove x ≠ pole := Fin.succAbove_ne pole x
  have hnotParallel : ∀ ratio : ℝ, D.atom (pole.succAbove x) ≠ ratio • D.atom pole :=
    fun ratio hpar => hprim pole (pole.succAbove x) ratio hxpole.symm hpar
  have hnormalNe : bracketNormal (D.atom pole) (D.atom (pole.succAbove x)) ≠ 0 :=
    bracketNormal_ne_zero_of_not_parallel _ _ hpoleNe hnotParallel
  set coplanarSet : Finset (Fin 6) :=
    {pole, pole.succAbove x, pole.succAbove y, pole.succAbove z} with hset
  have hcoplanar : ∀ label ∈ coplanarSet,
      D.atom label ⬝ᵥ bracketNormal (D.atom pole) (D.atom (pole.succAbove x)) = 0 := by
    intro label hlabel
    simp only [hset, Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl | rfl
    · exact dotProduct_bracketNormal_left _ _
    · exact dotProduct_bracketNormal_right _ _
    · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hxy'
    · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hxz'
  have hcap := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie D hprim htie coplanarSet
    hnormalNe hcoplanar
  have hinj := Fin.succAbove_right_injective (p := pole)
  have hcard : coplanarSet.card = 4 := by
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact fun h => hyz (hinj h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hxy (hinj h), fun h => hxz (hinj h)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => (Fin.succAbove_ne pole x) h.symm, fun h => (Fin.succAbove_ne pole y) h.symm,
        fun h => (Fin.succAbove_ne pole z) h.symm⟩
  omega

/-- **TWO COPLANAR PAIRS THROUGH THE POLE.**  At a primitive `(6,3)` tie, a
long pole whose planar design is a rank-two tie lies on two coplanar triples
that share only the pole. -/
theorem two_coplanar_pairs_of_polarPlanarDesignAt_isTie (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D) {pole : Fin 6}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) :
    ∃ a b c d : Fin 5, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
      ∧ tripleBracket (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) = 0
      ∧ tripleBracket (D.atom pole) (D.atom (pole.succAbove c)) (D.atom (pole.succAbove d)) = 0 := by
  classical
  set E := polarPlanarDesignAt D hlong with hE
  have hlive : ∀ label : Fin 5, E.atom label 0 ≠ 0 ∨ E.atom label 1 ≠ 0 :=
    fun label => atom_coordinate_ne_zero_of_one_le_leverage E
      (one_le_leverage_of_isTie_rankTwo E (by norm_num) htieE label)
  obtain ⟨hcard, -, -⟩ := polarPlanarDesignAt_isTie_structure D hlong (by norm_num) htieE
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin 5)),
      rankTwoParallelClass E x ∈ parallelClasses E :=
    fun x _ => parallelClass_mem_parallelClasses E x
  have hlt : (parallelClasses E).card < (Finset.univ : Finset (Fin 5)).card := by
    rw [hcard, Finset.card_univ, Fintype.card_fin]; norm_num
  obtain ⟨a, -, b, -, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hbmem : b ∈ rankTwoParallelClass E a := by
    rw [heq]; exact self_mem_parallelClass E b
  -- the class of `a` is exactly the pair
  have hcapA := parallelClass_card_le_two_of_polarPlanarDesignAt_isTie D hprim htie hlong htieE a
  have hsub : ({a, b} : Finset (Fin 5)) ⊆ rankTwoParallelClass E a := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · rw [h]; exact self_mem_parallelClass E a
    · rw [h]; exact hbmem
  have hclassA : rankTwoParallelClass E a = {a, b} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hcapA)).symm
  -- the remaining three atoms map into the other two classes
  set rest : Finset (Fin 5) := (rankTwoParallelClass E a)ᶜ with hrest
  have hrestCard : rest.card = 3 := by
    rw [hrest, Finset.card_compl, Fintype.card_fin, hclassA, Finset.card_pair hab]
  have hmaps' : ∀ x ∈ rest, rankTwoParallelClass E x ∈ (parallelClasses E).erase
      (rankTwoParallelClass E a) := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, parallelClass_mem_parallelClasses E x⟩
    intro hxa
    have hxmem : x ∈ rankTwoParallelClass E a := by
      rw [← hxa]; exact self_mem_parallelClass E x
    exact (Finset.mem_compl.mp hx) hxmem
  have hlt' : ((parallelClasses E).erase (rankTwoParallelClass E a)).card < rest.card := by
    rw [Finset.card_erase_of_mem (parallelClass_mem_parallelClasses E a), hcard, hrestCard]
    norm_num
  obtain ⟨c, hc, d, hd, hcd, heq'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt' hmaps'
  have hdmem : d ∈ rankTwoParallelClass E c := by
    rw [heq']; exact self_mem_parallelClass E d
  have hcOut : c ∉ ({a, b} : Finset (Fin 5)) := by
    rw [← hclassA]; exact Finset.mem_compl.mp hc
  have hdOut : d ∉ ({a, b} : Finset (Fin 5)) := by
    rw [← hclassA]; exact Finset.mem_compl.mp hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcOut hdOut
  refine ⟨a, b, c, d, hab, hcd, fun h => hcOut.1 h.symm, fun h => hdOut.1 h.symm,
    fun h => hcOut.2 h.symm, fun h => hdOut.2 h.symm, ?_, ?_⟩
  · exact (mem_parallelClass_polarPlanarDesignAt_iff D hlong a b).mp hbmem
  · exact (mem_parallelClass_polarPlanarDesignAt_iff D hlong c d).mp hdmem

end Gtz
