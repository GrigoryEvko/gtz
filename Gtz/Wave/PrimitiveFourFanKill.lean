/-
# The primitive positive four-fan is empty

A primitive positive four-fan in `D` becomes, under the tie-preserving sharp
duality, a strict four-clique in `D*`.  The four fan triples complement to all
four erase-one weak dominators of that clique.  Two of them and one strict
pair make the whole four-set gap positive definite.  This is exactly the
primitive total-four-block package killed by `FourBlockCutRelabel`.
-/
import Gtz.Wave.FourBlockCutRelabel
import Gtz.Wave.PrimitiveFourFanSharpClique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **A PRIMITIVE POSITIVE FOUR-FAN IS IMPOSSIBLE.**  Its sharp complementary
quadruple is exactly the primitive total-four-block package already killed by
the mixed Parseval theorem. -/
theorem false_of_primitive_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (N : NaimarkDual D 3) (sharpFrame : SharpFrame N) (hsix : (2 : ℕ) ≤ 6)
    {fanFirst fanSecond : Fin 6} (hfanPair : fanFirst ≠ fanSecond)
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (hfan : ∀ completion : Fin 6,
      completion ≠ fanFirst → completion ≠ fanSecond →
        Dominates D {fanFirst, fanSecond, completion}) : False := by
  classical
  let dual := naimarkSharpDesign sharpFrame hsix
  have hdualTie : IsTie dual :=
    isTie_naimarkSharpDesign_of_isTie sharpFrame hsix htie
  have hdualPrimitive : IsPrimitiveDesign dual :=
    isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie
      D N sharpFrame hsix hprimitive htie
  obtain ⟨congruence, hcongruenceUnit, hcongruence⟩ :=
    exists_congruence_to_one (posDef_totalGap D (by norm_num))
  let fanSet : Finset (Fin 6) := {fanFirst, fanSecond}
  let block : Finset (Fin 6) := fanSetᶜ
  have hfanCard : fanSet.card = 2 := Finset.card_pair hfanPair
  have hblockCard : block.card = 4 := by
    simp only [block, Finset.card_compl, hfanCard, Fintype.card_fin]
  have hblockMem : ∀ label, label ∈ block →
      label ≠ fanFirst ∧ label ≠ fanSecond := by
    intro label hlabel
    change label ∈ fanSetᶜ at hlabel
    rw [Finset.mem_compl] at hlabel
    simp only [fanSet, Finset.mem_insert, Finset.mem_singleton] at hlabel
    push Not at hlabel
    exact hlabel
  have hhall : ∀ label ∈ block, Dominates dual (block.erase label) := by
    intro label hlabel
    obtain ⟨hlabelFirst, hlabelSecond⟩ := hblockMem label hlabel
    have hselectedCard : ({fanFirst, fanSecond, label} : Finset (Fin 6)).card = 3 :=
      card_triple_eq hfanPair hlabelFirst.symm hlabelSecond.symm
    have hflip := (dominates_iff_dominates_naimarkSharpDesign_compl_finset
      sharpFrame hsix ({fanFirst, fanSecond, label} : Finset (Fin 6))
      hselectedCard).mp (hfan label hlabelFirst hlabelSecond)
    have hcompl : ({fanFirst, fanSecond, label} : Finset (Fin 6))ᶜ
        = block.erase label := by
      ext probe
      simp only [block, fanSet, Finset.mem_compl, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_erase]
      tauto
    rwa [hcompl] at hflip
  have hclique : ∀ first second : Fin 6,
      first ≠ fanFirst → first ≠ fanSecond →
      second ≠ fanFirst → second ≠ fanSecond → first ≠ second →
      0 < pairGapMinor (dual.atom first) (dual.atom second) :=
    naimarkSharp_pairGapMinor_pos_on_outside_of_primitive_fourFan
      D htie hprimitive N sharpFrame hsix congruence hcongruenceUnit hcongruence
      hfanPair hminor hfan
  let pick : Fin 4 → Fin 6 := subsetPick block hblockCard
  have hpickInj : Function.Injective pick := subsetPick_injective block hblockCard
  have hpickMem : ∀ index, pick index ∈ block := subsetPick_mem block hblockCard
  have hp01 : pick 0 ≠ pick 1 := fun h => by have := hpickInj h; omega
  have hp02 : pick 0 ≠ pick 2 := fun h => by have := hpickInj h; omega
  have hp03 : pick 0 ≠ pick 3 := fun h => by have := hpickInj h; omega
  have hp12 : pick 1 ≠ pick 2 := fun h => by have := hpickInj h; omega
  have hp13 : pick 1 ≠ pick 3 := fun h => by have := hpickInj h; omega
  have hp23 : pick 2 ≠ pick 3 := fun h => by have := hpickInj h; omega
  have henum : ({pick 0, pick 1, pick 2, pick 3} : Finset (Fin 6)) = block := by
    have himage : Finset.image pick Finset.univ = block := by
      ext label
      constructor
      · intro hmem
        obtain ⟨index, _hindex, rfl⟩ := Finset.mem_image.mp hmem
        exact hpickMem index
      · intro hmem
        obtain ⟨index, hindex⟩ := subsetPick_surjOn block hblockCard hmem
        exact Finset.mem_image.mpr ⟨index, Finset.mem_univ index, hindex⟩
    rw [← himage]
    ext label
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨index, rfl⟩
      fin_cases index <;> simp
  have herase2 : block.erase (pick 2) = {pick 0, pick 1, pick 3} := by
    rw [← henum]
    ext label
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have herase3 : block.erase (pick 3) = {pick 0, pick 1, pick 2} := by
    rw [← henum]
    ext label
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hpickOutside : ∀ index, pick index ≠ fanFirst ∧ pick index ≠ fanSecond :=
    fun index => hblockMem (pick index) (hpickMem index)
  have hdom2 : Dominates dual {pick 0, pick 1, pick 2} := by
    rw [← herase3]
    exact hhall (pick 3) (hpickMem 3)
  have hdom3 : Dominates dual {pick 0, pick 1, pick 3} := by
    rw [← herase2]
    exact hhall (pick 2) (hpickMem 2)
  have hpairMinor : 0 < pairGapMinor (dual.atom (pick 0)) (dual.atom (pick 1)) :=
    hclique (pick 0) (pick 1) (hpickOutside 0).1 (hpickOutside 0).2
      (hpickOutside 1).1 (hpickOutside 1).2 hp01
  have hblockGap : (subsetSum dual block - 1).PosDef := by
    have hraw := posDef_fourSetGap_of_primitive_fourFanPair
      dual hdualTie hdualPrimitive hp01 hp02 hp12 hp03 hp13 hp23
      hpairMinor hdom2 hdom3
    rwa [henum] at hraw
  have hblockCompl : blockᶜ = {fanFirst, fanSecond} := by
    simp only [block, fanSet, compl_compl]
  exact false_of_primitiveTie_fourBlock dual hdualTie hdualPrimitive block hblockCard
    hblockGap hhall hblockCompl hfanPair

end Gtz
