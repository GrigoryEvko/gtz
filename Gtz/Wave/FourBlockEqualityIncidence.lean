/-
# Three dominated completions on the four-block equality shell

The equality-shell selector produces a weak exchange triple through an outside
atom and two atoms of a tight four-block.  Those two block atoms already occur
together in the two erase-one block triples obtained by deleting either of the
other block atoms.  Thus the selected internal pair belongs to at least three
weak dominators.

This file packages that finite incidence step.  Under strict internal pair
minors it produces exactly the input of
`Gtz.inv_cross_reading_product_lt_neg_one`: one strict pair and three distinct
dominated completions.
-/
import Gtz.Wave.PositiveKernelZMatrixRigidity
import Gtz.Wave.FourSetPsdLayer
import Gtz.Wave.PairMinorTarget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **ONE EQUALITY EXCHANGE PRODUCES A THREE-DOMINATOR PAIR.** -/
theorem exists_strictPair_three_dominators_of_fourBlock_equality
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    (hstrictPair : ∀ first ∈ F, ∀ second ∈ F, first ≠ second →
      0 < pairGapMinor (D.atom first) (D.atom second))
    {outside : Fin 6} (houtside : outside ∉ F)
    (hreading : D.atom outside ⬝ᵥ
      ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outside) = 1) :
    ∃ first second : Fin 6, first ≠ second ∧ first ∈ F ∧ second ∈ F
      ∧ 0 < pairGapMinor (D.atom first) (D.atom second)
      ∧ 3 ≤ ((dominatingFamily D 3).filter
        fun selected => ({first, second} : Finset (Fin 6)) ⊆ selected).card := by
  classical
  obtain ⟨selected, hselectedCard, hselectedOutside, hselectedSubset, hdominates⟩ :=
    fourBlock_outside_exists_exchange_dominator_of_isTie_of_invReading_eq_one
      D htie F hcard hgap hall houtside hreading
  let pair : Finset (Fin 6) := selected.erase outside
  have hpairCard : pair.card = 2 := by
    simp only [pair]
    rw [Finset.card_erase_of_mem hselectedOutside, hselectedCard]
  have hpairSubset : pair ⊆ F := by
    intro label hlabel
    have hlabelSelected : label ∈ selected := Finset.mem_of_mem_erase hlabel
    have hlabelNe : label ≠ outside := (Finset.mem_erase.mp hlabel).1
    have hmember := hselectedSubset hlabelSelected
    rcases Finset.mem_insert.mp hmember with heq | hF
    · exact absurd heq hlabelNe
    · exact hF
  let remaining : Finset (Fin 6) := F \ pair
  have hremainingCard : remaining.card = 2 := by
    simp only [remaining]
    rw [Finset.card_sdiff_of_subset hpairSubset, hcard, hpairCard]
  obtain ⟨otherFirst, otherSecond, hotherDistinct, hremainingPair⟩ :=
    Finset.card_eq_two.mp hremainingCard
  have hotherFirstRemaining : otherFirst ∈ remaining := by
    rw [hremainingPair]
    simp
  have hotherSecondRemaining : otherSecond ∈ remaining := by
    rw [hremainingPair]
    simp
  have hotherFirstF : otherFirst ∈ F :=
    (Finset.mem_sdiff.mp hotherFirstRemaining).1
  have hotherSecondF : otherSecond ∈ F :=
    (Finset.mem_sdiff.mp hotherSecondRemaining).1
  have hotherFirstNotPair : otherFirst ∉ pair :=
    (Finset.mem_sdiff.mp hotherFirstRemaining).2
  have hotherSecondNotPair : otherSecond ∉ pair :=
    (Finset.mem_sdiff.mp hotherSecondRemaining).2
  have hpairSubsetEraseFirst : pair ⊆ F.erase otherFirst := by
    intro label hlabel
    exact Finset.mem_erase.mpr
      ⟨fun heq => hotherFirstNotPair (heq ▸ hlabel), hpairSubset hlabel⟩
  have hpairSubsetEraseSecond : pair ⊆ F.erase otherSecond := by
    intro label hlabel
    exact Finset.mem_erase.mpr
      ⟨fun heq => hotherSecondNotPair (heq ▸ hlabel), hpairSubset hlabel⟩
  have hselectedPairSubset : pair ⊆ selected := Finset.erase_subset _ _
  have hselectedFamily : selected ∈ (dominatingFamily D 3).filter
      (fun triple => pair ⊆ triple) := by
    exact Finset.mem_filter.mpr
      ⟨(mem_dominatingFamily_iff D 3 selected).mpr
        ⟨hselectedCard, hdominates⟩, hselectedPairSubset⟩
  have hfirstEraseCard : (F.erase otherFirst).card = 3 := by
    rw [Finset.card_erase_of_mem hotherFirstF, hcard]
  have hsecondEraseCard : (F.erase otherSecond).card = 3 := by
    rw [Finset.card_erase_of_mem hotherSecondF, hcard]
  have hfirstEraseFamily : F.erase otherFirst ∈ (dominatingFamily D 3).filter
      (fun triple => pair ⊆ triple) := by
    exact Finset.mem_filter.mpr
      ⟨(mem_dominatingFamily_iff D 3 (F.erase otherFirst)).mpr
        ⟨hfirstEraseCard, hall otherFirst hotherFirstF⟩,
        hpairSubsetEraseFirst⟩
  have hsecondEraseFamily : F.erase otherSecond ∈ (dominatingFamily D 3).filter
      (fun triple => pair ⊆ triple) := by
    exact Finset.mem_filter.mpr
      ⟨(mem_dominatingFamily_iff D 3 (F.erase otherSecond)).mpr
        ⟨hsecondEraseCard, hall otherSecond hotherSecondF⟩,
        hpairSubsetEraseSecond⟩
  have hselectedNeFirst : selected ≠ F.erase otherFirst := by
    intro heq
    have : outside ∈ F := by
      exact Finset.mem_of_mem_erase (heq ▸ hselectedOutside)
    exact houtside this
  have hselectedNeSecond : selected ≠ F.erase otherSecond := by
    intro heq
    have : outside ∈ F := by
      exact Finset.mem_of_mem_erase (heq ▸ hselectedOutside)
    exact houtside this
  have heraseDistinct : F.erase otherFirst ≠ F.erase otherSecond := by
    intro heq
    have hmem : otherSecond ∈ F.erase otherFirst :=
      Finset.mem_erase.mpr ⟨Ne.symm hotherDistinct, hotherSecondF⟩
    rw [heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  let threeFamily : Finset (Finset (Fin 6)) :=
    {selected, F.erase otherFirst, F.erase otherSecond}
  have hthreeCard : threeFamily.card = 3 := by
    simp only [threeFamily]
    rw [Finset.card_insert_of_notMem (by simp [hselectedNeFirst, hselectedNeSecond]),
      Finset.card_insert_of_notMem (by simp [heraseDistinct]),
      Finset.card_singleton]
  have hthreeSubset : threeFamily ⊆ (dominatingFamily D 3).filter
      (fun triple => pair ⊆ triple) := by
    intro triple htriple
    simp only [threeFamily, Finset.mem_insert, Finset.mem_singleton] at htriple
    rcases htriple with rfl | rfl | rfl
    · exact hselectedFamily
    · exact hfirstEraseFamily
    · exact hsecondEraseFamily
  have hcount : 3 ≤ ((dominatingFamily D 3).filter
      (fun triple => pair ⊆ triple)).card := by
    have hle := Finset.card_le_card hthreeSubset
    rw [hthreeCard] at hle
    exact hle
  obtain ⟨first, second, hdistinct, hpairEq⟩ := Finset.card_eq_two.mp hpairCard
  have hfirstPair : first ∈ pair := by rw [hpairEq]; simp
  have hsecondPair : second ∈ pair := by rw [hpairEq]; simp
  have hfirstF := hpairSubset hfirstPair
  have hsecondF := hpairSubset hsecondPair
  refine ⟨first, second, hdistinct, hfirstF, hsecondF,
    hstrictPair first hfirstF second hsecondF hdistinct, ?_⟩
  rw [← hpairEq]
  exact hcount

/-- Either complement atom may be used: a tight positive four-block with
strict internal pairs contains a strict pair carried by at least three weak
dominators. -/
theorem exists_strictPair_three_dominators_of_two_compl_fourBlock
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    (hstrictPair : ∀ first ∈ F, ∀ second ∈ F, first ≠ second →
      0 < pairGapMinor (D.atom first) (D.atom second))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    ∃ first second : Fin 6, first ≠ second ∧ first ∈ F ∧ second ∈ F
      ∧ 0 < pairGapMinor (D.atom first) (D.atom second)
      ∧ 3 ≤ ((dominatingFamily D 3).filter
        fun selected => ({first, second} : Finset (Fin 6)) ⊆ selected).card := by
  have hfirstCompl : outsideFirst ∈ Fᶜ := by
    rw [houtside]
    simp
  have hfirstOutside : outsideFirst ∉ F := Finset.mem_compl.mp hfirstCompl
  have hreadings := two_compl_fourBlock_invReading_eq_one_of_isTie
    D htie F hcard hgap hall houtside hdistinct
  exact exists_strictPair_three_dominators_of_fourBlock_equality
    D htie F hcard hgap hall hstrictPair hfirstOutside hreadings.1

end Gtz
