/-
# All distinct cut pairs, and the primitive four-block kill

Two block permutations transport the canonical A/B Parseval jaw to A/C and
B/C.  Swapping the two outside labels covers the opposite orientations.  The
nine possible cut pairs then split into three same-cut contradictions and six
positive-weight contradictions.

The final theorem normalizes an actual primitive `(6,3)` tie and supplies the
unit block, two unit outside atoms, all exchange refusals, pair independence,
and the exact weighted moment equation.  Hence a positive four-set whose four
erasures dominate cannot occur at a primitive tie.
-/
import Gtz.Wave.FourBlockCutParseval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The canonical jaw with the second outside on cut C instead of cut B. -/
theorem parallel_of_positive_otherWeight_of_cutAC
    (atom : Fin 4 → (Fin 3 → ℝ)) (blockWeight : Fin 4 → ℝ)
    (cutOutside otherOutside : Fin 3 → ℝ)
    (cutWeight otherWeight : ℝ)
    (hatomUnit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hcutUnit : cutOutside ⬝ᵥ cutOutside = 1)
    (hotherUnit : otherOutside ⬝ᵥ otherOutside = 1)
    (hotherWeight : 0 < otherWeight)
    (hcut02 : unitOutsideDefect atom cutOutside 0 2 = 0)
    (hcut03 : unitOutsideDefect atom cutOutside 0 3 = 0)
    (hcut12 : unitOutsideDefect atom cutOutside 1 2 = 0)
    (hcut13 : unitOutsideDefect atom cutOutside 1 3 = 0)
    (hother01 : unitOutsideDefect atom otherOutside 0 1 = 0)
    (hother02 : unitOutsideDefect atom otherOutside 0 2 = 0)
    (hother31 : unitOutsideDefect atom otherOutside 3 1 = 0)
    (hother32 : unitOutsideDefect atom otherOutside 3 2 = 0)
    (hmoment :
      (∑ index, blockWeight index • atomMatrix (atom index))
          + cutWeight • atomMatrix cutOutside
          + otherWeight • atomMatrix otherOutside
        = (∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    (∃ index : Fin 4, ∃ ratio : ℝ, atom index = ratio • cutOutside) ∨
      ∃ index : Fin 4, ∃ ratio : ℝ, otherOutside = ratio • atom index := by
  let relAtom : Fin 4 → (Fin 3 → ℝ) := ![atom 0, atom 1, atom 3, atom 2]
  let relWeight : Fin 4 → ℝ := ![blockWeight 0, blockWeight 1,
    blockWeight 3, blockWeight 2]
  have hrelUnit : ∀ index, relAtom index ⬝ᵥ relAtom index = 1 := by
    intro index
    fin_cases index <;> simp [relAtom, hatomUnit]
  have hsumRel : (∑ index, atomMatrix (relAtom index))
      = ∑ index, atomMatrix (atom index) := by
    simp [Fin.sum_univ_four, relAtom]
    abel
  have hweightedRel : (∑ index, relWeight index • atomMatrix (relAtom index))
      = ∑ index, blockWeight index • atomMatrix (atom index) := by
    simp [Fin.sum_univ_four, relAtom, relWeight]
    abel
  have hrelGap : ((∑ index, atomMatrix (relAtom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    rw [hsumRel]
    exact hgap
  have hrelMoment :
      (∑ index, relWeight index • atomMatrix (relAtom index))
          + cutWeight • atomMatrix cutOutside
          + otherWeight • atomMatrix otherOutside
        = (∑ index, atomMatrix (relAtom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hweightedRel, hsumRel]
    exact hmoment
  have hresult := parallel_of_positive_otherWeight_of_cutAB
    relAtom relWeight cutOutside otherOutside cutWeight otherWeight hrelUnit hrelGap
    hcutUnit hotherUnit hotherWeight hcut03 hcut02 hcut13 hcut12
    hother01 hother02 hother31 hother32 hrelMoment
  rcases hresult with ⟨index, ratio, hparallel⟩ | ⟨index, ratio, hparallel⟩
  · left
    fin_cases index
    · exact ⟨0, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨1, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨3, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨2, ratio, by simpa [relAtom] using hparallel⟩
  · right
    fin_cases index
    · exact ⟨0, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨1, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨3, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨2, ratio, by simpa [relAtom] using hparallel⟩

/-- The canonical jaw relabeled from cuts A/B to cuts B/C. -/
theorem parallel_of_positive_otherWeight_of_cutBC
    (atom : Fin 4 → (Fin 3 → ℝ)) (blockWeight : Fin 4 → ℝ)
    (cutOutside otherOutside : Fin 3 → ℝ)
    (cutWeight otherWeight : ℝ)
    (hatomUnit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hcutUnit : cutOutside ⬝ᵥ cutOutside = 1)
    (hotherUnit : otherOutside ⬝ᵥ otherOutside = 1)
    (hotherWeight : 0 < otherWeight)
    (hcut01 : unitOutsideDefect atom cutOutside 0 1 = 0)
    (hcut03 : unitOutsideDefect atom cutOutside 0 3 = 0)
    (hcut21 : unitOutsideDefect atom cutOutside 2 1 = 0)
    (hcut23 : unitOutsideDefect atom cutOutside 2 3 = 0)
    (hother01 : unitOutsideDefect atom otherOutside 0 1 = 0)
    (hother02 : unitOutsideDefect atom otherOutside 0 2 = 0)
    (hother31 : unitOutsideDefect atom otherOutside 3 1 = 0)
    (hother32 : unitOutsideDefect atom otherOutside 3 2 = 0)
    (hmoment :
      (∑ index, blockWeight index • atomMatrix (atom index))
          + cutWeight • atomMatrix cutOutside
          + otherWeight • atomMatrix otherOutside
        = (∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    (∃ index : Fin 4, ∃ ratio : ℝ, atom index = ratio • cutOutside) ∨
      ∃ index : Fin 4, ∃ ratio : ℝ, otherOutside = ratio • atom index := by
  let relAtom : Fin 4 → (Fin 3 → ℝ) := ![atom 0, atom 2, atom 3, atom 1]
  let relWeight : Fin 4 → ℝ := ![blockWeight 0, blockWeight 2,
    blockWeight 3, blockWeight 1]
  have hrelUnit : ∀ index, relAtom index ⬝ᵥ relAtom index = 1 := by
    intro index
    fin_cases index <;> simp [relAtom, hatomUnit]
  have hsumRel : (∑ index, atomMatrix (relAtom index))
      = ∑ index, atomMatrix (atom index) := by
    simp [Fin.sum_univ_four, relAtom]
    abel
  have hweightedRel : (∑ index, relWeight index • atomMatrix (relAtom index))
      = ∑ index, blockWeight index • atomMatrix (atom index) := by
    simp [Fin.sum_univ_four, relAtom, relWeight]
    abel
  have hrelGap : ((∑ index, atomMatrix (relAtom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    rw [hsumRel]
    exact hgap
  have hrelMoment :
      (∑ index, relWeight index • atomMatrix (relAtom index))
          + cutWeight • atomMatrix cutOutside
          + otherWeight • atomMatrix otherOutside
        = (∑ index, atomMatrix (relAtom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hweightedRel, hsumRel]
    exact hmoment
  have hresult := parallel_of_positive_otherWeight_of_cutAB
    relAtom relWeight cutOutside otherOutside cutWeight otherWeight hrelUnit hrelGap
    hcutUnit hotherUnit hotherWeight hcut03 hcut01 hcut23 hcut21
    hother02 hother01 hother32 hother31 hrelMoment
  rcases hresult with ⟨index, ratio, hparallel⟩ | ⟨index, ratio, hparallel⟩
  · left
    fin_cases index
    · exact ⟨0, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨2, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨3, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨1, ratio, by simpa [relAtom] using hparallel⟩
  · right
    fin_cases index
    · exact ⟨0, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨2, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨3, ratio, by simpa [relAtom] using hparallel⟩
    · exact ⟨1, ratio, by simpa [relAtom] using hparallel⟩

/-- **ALL SIX DISTINCT CUT PAIRS ARE IMPOSSIBLE.**  Exchange refusal supplies
the two cuts, pair independence excludes isolated/same-cut branches, and the
three jaws (AB, AC, BC) plus outside swapping spend the two positive weights. -/
theorem false_of_two_unitOutside_refusals_of_positive_moment
    (atom : Fin 4 → (Fin 3 → ℝ)) (blockWeight : Fin 4 → ℝ)
    (left right : Fin 3 → ℝ) (leftWeight rightWeight : ℝ)
    (hatomUnit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hleftUnit : left ⬝ᵥ left = 1) (hrightUnit : right ⬝ᵥ right = 1)
    (hleftWeight : 0 < leftWeight) (hrightWeight : 0 < rightWeight)
    (hallLeft : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ left) * (atom second ⬝ᵥ left)
          - 2 * (atom first ⬝ᵥ atom second)) ≤ 0)
    (hallRight : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ right) * (atom second ⬝ᵥ right)
          - 2 * (atom first ⬝ᵥ atom second)) ≤ 0)
    (hblockPair : ∀ first second, first ≠ second →
      0 < pairGramDet (atom first) (atom second))
    (hleftPair : ∀ index, 0 < pairGramDet (atom index) left)
    (hrightPair : ∀ index, 0 < pairGramDet (atom index) right)
    (houtsidePair : 0 < pairGramDet left right)
    (hmoment :
      (∑ index, blockWeight index • atomMatrix (atom index))
          + leftWeight • atomMatrix left + rightWeight • atomMatrix right
        = (∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)) : False := by
  have hleftCuts := orientedFour_parallel_or_twoCut_of_unitOutside_refusal
    atom hatomUnit hgap left hleftUnit hallLeft
  have hrightCuts := orientedFour_parallel_or_twoCut_of_unitOutside_refusal
    atom hatomUnit hgap right hrightUnit hallRight
  rcases hleftCuts with hparallel | hleftCuts
  · obtain ⟨index, ratio, hparallel⟩ := hparallel
    have hp := hleftPair index
    rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
    linarith
  rcases hrightCuts with hparallel | hrightCuts
  · obtain ⟨index, ratio, hparallel⟩ := hparallel
    have hp := hrightPair index
    rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
    linarith
  have hgapExpanded :
      (atomMatrix (atom 0) + atomMatrix (atom 1) + atomMatrix (atom 2)
        + atomMatrix (atom 3) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    convert hgap using 1
    rw [Fin.sum_univ_four]
  have hgapB :
      (atomMatrix (atom 0) + atomMatrix (atom 2) + atomMatrix (atom 1)
        + atomMatrix (atom 3) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    simpa only [add_assoc, add_left_comm, add_comm] using hgapExpanded
  have hgapC :
      (atomMatrix (atom 0) + atomMatrix (atom 3) + atomMatrix (atom 1)
        + atomMatrix (atom 2) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    simpa only [add_assoc, add_left_comm, add_comm] using hgapExpanded
  have hplanesA : ∀ outside, outside ⬝ᵥ outside = 1 →
      (∀ index, 0 < pairGramDet (atom index) outside) →
      unitOutsideDefect atom outside 0 2 = 0 →
      unitOutsideDefect atom outside 0 3 = 0 →
      unitOutsideDefect atom outside 1 2 = 0 →
      tripleBracket (atom 0) (atom 1) outside = 0 ∧
        tripleBracket (atom 2) (atom 3) outside = 0 := by
    intro outside hunit hpair h02 h03 h12
    rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside hunit 0 1 2 3 h02 h03 h12 with hpar | hpar | hplanes
    · have hp := hpair 0
      rw [hpar, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · have hp := hpair 2
      rw [hpar, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · exact hplanes
  have hplanesB : ∀ outside, outside ⬝ᵥ outside = 1 →
      (∀ index, 0 < pairGramDet (atom index) outside) →
      unitOutsideDefect atom outside 0 1 = 0 →
      unitOutsideDefect atom outside 0 3 = 0 →
      unitOutsideDefect atom outside 2 1 = 0 →
      tripleBracket (atom 0) (atom 2) outside = 0 ∧
        tripleBracket (atom 1) (atom 3) outside = 0 := by
    intro outside hunit hpair h01 h03 h21
    rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside hunit 0 2 1 3 h01 h03 h21 with hpar | hpar | hplanes
    · have hp := hpair 0
      rw [hpar, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · have hp := hpair 1
      rw [hpar, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · exact hplanes
  have hplanesC : ∀ outside, outside ⬝ᵥ outside = 1 →
      (∀ index, 0 < pairGramDet (atom index) outside) →
      unitOutsideDefect atom outside 0 1 = 0 →
      unitOutsideDefect atom outside 0 2 = 0 →
      unitOutsideDefect atom outside 3 1 = 0 →
      tripleBracket (atom 0) (atom 3) outside = 0 ∧
        tripleBracket (atom 1) (atom 2) outside = 0 := by
    intro outside hunit hpair h01 h02 h31
    rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside hunit 0 3 1 2 h01 h02 h31 with hpar | hpar | hplanes
    · have hp := hpair 0
      rw [hpar, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · have hp := hpair 1
      rw [hpar, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · exact hplanes
  have hmomentSwap :
      (∑ index, blockWeight index • atomMatrix (atom index))
          + rightWeight • atomMatrix right + leftWeight • atomMatrix left
        = (∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← hmoment]
    abel
  rcases hleftCuts with hleftA | hleftB | hleftC <;>
    rcases hrightCuts with hrightA | hrightB | hrightC
  · have hpLeft := hplanesA left hleftUnit hleftPair
      hleftA.1 hleftA.2.1 hleftA.2.2.1
    have hpRight := hplanesA right hrightUnit hrightPair
      hrightA.1 hrightA.2.1 hrightA.2.2.1
    exact false_of_two_outside_same_pairPlanes (atom 0) (atom 1) (atom 2) (atom 3)
      left right hgapExpanded (hblockPair 0 1 (by decide))
      (hblockPair 2 3 (by decide)) houtsidePair
      hpLeft.1 hpRight.1 hpLeft.2 hpRight.2
  · rcases parallel_of_positive_otherWeight_of_cutAB atom blockWeight left right
      leftWeight rightWeight hatomUnit hgap hleftUnit hrightUnit hrightWeight
      hleftA.1 hleftA.2.1 hleftA.2.2.1 hleftA.2.2.2
      hrightB.1 hrightB.2.1 hrightB.2.2.1 hrightB.2.2.2 hmoment with hpar | hpar
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hleftPair index
      rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hrightPair index
      rw [hparallel, pairGramDet_smul_self] at hp
      linarith
  · rcases parallel_of_positive_otherWeight_of_cutAC atom blockWeight left right
      leftWeight rightWeight hatomUnit hgap hleftUnit hrightUnit hrightWeight
      hleftA.1 hleftA.2.1 hleftA.2.2.1 hleftA.2.2.2
      hrightC.1 hrightC.2.1 hrightC.2.2.1 hrightC.2.2.2 hmoment with hpar | hpar
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hleftPair index
      rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hrightPair index
      rw [hparallel, pairGramDet_smul_self] at hp
      linarith
  · rcases parallel_of_positive_otherWeight_of_cutAB atom blockWeight right left
      rightWeight leftWeight hatomUnit hgap hrightUnit hleftUnit hleftWeight
      hrightA.1 hrightA.2.1 hrightA.2.2.1 hrightA.2.2.2
      hleftB.1 hleftB.2.1 hleftB.2.2.1 hleftB.2.2.2 hmomentSwap with hpar | hpar
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hrightPair index
      rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hleftPair index
      rw [hparallel, pairGramDet_smul_self] at hp
      linarith
  · have hpLeft := hplanesB left hleftUnit hleftPair
      hleftB.1 hleftB.2.1 hleftB.2.2.1
    have hpRight := hplanesB right hrightUnit hrightPair
      hrightB.1 hrightB.2.1 hrightB.2.2.1
    exact false_of_two_outside_same_pairPlanes (atom 0) (atom 2) (atom 1) (atom 3)
      left right hgapB (hblockPair 0 2 (by decide))
      (hblockPair 1 3 (by decide)) houtsidePair
      hpLeft.1 hpRight.1 hpLeft.2 hpRight.2
  · rcases parallel_of_positive_otherWeight_of_cutBC atom blockWeight left right
      leftWeight rightWeight hatomUnit hgap hleftUnit hrightUnit hrightWeight
      hleftB.1 hleftB.2.1 hleftB.2.2.1 hleftB.2.2.2
      hrightC.1 hrightC.2.1 hrightC.2.2.1 hrightC.2.2.2 hmoment with hpar | hpar
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hleftPair index
      rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hrightPair index
      rw [hparallel, pairGramDet_smul_self] at hp
      linarith
  · rcases parallel_of_positive_otherWeight_of_cutAC atom blockWeight right left
      rightWeight leftWeight hatomUnit hgap hrightUnit hleftUnit hleftWeight
      hrightA.1 hrightA.2.1 hrightA.2.2.1 hrightA.2.2.2
      hleftC.1 hleftC.2.1 hleftC.2.2.1 hleftC.2.2.2 hmomentSwap with hpar | hpar
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hrightPair index
      rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hleftPair index
      rw [hparallel, pairGramDet_smul_self] at hp
      linarith
  · rcases parallel_of_positive_otherWeight_of_cutBC atom blockWeight right left
      rightWeight leftWeight hatomUnit hgap hrightUnit hleftUnit hleftWeight
      hrightB.1 hrightB.2.1 hrightB.2.2.1 hrightB.2.2.2
      hleftC.1 hleftC.2.1 hleftC.2.2.1 hleftC.2.2.2 hmomentSwap with hpar | hpar
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hrightPair index
      rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
      linarith
    · obtain ⟨index, ratio, hparallel⟩ := hpar
      have hp := hleftPair index
      rw [hparallel, pairGramDet_smul_self] at hp
      linarith
  · have hpLeft := hplanesC left hleftUnit hleftPair
      hleftC.1 hleftC.2.1 hleftC.2.2.1
    have hpRight := hplanesC right hrightUnit hrightPair
      hrightC.1 hrightC.2.1 hrightC.2.2.1
    exact false_of_two_outside_same_pairPlanes (atom 0) (atom 3) (atom 1) (atom 2)
      left right hgapC (hblockPair 0 3 (by decide))
      (hblockPair 1 2 (by decide)) houtsidePair
      hpLeft.1 hpRight.1 hpLeft.2 hpRight.2

/-- **THE PRIMITIVE FOUR-BLOCK PACKAGE IS EMPTY.**  This is the actual design
consumer of the mixed Parseval jaw. -/
theorem false_of_primitiveTie_fourBlock
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) : False := by
  classical
  let pick : Fin 4 → Fin 6 := subsetPick F hcard
  let atom : Fin 4 → (Fin 3 → ℝ) := fun index => D.atom (pick index)
  have hpickInj : Function.Injective pick := subsetPick_injective F hcard
  have hpickMem : ∀ index, pick index ∈ F := subsetPick_mem F hcard
  have himage : Finset.image pick Finset.univ = F := by
    ext label
    constructor
    · intro hmem
      obtain ⟨index, _hindex, rfl⟩ := Finset.mem_image.mp hmem
      exact hpickMem index
    · intro hmem
      obtain ⟨index, hindex⟩ := subsetPick_surjOn F hcard hmem
      exact Finset.mem_image.mpr ⟨index, Finset.mem_univ index, hindex⟩
  have hsumAtom : (∑ index, atomMatrix (atom index)) = subsetSum D F := by
    rw [← himage, subsetSum]
    rw [Finset.sum_image fun first _ second _ heq => hpickInj heq]
  have hdetUnit : IsUnit (subsetSum D F - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos)
  have heraseZero := fourBlock_erase_gapDet_eq_zero_of_isTie D htie F hcard hall
  have hfirstCompl : outsideFirst ∈ Fᶜ := by rw [houtside]; simp
  have hsecondCompl : outsideSecond ∈ Fᶜ := by rw [houtside]; simp
  have hfirstOutside : outsideFirst ∉ F := Finset.mem_compl.mp hfirstCompl
  have hsecondOutside : outsideSecond ∉ F := Finset.mem_compl.mp hsecondCompl
  obtain ⟨hfirstShellRaw, hsecondShellRaw⟩ :=
    two_compl_fourBlock_invReading_eq_one_of_isTie
      D htie F hcard hgap hall houtside hdistinct
  let form : Matrix (Fin 3) (Fin 3) ℝ := subsetSum D F - 1
  obtain ⟨whitener, hwhitenerUnit, hwhiten⟩ := exists_congruence_to_one hgap
  have hwhitenForm : whitenerᵀ * form * whitener = 1 := by
    simpa only [form] using hwhiten
  have hwhitenerInv : whitener * whitenerᵀ = form⁻¹ :=
    mul_transpose_eq_inv_of_congruence_to_one hwhitenerUnit hwhitenForm
  let normalized : Fin 4 → (Fin 3 → ℝ) := fun index => whitenerᵀ *ᵥ atom index
  let normalizedFirst : Fin 3 → ℝ := whitenerᵀ *ᵥ D.atom outsideFirst
  let normalizedSecond : Fin 3 → ℝ := whitenerᵀ *ᵥ D.atom outsideSecond
  have hnormalizedUnit : ∀ index,
      normalized index ⬝ᵥ normalized index = 1 := by
    intro index
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ D.atom (pick index)) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using fourBlock_member_invReading_eq_one
      D F hdetUnit heraseZero (hpickMem index)
  have hnormalizedFirstUnit : normalizedFirst ⬝ᵥ normalizedFirst = 1 := by
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ D.atom outsideFirst) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using hfirstShellRaw
  have hnormalizedSecondUnit : normalizedSecond ⬝ᵥ normalizedSecond = 1 := by
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ D.atom outsideSecond) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using hsecondShellRaw
  have hsumConj :
      (∑ index, atomMatrix (normalized index))
        = whitenerᵀ * (∑ index, atomMatrix (atom index)) * whitener := by
    have hconj := sum_atomMatrix_conj atom whitener (Finset.univ : Finset (Fin 4))
    simpa only [Finset.sum_filter, Finset.mem_univ, ite_true, normalized] using hconj
  have hnormalizedGapShape :
      (∑ index, atomMatrix (normalized index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = whitenerᵀ * whitener := by
    rw [hsumConj, hsumAtom]
    have hsumShape : subsetSum D F = form + 1 := by
      simp only [form]
      abel
    rw [hsumShape, Matrix.mul_add, Matrix.add_mul, hwhitenForm]
    simp only [Matrix.mul_one]
    abel
  have hnormalizedGap :
      ((∑ index, atomMatrix (normalized index))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    rw [hnormalizedGapShape]
    have hcongr := (posDef_congr_right
      (X := (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (P := whitener) Matrix.transpose_one hwhitenerUnit).mp Matrix.PosDef.one
    simpa only [Matrix.mul_one] using hcongr
  have hformSymm : formᵀ = form := by
    simpa only [form] using PosDef.transpose_eq hgap
  have hrefusal : ∀ outside, outside ∉ F → ∀ first second, first ≠ second →
      ¬ (form + atomMatrix (D.atom outside) - atomMatrix (atom first)
        - atomMatrix (atom second)).PosDef := by
    intro outside hout first second hne hpd
    have hcardExchange := fourBlockExchangeSet_card_eq_three F hcard hout hne
    have hgapExchange := fourBlockExchangeSet_gap_eq D F hcard hout hne
    apply htie.2 (fourBlockExchangeSet F hcard outside first second) hcardExchange
    rw [hgapExchange]
    simpa only [atom, pick, form] using hpd
  have hallNormalized : ∀ outside normalizedOutside,
      normalizedOutside = whitenerᵀ *ᵥ D.atom outside → outside ∉ F →
      normalizedOutside ⬝ᵥ normalizedOutside = 1 →
      ∀ first second, first ≠ second →
        (normalized first ⬝ᵥ normalized second)
          * (2 * (normalized first ⬝ᵥ normalizedOutside)
                * (normalized second ⬝ᵥ normalizedOutside)
            - 2 * (normalized first ⬝ᵥ normalized second)) ≤ 0 := by
    intro outside normalizedOutside hnormalizedOutside hout houtsideUnit first second hne
    by_contra hnotLe
    have hscalarPos := lt_of_not_ge hnotLe
    have hread : normalized first ⬝ᵥ normalizedOutside ≠ 0 := by
      intro hzero
      rw [hzero] at hscalarPos
      nlinarith [sq_nonneg (normalized first ⬝ᵥ normalized second)]
    have hstrictNormalized :=
      (posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos
        normalizedOutside (normalized first) (normalized second)
        (hnormalizedUnit first) (hnormalizedUnit second) hread).mpr (by
          simpa only [houtsideUnit, one_add_one_eq_two] using hscalarPos)
    let exchange : Matrix (Fin 3) (Fin 3) ℝ :=
      form + atomMatrix (D.atom outside) - atomMatrix (atom first) - atomMatrix (atom second)
    have hexchangeSymm : exchangeᵀ = exchange := by
      simp only [exchange, Matrix.transpose_sub, Matrix.transpose_add,
        hformSymm, transpose_atomMatrix]
    have hcongrShape : whitenerᵀ * exchange * whitener
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix normalizedOutside
            - atomMatrix (normalized first) - atomMatrix (normalized second) := by
      simp only [exchange, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, transpose_mul_atomMatrix_mul, normalized, atom]
      rw [hnormalizedOutside, hwhitenForm]
    have hstrictRaw : exchange.PosDef :=
      (posDef_congr_right hexchangeSymm hwhitenerUnit).mpr
        (hcongrShape ▸ hstrictNormalized)
    exact hrefusal outside hout first second hne hstrictRaw
  have hallFirst := hallNormalized outsideFirst normalizedFirst rfl hfirstOutside
    hnormalizedFirstUnit
  have hallSecond := hallNormalized outsideSecond normalizedSecond rfl hsecondOutside
    hnormalizedSecondUnit
  have hnormalizedBlockPair : ∀ first second, first ≠ second →
      0 < pairGramDet (normalized first) (normalized second) := by
    intro first second hne
    exact pairGramDet_pos_transpose_mulVec_of_pos whitener hwhitenerUnit
      (atom first) (atom second) (by
        have hraw := pairGramDet_pos_of_primitive D hprimitive
          (fun heq => hne (hpickInj heq))
        simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf, atom] using hraw)
  have hnormalizedFirstPair : ∀ index,
      0 < pairGramDet (normalized index) normalizedFirst := by
    intro index
    exact pairGramDet_pos_transpose_mulVec_of_pos whitener hwhitenerUnit
      (atom index) (D.atom outsideFirst) (by
        have hne : pick index ≠ outsideFirst := by
          intro heq; exact hfirstOutside (heq ▸ hpickMem index)
        have hraw := pairGramDet_pos_of_primitive D hprimitive hne
        simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf, atom] using hraw)
  have hnormalizedSecondPair : ∀ index,
      0 < pairGramDet (normalized index) normalizedSecond := by
    intro index
    exact pairGramDet_pos_transpose_mulVec_of_pos whitener hwhitenerUnit
      (atom index) (D.atom outsideSecond) (by
        have hne : pick index ≠ outsideSecond := by
          intro heq; exact hsecondOutside (heq ▸ hpickMem index)
        have hraw := pairGramDet_pos_of_primitive D hprimitive hne
        simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf, atom] using hraw)
  have hnormalizedOutsidePair : 0 < pairGramDet normalizedFirst normalizedSecond :=
    pairGramDet_pos_transpose_mulVec_of_pos whitener hwhitenerUnit
      (D.atom outsideFirst) (D.atom outsideSecond) (by
        have hraw := pairGramDet_pos_of_primitive D hprimitive hdistinct
        simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf] using hraw)
  let normalizedAll : Fin 6 → (Fin 3 → ℝ) :=
    fun label => whitenerᵀ *ᵥ D.atom label
  have hparsevalNormalized :
      (∑ label, D.weight label • atomMatrix (normalizedAll label))
        = whitenerᵀ * whitener := by
    calc
      (∑ label, D.weight label • atomMatrix (normalizedAll label))
          = ∑ label, whitenerᵀ
              * (D.weight label • atomMatrix (D.atom label)) * whitener := by
                refine Finset.sum_congr rfl fun label _ => ?_
                simp only [normalizedAll, Matrix.mul_smul, Matrix.smul_mul,
                  transpose_mul_atomMatrix_mul]
      _ = whitenerᵀ * (∑ label,
            D.weight label • atomMatrix (D.atom label)) * whitener := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = whitenerᵀ * whitener := by rw [D.isParseval, Matrix.mul_one]
  have hblockWeighted :
      (∑ index, D.weight (pick index) • atomMatrix (normalized index))
        = ∑ label ∈ F, D.weight label • atomMatrix (normalizedAll label) := by
    rw [← himage, Finset.sum_image fun first _ second _ heq => hpickInj heq]
  have hcomplWeighted :
      (∑ label ∈ Fᶜ, D.weight label • atomMatrix (normalizedAll label))
        = D.weight outsideFirst • atomMatrix normalizedFirst
          + D.weight outsideSecond • atomMatrix normalizedSecond := by
    rw [houtside, Finset.sum_pair hdistinct]
  have hsplit := Finset.sum_add_sum_compl F
    (fun label => D.weight label • atomMatrix (normalizedAll label))
  have hmoment :
      (∑ index, D.weight (pick index) • atomMatrix (normalized index))
          + D.weight outsideFirst • atomMatrix normalizedFirst
          + D.weight outsideSecond • atomMatrix normalizedSecond
        = (∑ index, atomMatrix (normalized index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    calc
      _ = (∑ label ∈ F, D.weight label • atomMatrix (normalizedAll label))
          + (∑ label ∈ Fᶜ,
            D.weight label • atomMatrix (normalizedAll label)) := by
              rw [hblockWeighted, hcomplWeighted]
              abel
      _ = ∑ label, D.weight label • atomMatrix (normalizedAll label) := hsplit
      _ = whitenerᵀ * whitener := hparsevalNormalized
      _ = _ := hnormalizedGapShape.symm
  exact false_of_two_unitOutside_refusals_of_positive_moment
    normalized (fun index => D.weight (pick index)) normalizedFirst normalizedSecond
    (D.weight outsideFirst) (D.weight outsideSecond) hnormalizedUnit hnormalizedGap
    hnormalizedFirstUnit hnormalizedSecondUnit (D.weight_pos outsideFirst)
    (D.weight_pos outsideSecond) hallFirst hallSecond hnormalizedBlockPair
    hnormalizedFirstPair hnormalizedSecondPair hnormalizedOutsidePair hmoment

end Gtz
