/-
# Uniform label lifts through one and two merges

Choose one restored copy at the merged index and use `succAbove` elsewhere.
This single injective label map uniformly covers kept, dropped, and unsplit
subsets.  Composing two such maps gives the four original six-point lifts of
every final four-point subset, with cardinality preserved automatically.
-/
import Gtz.Wave.FourThreePairMinorPositive

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Finset

def mergeChoiceLabel
    {size : ℕ} (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (chooseKept : Bool) (index : Fin size) : Fin (size+1) :=
  if index = keptIndex then if chooseKept then keptLabel else dropLabel
  else dropLabel.succAbove index

theorem mergeChoiceLabel_injective
    {size : ℕ} {keptLabel dropLabel : Fin (size+1)} {keptIndex : Fin size}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (chooseKept : Bool) :
    Function.Injective
      (mergeChoiceLabel keptLabel dropLabel keptIndex hkeptIndex chooseKept) := by
  intro first second heq
  by_cases hfirst : first = keptIndex
  · subst first
    by_cases hsecond : second = keptIndex
    · exact hsecond.symm
    · exfalso
      rw [mergeChoiceLabel, if_pos rfl, mergeChoiceLabel,
        if_neg hsecond] at heq
      cases chooseKept
      · simp only [Bool.false_eq_true, if_false] at heq
        exact Fin.succAbove_ne dropLabel second heq.symm
      · simp only [if_true] at heq
        rw [← hkeptIndex] at heq
        exact hsecond (Fin.succAbove_right_injective heq).symm
  · by_cases hsecond : second = keptIndex
    · subst second
      exfalso
      rw [mergeChoiceLabel, if_neg hfirst, mergeChoiceLabel,
        if_pos rfl] at heq
      cases chooseKept
      · simp only [Bool.false_eq_true, if_false] at heq
        exact Fin.succAbove_ne dropLabel first heq
      · simp only [if_true] at heq
        rw [← hkeptIndex] at heq
        exact hfirst (Fin.succAbove_right_injective heq)
    · rw [mergeChoiceLabel, if_neg hfirst, mergeChoiceLabel,
        if_neg hsecond] at heq
      exact Fin.succAbove_right_injective heq

def mergeChoiceLift
    {size : ℕ} (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (chooseKept : Bool) (selected : Finset (Fin size)) :
    Finset (Fin (size+1)) :=
  selected.image
    (mergeChoiceLabel keptLabel dropLabel keptIndex hkeptIndex chooseKept)

theorem mergeChoiceLift_card
    {size : ℕ} (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (chooseKept : Bool) (selected : Finset (Fin size)) :
    (mergeChoiceLift keptLabel dropLabel keptIndex hkeptIndex
      chooseKept selected).card = selected.card := by
  exact Finset.card_image_of_injective _
    (mergeChoiceLabel_injective hkeptIndex chooseKept)

theorem mergeChoiceLabel_mem_lift
    {size : ℕ} (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (chooseKept : Bool) {selected : Finset (Fin size)} {index : Fin size}
    (hindex : index ∈ selected) :
    mergeChoiceLabel keptLabel dropLabel keptIndex hkeptIndex chooseKept index
      ∈ mergeChoiceLift keptLabel dropLabel keptIndex hkeptIndex
        chooseKept selected := by
  rw [mergeChoiceLift, Finset.mem_image]
  exact ⟨index, hindex, rfl⟩

/-- At a literal equal-atom merge, either restored copy has exactly the
merged atom, while every other label is unchanged. -/
theorem atom_mergeChoiceLabel_eq_mergedParallelDesign
    {size rank : ℕ} (design : WeightedDesign (size+1) rank)
    {keptLabel dropLabel : Fin (size+1)}
    {keptIndex : Fin size}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hequal : design.atom keptLabel = design.atom dropLabel)
    (chooseKept : Bool) (index : Fin size) :
    design.atom
        (mergeChoiceLabel keptLabel dropLabel keptIndex hkeptIndex
          chooseKept index)
      = (mergedParallelDesign design keptLabel dropLabel 1 keptIndex
          hkeptIndex (by simpa only [one_smul] using hequal.symm)).atom index := by
  have hsum : design.weight keptLabel+design.weight dropLabel ≠ 0 :=
    (add_pos (design.weight_pos keptLabel) (design.weight_pos dropLabel)).ne'
  by_cases hindex : index = keptIndex
  · subst index
    rw [mergedParallelDesign_atom_kept]
    rw [mergeScaleSq_one hsum, Real.sqrt_one, one_smul]
    cases chooseKept
    · simp [mergeChoiceLabel, hequal]
    · simp [mergeChoiceLabel]
  · rw [mergedParallelDesign_atom_of_ne design keptLabel dropLabel 1
      hkeptIndex (by simpa only [one_smul] using hequal.symm) hindex]
    simp [mergeChoiceLabel, hindex]

def nestedMergeChoiceLabel
    {size : ℕ}
    (firstKept firstDrop : Fin (size+2)) (firstKeptIndex : Fin (size+1))
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (secondKept secondDrop : Fin (size+1)) (secondKeptIndex : Fin size)
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (firstChoice secondChoice : Bool) (index : Fin size) : Fin (size+2) :=
  mergeChoiceLabel firstKept firstDrop firstKeptIndex hfirstIndex firstChoice
    (mergeChoiceLabel secondKept secondDrop secondKeptIndex hsecondIndex
      secondChoice index)

theorem nestedMergeChoiceLabel_injective
    {size : ℕ}
    {firstKept firstDrop : Fin (size+2)} {firstKeptIndex : Fin (size+1)}
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    {secondKept secondDrop : Fin (size+1)} {secondKeptIndex : Fin size}
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (firstChoice secondChoice : Bool) :
    Function.Injective
      (nestedMergeChoiceLabel firstKept firstDrop firstKeptIndex hfirstIndex
        secondKept secondDrop secondKeptIndex hsecondIndex
        firstChoice secondChoice) :=
  (mergeChoiceLabel_injective hfirstIndex firstChoice).comp
    (mergeChoiceLabel_injective hsecondIndex secondChoice)

def nestedMergeChoiceLift
    {size : ℕ}
    (firstKept firstDrop : Fin (size+2)) (firstKeptIndex : Fin (size+1))
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (secondKept secondDrop : Fin (size+1)) (secondKeptIndex : Fin size)
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (firstChoice secondChoice : Bool) (selected : Finset (Fin size)) :
    Finset (Fin (size+2)) :=
  selected.image
    (nestedMergeChoiceLabel firstKept firstDrop firstKeptIndex hfirstIndex
      secondKept secondDrop secondKeptIndex hsecondIndex
      firstChoice secondChoice)

theorem nestedMergeChoiceLift_card
    {size : ℕ}
    (firstKept firstDrop : Fin (size+2)) (firstKeptIndex : Fin (size+1))
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (secondKept secondDrop : Fin (size+1)) (secondKeptIndex : Fin size)
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (firstChoice secondChoice : Bool) (selected : Finset (Fin size)) :
    (nestedMergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
      secondKept secondDrop secondKeptIndex hsecondIndex
      firstChoice secondChoice selected).card = selected.card := by
  exact Finset.card_image_of_injective _
    (nestedMergeChoiceLabel_injective hfirstIndex hsecondIndex
      firstChoice secondChoice)

theorem nestedMergeChoiceLabel_mem_lift
    {size : ℕ}
    (firstKept firstDrop : Fin (size+2)) (firstKeptIndex : Fin (size+1))
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (secondKept secondDrop : Fin (size+1)) (secondKeptIndex : Fin size)
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (firstChoice secondChoice : Bool)
    {selected : Finset (Fin size)} {index : Fin size} (hindex : index ∈ selected) :
    nestedMergeChoiceLabel firstKept firstDrop firstKeptIndex hfirstIndex
        secondKept secondDrop secondKeptIndex hsecondIndex
        firstChoice secondChoice index
      ∈ nestedMergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
        secondKept secondDrop secondKeptIndex hsecondIndex
        firstChoice secondChoice selected := by
  rw [nestedMergeChoiceLift, Finset.mem_image]
  exact ⟨index, hindex, rfl⟩

/-- Two equal-atom merge choices have the final double-merged atom as their
common boundary value. -/
theorem atom_nestedMergeChoiceLabel_eq_doubleMerged
    {size rank : ℕ} (design : WeightedDesign (size+2) rank)
    {firstKept firstDrop : Fin (size+2)}
    {firstKeptIndex : Fin (size+1)}
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstEqual : design.atom firstKept = design.atom firstDrop)
    {secondKept secondDrop : Fin (size+1)}
    {secondKeptIndex : Fin size}
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondEqual :
      (mergedParallelDesign design firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)).atom secondKept
      = (mergedParallelDesign design firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)).atom secondDrop)
    (firstChoice secondChoice : Bool) (index : Fin size) :
    design.atom
        (nestedMergeChoiceLabel firstKept firstDrop firstKeptIndex hfirstIndex
          secondKept secondDrop secondKeptIndex hsecondIndex
          firstChoice secondChoice index)
      = (mergedParallelDesign
          (mergedParallelDesign design firstKept firstDrop 1 firstKeptIndex
            hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm))
          secondKept secondDrop 1 secondKeptIndex hsecondIndex
          (by simpa only [one_smul] using hsecondEqual.symm)).atom index := by
  let firstMerged := mergedParallelDesign design firstKept firstDrop 1
    firstKeptIndex hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)
  calc
    _ = firstMerged.atom
        (mergeChoiceLabel secondKept secondDrop secondKeptIndex hsecondIndex
          secondChoice index) :=
      atom_mergeChoiceLabel_eq_mergedParallelDesign design hfirstIndex
        hfirstEqual firstChoice _
    _ = _ := atom_mergeChoiceLabel_eq_mergedParallelDesign
      firstMerged hsecondIndex hsecondEqual secondChoice index

end Gtz
