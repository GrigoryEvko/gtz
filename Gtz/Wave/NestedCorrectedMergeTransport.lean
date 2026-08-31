/-
# Exact transport through two corrected merges

One uniform perturbation packages the kept, dropped, and unsplit cases of a
corrected merge.  Applying that identity twice shows that the original nested
lift, conjugated by the product of the two whiteners, is the final gap plus
the second perturbation plus the first perturbation conjugated through the
second whitener.
-/
import Gtz.Wave.NestedMergeTieSign
import Gtz.Wave.DoubleCorrectedMergeLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

noncomputable def mergeChoicePerturbation
    {size : ℕ} (design : WeightedDesign (size+1) 3)
    (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (chooseKept : Bool) (selected : Finset (Fin size)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if keptIndex ∈ selected then
    if chooseKept then
      keptMergePerturbation (arbitraryMergeWhitener design keptLabel dropLabel)
        (design.weight keptLabel) (design.weight dropLabel)
        (mergedAtom (design.weight keptLabel) (design.weight dropLabel)
          (design.atom keptLabel) (design.atom dropLabel))
        (design.atom keptLabel-design.atom dropLabel)
    else
      droppedMergePerturbation (arbitraryMergeWhitener design keptLabel dropLabel)
        (design.weight keptLabel) (design.weight dropLabel)
        (mergedAtom (design.weight keptLabel) (design.weight dropLabel)
          (design.atom keptLabel) (design.atom dropLabel))
        (design.atom keptLabel-design.atom dropLabel)
  else 1-(arbitraryMergeWhitener design keptLabel dropLabel)ᵀ
    * arbitraryMergeWhitener design keptLabel dropLabel

theorem mergeChoiceLift_eq_kept
    {size : ℕ} (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    {selected : Finset (Fin size)} (hmem : keptIndex ∈ selected) :
    mergeChoiceLift keptLabel dropLabel keptIndex hkeptIndex true selected
      = keptMergeLift keptLabel dropLabel keptIndex selected := by
  ext label
  simp only [mergeChoiceLift, mergeChoiceLabel, keptMergeLift,
    mergeRestLift, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨index, hindex, rfl⟩
    by_cases h : index = keptIndex
    · subst index
      simp
    · right
      exact ⟨index, Finset.mem_erase.mpr ⟨h, hindex⟩, by simp [h]⟩
  · rintro (rfl | ⟨index, hindex, rfl⟩)
    · exact ⟨keptIndex, hmem, by simp⟩
    · exact ⟨index, (Finset.mem_erase.mp hindex).2,
        by simp [Finset.mem_erase.mp hindex |>.1]⟩

theorem mergeChoiceLift_eq_dropped
    {size : ℕ} (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    {selected : Finset (Fin size)} (hmem : keptIndex ∈ selected) :
    mergeChoiceLift keptLabel dropLabel keptIndex hkeptIndex false selected
      = droppedMergeLift dropLabel keptIndex selected := by
  ext label
  simp only [mergeChoiceLift, mergeChoiceLabel, droppedMergeLift,
    mergeRestLift, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨index, hindex, rfl⟩
    by_cases h : index = keptIndex
    · subst index
      simp
    · right
      exact ⟨index, Finset.mem_erase.mpr ⟨h, hindex⟩, by simp [h]⟩
  · rintro (rfl | ⟨index, hindex, rfl⟩)
    · exact ⟨keptIndex, hmem, by simp⟩
    · exact ⟨index, (Finset.mem_erase.mp hindex).2,
        by simp [Finset.mem_erase.mp hindex |>.1]⟩

theorem mergeChoiceLift_eq_unsplit
    {size : ℕ} (keptLabel dropLabel : Fin (size+1)) (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (chooseKept : Bool) {selected : Finset (Fin size)}
    (hnotMem : keptIndex ∉ selected) :
    mergeChoiceLift keptLabel dropLabel keptIndex hkeptIndex
      chooseKept selected = selected.image dropLabel.succAbove := by
  ext label
  simp only [mergeChoiceLift, mergeChoiceLabel, Finset.mem_image]
  constructor
  · rintro ⟨index, hindex, rfl⟩
    have hne : index ≠ keptIndex := by
      intro h
      subst index
      exact hnotMem hindex
    exact ⟨index, hindex, by simp [mergeChoiceLabel, hne]⟩
  · rintro ⟨index, hindex, rfl⟩
    have hne : index ≠ keptIndex := by
      intro h
      subst index
      exact hnotMem hindex
    exact ⟨index, hindex, by simp [mergeChoiceLabel, hne]⟩

/-- **THE UNIFORM ONE-MERGE CONGRUENCE.** -/
theorem congruent_mergeChoiceLift_gap_eq_corrected_add_perturbation
    {size : ℕ} (design : WeightedDesign (size+1) 3)
    {keptLabel dropLabel : Fin (size+1)} {keptIndex : Fin size}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass design keptLabel dropLabel
      * leverageOf (design.atom keptLabel-design.atom dropLabel) < 1)
    (chooseKept : Bool) (selected : Finset (Fin size)) :
    (arbitraryMergeWhitener design keptLabel dropLabel)ᵀ
        * (subsetSum design
            (mergeChoiceLift keptLabel dropLabel keptIndex hkeptIndex
              chooseKept selected)-1)
        * arbitraryMergeWhitener design keptLabel dropLabel
      = (subsetSum (correctedArbitraryMergedDesign design keptLabel dropLabel
            keptIndex hkeptIndex hunsat) selected-1)
        + mergeChoicePerturbation design keptLabel dropLabel keptIndex
            chooseKept selected := by
  by_cases hmem : keptIndex ∈ selected
  · cases chooseKept
    · rw [mergeChoiceLift_eq_dropped keptLabel dropLabel keptIndex
        hkeptIndex hmem,
      congruent_droppedMergeLift_gap_eq_corrected_add_perturbation
        design hkeptIndex hunsat hmem]
      simp [mergeChoicePerturbation, hmem]
    · rw [mergeChoiceLift_eq_kept keptLabel dropLabel keptIndex
        hkeptIndex hmem,
      congruent_keptMergeLift_gap_eq_corrected_add_perturbation
        design hkeptIndex hunsat hmem]
      simp [mergeChoicePerturbation, hmem]
  · rw [mergeChoiceLift_eq_unsplit keptLabel dropLabel keptIndex
      hkeptIndex chooseKept hmem,
    congruent_succAboveLift_gap_expansion design hkeptIndex hunsat hmem]
    simp [mergeChoicePerturbation, hmem]

theorem nestedMergeChoiceLift_eq_iterated
    {size : ℕ}
    (firstKept firstDrop : Fin (size+2)) (firstKeptIndex : Fin (size+1))
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (secondKept secondDrop : Fin (size+1)) (secondKeptIndex : Fin size)
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (firstChoice secondChoice : Bool) (selected : Finset (Fin size)) :
    nestedMergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
        secondKept secondDrop secondKeptIndex hsecondIndex
        firstChoice secondChoice selected
      = mergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
          firstChoice
          (mergeChoiceLift secondKept secondDrop secondKeptIndex hsecondIndex
            secondChoice selected) := by
  rw [nestedMergeChoiceLift, mergeChoiceLift, mergeChoiceLift,
    Finset.image_image]
  rfl

/-- **THE EXACT TWO-MERGE CONGRUENCE.** -/
theorem congruent_nestedMergeChoiceLift_gap_eq_doubleCorrected
    {size : ℕ} (design : WeightedDesign (size+2) 3)
    {firstKept firstDrop : Fin (size+2)} {firstKeptIndex : Fin (size+1)}
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstUnsat : arbitraryMergeReducedMass design firstKept firstDrop
      * leverageOf (design.atom firstKept-design.atom firstDrop) < 1)
    {secondKept secondDrop : Fin (size+1)} {secondKeptIndex : Fin size}
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondUnsat : arbitraryMergeReducedMass
      (correctedArbitraryMergedDesign design firstKept firstDrop
        firstKeptIndex hfirstIndex hfirstUnsat) secondKept secondDrop
      * leverageOf
        ((correctedArbitraryMergedDesign design firstKept firstDrop
            firstKeptIndex hfirstIndex hfirstUnsat).atom secondKept
          -(correctedArbitraryMergedDesign design firstKept firstDrop
            firstKeptIndex hfirstIndex hfirstUnsat).atom secondDrop) < 1)
    (firstChoice secondChoice : Bool) (selected : Finset (Fin size)) :
    let firstDesign := correctedArbitraryMergedDesign design firstKept firstDrop
      firstKeptIndex hfirstIndex hfirstUnsat
    let secondDesign := correctedArbitraryMergedDesign firstDesign
      secondKept secondDrop secondKeptIndex hsecondIndex hsecondUnsat
    let firstWhitener := arbitraryMergeWhitener design firstKept firstDrop
    let secondWhitener := arbitraryMergeWhitener firstDesign secondKept secondDrop
    (firstWhitener*secondWhitener)ᵀ
        * (subsetSum design
          (nestedMergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
            secondKept secondDrop secondKeptIndex hsecondIndex
            firstChoice secondChoice selected)-1)
        * (firstWhitener*secondWhitener)
      = (subsetSum secondDesign selected-1)
        + mergeChoicePerturbation firstDesign secondKept secondDrop
            secondKeptIndex secondChoice selected
        + secondWhitenerᵀ
            * mergeChoicePerturbation design firstKept firstDrop
                firstKeptIndex firstChoice
                (mergeChoiceLift secondKept secondDrop secondKeptIndex
                  hsecondIndex secondChoice selected)
            * secondWhitener := by
  dsimp only
  rw [nestedMergeChoiceLift_eq_iterated]
  have hfirst :=
    congruent_mergeChoiceLift_gap_eq_corrected_add_perturbation
      design hfirstIndex hfirstUnsat firstChoice
        (mergeChoiceLift secondKept secondDrop secondKeptIndex hsecondIndex
          secondChoice selected)
  have hsecond :=
    congruent_mergeChoiceLift_gap_eq_corrected_add_perturbation
      (correctedArbitraryMergedDesign design firstKept firstDrop
        firstKeptIndex hfirstIndex hfirstUnsat)
      hsecondIndex hsecondUnsat secondChoice selected
  calc
    ((arbitraryMergeWhitener design firstKept firstDrop) *
          arbitraryMergeWhitener
            (correctedArbitraryMergedDesign design firstKept firstDrop
              firstKeptIndex hfirstIndex hfirstUnsat)
            secondKept secondDrop)ᵀ
        * (subsetSum design
            (mergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
              firstChoice
              (mergeChoiceLift secondKept secondDrop secondKeptIndex
                hsecondIndex secondChoice selected))-1)
        * ((arbitraryMergeWhitener design firstKept firstDrop) *
          arbitraryMergeWhitener
            (correctedArbitraryMergedDesign design firstKept firstDrop
              firstKeptIndex hfirstIndex hfirstUnsat)
            secondKept secondDrop)
        = (arbitraryMergeWhitener
              (correctedArbitraryMergedDesign design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat)
              secondKept secondDrop)ᵀ
            * ((arbitraryMergeWhitener design firstKept firstDrop)ᵀ
                * (subsetSum design
                    (mergeChoiceLift firstKept firstDrop firstKeptIndex
                      hfirstIndex firstChoice
                      (mergeChoiceLift secondKept secondDrop secondKeptIndex
                        hsecondIndex secondChoice selected))-1)
                * arbitraryMergeWhitener design firstKept firstDrop)
            * arbitraryMergeWhitener
                (correctedArbitraryMergedDesign design firstKept firstDrop
                  firstKeptIndex hfirstIndex hfirstUnsat)
                secondKept secondDrop := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = (arbitraryMergeWhitener
              (correctedArbitraryMergedDesign design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat)
              secondKept secondDrop)ᵀ
            * ((subsetSum
                  (correctedArbitraryMergedDesign design firstKept firstDrop
                    firstKeptIndex hfirstIndex hfirstUnsat)
                  (mergeChoiceLift secondKept secondDrop secondKeptIndex
                    hsecondIndex secondChoice selected)-1)
                + mergeChoicePerturbation design firstKept firstDrop
                    firstKeptIndex firstChoice
                    (mergeChoiceLift secondKept secondDrop secondKeptIndex
                      hsecondIndex secondChoice selected))
            * arbitraryMergeWhitener
                (correctedArbitraryMergedDesign design firstKept firstDrop
                  firstKeptIndex hfirstIndex hfirstUnsat)
                secondKept secondDrop := by rw [hfirst]
    _ = (arbitraryMergeWhitener
              (correctedArbitraryMergedDesign design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat)
              secondKept secondDrop)ᵀ
            * (subsetSum
                (correctedArbitraryMergedDesign design firstKept firstDrop
                  firstKeptIndex hfirstIndex hfirstUnsat)
                (mergeChoiceLift secondKept secondDrop secondKeptIndex
                  hsecondIndex secondChoice selected)-1)
            * arbitraryMergeWhitener
                (correctedArbitraryMergedDesign design firstKept firstDrop
                  firstKeptIndex hfirstIndex hfirstUnsat)
                secondKept secondDrop
          + (arbitraryMergeWhitener
              (correctedArbitraryMergedDesign design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat)
              secondKept secondDrop)ᵀ
            * mergeChoicePerturbation design firstKept firstDrop
                firstKeptIndex firstChoice
                (mergeChoiceLift secondKept secondDrop secondKeptIndex
                  hsecondIndex secondChoice selected)
            * arbitraryMergeWhitener
                (correctedArbitraryMergedDesign design firstKept firstDrop
                  firstKeptIndex hfirstIndex hfirstUnsat)
                secondKept secondDrop := by noncomm_ring
    _ = ((subsetSum
            (correctedArbitraryMergedDesign
              (correctedArbitraryMergedDesign design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat)
              secondKept secondDrop secondKeptIndex hsecondIndex hsecondUnsat)
            selected-1)
          + mergeChoicePerturbation
              (correctedArbitraryMergedDesign design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat)
              secondKept secondDrop secondKeptIndex secondChoice selected)
          + (arbitraryMergeWhitener
              (correctedArbitraryMergedDesign design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat)
              secondKept secondDrop)ᵀ
            * mergeChoicePerturbation design firstKept firstDrop
                firstKeptIndex firstChoice
                (mergeChoiceLift secondKept secondDrop secondKeptIndex
                  hsecondIndex secondChoice selected)
            * arbitraryMergeWhitener
                (correctedArbitraryMergedDesign design firstKept firstDrop
                  firstKeptIndex hfirstIndex hfirstUnsat)
                secondKept secondDrop := by rw [hsecond]
    _ = _ := by abel

end Gtz
