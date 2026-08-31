/-
# Actual triple transport through the corrected merge

Let two labels of a six-point design be merged into one label of a five-point
design.  A downstairs triple containing the merged label has two canonical
upstairs lifts, obtained by restoring either copy.  This module proves that
both lifts have the same cardinality, identifies all three subset sums
exactly, and transports the tie refusal through the merge whitener.

Together with `CorrectedMergeBlockExpansion`, these identities turn the free
left/right block expansion into an expansion of actual design triples.
-/
import Gtz.Wave.CorrectedMergeBlockExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- The surviving labels of a downstairs subset after removing its merged
label and lifting through `succAbove`. -/
def mergeRestLift {m : ℕ} (dropLabel : Fin (m+1)) (keptIndex : Fin m)
    (selected : Finset (Fin m)) : Finset (Fin (m+1)) :=
  (selected.erase keptIndex).image dropLabel.succAbove

/-- Restore the kept copy of the merged label. -/
def keptMergeLift {m : ℕ} (keptLabel dropLabel : Fin (m+1))
    (keptIndex : Fin m) (selected : Finset (Fin m)) : Finset (Fin (m+1)) :=
  insert keptLabel (mergeRestLift dropLabel keptIndex selected)

/-- Restore the dropped copy of the merged label. -/
def droppedMergeLift {m : ℕ} (dropLabel : Fin (m+1))
    (keptIndex : Fin m) (selected : Finset (Fin m)) : Finset (Fin (m+1)) :=
  insert dropLabel (mergeRestLift dropLabel keptIndex selected)

theorem keptLabel_not_mem_mergeRestLift
    {m : ℕ} {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (selected : Finset (Fin m)) :
    keptLabel ∉ mergeRestLift dropLabel keptIndex selected := by
  rw [mergeRestLift, Finset.mem_image]
  rintro ⟨index, hindex, himage⟩
  have hindexEq : index = keptIndex :=
    Fin.succAbove_right_injective (himage.trans hkeptIndex.symm)
  exact (Finset.mem_erase.mp hindex).1 hindexEq

theorem dropLabel_not_mem_mergeRestLift
    {m : ℕ} (dropLabel : Fin (m+1)) (keptIndex : Fin m)
    (selected : Finset (Fin m)) :
    dropLabel ∉ mergeRestLift dropLabel keptIndex selected := by
  rw [mergeRestLift, Finset.mem_image]
  rintro ⟨index, _hindex, himage⟩
  exact Fin.succAbove_ne dropLabel index himage

/-- Both copy lifts preserve the size of every subset that contains the
merged label. -/
theorem keptMergeLift_card_eq
    {m : ℕ} {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected) :
    (keptMergeLift keptLabel dropLabel keptIndex selected).card = selected.card := by
  rw [keptMergeLift, Finset.card_insert_of_notMem
    (keptLabel_not_mem_mergeRestLift hkeptIndex selected), mergeRestLift,
    Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  exact Finset.card_erase_add_one hmem

theorem droppedMergeLift_card_eq
    {m : ℕ} {dropLabel : Fin (m+1)} {keptIndex : Fin m}
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected) :
    (droppedMergeLift dropLabel keptIndex selected).card = selected.card := by
  rw [droppedMergeLift, Finset.card_insert_of_notMem
    (dropLabel_not_mem_mergeRestLift dropLabel keptIndex selected), mergeRestLift,
    Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  exact Finset.card_erase_add_one hmem

/-- The kept-copy lift is the common surviving sum plus the kept atom. -/
theorem subsetSum_keptMergeLift_eq
    {m k : ℕ} (D : WeightedDesign (m+1) k)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (selected : Finset (Fin m)) :
    subsetSum D (keptMergeLift keptLabel dropLabel keptIndex selected)
      = (∑ index ∈ selected.erase keptIndex,
          atomMatrix (D.atom (dropLabel.succAbove index)))
        + atomMatrix (D.atom keptLabel) := by
  rw [keptMergeLift, subsetSum, Finset.sum_insert
    (keptLabel_not_mem_mergeRestLift hkeptIndex selected), mergeRestLift,
    Finset.sum_image
      (fun left _ right _ hcast => Fin.succAbove_right_injective hcast)]
  abel

/-- The dropped-copy lift is the same surviving sum plus the dropped atom. -/
theorem subsetSum_droppedMergeLift_eq
    {m k : ℕ} (D : WeightedDesign (m+1) k)
    (dropLabel : Fin (m+1)) (keptIndex : Fin m)
    (selected : Finset (Fin m)) :
    subsetSum D (droppedMergeLift dropLabel keptIndex selected)
      = (∑ index ∈ selected.erase keptIndex,
          atomMatrix (D.atom (dropLabel.succAbove index)))
        + atomMatrix (D.atom dropLabel) := by
  rw [droppedMergeLift, subsetSum, Finset.sum_insert
    (dropLabel_not_mem_mergeRestLift dropLabel keptIndex selected), mergeRestLift,
    Finset.sum_image
      (fun left _ right _ hcast => Fin.succAbove_right_injective hcast)]
  abel

/-- A raw merged subset containing the merged index is the common surviving
sum plus the weighted-mean atom. -/
theorem sum_arbitraryMergedAtomMatrix_of_mem
    {m k : ℕ} (atom : Fin (m+1) → Fin k → ℝ)
    (weight : Fin (m+1) → ℝ)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m)
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected) :
    ∑ index ∈ selected,
        atomMatrix (arbitraryMergedAtom atom weight
          keptLabel dropLabel keptIndex index)
      = (∑ index ∈ selected.erase keptIndex,
          atomMatrix (atom (dropLabel.succAbove index)))
        + atomMatrix (mergedAtom (weight keptLabel) (weight dropLabel)
            (atom keptLabel) (atom dropLabel)) := by
  rw [← Finset.sum_erase_add selected
    (fun index => atomMatrix (arbitraryMergedAtom atom weight
      keptLabel dropLabel keptIndex index)) hmem]
  have hrest : (∑ index ∈ selected.erase keptIndex,
      atomMatrix (arbitraryMergedAtom atom weight
        keptLabel dropLabel keptIndex index))
      = ∑ index ∈ selected.erase keptIndex,
          atomMatrix (atom (dropLabel.succAbove index)) := by
    refine Finset.sum_congr rfl fun index hindex => ?_
    rw [arbitraryMergedAtom, Function.update_of_ne
      (Finset.mem_erase.mp hindex).1]
  rw [hrest, arbitraryMergedAtom, Function.update_self]

/-- Away from the merged index, the raw merge is literally the `succAbove`
lift of the original atoms. -/
theorem sum_arbitraryMergedAtomMatrix_of_not_mem
    {m k : ℕ} (atom : Fin (m+1) → Fin k → ℝ)
    (weight : Fin (m+1) → ℝ)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m)
    {selected : Finset (Fin m)} (hmem : keptIndex ∉ selected) :
    ∑ index ∈ selected,
        atomMatrix (arbitraryMergedAtom atom weight
          keptLabel dropLabel keptIndex index)
      = ∑ index ∈ selected,
          atomMatrix (atom (dropLabel.succAbove index)) := by
  refine Finset.sum_congr rfl fun index hindex => ?_
  rw [arbitraryMergedAtom, Function.update_of_ne]
  exact fun hindexEq => hmem (hindexEq ▸ hindex)

/-- The corrected merged subset is exactly the raw merged subset conjugated
by the rank-one whitener. -/
theorem subsetSum_correctedArbitraryMergedDesign_of_mem
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected) :
    subsetSum (correctedArbitraryMergedDesign D keptLabel dropLabel keptIndex
        hkeptIndex hunsat) selected
      = (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
          * ((∑ index ∈ selected.erase keptIndex,
                atomMatrix (D.atom (dropLabel.succAbove index)))
            + atomMatrix (mergedAtom (D.weight keptLabel) (D.weight dropLabel)
                (D.atom keptLabel) (D.atom dropLabel)))
          * arbitraryMergeWhitener D keptLabel dropLabel := by
  rw [correctedArbitraryMergedDesign,
    subsetSum_whitenedFamilyDesign_eq_conjugate,
    sum_arbitraryMergedAtomMatrix_of_mem D.atom D.weight
      keptLabel dropLabel keptIndex hmem]

/-- A corrected subset avoiding the merged index is the congruent image of
its ordinary `succAbove` lift. -/
theorem subsetSum_correctedArbitraryMergedDesign_of_not_mem
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    {selected : Finset (Fin m)} (hmem : keptIndex ∉ selected) :
    subsetSum (correctedArbitraryMergedDesign D keptLabel dropLabel keptIndex
        hkeptIndex hunsat) selected
      = (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
          * subsetSum D (selected.image dropLabel.succAbove)
          * arbitraryMergeWhitener D keptLabel dropLabel := by
  rw [correctedArbitraryMergedDesign,
    subsetSum_whitenedFamilyDesign_eq_conjugate,
    sum_arbitraryMergedAtomMatrix_of_not_mem D.atom D.weight
      keptLabel dropLabel keptIndex hmem, subsetSum, Finset.sum_image
      (fun left _ right _ hcast => Fin.succAbove_right_injective hcast)]

/-- The whitening congruence itself forces the arbitrary merge whitener to be
invertible.  No separate spectral estimate is needed. -/
theorem arbitraryMergeWhitener_det_isUnit
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1))
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1) :
    IsUnit (arbitraryMergeWhitener D keptLabel dropLabel).det := by
  have hdet := congrArg Matrix.det
    (arbitraryMergeWhitener_congruence D keptLabel dropLabel hunsat)
  have hne : (arbitraryMergeWhitener D keptLabel dropLabel).det ≠ 0 := by
    intro hzero
    simp only [Matrix.det_mul, Matrix.det_transpose, hzero, zero_mul,
      mul_zero, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  exact isUnit_iff_ne_zero.mpr hne

/-- A tie refuses the conjugated kept-copy lift. -/
theorem not_posDef_congruent_keptMergeLift_of_isTie
    {m : ℕ} (D : WeightedDesign (m+1) 3) (htie : IsTie D)
    {keptLabel dropLabel : Fin (m+1)}
    {keptIndex : Fin m} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected)
    (hcard : selected.card = 3)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1) :
    ¬ ((arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (((∑ index ∈ selected.erase keptIndex,
                atomMatrix (D.atom (dropLabel.succAbove index)))
              + atomMatrix (D.atom keptLabel)) - 1)
        * arbitraryMergeWhitener D keptLabel dropLabel).PosDef := by
  let lifted := keptMergeLift keptLabel dropLabel keptIndex selected
  have hraw : ¬ (subsetSum D lifted - 1).PosDef :=
    htie.2 lifted (by
      dsimp only [lifted]
      rw [keptMergeLift_card_eq hkeptIndex hmem, hcard])
  have hsum := subsetSum_keptMergeLift_eq D hkeptIndex selected
  have hsymm : ((((∑ index ∈ selected.erase keptIndex,
          atomMatrix (D.atom (dropLabel.succAbove index)))
        + atomMatrix (D.atom keptLabel)) - 1)ᵀ)
      = ((∑ index ∈ selected.erase keptIndex,
          atomMatrix (D.atom (dropLabel.succAbove index)))
        + atomMatrix (D.atom keptLabel)) - 1 := by
    rw [← hsum]
    exact subsetSum_sub_one_transpose D lifted
  intro hcongruent
  apply hraw
  rw [hsum]
  exact (posDef_congr_right hsymm
    (arbitraryMergeWhitener_det_isUnit D keptLabel dropLabel hunsat)).mpr
      hcongruent

/-- A tie also refuses the conjugated dropped-copy lift. -/
theorem not_posDef_congruent_droppedMergeLift_of_isTie
    {m : ℕ} (D : WeightedDesign (m+1) 3) (htie : IsTie D)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected)
    (hcard : selected.card = 3)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1) :
    ¬ ((arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (((∑ index ∈ selected.erase keptIndex,
                atomMatrix (D.atom (dropLabel.succAbove index)))
              + atomMatrix (D.atom dropLabel)) - 1)
        * arbitraryMergeWhitener D keptLabel dropLabel).PosDef := by
  let lifted := droppedMergeLift dropLabel keptIndex selected
  have hraw : ¬ (subsetSum D lifted - 1).PosDef :=
    htie.2 lifted (by
      dsimp only [lifted]
      rw [droppedMergeLift_card_eq hmem, hcard])
  have hsum := subsetSum_droppedMergeLift_eq D dropLabel keptIndex selected
  have hsymm : ((((∑ index ∈ selected.erase keptIndex,
          atomMatrix (D.atom (dropLabel.succAbove index)))
        + atomMatrix (D.atom dropLabel)) - 1)ᵀ)
      = ((∑ index ∈ selected.erase keptIndex,
          atomMatrix (D.atom (dropLabel.succAbove index)))
        + atomMatrix (D.atom dropLabel)) - 1 := by
    rw [← hsum]
    exact subsetSum_sub_one_transpose D lifted
  intro hcongruent
  apply hraw
  rw [hsum]
  exact (posDef_congr_right hsymm
    (arbitraryMergeWhitener_det_isUnit D keptLabel dropLabel hunsat)).mpr
      hcongruent

/-- A tie refuses every conjugated lift of a triple that avoids the merged
index as well. -/
theorem not_posDef_congruent_succAboveLift_of_isTie
    {m : ℕ} (D : WeightedDesign (m+1) 3) (htie : IsTie D)
    (keptLabel dropLabel : Fin (m+1))
    {selected : Finset (Fin m)} (hcard : selected.card = 3)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1) :
    ¬ ((arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (subsetSum D (selected.image dropLabel.succAbove) - 1)
        * arbitraryMergeWhitener D keptLabel dropLabel).PosDef := by
  have hcardLift : (selected.image dropLabel.succAbove).card = 3 := by
    rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hcard]
  have hraw := htie.2 (selected.image dropLabel.succAbove) hcardLift
  exact fun hcongruent => hraw
    ((posDef_congr_right
      (subsetSum_sub_one_transpose D (selected.image dropLabel.succAbove))
      (arbitraryMergeWhitener_det_isUnit D keptLabel dropLabel hunsat)).mpr
        hcongruent)

/-- **THE ACTUAL KEPT-COPY SIGNED BLOCK.**  The left expansion is now an
identity between a genuine upstairs subset and a genuine corrected-merge
subset. -/
theorem congruent_keptMergeLift_gap_expansion
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected) :
    (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (subsetSum D (keptMergeLift keptLabel dropLabel keptIndex selected) - 1)
        * arbitraryMergeWhitener D keptLabel dropLabel
      = (subsetSum (correctedArbitraryMergedDesign D keptLabel dropLabel
            keptIndex hkeptIndex hunsat) selected - 1)
        + (1 - (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
            * arbitraryMergeWhitener D keptLabel dropLabel)
        + (D.weight dropLabel / (D.weight keptLabel + D.weight dropLabel)) •
            ((arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
              * linePairForm
                  (mergedAtom (D.weight keptLabel) (D.weight dropLabel)
                    (D.atom keptLabel) (D.atom dropLabel))
                  (D.atom keptLabel - D.atom dropLabel)
              * arbitraryMergeWhitener D keptLabel dropLabel)
        + (D.weight dropLabel / (D.weight keptLabel + D.weight dropLabel))^2 •
            ((arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
              * atomMatrix (D.atom keptLabel - D.atom dropLabel)
              * arbitraryMergeWhitener D keptLabel dropLabel) := by
  rw [subsetSum_keptMergeLift_eq D hkeptIndex selected,
    subsetSum_correctedArbitraryMergedDesign_of_mem D keptLabel dropLabel
      keptIndex hkeptIndex hunsat hmem]
  exact congruent_leftSplitGap_expansion
    (∑ index ∈ selected.erase keptIndex,
      atomMatrix (D.atom (dropLabel.succAbove index)))
    (arbitraryMergeWhitener D keptLabel dropLabel)
    (D.atom keptLabel) (D.atom dropLabel)
    (D.weight_pos keptLabel) (D.weight_pos dropLabel)

/-- **THE ACTUAL DROPPED-COPY SIGNED BLOCK.** -/
theorem congruent_droppedMergeLift_gap_expansion
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    {selected : Finset (Fin m)} (hmem : keptIndex ∈ selected) :
    (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (subsetSum D (droppedMergeLift dropLabel keptIndex selected) - 1)
        * arbitraryMergeWhitener D keptLabel dropLabel
      = (subsetSum (correctedArbitraryMergedDesign D keptLabel dropLabel
            keptIndex hkeptIndex hunsat) selected - 1)
        + (1 - (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
            * arbitraryMergeWhitener D keptLabel dropLabel)
        + (-(D.weight keptLabel / (D.weight keptLabel + D.weight dropLabel))) •
            ((arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
              * linePairForm
                  (mergedAtom (D.weight keptLabel) (D.weight dropLabel)
                    (D.atom keptLabel) (D.atom dropLabel))
                  (D.atom keptLabel - D.atom dropLabel)
              * arbitraryMergeWhitener D keptLabel dropLabel)
        + (-(D.weight keptLabel / (D.weight keptLabel + D.weight dropLabel)))^2 •
            ((arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
              * atomMatrix (D.atom keptLabel - D.atom dropLabel)
              * arbitraryMergeWhitener D keptLabel dropLabel) := by
  rw [subsetSum_droppedMergeLift_eq D dropLabel keptIndex selected,
    subsetSum_correctedArbitraryMergedDesign_of_mem D keptLabel dropLabel
      keptIndex hkeptIndex hunsat hmem]
  exact congruent_rightSplitGap_expansion
    (∑ index ∈ selected.erase keptIndex,
      atomMatrix (D.atom (dropLabel.succAbove index)))
    (arbitraryMergeWhitener D keptLabel dropLabel)
    (D.atom keptLabel) (D.atom dropLabel)
    (D.weight_pos keptLabel) (D.weight_pos dropLabel)

/-- **THE ACTUAL UNSPLIT BLOCK.**  A downstairs triple avoiding the merged
index has only the common metric correction and no signed split term. -/
theorem congruent_succAboveLift_gap_expansion
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    {selected : Finset (Fin m)} (hmem : keptIndex ∉ selected) :
    (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (subsetSum D (selected.image dropLabel.succAbove) - 1)
        * arbitraryMergeWhitener D keptLabel dropLabel
      = (subsetSum (correctedArbitraryMergedDesign D keptLabel dropLabel
            keptIndex hkeptIndex hunsat) selected - 1)
        + (1 - (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
            * arbitraryMergeWhitener D keptLabel dropLabel) := by
  rw [subsetSum_correctedArbitraryMergedDesign_of_not_mem
    D keptLabel dropLabel keptIndex hkeptIndex hunsat hmem]
  noncomm_ring

end Gtz
