/-
# Exact merging inside a raw defect moment

The five base atoms on a spike face resolve `I - sigma dd^T`, not `I`, so the
ordinary `mergedParallelDesign` package cannot be applied to them in rank
three.  Its algebraic core is target-independent: two exactly proportional
rank-one terms merge into one rescaled rank-one term.  This module extracts
that identity and packages the four surviving raw atoms with the same weights,
weight sum, and defect moment.
-/
import Gtz.Reduction.SplitTransfer
import Gtz.Wave.SelectionDefectParseval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

noncomputable def mergedRawWeight (weight : Fin 5 → ℝ)
    (keptLabel dropLabel : Fin 5) (keptIndex : Fin 4) : Fin 4 → ℝ :=
  Function.update (fun index => weight (dropLabel.succAbove index)) keptIndex
    (weight keptLabel + weight dropLabel)

noncomputable def mergedRawAtom (atom : Fin 5 → (Fin 3 → ℝ))
    (weight : Fin 5 → ℝ) (keptLabel dropLabel : Fin 5) (ratio : ℝ)
    (keptIndex : Fin 4) : Fin 4 → (Fin 3 → ℝ) :=
  Function.update (fun index => atom (dropLabel.succAbove index)) keptIndex
    (Real.sqrt (mergeScaleSq (weight keptLabel) (weight dropLabel) ratio)
      • atom keptLabel)

/-- Two proportional weighted rank-one atoms merge exactly. -/
theorem weighted_atomMatrix_mergedRaw_eq
    {weightKept weightDrop ratio : ℝ} {atomKept atomDrop : Fin 3 → ℝ}
    (hweightKept : 0 < weightKept) (hweightDrop : 0 < weightDrop)
    (hparallel : atomDrop = ratio • atomKept) :
    (weightKept+weightDrop) • atomMatrix
        (Real.sqrt (mergeScaleSq weightKept weightDrop ratio) • atomKept)
      = weightKept • atomMatrix atomKept + weightDrop • atomMatrix atomDrop := by
  have hweightSumPos : 0 < weightKept+weightDrop := add_pos hweightKept hweightDrop
  have hscaleNonneg : 0 ≤ mergeScaleSq weightKept weightDrop ratio := by
    rw [mergeScaleSq]
    exact div_nonneg (by nlinarith [sq_nonneg ratio]) hweightSumPos.le
  have hscaleIdentity : (weightKept+weightDrop)
      * mergeScaleSq weightKept weightDrop ratio
        = weightKept+weightDrop*ratio^2 := by
    rw [mergeScaleSq]
    field_simp
  rw [atomMatrix_smul, Real.sq_sqrt hscaleNonneg, hparallel, atomMatrix_smul,
    smul_smul, smul_smul, ← add_smul, hscaleIdentity]

theorem mergedRawWeight_pos
    (weight : Fin 5 → ℝ) (hweightPos : ∀ label, 0 < weight label)
    (keptLabel dropLabel : Fin 5) (keptIndex : Fin 4) :
    ∀ index, 0 < mergedRawWeight weight keptLabel dropLabel keptIndex index := by
  intro index
  by_cases hindex : index = keptIndex
  · subst index
    rw [mergedRawWeight, Function.update_self]
    exact add_pos (hweightPos keptLabel) (hweightPos dropLabel)
  · rw [mergedRawWeight, Function.update_of_ne hindex]
    exact hweightPos _

theorem sum_mergedRawWeight
    (weight : Fin 5 → ℝ) (hsum : ∑ label, weight label = 1)
    {keptLabel dropLabel : Fin 5} {keptIndex : Fin 4}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel) :
    ∑ index, mergedRawWeight weight keptLabel dropLabel keptIndex index = 1 := by
  have hoff : ∑ index, weight (dropLabel.succAbove index) = 1-weight dropLabel := by
    have hsplit := Fin.sum_univ_succAbove weight dropLabel
    rw [hsum] at hsplit
    linarith
  rw [sum_eq_add_diff_of_agree_off (fun index => weight (dropLabel.succAbove index))
    (mergedRawWeight weight keptLabel dropLabel keptIndex) keptIndex
    (fun index hindex => Function.update_of_ne hindex _ _),
    mergedRawWeight, Function.update_self, hoff, hkeptIndex]
  ring

/-- The raw merge preserves an arbitrary matrix-valued moment, in particular
the spike defect moment. -/
theorem sum_mergedRawMoment
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    {target : Matrix (Fin 3) (Fin 3) ℝ}
    (hmoment : ∑ label, weight label • atomMatrix (atom label) = target)
    {keptLabel dropLabel : Fin 5} {ratio : ℝ} {keptIndex : Fin 4}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : atom dropLabel = ratio • atom keptLabel) :
    ∑ index, mergedRawWeight weight keptLabel dropLabel keptIndex index
        • atomMatrix (mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex index)
      = target := by
  have hoff : ∑ index, weight (dropLabel.succAbove index)
        • atomMatrix (atom (dropLabel.succAbove index))
      = target-weight dropLabel • atomMatrix (atom dropLabel) := by
    have hsplit := Fin.sum_univ_succAbove
      (fun label => weight label • atomMatrix (atom label)) dropLabel
    rw [hmoment] at hsplit
    rw [eq_sub_iff_add_eq, add_comm]
    exact hsplit.symm
  rw [sum_eq_add_diff_of_agree_off
    (fun index => weight (dropLabel.succAbove index)
      • atomMatrix (atom (dropLabel.succAbove index)))
    (fun index => mergedRawWeight weight keptLabel dropLabel keptIndex index
      • atomMatrix (mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex index))
    keptIndex (fun index hindex => by
      rw [mergedRawWeight, mergedRawAtom, Function.update_of_ne hindex,
        Function.update_of_ne hindex]),
    mergedRawWeight, mergedRawAtom, Function.update_self, Function.update_self,
    hoff, hkeptIndex,
    weighted_atomMatrix_mergedRaw_eq (hweightPos keptLabel) (hweightPos dropLabel)
      hparallel]
  abel

/-- **A NONPRIMITIVE POSITIVE RAW DEFECT OBJECT DESCENDS TO FOUR RAW ATOMS.** -/
theorem exists_mergedRawDefect_of_parallel
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    {target : Matrix (Fin 3) (Fin 3) ℝ}
    (hmoment : ∑ label, weight label • atomMatrix (atom label) = target)
    {keptLabel dropLabel : Fin 5} {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : atom dropLabel = ratio • atom keptLabel) :
    ∃ keptIndex : Fin 4, dropLabel.succAbove keptIndex = keptLabel
      ∧ (∀ index, 0 < mergedRawWeight weight keptLabel dropLabel keptIndex index)
      ∧ (∑ index, mergedRawWeight weight keptLabel dropLabel keptIndex index = 1)
      ∧ (∑ index, mergedRawWeight weight keptLabel dropLabel keptIndex index
          • atomMatrix (mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex index)
        = target) := by
  obtain ⟨keptIndex, hkeptIndex⟩ := Fin.exists_succAbove_eq hdistinct
  exact ⟨keptIndex, hkeptIndex,
    mergedRawWeight_pos weight hweightPos keptLabel dropLabel keptIndex,
    sum_mergedRawWeight weight hweightSum hkeptIndex,
    sum_mergedRawMoment atom weight hweightPos hmoment hkeptIndex hparallel⟩

end Gtz
