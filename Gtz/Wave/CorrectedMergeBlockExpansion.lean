/-
# Exact signed block expansion around the corrected merge

Fix the sum of the two nonsplit atoms of a triple.  Replacing the merged atom
by the left or right copy and conjugating by the rank-one whitener produces:

* the corrected merged triple gap;
* one common whitening correction `I - R^T R`;
* unequal opposite multiples of the conjugated line-pair form;
* an exact quadratic rank-one remainder.

This is the algebraic plus/minus block transport consumed by the balanced
split-germ theorem.
-/
import Gtz.Wave.CorrectedMergeBoundaryTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- Conjugating an original-copy gap and comparing with the corrected merged
gap leaves the common metric correction and the atom replacement. -/
theorem congruent_splitGap_eq_corrected_add
    {k : ℕ} (otherSum R : Matrix (Fin k) (Fin k) ℝ)
    (original merged : Fin k → ℝ) :
    Rᵀ * (otherSum + atomMatrix original - 1) * R
      = (Rᵀ * (otherSum + atomMatrix merged) * R - 1)
        + (1 - Rᵀ * R)
        + Rᵀ * (atomMatrix original - atomMatrix merged) * R := by
  noncomm_ring

/-- Conjugated left-copy replacement, with its exact first and second order
terms. -/
theorem congruent_leftAtom_sub_merged_expansion
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    {leftWeight rightWeight : ℝ} (left right : Fin 3 → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    Rᵀ * (atomMatrix left
        - atomMatrix (mergedAtom leftWeight rightWeight left right)) * R
      = (rightWeight / (leftWeight + rightWeight)) •
          (Rᵀ * linePairForm
            (mergedAtom leftWeight rightWeight left right) (left - right) * R)
        + (rightWeight / (leftWeight + rightWeight))^2 •
          (Rᵀ * atomMatrix (left - right) * R) := by
  rw [atomMatrix_sub_mergedAtom_left_expansion left right hleft hright]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, linePairForm]

/-- Conjugated right-copy replacement. -/
theorem congruent_rightAtom_sub_merged_expansion
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    {leftWeight rightWeight : ℝ} (left right : Fin 3 → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    Rᵀ * (atomMatrix right
        - atomMatrix (mergedAtom leftWeight rightWeight left right)) * R
      = (-(leftWeight / (leftWeight + rightWeight))) •
          (Rᵀ * linePairForm
            (mergedAtom leftWeight rightWeight left right) (left - right) * R)
        + (-(leftWeight / (leftWeight + rightWeight)))^2 •
          (Rᵀ * atomMatrix (left - right) * R) := by
  rw [atomMatrix_sub_mergedAtom_right_expansion left right hleft hright]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, linePairForm]

/-- **THE EXACT LEFT SIGNED BLOCK.** -/
theorem congruent_leftSplitGap_expansion
    (otherSum R : Matrix (Fin 3) (Fin 3) ℝ)
    {leftWeight rightWeight : ℝ} (left right : Fin 3 → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    Rᵀ * (otherSum + atomMatrix left - 1) * R
      = (Rᵀ * (otherSum
          + atomMatrix (mergedAtom leftWeight rightWeight left right)) * R - 1)
        + (1 - Rᵀ * R)
        + (rightWeight / (leftWeight + rightWeight)) •
          (Rᵀ * linePairForm
            (mergedAtom leftWeight rightWeight left right) (left - right) * R)
        + (rightWeight / (leftWeight + rightWeight))^2 •
          (Rᵀ * atomMatrix (left - right) * R) := by
  rw [congruent_splitGap_eq_corrected_add otherSum R left
      (mergedAtom leftWeight rightWeight left right),
    congruent_leftAtom_sub_merged_expansion R left right hleft hright]
  abel

/-- **THE EXACT RIGHT SIGNED BLOCK.** -/
theorem congruent_rightSplitGap_expansion
    (otherSum R : Matrix (Fin 3) (Fin 3) ℝ)
    {leftWeight rightWeight : ℝ} (left right : Fin 3 → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    Rᵀ * (otherSum + atomMatrix right - 1) * R
      = (Rᵀ * (otherSum
          + atomMatrix (mergedAtom leftWeight rightWeight left right)) * R - 1)
        + (1 - Rᵀ * R)
        + (-(leftWeight / (leftWeight + rightWeight))) •
          (Rᵀ * linePairForm
            (mergedAtom leftWeight rightWeight left right) (left - right) * R)
        + (-(leftWeight / (leftWeight + rightWeight)))^2 •
          (Rᵀ * atomMatrix (left - right) * R) := by
  rw [congruent_splitGap_eq_corrected_add otherSum R right
      (mergedAtom leftWeight rightWeight left right),
    congruent_rightAtom_sub_merged_expansion R left right hleft hright]
  abel

end Gtz
