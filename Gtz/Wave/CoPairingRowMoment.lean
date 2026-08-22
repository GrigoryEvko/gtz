/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CoReadingDowndate
import Gtz.Reduction.RealVolumeFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The row moment of the co-pairing matrix

The moment family reads a design against a form and returns a trace.  Every
member so far is a TOTAL: `Gtz.sum_weight_mul_totalGapReading` and
`Gtz.sum_totalGapReading` read the diagonal, and `Gtz.sum_sq_coPairing` reads the
whole square.  This module lands the ROW.

Fix a label and read the co-pairing column above it.  The weighted square of
that column and its unweighted square differ by exactly the co-reading at the
label:

    sum over c of  t_c * coPairing D c d ^ 2
      = (sum over c of coPairing D c d ^ 2)  -  totalGapReading D d

Both sides are readings of the label against the SQUARED inverse gap, and that
is the content.  The Hadamard square of the co-pairing matrix, applied to the
weight vector, returns the squared-inverse readings.  The campaign wanted this
as a whitened weight formula.  The tree carries no whitening and no matrix
square root by policy, so it is stated here in the raw metric, where it needs
neither.

The mechanism is one rank-one form.  Put `u = (totalGap D)⁻¹ g_d`.  Then
`coPairing D c d` is the pairing of `g_c` with `u`, its square is the reading of
`g_c` against `Gtz.atomMatrix u`, and the two landed trace laws finish both sides
at once.  Parseval kills the weighted one, and the total moment splits the
unweighted one through `subsetSum = totalGap + 1`.

Part 3 closes the loop.  Summing the row law over the label returns
`Gtz.sum_sq_coPairing` on the nose, so the row law is a genuine refinement of the
landed double sum and not a restatement of it.
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — two readings of a rank-one form -/

/-- **THE TRACE OF A RANK-ONE FORM AGAINST A MATRIX** is that matrix read at the
spanning vector, through its transpose. -/
theorem trace_atomMatrix_mul_form (probe : Fin k → ℝ) (form : Matrix (Fin k) (Fin k) ℝ) :
    Matrix.trace (atomMatrix probe * form) = probe ⬝ᵥ (formᵀ *ᵥ probe) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, atomMatrix,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun firstCoord _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun secondCoord _ => by ring

/-- **THE INVERSE GAP IS SELF-ADJOINT.**  The gap is symmetric, so its inverse
moves across a pairing untouched. -/
theorem dotProduct_inv_totalGap_comm (D : WeightedDesign m k)
    (leftProbe rightProbe : Fin k → ℝ) :
    ((totalGap D)⁻¹ *ᵥ leftProbe) ⬝ᵥ rightProbe
      = leftProbe ⬝ᵥ ((totalGap D)⁻¹ *ᵥ rightProbe) := by
  have hsymm : ((totalGap D)⁻¹)ᵀ = (totalGap D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, totalGap_transpose]
  rw [Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, hsymm]

/-- The squared-inverse reading of a label, in the two shapes the row law needs. -/
theorem dotProduct_inv_mulVec_self (D : WeightedDesign m k) (label : Fin m) :
    ((totalGap D)⁻¹ *ᵥ D.atom label) ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom label)
      = D.atom label ⬝ᵥ (((totalGap D)⁻¹ * (totalGap D)⁻¹) *ᵥ D.atom label) := by
  rw [dotProduct_inv_totalGap_comm D (D.atom label) ((totalGap D)⁻¹ *ᵥ D.atom label),
    Matrix.mulVec_mulVec]

/-- The squared co-pairing is a reading of the left atom against the rank-one
form spanned by the inverse gap applied to the right atom. -/
theorem sq_coPairing_eq_reading (D : WeightedDesign m k) (leftLabel rightLabel : Fin m) :
    coPairing D leftLabel rightLabel ^ 2
      = D.atom leftLabel
        ⬝ᵥ ((atomMatrix ((totalGap D)⁻¹ *ᵥ D.atom rightLabel)) *ᵥ D.atom leftLabel) := by
  rw [dotProduct_atomMatrix_mulVec, coPairing, dotProduct_comm]

/-! ## Part 2 — the row law -/

/-- **THE WEIGHTED ROW MOMENT.**  The weighted square of a co-pairing column is
the reading of that label against the squared inverse gap.  Parseval does the
whole job: the weighted total of a reading is the trace, and the trace of a
rank-one form is the leverage of its spanning vector. -/
theorem sum_weight_mul_sq_coPairing_row (D : WeightedDesign m k) (label : Fin m) :
    (∑ other, D.weight other * coPairing D other label ^ 2)
      = D.atom label ⬝ᵥ (((totalGap D)⁻¹ * (totalGap D)⁻¹) *ᵥ D.atom label) := by
  simp only [sq_coPairing_eq_reading D _ label]
  rw [sum_weight_mul_reading_eq_trace_gen D
      (atomMatrix ((totalGap D)⁻¹ *ᵥ D.atom label)),
    trace_atomMatrix, leverageOf_eq_dotProduct, dotProduct_inv_mulVec_self]

/-- **THE UNWEIGHTED ROW MOMENT.**  The unweighted square of a co-pairing column
splits into the co-reading at the label and the same squared-inverse reading.
The total moment supplies the split. -/
theorem sum_sq_coPairing_row (D : WeightedDesign m k) (hm : 2 ≤ m) (label : Fin m) :
    (∑ other, coPairing D other label ^ 2)
      = totalGapReading D label
        + D.atom label ⬝ᵥ (((totalGap D)⁻¹ * (totalGap D)⁻¹) *ᵥ D.atom label) := by
  have htotal : subsetSum D Finset.univ = totalGap D + 1 := by
    rw [totalGap, sub_add_cancel]
  have hcancel : (totalGap D) *ᵥ ((totalGap D)⁻¹ *ᵥ D.atom label) = D.atom label := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_totalGap D hm),
      Matrix.one_mulVec]
  simp only [sq_coPairing_eq_reading D _ label]
  rw [sum_reading_eq_trace_mul_total D
      (atomMatrix ((totalGap D)⁻¹ *ᵥ D.atom label)),
    trace_atomMatrix_mul_form, htotal, Matrix.transpose_add, totalGap_transpose,
    Matrix.transpose_one, Matrix.add_mulVec, dotProduct_add, hcancel, Matrix.one_mulVec,
    dotProduct_inv_mulVec_self, dotProduct_inv_totalGap_comm, totalGapReading]

/-- **THE ROW LAW.**  The weighted and unweighted squares of a co-pairing column
differ by exactly the co-reading at that label.

This is the row-wise refinement of `Gtz.sum_sq_coPairing`, and it is the raw form
of the weight formula the campaign wanted: the Hadamard square of the co-pairing
matrix, read against the weight vector. -/
theorem sum_weight_mul_sq_coPairing_row_eq_sub (D : WeightedDesign m k) (hm : 2 ≤ m)
    (label : Fin m) :
    (∑ other, D.weight other * coPairing D other label ^ 2)
      = (∑ other, coPairing D other label ^ 2) - totalGapReading D label := by
  rw [sum_weight_mul_sq_coPairing_row D label, sum_sq_coPairing_row D hm label]
  ring

/-! ## Part 3 — the consistency check

The row law must return the landed double sum when summed over the label.  It
does, and the derivation uses no new ingredient.
-/

/-- The total of the squared-inverse readings is the sum of the two inverse
traces. -/
theorem sum_reading_sq_inv_totalGap (D : WeightedDesign m k) (hm : 2 ≤ m) :
    (∑ label, D.atom label ⬝ᵥ (((totalGap D)⁻¹ * (totalGap D)⁻¹) *ᵥ D.atom label))
      = Matrix.trace (totalGap D)⁻¹
        + Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹) := by
  have htotal : subsetSum D Finset.univ = totalGap D + 1 := by
    rw [totalGap, sub_add_cancel]
  rw [sum_reading_eq_trace_mul_total D ((totalGap D)⁻¹ * (totalGap D)⁻¹), htotal,
    Matrix.mul_add, Matrix.mul_one, Matrix.trace_add]
  refine congrArg₂ _ ?_ rfl
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_totalGap D hm),
    Matrix.mul_one]

/-- **THE ROW LAW RETURNS THE LANDED DOUBLE SUM.**  Summing the unweighted row
moment over the label reproduces `Gtz.sum_sq_coPairing` on the nose. -/
theorem sum_sq_coPairing_of_row (D : WeightedDesign m k) (hm : 2 ≤ m) :
    (∑ leftLabel, ∑ rightLabel, coPairing D leftLabel rightLabel ^ 2)
      = (k : ℝ) + 2 * Matrix.trace (totalGap D)⁻¹
        + Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹) := by
  rw [Finset.sum_comm]
  simp only [sum_sq_coPairing_row D hm]
  rw [Finset.sum_add_distrib, sum_totalGapReading D hm, sum_reading_sq_inv_totalGap D hm]
  ring

end Gtz
