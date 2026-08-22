/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CoReadingGaugeAndTrace
import Gtz.Wave.CoTripleAggregate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The inverse trace window closes on the strict side

`Gtz.trace_totalGap_inv_sq_window` traps the square of the inverse trace against
the trace of the square, with the upper side non-strict.  The strict side needs
one fact about a positive definite form of size three, and this module supplies
it.

The gap between the two readings is exactly twice the second minor sum, at every
square matrix of size three, and the identity is polynomial in the entries.  At a
positive definite form each of the three two-by-two principal minors is the
determinant of a positive definite submatrix, so the sum is strictly positive.

The window that results is two-sided and strict on one end:

  `(trace M)^2 / 3  <=  trace (M * M)  <  (trace M)^2`

At the inverse of the total gap the two ends read the first two power sums of the
inverse spectrum, which the co-reading budget consumes.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ### Part 1 — the gap between the two trace readings -/

/-- **THE GAP IS TWICE THE SECOND MINOR SUM.**  A polynomial identity in the
entries, at every square matrix of size three.  No symmetry and no positivity. -/
theorem sq_trace_sub_trace_mul_self (form : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace form ^ 2 - Matrix.trace (form * form) = 2 * secondMinorSum form := by
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, secondMinorSum]
  ring

/-- **THE SECOND MINOR SUM IS STRICTLY POSITIVE AT A POSITIVE DEFINITE FORM.**
Every two-by-two principal submatrix of a positive definite form is positive
definite, so each of the three minors is a strictly positive determinant. -/
theorem secondMinorSum_pos {form : Matrix (Fin 3) (Fin 3) ℝ} (hform : form.PosDef) :
    0 < secondMinorSum form := by
  have hminor : ∀ pick : Fin 2 → Fin 3, Function.Injective pick →
      0 < form (pick 0) (pick 0) * form (pick 1) (pick 1)
        - form (pick 0) (pick 1) * form (pick 1) (pick 0) := by
    intro pick hinj
    have hdet := (hform.submatrix hinj).det_pos
    rw [Matrix.det_fin_two] at hdet
    simpa [Matrix.submatrix_apply] using hdet
  have hzeroOne := hminor ![0, 1] (by decide)
  have hzeroTwo := hminor ![0, 2] (by decide)
  have honeTwo := hminor ![1, 2] (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_fin_one] at hzeroOne hzeroTwo honeTwo
  rw [secondMinorSum]
  linarith

/-- **THE STRICT UPPER READING.**  At a positive definite form of size three the
trace of the square is strictly under the square of the trace. -/
theorem trace_mul_self_lt_sq_trace {form : Matrix (Fin 3) (Fin 3) ℝ} (hform : form.PosDef) :
    Matrix.trace (form * form) < Matrix.trace form ^ 2 := by
  have hgap := sq_trace_sub_trace_mul_self form
  have hpos := secondMinorSum_pos hform
  linarith

/-! ### Part 2 — the closed window at the total gap inverse -/

/-- **THE WINDOW, STRICT ABOVE.**  The two power sums of the inverse spectrum sit
in a two-sided band, and the upper end is strict.

`Gtz.trace_totalGap_inv_sq_window` gives the same band with a non-strict upper
end.  The strictness comes from the second minor sum of a positive definite
form. -/
theorem trace_totalGap_inv_sq_window_strict (D : WeightedDesign m 3) (hm : 2 ≤ m) :
    Matrix.trace (totalGap D)⁻¹ ^ 2
        ≤ 3 * Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹)
      ∧ Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹)
        < Matrix.trace (totalGap D)⁻¹ ^ 2 :=
  ⟨(trace_totalGap_inv_sq_window D hm).1,
    trace_mul_self_lt_sq_trace (posDef_totalGap_inv D hm)⟩

/-- The strict upper reading at the total gap inverse, on its own. -/
theorem trace_totalGap_inv_mul_self_lt_sq_trace (D : WeightedDesign m 3) (hm : 2 ≤ m) :
    Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹) < Matrix.trace (totalGap D)⁻¹ ^ 2 :=
  trace_mul_self_lt_sq_trace (posDef_totalGap_inv D hm)

/-- **THE SECOND MINOR SUM OF THE INVERSE IS THE GAP.**  The band above is exactly
a statement about the second symmetric function of the inverse spectrum. -/
theorem sq_trace_totalGap_inv_sub_trace_mul_self (D : WeightedDesign m 3) :
    Matrix.trace (totalGap D)⁻¹ ^ 2
        - Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹)
      = 2 * secondMinorSum (totalGap D)⁻¹ :=
  sq_trace_sub_trace_mul_self _

end Gtz
