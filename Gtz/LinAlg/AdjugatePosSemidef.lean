/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Adjugate

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The adjugate of a positive semidefinite matrix

The definite case is elementary: `adjugate M = det M * M⁻¹`, the determinant of a
positive definite matrix is positive, and the inverse of a positive definite
matrix is positive definite.  That argument needs an inverse, so it stops at the
boundary of the definite cone.  `Gtz.posDef_adjugate_fin_three` is the shipped
form of it at size three.

This module carries the statement across that boundary.  One identity does the
whole work.  The adjugate reverses a product, and it commutes with the transpose,
so a factorization `M = Lᴴ L` gives

  `adjugate M = adjugate L * (adjugate L)ᴴ` ,

and a matrix times its own conjugate transpose is positive semidefinite.

The factorization is `CStarAlgebra.nonneg_iff_eq_star_mul_self`, which reads a
positive semidefinite matrix as `star L * L` through the C-star order on the
matrix algebra.  `Gtz.exists_congruence_to_one` already consumes the same
factorization.  No square root, no eigenvalue and no limit appear.

## The routes that this module does not take

Mathlib carries no `Matrix.sqrt`, so the symmetric factorization `M = S * S` is
not available.  It is also not necessary, because the identity above needs only
`L`.

A second route reaches the same statement.  For every positive `eps` the shifted
matrix `M + eps * 1` is positive definite, so the adjugate of the shift is
positive definite.  `Continuous.matrix_adjugate` makes the quadratic form of that
adjugate a continuous function of `eps` at a fixed probe, and the limit at zero
keeps the weak inequality.  That route reads a topology where this one reads an
identity.

## The field

The proof reads no eigenvalue, and every step has a complex analogue.  So this
module transfers to the Hermitian forms word for word, and it supplies no real
ingredient to a lane that consumes it.
-/

namespace Gtz

open Matrix

open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **THE ADJUGATE OF A POSITIVE DEFINITE MATRIX IS POSITIVE DEFINITE.**  The
adjugate is the determinant times the inverse, the determinant is positive, and
the inverse is positive definite.

This is `Gtz.posDef_adjugate_fin_three` with the index type free. -/
theorem posDef_adjugate {form : Matrix n n ℝ} (hposDef : form.PosDef) :
    form.adjugate.PosDef := by
  have hdet : 0 < form.det := hposDef.det_pos
  have hadj : form.adjugate = form.det • form⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ (ne_of_gt hdet),
      one_smul]
  rw [hadj]
  exact hposDef.inv.smul hdet

/-- **THE ADJUGATE OF A POSITIVE SEMIDEFINITE MATRIX IS POSITIVE SEMIDEFINITE.**

The eigenvalue picture is the reason.  For a symmetric matrix of size three with
eigenvalues `a`, `b` and `c`, the adjugate has the same eigenvectors with
eigenvalues `b * c`, `a * c` and `a * b`, and each product is nonnegative when
the three eigenvalues are.  In general the adjugate is the top compound matrix,
and a compound of a positive semidefinite matrix is positive semidefinite.

The proof reads no eigenvalue.  It factors the matrix as `Lᴴ L`, reverses the
product through `Matrix.adjugate_mul_distrib`, and moves the transpose through
`Matrix.adjugate_transpose`. -/
theorem posSemidef_adjugate {form : Matrix n n ℝ} (hpsd : form.PosSemidef) :
    form.adjugate.PosSemidef := by
  obtain ⟨factor, hfactor⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
  have hstar : form = factorᴴ * factor := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hfactor
  have hadj : form.adjugate = factor.adjugate * (factor.adjugate)ᵀ := by
    rw [hstar, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.adjugate_mul_distrib,
      Matrix.adjugate_transpose]
  rw [hadj, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

end Gtz
