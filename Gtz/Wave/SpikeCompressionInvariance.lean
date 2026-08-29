/-
# Compression invariance at the defect direction

The defect whitener `1 - c d d^T` acts as the identity on the plane
orthogonal to `d`.  As a result the compression of any conjugated form onto
that plane does not depend on the defect mass.  Together with the Schur
refusal of a spike triple, every non-strict spike triple bounds its
compression form by the squared cross reading divided by the defect entry:
the compressions of a resolved tie are close to refusing, in proportion to
the reciprocal spike leverage.
-/
import Gtz.Wave.SpikeTripleSchur

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- The defect whitener fixes the orthogonal plane. -/
theorem defectWhitener_mulVec_of_perp {d x : Fin 3 → ℝ} (c : ℝ)
    (hperp : d ⬝ᵥ x = 0) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - c • atomMatrix d) *ᵥ x = x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    atomMatrix_mulVec, hperp, zero_smul, smul_zero, sub_zero]

/-- **THE COMPRESSION IS DEFECT-FREE.**  On the orthogonal plane, the form of
a whitened matrix equals the form of the raw matrix. -/
theorem compression_form_defectWhitener_invariant
    (A : Matrix (Fin 3) (Fin 3) ℝ) {d x : Fin 3 → ℝ} (c : ℝ)
    (hperp : d ⬝ᵥ x = 0) :
    x ⬝ᵥ ((((1 : Matrix (Fin 3) (Fin 3) ℝ) - c • atomMatrix d) * A
        * ((1 : Matrix (Fin 3) (Fin 3) ℝ) - c • atomMatrix d)) *ᵥ x)
      = x ⬝ᵥ (A *ᵥ x) := by
  set R : Matrix (Fin 3) (Fin 3) ℝ := 1 - c • atomMatrix d with hR
  have hRsym : Rᵀ = R := by
    rw [hR, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      transpose_eq_of_isHermitian (posSemidef_atomMatrix d).1]
  have hfix : R *ᵥ x = x := defectWhitener_mulVec_of_perp c hperp
  calc x ⬝ᵥ ((R * A * R) *ᵥ x)
      = x ⬝ᵥ (R *ᵥ (A *ᵥ (R *ᵥ x))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ (R *ᵥ (A *ᵥ x)) := by rw [hfix]
    _ = (x ᵥ* R) ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
    _ = (R *ᵥ x) ⬝ᵥ (A *ᵥ x) := by rw [← Matrix.mulVec_transpose, hRsym]
    _ = x ⬝ᵥ (A *ᵥ x) := by rw [hfix]

/-- **THE COMPRESSION BOUND OF A NON-STRICT SPIKE TRIPLE.**  The refusal
probe bounds the compression form by the squared cross reading over the
defect entry. -/
theorem compression_form_le_of_spike_refusal
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Sᵀ = S) {d : Fin 3 → ℝ}
    (hunit : d ⬝ᵥ d = 1) {spikeLev : ℝ}
    (hentry : 0 < d ⬝ᵥ (S *ᵥ d) + spikeLev - 1)
    (hnot : ¬ (S + spikeLev • atomMatrix d - 1).PosDef) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x ⬝ᵥ d = 0
      ∧ x ⬝ᵥ ((S - 1) *ᵥ x)
          ≤ (x ⬝ᵥ (S *ᵥ d)) ^ 2 / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) := by
  obtain ⟨x, hx, hperp, hbound⟩ :=
    exists_perp_schur_refusal_of_not_posDef hsym hunit hentry hnot
  refine ⟨x, hx, hperp, ?_⟩
  rw [le_div_iff₀ hentry, mul_comm]
  exact hbound

end Gtz
