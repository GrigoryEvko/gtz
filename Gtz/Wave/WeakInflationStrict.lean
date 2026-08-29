/-
# Weak sets inflate to strict domination

A weak set has `S - 1` positive semidefinite.  Any inflation of the atom
sum by a factor more than one makes the gap positive definite: for a
nonzero probe, the form is at least `(c - 1)` times the positive dot
square.  This is the engine of the zeroth-order kill at the equality
stratum of the spike face: a base triple that is weak at the boundary
object becomes a strict dominator at every positive resolution scale.
-/
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **INFLATION MAKES A WEAK SET STRICT.**  If `S - 1` is positive
semidefinite and `1 < c`, then `c • S - 1` is positive definite. -/
theorem posDef_smul_sub_one_of_weak {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hweak : (S - 1).PosSemidef) {c : ℝ} (hc : 1 < c) :
    (c • S - 1).PosDef := by
  have hSherm : Sᵀ = S := by
    have h := hweak.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_one, sub_left_inj] at h
    exact h
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      hSherm]
  · rw [star_trivial]
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hweak).2 x
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.one_mulVec] at hquad
    have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith [hquad, hxx, mul_nonneg (by linarith : (0:ℝ) ≤ c - 1) hquad]

end Gtz
