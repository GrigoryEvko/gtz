/-
# The ordered triple-product sum is the cube trace, for ANY symmetric matrix

`Gtz.IsHollowInvolution.sum_tripleProduct_ordered_eq_zero`
(`Gtz/Quantitative/MinorSumIdentities.lean`) proves that the ordered sum
`Σ_{x,y,z} M_xy M_xz M_yz` VANISHES for a hollow symmetric involution, and the
`(6,3)` reading `Σ_T P_T = 0` is drawn from it at the equal-share stratum, where
`M * M = 1`.

The vanishing is a fact about the INVOLUTION, not about the sum.  The sum itself
is an identity requiring only SYMMETRY:

    `Σ_{x,y,z} M_xy M_xz M_yz = trace (M * M * M)` .

Hollowness plays no role, and neither does `M * M = 1`; the landed vanishing is the
special case in which the involution forces `M * M * M = M` and hollowness forces
`trace M = 0`.

The identity is one reindexing.  Expanding the cube trace,

    `trace (M * M * M) = Σ_i Σ_k Σ_j  M_ij M_jk M_ki` ,

and symmetry rewrites `M_ki` as `M_ik`, after which the three factors are exactly
the summand above with the two inner sums exchanged.

**Why this is worth separating.**  Off the equal-share stratum the involution
hypothesis is unavailable — the direction Gram of a design with a non-constant
share is not a scaled projection — and the ordered sum is then a genuine invariant
rather than zero.  This file supplies the value it takes.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Quantitative.MinorSumIdentities

namespace Gtz

open Matrix

set_option autoImplicit false

variable {size : ℕ}

/-- **THE ORDERED TRIPLE-PRODUCT SUM IS THE CUBE TRACE.**  For every symmetric
matrix, with no hollowness and no involution hypothesis. -/
theorem sum_ordered_tripleProduct_eq_trace_cube
    {mat : Matrix (Fin size) (Fin size) ℝ} (hsymm : mat.IsSymm) :
    (∑ first, ∑ second, ∑ third,
        mat first second * mat first third * mat second third)
      = (mat * mat * mat).trace := by
  classical
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun second _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun third _ => ?_
  refine Finset.sum_congr rfl fun first _ => ?_
  rw [hsymm.apply first second, hsymm.apply second third]

end Gtz
