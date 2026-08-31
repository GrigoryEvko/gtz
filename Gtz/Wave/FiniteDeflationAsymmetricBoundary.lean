/-
# The reduced asymmetric endpoint at x = ratio = 1

Bernstein evaluation at one selects the last coefficient.  Combined with the
staged power reconstruction, this reduces the positive five-variable value to
the signed outer slice `20` evaluated at ratio one, without expanding the
40,425-entry tensor.
-/
import Gtz.Wave.FiniteDeflationAsymmetricMiddle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Polynomial

theorem bernstein_fin_sum_eval_one (degree : ℕ)
    (coeff : Fin (degree+1) -> ℝ) :
    (∑ i : Fin (degree+1),
      coeff i * (bernsteinPolynomial ℝ degree i.val).eval 1) =
      coeff ⟨degree, Nat.lt_succ_self degree⟩ := by
  classical
  let last : Fin (degree+1) := ⟨degree, Nat.lt_succ_self degree⟩
  have hsum :
      (∑ i : Fin (degree+1),
        coeff i * (bernsteinPolynomial ℝ degree i.val).eval 1) =
        coeff last * (bernsteinPolynomial ℝ degree last.val).eval 1 := by
    refine Finset.sum_eq_single last ?_ ?_
    · intro i _ hi
      have hval : i.val ≠ degree := by
        intro h
        apply hi
        exact Fin.ext h
      simp [bernsteinPolynomial.eval_at_1, hval]
    · simp
  rw [hsum]
  simp [last, bernsteinPolynomial.eval_at_1]

theorem asymmetricLargeEndpointPowerValue_one_eq_ratioLast
    (ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointPowerValue 1 ratio alpha beta e =
      asymmetricLargeEndpointPowerRatio 20 ratio alpha beta e := by
  have hrec := bernsteinPowerTransformTwenty_reconstruct
    (fun i => asymmetricLargeEndpointPowerRatio i ratio alpha beta e) 1
  rw [bernstein_fin_sum_eval_one] at hrec
  simpa [asymmetricLargeEndpointPowerValue] using hrec.symm

noncomputable def asymmetricLargeEndpointBoundaryCore
    (alpha beta e : ℝ) : ℝ :=
  asymmetricLargeEndpointMiddleValue20 1 alpha beta e

theorem asymmetricLargeEndpointBoundaryCore_pos
    {alpha beta e : ℝ}
    (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (hbetaZero : 0 <= beta) (hbetaOne : beta <= 1)
    (heZero : 0 <= e) (heOne : e <= 1) :
    0 < asymmetricLargeEndpointBoundaryCore alpha beta e := by
  have hpositive := asymmetricLargeEndpointPowerValue_pos
    (x := (1:ℝ)) (ratio := (1:ℝ))
    (alpha := alpha) (beta := beta) (e := e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    halphaZero halphaOne hbetaZero hbetaOne heZero heOne
  rw [asymmetricLargeEndpointPowerValue_one_eq_ratioLast,
    asymmetricLargeEndpointPowerRatio20_eq_middle] at hpositive
  exact hpositive

end Gtz
