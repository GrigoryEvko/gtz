/-
# Staged power reconstruction of the asymmetric Bernstein tensor

The literal tensor is converted one variable at a time.  Each outer stage
treats the already-converted inner polynomial as a scalar coefficient, so no
proof ever expands all 40,425 entries simultaneously.
-/
import Gtz.Wave.FiniteDeflationAsymmetricBernstein
import Gtz.Wave.FiniteDeflationBernsteinPower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

open Polynomial

noncomputable def asymmetricLargeEndpointPowerE
    (i : Fin 21) (j : Fin 11) (a b : Fin 5) (e : ℝ) : ℝ :=
  ∑ q : Fin 7,
    bernsteinPowerTransformSix
      (fun k => asymmetricLargeEndpointBernsteinCoeff i j a b k) q *
      e ^ q.val

noncomputable def asymmetricLargeEndpointPowerBeta
    (i : Fin 21) (j : Fin 11) (a : Fin 5) (beta e : ℝ) : ℝ :=
  ∑ q : Fin 5,
    bernsteinPowerTransformFour
      (fun b => asymmetricLargeEndpointPowerE i j a b e) q *
      beta ^ q.val

noncomputable def asymmetricLargeEndpointPowerAlpha
    (i : Fin 21) (j : Fin 11) (alpha beta e : ℝ) : ℝ :=
  ∑ q : Fin 5,
    bernsteinPowerTransformFour
      (fun a => asymmetricLargeEndpointPowerBeta i j a beta e) q *
      alpha ^ q.val

noncomputable def asymmetricLargeEndpointPowerRatio
    (i : Fin 21) (ratio alpha beta e : ℝ) : ℝ :=
  ∑ q : Fin 11,
    bernsteinPowerTransformTen
      (fun j => asymmetricLargeEndpointPowerAlpha i j alpha beta e) q *
      ratio ^ q.val

noncomputable def asymmetricLargeEndpointPowerValue
    (x ratio alpha beta e : ℝ) : ℝ :=
  ∑ q : Fin 21,
    bernsteinPowerTransformTwenty
      (fun i => asymmetricLargeEndpointPowerRatio i ratio alpha beta e) q *
      x ^ q.val

theorem asymmetricLargeEndpointBernsteinValue_eq_powerValue
    (x ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointBernsteinValue x ratio alpha beta e =
      asymmetricLargeEndpointPowerValue x ratio alpha beta e := by
  rw [asymmetricLargeEndpointBernsteinValue]
  have hE : ∀ i : Fin 21, ∀ j : Fin 11, ∀ a b : Fin 5,
      (∑ k : Fin 7,
        asymmetricLargeEndpointBernsteinCoeff i j a b k *
          (bernsteinPolynomial ℝ 6 k.val).eval e) =
        asymmetricLargeEndpointPowerE i j a b e := by
    intro i j a b
    exact bernsteinPowerTransformSix_reconstruct
      (fun k => asymmetricLargeEndpointBernsteinCoeff i j a b k) e
  simp_rw [hE]
  have hBeta : ∀ i : Fin 21, ∀ j : Fin 11, ∀ a : Fin 5,
      (∑ b : Fin 5, asymmetricLargeEndpointPowerE i j a b e *
        (bernsteinPolynomial ℝ 4 b.val).eval beta) =
        asymmetricLargeEndpointPowerBeta i j a beta e := by
    intro i j a
    exact bernsteinPowerTransformFour_reconstruct
      (fun b => asymmetricLargeEndpointPowerE i j a b e) beta
  simp_rw [hBeta]
  have hAlpha : ∀ i : Fin 21, ∀ j : Fin 11,
      (∑ a : Fin 5, asymmetricLargeEndpointPowerBeta i j a beta e *
        (bernsteinPolynomial ℝ 4 a.val).eval alpha) =
        asymmetricLargeEndpointPowerAlpha i j alpha beta e := by
    intro i j
    exact bernsteinPowerTransformFour_reconstruct
      (fun a => asymmetricLargeEndpointPowerBeta i j a beta e) alpha
  simp_rw [hAlpha]
  have hRatio : ∀ i : Fin 21,
      (∑ j : Fin 11, asymmetricLargeEndpointPowerAlpha i j alpha beta e *
        (bernsteinPolynomial ℝ 10 j.val).eval ratio) =
        asymmetricLargeEndpointPowerRatio i ratio alpha beta e := by
    intro i
    exact bernsteinPowerTransformTen_reconstruct
      (fun j => asymmetricLargeEndpointPowerAlpha i j alpha beta e) ratio
  simp_rw [hRatio]
  exact bernsteinPowerTransformTwenty_reconstruct
    (fun i => asymmetricLargeEndpointPowerRatio i ratio alpha beta e) x

theorem asymmetricLargeEndpointPowerValue_pos
    {x ratio alpha beta e : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1)
    (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (hbetaZero : 0 <= beta) (hbetaOne : beta <= 1)
    (heZero : 0 <= e) (heOne : e <= 1) :
    0 < asymmetricLargeEndpointPowerValue x ratio alpha beta e := by
  rw [← asymmetricLargeEndpointBernsteinValue_eq_powerValue]
  exact asymmetricLargeEndpointBernsteinValue_pos
    hxZero hxOne hratioZero hratioOne halphaZero halphaOne
    hbetaZero hbetaOne heZero heOne

end Gtz
