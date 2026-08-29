/-
# Exact Bernstein tensor for the asymmetric finite-deflation endpoint

The genuine arbitrary-split squared-residual core has degree
`(20,10,4,4,6)`.  Its 40,425 exact Bernstein coefficients are stored as the
uniform floor `978431510289600` plus nonnegative rational slack.
-/
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice0
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice1
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice2
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice3
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice4
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice5
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice6
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice7
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice8
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice9
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice10
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice11
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice12
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice13
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice14
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice15
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice16
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice17
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice18
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice19
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinSlice20

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

def asymmetricLargeEndpointBernsteinSlack :
    Fin 21 -> Fin 11 -> Fin 5 -> Fin 5 -> Fin 7 -> ℚ≥0 :=
  fun x => finiteCollarFinTwentyOne
      asymmetricLargeEndpointBernsteinSlice0
      asymmetricLargeEndpointBernsteinSlice1
      asymmetricLargeEndpointBernsteinSlice2
      asymmetricLargeEndpointBernsteinSlice3
      asymmetricLargeEndpointBernsteinSlice4
      asymmetricLargeEndpointBernsteinSlice5
      asymmetricLargeEndpointBernsteinSlice6
      asymmetricLargeEndpointBernsteinSlice7
      asymmetricLargeEndpointBernsteinSlice8
      asymmetricLargeEndpointBernsteinSlice9
      asymmetricLargeEndpointBernsteinSlice10
      asymmetricLargeEndpointBernsteinSlice11
      asymmetricLargeEndpointBernsteinSlice12
      asymmetricLargeEndpointBernsteinSlice13
      asymmetricLargeEndpointBernsteinSlice14
      asymmetricLargeEndpointBernsteinSlice15
      asymmetricLargeEndpointBernsteinSlice16
      asymmetricLargeEndpointBernsteinSlice17
      asymmetricLargeEndpointBernsteinSlice18
      asymmetricLargeEndpointBernsteinSlice19
      asymmetricLargeEndpointBernsteinSlice20 x

def asymmetricLargeEndpointBernsteinData :
    Fin 21 -> Fin 11 -> Fin 5 -> Fin 5 -> Fin 7 -> ℚ :=
  fun i j a b k =>
    978431510289600 + asymmetricLargeEndpointBernsteinSlack i j a b k

theorem asymmetricLargeEndpointBernsteinData_ge
    (i : Fin 21) (j : Fin 11) (a : Fin 5) (b : Fin 5) (k : Fin 7) :
    (978431510289600 : ℚ) <=
      asymmetricLargeEndpointBernsteinData i j a b k := by
  rw [asymmetricLargeEndpointBernsteinData]
  have hnonneg := NNRat.coe_nonneg
    (asymmetricLargeEndpointBernsteinSlack i j a b k)
  linarith

noncomputable def asymmetricLargeEndpointBernsteinCoeff
    (i : Fin 21) (j : Fin 11) (a : Fin 5) (b : Fin 5) (k : Fin 7) : ℝ :=
  ((asymmetricLargeEndpointBernsteinData i j a b k : ℚ) : ℝ)

theorem asymmetricLargeEndpointBernsteinCoeff_ge
    (i : Fin 21) (j : Fin 11) (a : Fin 5) (b : Fin 5) (k : Fin 7) :
    (978431510289600 : ℝ) <=
      asymmetricLargeEndpointBernsteinCoeff i j a b k := by
  rw [asymmetricLargeEndpointBernsteinCoeff]
  exact_mod_cast asymmetricLargeEndpointBernsteinData_ge i j a b k

noncomputable def asymmetricLargeEndpointBernsteinValue
    (x ratio alpha beta e : ℝ) : ℝ :=
  ∑ i : Fin 21,
    (∑ j : Fin 11,
      (∑ a : Fin 5,
        (∑ b : Fin 5,
          (∑ k : Fin 7,
            asymmetricLargeEndpointBernsteinCoeff i j a b k *
              (bernsteinPolynomial ℝ 6 k.val).eval e) *
            (bernsteinPolynomial ℝ 4 b.val).eval beta) *
          (bernsteinPolynomial ℝ 4 a.val).eval alpha) *
        (bernsteinPolynomial ℝ 10 j.val).eval ratio) *
      (bernsteinPolynomial ℝ 20 i.val).eval x

theorem floor_le_asymmetricLargeEndpointBernsteinValue
    {x ratio alpha beta e : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1)
    (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (hbetaZero : 0 <= beta) (hbetaOne : beta <= 1)
    (heZero : 0 <= e) (heOne : e <= 1) :
    (978431510289600 : ℝ) <=
      asymmetricLargeEndpointBernsteinValue x ratio alpha beta e := by
  rw [asymmetricLargeEndpointBernsteinValue]
  have hE : ∀ i : Fin 21, ∀ j : Fin 11, ∀ a : Fin 5, ∀ b : Fin 5,
      (978431510289600 : ℝ) <= ∑ k : Fin 7,
        asymmetricLargeEndpointBernsteinCoeff i j a b k *
          (bernsteinPolynomial ℝ 6 k.val).eval e := by
    intro i j a b
    exact bernstein_coeff_floor_fin 6 _
      (fun k => asymmetricLargeEndpointBernsteinCoeff_ge i j a b k)
      heZero heOne
  have hBeta : ∀ i : Fin 21, ∀ j : Fin 11, ∀ a : Fin 5,
      (978431510289600 : ℝ) <= ∑ b : Fin 5,
        (∑ k : Fin 7, asymmetricLargeEndpointBernsteinCoeff i j a b k *
          (bernsteinPolynomial ℝ 6 k.val).eval e) *
          (bernsteinPolynomial ℝ 4 b.val).eval beta := by
    intro i j a
    exact bernstein_coeff_floor_fin 4 _ (hE i j a) hbetaZero hbetaOne
  have hAlpha : ∀ i : Fin 21, ∀ j : Fin 11,
      (978431510289600 : ℝ) <= ∑ a : Fin 5,
        (∑ b : Fin 5,
          (∑ k : Fin 7, asymmetricLargeEndpointBernsteinCoeff i j a b k *
            (bernsteinPolynomial ℝ 6 k.val).eval e) *
            (bernsteinPolynomial ℝ 4 b.val).eval beta) *
          (bernsteinPolynomial ℝ 4 a.val).eval alpha := by
    intro i j
    exact bernstein_coeff_floor_fin 4 _ (hBeta i j) halphaZero halphaOne
  have hRatio : ∀ i : Fin 21,
      (978431510289600 : ℝ) <= ∑ j : Fin 11,
        (∑ a : Fin 5,
          (∑ b : Fin 5,
            (∑ k : Fin 7, asymmetricLargeEndpointBernsteinCoeff i j a b k *
              (bernsteinPolynomial ℝ 6 k.val).eval e) *
              (bernsteinPolynomial ℝ 4 b.val).eval beta) *
            (bernsteinPolynomial ℝ 4 a.val).eval alpha) *
          (bernsteinPolynomial ℝ 10 j.val).eval ratio := by
    intro i
    exact bernstein_coeff_floor_fin 10 _ (hAlpha i) hratioZero hratioOne
  exact bernstein_coeff_floor_fin 20 _ hRatio hxZero hxOne

theorem asymmetricLargeEndpointBernsteinValue_pos
    {x ratio alpha beta e : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1)
    (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (hbetaZero : 0 <= beta) (hbetaOne : beta <= 1)
    (heZero : 0 <= e) (heOne : e <= 1) :
    0 < asymmetricLargeEndpointBernsteinValue x ratio alpha beta e := by
  linarith [floor_le_asymmetricLargeEndpointBernsteinValue
    hxZero hxOne hratioZero hratioOne halphaZero halphaOne
    hbetaZero hbetaOne heZero heOne]

end Gtz
