/-
# Symmetric finite-deflation middle weld, group 12
-/
import Gtz.Wave.FiniteDeflationSymmetricWeldDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

open Polynomial

theorem middleBernstein12_eq
    (ratio survivingWeight : ℝ) :
    ∑ j : Fin 9,
      (∑ k : Fin 7,
        symmetricLargeEndpointBernsteinCoeffFin 12 j k *
          (bernsteinPolynomial ℝ 6 k.val).eval survivingWeight)
        * (bernsteinPolynomial ℝ 8 j.val).eval ratio = symmetricLargeEndpointMiddle12_6 ratio * survivingWeight ^ 6
      + symmetricLargeEndpointMiddle12_5 ratio * survivingWeight ^ 5
      + symmetricLargeEndpointMiddle12_4 ratio * survivingWeight ^ 4
      + symmetricLargeEndpointMiddle12_3 ratio * survivingWeight ^ 3
      + symmetricLargeEndpointMiddle12_2 ratio * survivingWeight ^ 2
      + symmetricLargeEndpointMiddle12_1 ratio * survivingWeight
      + symmetricLargeEndpointMiddle12_0 ratio := by
  rw [finiteCollar_sum_fin_nine]
  simp_rw [finiteCollar_sum_fin_seven]
  norm_num (config := { maxSteps := 1000000 }) [
    symmetricLargeEndpointBernsteinCoeffFin,
    symmetricLargeEndpointBernsteinData,
    symmetricLargeEndpointBernsteinSlackData,
    finiteCollarFinSeven_apply_0, finiteCollarFinSeven_numeral_0, finiteCollarFinSeven_apply_1, finiteCollarFinSeven_numeral_1, finiteCollarFinSeven_apply_2, finiteCollarFinSeven_numeral_2, finiteCollarFinSeven_apply_3, finiteCollarFinSeven_numeral_3, finiteCollarFinSeven_apply_4, finiteCollarFinSeven_numeral_4, finiteCollarFinSeven_apply_5, finiteCollarFinSeven_numeral_5, finiteCollarFinSeven_apply_6, finiteCollarFinSeven_numeral_6, finiteCollarFinNine_apply_0, finiteCollarFinNine_numeral_0, finiteCollarFinNine_apply_1, finiteCollarFinNine_numeral_1, finiteCollarFinNine_apply_2, finiteCollarFinNine_numeral_2, finiteCollarFinNine_apply_3, finiteCollarFinNine_numeral_3, finiteCollarFinNine_apply_4, finiteCollarFinNine_numeral_4, finiteCollarFinNine_apply_5, finiteCollarFinNine_numeral_5, finiteCollarFinNine_apply_6, finiteCollarFinNine_numeral_6, finiteCollarFinNine_apply_7, finiteCollarFinNine_numeral_7, finiteCollarFinNine_apply_8, finiteCollarFinNine_numeral_8, finiteCollarFinSeventeen_apply_0, finiteCollarFinSeventeen_numeral_0, finiteCollarFinSeventeen_apply_1, finiteCollarFinSeventeen_numeral_1, finiteCollarFinSeventeen_apply_2, finiteCollarFinSeventeen_numeral_2, finiteCollarFinSeventeen_apply_3, finiteCollarFinSeventeen_numeral_3, finiteCollarFinSeventeen_apply_4, finiteCollarFinSeventeen_numeral_4, finiteCollarFinSeventeen_apply_5, finiteCollarFinSeventeen_numeral_5, finiteCollarFinSeventeen_apply_6, finiteCollarFinSeventeen_numeral_6, finiteCollarFinSeventeen_apply_7, finiteCollarFinSeventeen_numeral_7, finiteCollarFinSeventeen_apply_8, finiteCollarFinSeventeen_numeral_8, finiteCollarFinSeventeen_apply_9, finiteCollarFinSeventeen_numeral_9, finiteCollarFinSeventeen_apply_10, finiteCollarFinSeventeen_numeral_10, finiteCollarFinSeventeen_apply_11, finiteCollarFinSeventeen_numeral_11, finiteCollarFinSeventeen_apply_12, finiteCollarFinSeventeen_numeral_12, finiteCollarFinSeventeen_apply_13, finiteCollarFinSeventeen_numeral_13, finiteCollarFinSeventeen_apply_14, finiteCollarFinSeventeen_numeral_14, finiteCollarFinSeventeen_apply_15, finiteCollarFinSeventeen_numeral_15, finiteCollarFinSeventeen_apply_16, finiteCollarFinSeventeen_numeral_16,
    symmetricLargeEndpointBernsteinSlice12,
    bernsteinPolynomial, Nat.choose,
    symmetricLargeEndpointMiddle12_6, symmetricLargeEndpointMiddle12_5, symmetricLargeEndpointMiddle12_4, symmetricLargeEndpointMiddle12_3, symmetricLargeEndpointMiddle12_2, symmetricLargeEndpointMiddle12_1, symmetricLargeEndpointMiddle12_0]
  <;> ring

end Gtz
