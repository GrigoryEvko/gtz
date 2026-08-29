/-
# Final algebraic weld for the symmetric finite-deflation endpoint
-/
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle0
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle1
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle2
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle3
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle4
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle5
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle6
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle7
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle8
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle9
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle10
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle11
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle12
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle13
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle14
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle15
import Gtz.Wave.FiniteDeflationSymmetricWeldMiddle16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

open Polynomial

private theorem sum_fin_seventeen (f : Fin 17 -> ℝ) :
    (∑ i : Fin 17, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem outerBernstein0_eq (x ratio : ℝ) :
    (symmetricLargeEndpointMiddle0_0 ratio * (bernsteinPolynomial ℝ 16 0).eval x)
      + (symmetricLargeEndpointMiddle1_0 ratio * (bernsteinPolynomial ℝ 16 1).eval x)
      + (symmetricLargeEndpointMiddle2_0 ratio * (bernsteinPolynomial ℝ 16 2).eval x)
      + (symmetricLargeEndpointMiddle3_0 ratio * (bernsteinPolynomial ℝ 16 3).eval x)
      + (symmetricLargeEndpointMiddle4_0 ratio * (bernsteinPolynomial ℝ 16 4).eval x)
      + (symmetricLargeEndpointMiddle5_0 ratio * (bernsteinPolynomial ℝ 16 5).eval x)
      + (symmetricLargeEndpointMiddle6_0 ratio * (bernsteinPolynomial ℝ 16 6).eval x)
      + (symmetricLargeEndpointMiddle7_0 ratio * (bernsteinPolynomial ℝ 16 7).eval x)
      + (symmetricLargeEndpointMiddle8_0 ratio * (bernsteinPolynomial ℝ 16 8).eval x)
      + (symmetricLargeEndpointMiddle9_0 ratio * (bernsteinPolynomial ℝ 16 9).eval x)
      + (symmetricLargeEndpointMiddle10_0 ratio * (bernsteinPolynomial ℝ 16 10).eval x)
      + (symmetricLargeEndpointMiddle11_0 ratio * (bernsteinPolynomial ℝ 16 11).eval x)
      + (symmetricLargeEndpointMiddle12_0 ratio * (bernsteinPolynomial ℝ 16 12).eval x)
      + (symmetricLargeEndpointMiddle13_0 ratio * (bernsteinPolynomial ℝ 16 13).eval x)
      + (symmetricLargeEndpointMiddle14_0 ratio * (bernsteinPolynomial ℝ 16 14).eval x)
      + (symmetricLargeEndpointMiddle15_0 ratio * (bernsteinPolynomial ℝ 16 15).eval x)
      + (symmetricLargeEndpointMiddle16_0 ratio * (bernsteinPolynomial ℝ 16 16).eval x) = symmetricLargeEndpointOuter0 x ratio := by
  norm_num [bernsteinPolynomial, Nat.choose, symmetricLargeEndpointMiddle0_0, symmetricLargeEndpointMiddle1_0, symmetricLargeEndpointMiddle2_0, symmetricLargeEndpointMiddle3_0, symmetricLargeEndpointMiddle4_0, symmetricLargeEndpointMiddle5_0, symmetricLargeEndpointMiddle6_0, symmetricLargeEndpointMiddle7_0, symmetricLargeEndpointMiddle8_0, symmetricLargeEndpointMiddle9_0, symmetricLargeEndpointMiddle10_0, symmetricLargeEndpointMiddle11_0, symmetricLargeEndpointMiddle12_0, symmetricLargeEndpointMiddle13_0, symmetricLargeEndpointMiddle14_0, symmetricLargeEndpointMiddle15_0, symmetricLargeEndpointMiddle16_0,
    symmetricLargeEndpointOuter0]
  <;> ring

theorem outerBernstein1_eq (x ratio : ℝ) :
    (symmetricLargeEndpointMiddle0_1 ratio * (bernsteinPolynomial ℝ 16 0).eval x)
      + (symmetricLargeEndpointMiddle1_1 ratio * (bernsteinPolynomial ℝ 16 1).eval x)
      + (symmetricLargeEndpointMiddle2_1 ratio * (bernsteinPolynomial ℝ 16 2).eval x)
      + (symmetricLargeEndpointMiddle3_1 ratio * (bernsteinPolynomial ℝ 16 3).eval x)
      + (symmetricLargeEndpointMiddle4_1 ratio * (bernsteinPolynomial ℝ 16 4).eval x)
      + (symmetricLargeEndpointMiddle5_1 ratio * (bernsteinPolynomial ℝ 16 5).eval x)
      + (symmetricLargeEndpointMiddle6_1 ratio * (bernsteinPolynomial ℝ 16 6).eval x)
      + (symmetricLargeEndpointMiddle7_1 ratio * (bernsteinPolynomial ℝ 16 7).eval x)
      + (symmetricLargeEndpointMiddle8_1 ratio * (bernsteinPolynomial ℝ 16 8).eval x)
      + (symmetricLargeEndpointMiddle9_1 ratio * (bernsteinPolynomial ℝ 16 9).eval x)
      + (symmetricLargeEndpointMiddle10_1 ratio * (bernsteinPolynomial ℝ 16 10).eval x)
      + (symmetricLargeEndpointMiddle11_1 ratio * (bernsteinPolynomial ℝ 16 11).eval x)
      + (symmetricLargeEndpointMiddle12_1 ratio * (bernsteinPolynomial ℝ 16 12).eval x)
      + (symmetricLargeEndpointMiddle13_1 ratio * (bernsteinPolynomial ℝ 16 13).eval x)
      + (symmetricLargeEndpointMiddle14_1 ratio * (bernsteinPolynomial ℝ 16 14).eval x)
      + (symmetricLargeEndpointMiddle15_1 ratio * (bernsteinPolynomial ℝ 16 15).eval x)
      + (symmetricLargeEndpointMiddle16_1 ratio * (bernsteinPolynomial ℝ 16 16).eval x) = symmetricLargeEndpointOuter1 x ratio := by
  norm_num [bernsteinPolynomial, Nat.choose, symmetricLargeEndpointMiddle0_1, symmetricLargeEndpointMiddle1_1, symmetricLargeEndpointMiddle2_1, symmetricLargeEndpointMiddle3_1, symmetricLargeEndpointMiddle4_1, symmetricLargeEndpointMiddle5_1, symmetricLargeEndpointMiddle6_1, symmetricLargeEndpointMiddle7_1, symmetricLargeEndpointMiddle8_1, symmetricLargeEndpointMiddle9_1, symmetricLargeEndpointMiddle10_1, symmetricLargeEndpointMiddle11_1, symmetricLargeEndpointMiddle12_1, symmetricLargeEndpointMiddle13_1, symmetricLargeEndpointMiddle14_1, symmetricLargeEndpointMiddle15_1, symmetricLargeEndpointMiddle16_1,
    symmetricLargeEndpointOuter1]
  <;> ring

theorem outerBernstein2_eq (x ratio : ℝ) :
    (symmetricLargeEndpointMiddle0_2 ratio * (bernsteinPolynomial ℝ 16 0).eval x)
      + (symmetricLargeEndpointMiddle1_2 ratio * (bernsteinPolynomial ℝ 16 1).eval x)
      + (symmetricLargeEndpointMiddle2_2 ratio * (bernsteinPolynomial ℝ 16 2).eval x)
      + (symmetricLargeEndpointMiddle3_2 ratio * (bernsteinPolynomial ℝ 16 3).eval x)
      + (symmetricLargeEndpointMiddle4_2 ratio * (bernsteinPolynomial ℝ 16 4).eval x)
      + (symmetricLargeEndpointMiddle5_2 ratio * (bernsteinPolynomial ℝ 16 5).eval x)
      + (symmetricLargeEndpointMiddle6_2 ratio * (bernsteinPolynomial ℝ 16 6).eval x)
      + (symmetricLargeEndpointMiddle7_2 ratio * (bernsteinPolynomial ℝ 16 7).eval x)
      + (symmetricLargeEndpointMiddle8_2 ratio * (bernsteinPolynomial ℝ 16 8).eval x)
      + (symmetricLargeEndpointMiddle9_2 ratio * (bernsteinPolynomial ℝ 16 9).eval x)
      + (symmetricLargeEndpointMiddle10_2 ratio * (bernsteinPolynomial ℝ 16 10).eval x)
      + (symmetricLargeEndpointMiddle11_2 ratio * (bernsteinPolynomial ℝ 16 11).eval x)
      + (symmetricLargeEndpointMiddle12_2 ratio * (bernsteinPolynomial ℝ 16 12).eval x)
      + (symmetricLargeEndpointMiddle13_2 ratio * (bernsteinPolynomial ℝ 16 13).eval x)
      + (symmetricLargeEndpointMiddle14_2 ratio * (bernsteinPolynomial ℝ 16 14).eval x)
      + (symmetricLargeEndpointMiddle15_2 ratio * (bernsteinPolynomial ℝ 16 15).eval x)
      + (symmetricLargeEndpointMiddle16_2 ratio * (bernsteinPolynomial ℝ 16 16).eval x) = symmetricLargeEndpointOuter2 x ratio := by
  norm_num [bernsteinPolynomial, Nat.choose, symmetricLargeEndpointMiddle0_2, symmetricLargeEndpointMiddle1_2, symmetricLargeEndpointMiddle2_2, symmetricLargeEndpointMiddle3_2, symmetricLargeEndpointMiddle4_2, symmetricLargeEndpointMiddle5_2, symmetricLargeEndpointMiddle6_2, symmetricLargeEndpointMiddle7_2, symmetricLargeEndpointMiddle8_2, symmetricLargeEndpointMiddle9_2, symmetricLargeEndpointMiddle10_2, symmetricLargeEndpointMiddle11_2, symmetricLargeEndpointMiddle12_2, symmetricLargeEndpointMiddle13_2, symmetricLargeEndpointMiddle14_2, symmetricLargeEndpointMiddle15_2, symmetricLargeEndpointMiddle16_2,
    symmetricLargeEndpointOuter2]
  <;> ring

theorem outerBernstein3_eq (x ratio : ℝ) :
    (symmetricLargeEndpointMiddle0_3 ratio * (bernsteinPolynomial ℝ 16 0).eval x)
      + (symmetricLargeEndpointMiddle1_3 ratio * (bernsteinPolynomial ℝ 16 1).eval x)
      + (symmetricLargeEndpointMiddle2_3 ratio * (bernsteinPolynomial ℝ 16 2).eval x)
      + (symmetricLargeEndpointMiddle3_3 ratio * (bernsteinPolynomial ℝ 16 3).eval x)
      + (symmetricLargeEndpointMiddle4_3 ratio * (bernsteinPolynomial ℝ 16 4).eval x)
      + (symmetricLargeEndpointMiddle5_3 ratio * (bernsteinPolynomial ℝ 16 5).eval x)
      + (symmetricLargeEndpointMiddle6_3 ratio * (bernsteinPolynomial ℝ 16 6).eval x)
      + (symmetricLargeEndpointMiddle7_3 ratio * (bernsteinPolynomial ℝ 16 7).eval x)
      + (symmetricLargeEndpointMiddle8_3 ratio * (bernsteinPolynomial ℝ 16 8).eval x)
      + (symmetricLargeEndpointMiddle9_3 ratio * (bernsteinPolynomial ℝ 16 9).eval x)
      + (symmetricLargeEndpointMiddle10_3 ratio * (bernsteinPolynomial ℝ 16 10).eval x)
      + (symmetricLargeEndpointMiddle11_3 ratio * (bernsteinPolynomial ℝ 16 11).eval x)
      + (symmetricLargeEndpointMiddle12_3 ratio * (bernsteinPolynomial ℝ 16 12).eval x)
      + (symmetricLargeEndpointMiddle13_3 ratio * (bernsteinPolynomial ℝ 16 13).eval x)
      + (symmetricLargeEndpointMiddle14_3 ratio * (bernsteinPolynomial ℝ 16 14).eval x)
      + (symmetricLargeEndpointMiddle15_3 ratio * (bernsteinPolynomial ℝ 16 15).eval x)
      + (symmetricLargeEndpointMiddle16_3 ratio * (bernsteinPolynomial ℝ 16 16).eval x) = symmetricLargeEndpointOuter3 x ratio := by
  norm_num [bernsteinPolynomial, Nat.choose, symmetricLargeEndpointMiddle0_3, symmetricLargeEndpointMiddle1_3, symmetricLargeEndpointMiddle2_3, symmetricLargeEndpointMiddle3_3, symmetricLargeEndpointMiddle4_3, symmetricLargeEndpointMiddle5_3, symmetricLargeEndpointMiddle6_3, symmetricLargeEndpointMiddle7_3, symmetricLargeEndpointMiddle8_3, symmetricLargeEndpointMiddle9_3, symmetricLargeEndpointMiddle10_3, symmetricLargeEndpointMiddle11_3, symmetricLargeEndpointMiddle12_3, symmetricLargeEndpointMiddle13_3, symmetricLargeEndpointMiddle14_3, symmetricLargeEndpointMiddle15_3, symmetricLargeEndpointMiddle16_3,
    symmetricLargeEndpointOuter3]
  <;> ring

theorem outerBernstein4_eq (x ratio : ℝ) :
    (symmetricLargeEndpointMiddle0_4 ratio * (bernsteinPolynomial ℝ 16 0).eval x)
      + (symmetricLargeEndpointMiddle1_4 ratio * (bernsteinPolynomial ℝ 16 1).eval x)
      + (symmetricLargeEndpointMiddle2_4 ratio * (bernsteinPolynomial ℝ 16 2).eval x)
      + (symmetricLargeEndpointMiddle3_4 ratio * (bernsteinPolynomial ℝ 16 3).eval x)
      + (symmetricLargeEndpointMiddle4_4 ratio * (bernsteinPolynomial ℝ 16 4).eval x)
      + (symmetricLargeEndpointMiddle5_4 ratio * (bernsteinPolynomial ℝ 16 5).eval x)
      + (symmetricLargeEndpointMiddle6_4 ratio * (bernsteinPolynomial ℝ 16 6).eval x)
      + (symmetricLargeEndpointMiddle7_4 ratio * (bernsteinPolynomial ℝ 16 7).eval x)
      + (symmetricLargeEndpointMiddle8_4 ratio * (bernsteinPolynomial ℝ 16 8).eval x)
      + (symmetricLargeEndpointMiddle9_4 ratio * (bernsteinPolynomial ℝ 16 9).eval x)
      + (symmetricLargeEndpointMiddle10_4 ratio * (bernsteinPolynomial ℝ 16 10).eval x)
      + (symmetricLargeEndpointMiddle11_4 ratio * (bernsteinPolynomial ℝ 16 11).eval x)
      + (symmetricLargeEndpointMiddle12_4 ratio * (bernsteinPolynomial ℝ 16 12).eval x)
      + (symmetricLargeEndpointMiddle13_4 ratio * (bernsteinPolynomial ℝ 16 13).eval x)
      + (symmetricLargeEndpointMiddle14_4 ratio * (bernsteinPolynomial ℝ 16 14).eval x)
      + (symmetricLargeEndpointMiddle15_4 ratio * (bernsteinPolynomial ℝ 16 15).eval x)
      + (symmetricLargeEndpointMiddle16_4 ratio * (bernsteinPolynomial ℝ 16 16).eval x) = symmetricLargeEndpointOuter4 x ratio := by
  norm_num [bernsteinPolynomial, Nat.choose, symmetricLargeEndpointMiddle0_4, symmetricLargeEndpointMiddle1_4, symmetricLargeEndpointMiddle2_4, symmetricLargeEndpointMiddle3_4, symmetricLargeEndpointMiddle4_4, symmetricLargeEndpointMiddle5_4, symmetricLargeEndpointMiddle6_4, symmetricLargeEndpointMiddle7_4, symmetricLargeEndpointMiddle8_4, symmetricLargeEndpointMiddle9_4, symmetricLargeEndpointMiddle10_4, symmetricLargeEndpointMiddle11_4, symmetricLargeEndpointMiddle12_4, symmetricLargeEndpointMiddle13_4, symmetricLargeEndpointMiddle14_4, symmetricLargeEndpointMiddle15_4, symmetricLargeEndpointMiddle16_4,
    symmetricLargeEndpointOuter4]
  <;> ring

theorem outerBernstein5_eq (x ratio : ℝ) :
    (symmetricLargeEndpointMiddle0_5 ratio * (bernsteinPolynomial ℝ 16 0).eval x)
      + (symmetricLargeEndpointMiddle1_5 ratio * (bernsteinPolynomial ℝ 16 1).eval x)
      + (symmetricLargeEndpointMiddle2_5 ratio * (bernsteinPolynomial ℝ 16 2).eval x)
      + (symmetricLargeEndpointMiddle3_5 ratio * (bernsteinPolynomial ℝ 16 3).eval x)
      + (symmetricLargeEndpointMiddle4_5 ratio * (bernsteinPolynomial ℝ 16 4).eval x)
      + (symmetricLargeEndpointMiddle5_5 ratio * (bernsteinPolynomial ℝ 16 5).eval x)
      + (symmetricLargeEndpointMiddle6_5 ratio * (bernsteinPolynomial ℝ 16 6).eval x)
      + (symmetricLargeEndpointMiddle7_5 ratio * (bernsteinPolynomial ℝ 16 7).eval x)
      + (symmetricLargeEndpointMiddle8_5 ratio * (bernsteinPolynomial ℝ 16 8).eval x)
      + (symmetricLargeEndpointMiddle9_5 ratio * (bernsteinPolynomial ℝ 16 9).eval x)
      + (symmetricLargeEndpointMiddle10_5 ratio * (bernsteinPolynomial ℝ 16 10).eval x)
      + (symmetricLargeEndpointMiddle11_5 ratio * (bernsteinPolynomial ℝ 16 11).eval x)
      + (symmetricLargeEndpointMiddle12_5 ratio * (bernsteinPolynomial ℝ 16 12).eval x)
      + (symmetricLargeEndpointMiddle13_5 ratio * (bernsteinPolynomial ℝ 16 13).eval x)
      + (symmetricLargeEndpointMiddle14_5 ratio * (bernsteinPolynomial ℝ 16 14).eval x)
      + (symmetricLargeEndpointMiddle15_5 ratio * (bernsteinPolynomial ℝ 16 15).eval x)
      + (symmetricLargeEndpointMiddle16_5 ratio * (bernsteinPolynomial ℝ 16 16).eval x) = symmetricLargeEndpointOuter5 x ratio := by
  norm_num [bernsteinPolynomial, Nat.choose, symmetricLargeEndpointMiddle0_5, symmetricLargeEndpointMiddle1_5, symmetricLargeEndpointMiddle2_5, symmetricLargeEndpointMiddle3_5, symmetricLargeEndpointMiddle4_5, symmetricLargeEndpointMiddle5_5, symmetricLargeEndpointMiddle6_5, symmetricLargeEndpointMiddle7_5, symmetricLargeEndpointMiddle8_5, symmetricLargeEndpointMiddle9_5, symmetricLargeEndpointMiddle10_5, symmetricLargeEndpointMiddle11_5, symmetricLargeEndpointMiddle12_5, symmetricLargeEndpointMiddle13_5, symmetricLargeEndpointMiddle14_5, symmetricLargeEndpointMiddle15_5, symmetricLargeEndpointMiddle16_5,
    symmetricLargeEndpointOuter5]
  <;> ring

theorem outerBernstein6_eq (x ratio : ℝ) :
    (symmetricLargeEndpointMiddle0_6 ratio * (bernsteinPolynomial ℝ 16 0).eval x)
      + (symmetricLargeEndpointMiddle1_6 ratio * (bernsteinPolynomial ℝ 16 1).eval x)
      + (symmetricLargeEndpointMiddle2_6 ratio * (bernsteinPolynomial ℝ 16 2).eval x)
      + (symmetricLargeEndpointMiddle3_6 ratio * (bernsteinPolynomial ℝ 16 3).eval x)
      + (symmetricLargeEndpointMiddle4_6 ratio * (bernsteinPolynomial ℝ 16 4).eval x)
      + (symmetricLargeEndpointMiddle5_6 ratio * (bernsteinPolynomial ℝ 16 5).eval x)
      + (symmetricLargeEndpointMiddle6_6 ratio * (bernsteinPolynomial ℝ 16 6).eval x)
      + (symmetricLargeEndpointMiddle7_6 ratio * (bernsteinPolynomial ℝ 16 7).eval x)
      + (symmetricLargeEndpointMiddle8_6 ratio * (bernsteinPolynomial ℝ 16 8).eval x)
      + (symmetricLargeEndpointMiddle9_6 ratio * (bernsteinPolynomial ℝ 16 9).eval x)
      + (symmetricLargeEndpointMiddle10_6 ratio * (bernsteinPolynomial ℝ 16 10).eval x)
      + (symmetricLargeEndpointMiddle11_6 ratio * (bernsteinPolynomial ℝ 16 11).eval x)
      + (symmetricLargeEndpointMiddle12_6 ratio * (bernsteinPolynomial ℝ 16 12).eval x)
      + (symmetricLargeEndpointMiddle13_6 ratio * (bernsteinPolynomial ℝ 16 13).eval x)
      + (symmetricLargeEndpointMiddle14_6 ratio * (bernsteinPolynomial ℝ 16 14).eval x)
      + (symmetricLargeEndpointMiddle15_6 ratio * (bernsteinPolynomial ℝ 16 15).eval x)
      + (symmetricLargeEndpointMiddle16_6 ratio * (bernsteinPolynomial ℝ 16 16).eval x) = symmetricLargeEndpointOuter6 x ratio := by
  norm_num [bernsteinPolynomial, Nat.choose, symmetricLargeEndpointMiddle0_6, symmetricLargeEndpointMiddle1_6, symmetricLargeEndpointMiddle2_6, symmetricLargeEndpointMiddle3_6, symmetricLargeEndpointMiddle4_6, symmetricLargeEndpointMiddle5_6, symmetricLargeEndpointMiddle6_6, symmetricLargeEndpointMiddle7_6, symmetricLargeEndpointMiddle8_6, symmetricLargeEndpointMiddle9_6, symmetricLargeEndpointMiddle10_6, symmetricLargeEndpointMiddle11_6, symmetricLargeEndpointMiddle12_6, symmetricLargeEndpointMiddle13_6, symmetricLargeEndpointMiddle14_6, symmetricLargeEndpointMiddle15_6, symmetricLargeEndpointMiddle16_6,
    symmetricLargeEndpointOuter6]
  <;> ring

private theorem symmetricLargeEndpointValue_rearrange
    (x ratio survivingWeight : ℝ) :
    symmetricLargeEndpointBernsteinValue x ratio survivingWeight
      = ∑ i : Fin 17,
          (∑ j : Fin 9,
            (∑ k : Fin 7,
              symmetricLargeEndpointBernsteinCoeffFin i j k *
                (bernsteinPolynomial ℝ 6 k.val).eval survivingWeight)
              * (bernsteinPolynomial ℝ 8 j.val).eval ratio)
            * (bernsteinPolynomial ℝ 16 i.val).eval x := by
  rw [symmetricLargeEndpointBernsteinValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem symmetricLargeEndpointBernsteinValue_eq_core
    (x ratio survivingWeight : ℝ) :
    symmetricLargeEndpointBernsteinValue x ratio survivingWeight
      = symmetricLargeEndpointCore x ratio survivingWeight := by
  rw [symmetricLargeEndpointValue_rearrange, sum_fin_seventeen]
  rw [middleBernstein0_eq, middleBernstein1_eq, middleBernstein2_eq, middleBernstein3_eq, middleBernstein4_eq, middleBernstein5_eq, middleBernstein6_eq, middleBernstein7_eq, middleBernstein8_eq, middleBernstein9_eq, middleBernstein10_eq, middleBernstein11_eq, middleBernstein12_eq, middleBernstein13_eq, middleBernstein14_eq, middleBernstein15_eq, middleBernstein16_eq]
  calc
    _ = 
((symmetricLargeEndpointMiddle0_6 ratio * (bernsteinPolynomial ℝ 16 0).eval x) + (symmetricLargeEndpointMiddle1_6 ratio * (bernsteinPolynomial ℝ 16 1).eval x) + (symmetricLargeEndpointMiddle2_6 ratio * (bernsteinPolynomial ℝ 16 2).eval x) + (symmetricLargeEndpointMiddle3_6 ratio * (bernsteinPolynomial ℝ 16 3).eval x) + (symmetricLargeEndpointMiddle4_6 ratio * (bernsteinPolynomial ℝ 16 4).eval x) + (symmetricLargeEndpointMiddle5_6 ratio * (bernsteinPolynomial ℝ 16 5).eval x) + (symmetricLargeEndpointMiddle6_6 ratio * (bernsteinPolynomial ℝ 16 6).eval x) + (symmetricLargeEndpointMiddle7_6 ratio * (bernsteinPolynomial ℝ 16 7).eval x) + (symmetricLargeEndpointMiddle8_6 ratio * (bernsteinPolynomial ℝ 16 8).eval x) + (symmetricLargeEndpointMiddle9_6 ratio * (bernsteinPolynomial ℝ 16 9).eval x) + (symmetricLargeEndpointMiddle10_6 ratio * (bernsteinPolynomial ℝ 16 10).eval x) + (symmetricLargeEndpointMiddle11_6 ratio * (bernsteinPolynomial ℝ 16 11).eval x) + (symmetricLargeEndpointMiddle12_6 ratio * (bernsteinPolynomial ℝ 16 12).eval x) + (symmetricLargeEndpointMiddle13_6 ratio * (bernsteinPolynomial ℝ 16 13).eval x) + (symmetricLargeEndpointMiddle14_6 ratio * (bernsteinPolynomial ℝ 16 14).eval x) + (symmetricLargeEndpointMiddle15_6 ratio * (bernsteinPolynomial ℝ 16 15).eval x) + (symmetricLargeEndpointMiddle16_6 ratio * (bernsteinPolynomial ℝ 16 16).eval x)) * survivingWeight ^ 6      + ((symmetricLargeEndpointMiddle0_5 ratio * (bernsteinPolynomial ℝ 16 0).eval x) + (symmetricLargeEndpointMiddle1_5 ratio * (bernsteinPolynomial ℝ 16 1).eval x) + (symmetricLargeEndpointMiddle2_5 ratio * (bernsteinPolynomial ℝ 16 2).eval x) + (symmetricLargeEndpointMiddle3_5 ratio * (bernsteinPolynomial ℝ 16 3).eval x) + (symmetricLargeEndpointMiddle4_5 ratio * (bernsteinPolynomial ℝ 16 4).eval x) + (symmetricLargeEndpointMiddle5_5 ratio * (bernsteinPolynomial ℝ 16 5).eval x) + (symmetricLargeEndpointMiddle6_5 ratio * (bernsteinPolynomial ℝ 16 6).eval x) + (symmetricLargeEndpointMiddle7_5 ratio * (bernsteinPolynomial ℝ 16 7).eval x) + (symmetricLargeEndpointMiddle8_5 ratio * (bernsteinPolynomial ℝ 16 8).eval x) + (symmetricLargeEndpointMiddle9_5 ratio * (bernsteinPolynomial ℝ 16 9).eval x) + (symmetricLargeEndpointMiddle10_5 ratio * (bernsteinPolynomial ℝ 16 10).eval x) + (symmetricLargeEndpointMiddle11_5 ratio * (bernsteinPolynomial ℝ 16 11).eval x) + (symmetricLargeEndpointMiddle12_5 ratio * (bernsteinPolynomial ℝ 16 12).eval x) + (symmetricLargeEndpointMiddle13_5 ratio * (bernsteinPolynomial ℝ 16 13).eval x) + (symmetricLargeEndpointMiddle14_5 ratio * (bernsteinPolynomial ℝ 16 14).eval x) + (symmetricLargeEndpointMiddle15_5 ratio * (bernsteinPolynomial ℝ 16 15).eval x) + (symmetricLargeEndpointMiddle16_5 ratio * (bernsteinPolynomial ℝ 16 16).eval x)) * survivingWeight ^ 5      + ((symmetricLargeEndpointMiddle0_4 ratio * (bernsteinPolynomial ℝ 16 0).eval x) + (symmetricLargeEndpointMiddle1_4 ratio * (bernsteinPolynomial ℝ 16 1).eval x) + (symmetricLargeEndpointMiddle2_4 ratio * (bernsteinPolynomial ℝ 16 2).eval x) + (symmetricLargeEndpointMiddle3_4 ratio * (bernsteinPolynomial ℝ 16 3).eval x) + (symmetricLargeEndpointMiddle4_4 ratio * (bernsteinPolynomial ℝ 16 4).eval x) + (symmetricLargeEndpointMiddle5_4 ratio * (bernsteinPolynomial ℝ 16 5).eval x) + (symmetricLargeEndpointMiddle6_4 ratio * (bernsteinPolynomial ℝ 16 6).eval x) + (symmetricLargeEndpointMiddle7_4 ratio * (bernsteinPolynomial ℝ 16 7).eval x) + (symmetricLargeEndpointMiddle8_4 ratio * (bernsteinPolynomial ℝ 16 8).eval x) + (symmetricLargeEndpointMiddle9_4 ratio * (bernsteinPolynomial ℝ 16 9).eval x) + (symmetricLargeEndpointMiddle10_4 ratio * (bernsteinPolynomial ℝ 16 10).eval x) + (symmetricLargeEndpointMiddle11_4 ratio * (bernsteinPolynomial ℝ 16 11).eval x) + (symmetricLargeEndpointMiddle12_4 ratio * (bernsteinPolynomial ℝ 16 12).eval x) + (symmetricLargeEndpointMiddle13_4 ratio * (bernsteinPolynomial ℝ 16 13).eval x) + (symmetricLargeEndpointMiddle14_4 ratio * (bernsteinPolynomial ℝ 16 14).eval x) + (symmetricLargeEndpointMiddle15_4 ratio * (bernsteinPolynomial ℝ 16 15).eval x) + (symmetricLargeEndpointMiddle16_4 ratio * (bernsteinPolynomial ℝ 16 16).eval x)) * survivingWeight ^ 4      + ((symmetricLargeEndpointMiddle0_3 ratio * (bernsteinPolynomial ℝ 16 0).eval x) + (symmetricLargeEndpointMiddle1_3 ratio * (bernsteinPolynomial ℝ 16 1).eval x) + (symmetricLargeEndpointMiddle2_3 ratio * (bernsteinPolynomial ℝ 16 2).eval x) + (symmetricLargeEndpointMiddle3_3 ratio * (bernsteinPolynomial ℝ 16 3).eval x) + (symmetricLargeEndpointMiddle4_3 ratio * (bernsteinPolynomial ℝ 16 4).eval x) + (symmetricLargeEndpointMiddle5_3 ratio * (bernsteinPolynomial ℝ 16 5).eval x) + (symmetricLargeEndpointMiddle6_3 ratio * (bernsteinPolynomial ℝ 16 6).eval x) + (symmetricLargeEndpointMiddle7_3 ratio * (bernsteinPolynomial ℝ 16 7).eval x) + (symmetricLargeEndpointMiddle8_3 ratio * (bernsteinPolynomial ℝ 16 8).eval x) + (symmetricLargeEndpointMiddle9_3 ratio * (bernsteinPolynomial ℝ 16 9).eval x) + (symmetricLargeEndpointMiddle10_3 ratio * (bernsteinPolynomial ℝ 16 10).eval x) + (symmetricLargeEndpointMiddle11_3 ratio * (bernsteinPolynomial ℝ 16 11).eval x) + (symmetricLargeEndpointMiddle12_3 ratio * (bernsteinPolynomial ℝ 16 12).eval x) + (symmetricLargeEndpointMiddle13_3 ratio * (bernsteinPolynomial ℝ 16 13).eval x) + (symmetricLargeEndpointMiddle14_3 ratio * (bernsteinPolynomial ℝ 16 14).eval x) + (symmetricLargeEndpointMiddle15_3 ratio * (bernsteinPolynomial ℝ 16 15).eval x) + (symmetricLargeEndpointMiddle16_3 ratio * (bernsteinPolynomial ℝ 16 16).eval x)) * survivingWeight ^ 3      + ((symmetricLargeEndpointMiddle0_2 ratio * (bernsteinPolynomial ℝ 16 0).eval x) + (symmetricLargeEndpointMiddle1_2 ratio * (bernsteinPolynomial ℝ 16 1).eval x) + (symmetricLargeEndpointMiddle2_2 ratio * (bernsteinPolynomial ℝ 16 2).eval x) + (symmetricLargeEndpointMiddle3_2 ratio * (bernsteinPolynomial ℝ 16 3).eval x) + (symmetricLargeEndpointMiddle4_2 ratio * (bernsteinPolynomial ℝ 16 4).eval x) + (symmetricLargeEndpointMiddle5_2 ratio * (bernsteinPolynomial ℝ 16 5).eval x) + (symmetricLargeEndpointMiddle6_2 ratio * (bernsteinPolynomial ℝ 16 6).eval x) + (symmetricLargeEndpointMiddle7_2 ratio * (bernsteinPolynomial ℝ 16 7).eval x) + (symmetricLargeEndpointMiddle8_2 ratio * (bernsteinPolynomial ℝ 16 8).eval x) + (symmetricLargeEndpointMiddle9_2 ratio * (bernsteinPolynomial ℝ 16 9).eval x) + (symmetricLargeEndpointMiddle10_2 ratio * (bernsteinPolynomial ℝ 16 10).eval x) + (symmetricLargeEndpointMiddle11_2 ratio * (bernsteinPolynomial ℝ 16 11).eval x) + (symmetricLargeEndpointMiddle12_2 ratio * (bernsteinPolynomial ℝ 16 12).eval x) + (symmetricLargeEndpointMiddle13_2 ratio * (bernsteinPolynomial ℝ 16 13).eval x) + (symmetricLargeEndpointMiddle14_2 ratio * (bernsteinPolynomial ℝ 16 14).eval x) + (symmetricLargeEndpointMiddle15_2 ratio * (bernsteinPolynomial ℝ 16 15).eval x) + (symmetricLargeEndpointMiddle16_2 ratio * (bernsteinPolynomial ℝ 16 16).eval x)) * survivingWeight ^ 2      + ((symmetricLargeEndpointMiddle0_1 ratio * (bernsteinPolynomial ℝ 16 0).eval x) + (symmetricLargeEndpointMiddle1_1 ratio * (bernsteinPolynomial ℝ 16 1).eval x) + (symmetricLargeEndpointMiddle2_1 ratio * (bernsteinPolynomial ℝ 16 2).eval x) + (symmetricLargeEndpointMiddle3_1 ratio * (bernsteinPolynomial ℝ 16 3).eval x) + (symmetricLargeEndpointMiddle4_1 ratio * (bernsteinPolynomial ℝ 16 4).eval x) + (symmetricLargeEndpointMiddle5_1 ratio * (bernsteinPolynomial ℝ 16 5).eval x) + (symmetricLargeEndpointMiddle6_1 ratio * (bernsteinPolynomial ℝ 16 6).eval x) + (symmetricLargeEndpointMiddle7_1 ratio * (bernsteinPolynomial ℝ 16 7).eval x) + (symmetricLargeEndpointMiddle8_1 ratio * (bernsteinPolynomial ℝ 16 8).eval x) + (symmetricLargeEndpointMiddle9_1 ratio * (bernsteinPolynomial ℝ 16 9).eval x) + (symmetricLargeEndpointMiddle10_1 ratio * (bernsteinPolynomial ℝ 16 10).eval x) + (symmetricLargeEndpointMiddle11_1 ratio * (bernsteinPolynomial ℝ 16 11).eval x) + (symmetricLargeEndpointMiddle12_1 ratio * (bernsteinPolynomial ℝ 16 12).eval x) + (symmetricLargeEndpointMiddle13_1 ratio * (bernsteinPolynomial ℝ 16 13).eval x) + (symmetricLargeEndpointMiddle14_1 ratio * (bernsteinPolynomial ℝ 16 14).eval x) + (symmetricLargeEndpointMiddle15_1 ratio * (bernsteinPolynomial ℝ 16 15).eval x) + (symmetricLargeEndpointMiddle16_1 ratio * (bernsteinPolynomial ℝ 16 16).eval x)) * survivingWeight      + ((symmetricLargeEndpointMiddle0_0 ratio * (bernsteinPolynomial ℝ 16 0).eval x) + (symmetricLargeEndpointMiddle1_0 ratio * (bernsteinPolynomial ℝ 16 1).eval x) + (symmetricLargeEndpointMiddle2_0 ratio * (bernsteinPolynomial ℝ 16 2).eval x) + (symmetricLargeEndpointMiddle3_0 ratio * (bernsteinPolynomial ℝ 16 3).eval x) + (symmetricLargeEndpointMiddle4_0 ratio * (bernsteinPolynomial ℝ 16 4).eval x) + (symmetricLargeEndpointMiddle5_0 ratio * (bernsteinPolynomial ℝ 16 5).eval x) + (symmetricLargeEndpointMiddle6_0 ratio * (bernsteinPolynomial ℝ 16 6).eval x) + (symmetricLargeEndpointMiddle7_0 ratio * (bernsteinPolynomial ℝ 16 7).eval x) + (symmetricLargeEndpointMiddle8_0 ratio * (bernsteinPolynomial ℝ 16 8).eval x) + (symmetricLargeEndpointMiddle9_0 ratio * (bernsteinPolynomial ℝ 16 9).eval x) + (symmetricLargeEndpointMiddle10_0 ratio * (bernsteinPolynomial ℝ 16 10).eval x) + (symmetricLargeEndpointMiddle11_0 ratio * (bernsteinPolynomial ℝ 16 11).eval x) + (symmetricLargeEndpointMiddle12_0 ratio * (bernsteinPolynomial ℝ 16 12).eval x) + (symmetricLargeEndpointMiddle13_0 ratio * (bernsteinPolynomial ℝ 16 13).eval x) + (symmetricLargeEndpointMiddle14_0 ratio * (bernsteinPolynomial ℝ 16 14).eval x) + (symmetricLargeEndpointMiddle15_0 ratio * (bernsteinPolynomial ℝ 16 15).eval x) + (symmetricLargeEndpointMiddle16_0 ratio * (bernsteinPolynomial ℝ 16 16).eval x)) := by
      norm_num
      ring
    _ = symmetricLargeEndpointCore x ratio survivingWeight := by
      rw [outerBernstein0_eq, outerBernstein1_eq, outerBernstein2_eq, outerBernstein3_eq, outerBernstein4_eq, outerBernstein5_eq, outerBernstein6_eq]
      rfl

theorem symmetricLargeEndpointCore_pos
    {x ratio survivingWeight : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1)
    (hweightZero : 0 <= survivingWeight) (hweightOne : survivingWeight <= 1) :
    0 < symmetricLargeEndpointCore x ratio survivingWeight := by
  rw [← symmetricLargeEndpointBernsteinValue_eq_core]
  exact symmetricLargeEndpointBernsteinValue_pos
    hxZero hxOne hratioZero hratioOne hweightZero hweightOne

end Gtz
