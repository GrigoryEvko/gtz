/-
# Fixed-degree Bernstein-to-power reconstruction

The asymmetric collar uses degrees 20, 10, 4, 4 and 6.  These four linear
transforms convert a Bernstein coefficient vector to its ordinary power
coefficients.  Reconstruction is proved once with arbitrary coefficients;
the 40,425-entry table never needs global literal normalization.
-/
import Gtz.Wave.FiniteDeflationAsymmetricBernsteinBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

open Polynomial

@[simp] private theorem finiteCollarFinEleven_power_numeral_0
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 0 = a0 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_1
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 1 = a1 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_2
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 2 = a2 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_3
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 3 = a3 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_4
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 4 = a4 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_5
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 5 = a5 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_6
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 6 = a6 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_7
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 7 = a7 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_8
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 8 = a8 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_9
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 9 = a9 := by rfl

@[simp] private theorem finiteCollarFinEleven_power_numeral_10
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 10 = a10 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_0
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 0 = a0 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_1
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 1 = a1 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_2
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 2 = a2 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_3
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 3 = a3 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_4
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 4 = a4 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_5
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 5 = a5 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_6
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 6 = a6 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_7
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 7 = a7 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_8
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 8 = a8 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_9
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 9 = a9 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_10
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 10 = a10 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_11
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 11 = a11 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_12
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 12 = a12 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_13
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 13 = a13 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_14
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 14 = a14 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_15
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 15 = a15 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_16
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 16 = a16 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_17
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 17 = a17 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_18
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 18 = a18 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_19
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 19 = a19 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_power_numeral_20
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 20 = a20 := by rfl

theorem finiteCollar_sum_fin_eleven (f : Fin 11 -> ℝ) :
    (∑ i : Fin 11, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem finiteCollar_sum_fin_twentyOne (f : Fin 21 -> ℝ) :
    (∑ i : Fin 21, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 := by
  simp [Fin.sum_univ_succ, add_assoc]

noncomputable def bernsteinPowerTransformFour
    (coeff : Fin 5 -> ℝ) : Fin 5 -> ℝ :=
  finiteCollarFinFive
    (coeff 0)
    (- 4 * coeff 0 + 4 * coeff 1)
    (6 * coeff 0 - 12 * coeff 1 + 6 * coeff 2)
    (- 4 * coeff 0 + 12 * coeff 1 - 12 * coeff 2 + 4 * coeff 3)
    (coeff 0 - 4 * coeff 1 + 6 * coeff 2 - 4 * coeff 3 + coeff 4)

theorem bernsteinPowerTransformFour_reconstruct
    (coeff : Fin 5 -> ℝ) (point : ℝ) :
    (∑ k : Fin 5, coeff k *
        (bernsteinPolynomial ℝ 4 k.val).eval point)
      = ∑ q : Fin 5,
          bernsteinPowerTransformFour coeff q * point ^ q.val := by
  rw [finiteCollar_sum_fin_five, finiteCollar_sum_fin_five]
  norm_num [bernsteinPowerTransformFour, bernsteinPolynomial, Nat.choose]
  ring

noncomputable def bernsteinPowerTransformSix
    (coeff : Fin 7 -> ℝ) : Fin 7 -> ℝ :=
  finiteCollarFinSeven
    (coeff 0)
    (- 6 * coeff 0 + 6 * coeff 1)
    (15 * coeff 0 - 30 * coeff 1 + 15 * coeff 2)
    (- 20 * coeff 0 + 60 * coeff 1 - 60 * coeff 2 + 20 * coeff 3)
    (15 * coeff 0 - 60 * coeff 1 + 90 * coeff 2 - 60 * coeff 3 + 15 * coeff 4)
    (- 6 * coeff 0 + 30 * coeff 1 - 60 * coeff 2 + 60 * coeff 3 - 30 * coeff 4 + 6 * coeff 5)
    (coeff 0 - 6 * coeff 1 + 15 * coeff 2 - 20 * coeff 3 + 15 * coeff 4 - 6 * coeff 5 + coeff 6)

theorem bernsteinPowerTransformSix_reconstruct
    (coeff : Fin 7 -> ℝ) (point : ℝ) :
    (∑ k : Fin 7, coeff k *
        (bernsteinPolynomial ℝ 6 k.val).eval point)
      = ∑ q : Fin 7,
          bernsteinPowerTransformSix coeff q * point ^ q.val := by
  rw [finiteCollar_sum_fin_seven, finiteCollar_sum_fin_seven]
  norm_num [bernsteinPowerTransformSix, bernsteinPolynomial, Nat.choose]
  ring

noncomputable def bernsteinPowerTransformTen
    (coeff : Fin 11 -> ℝ) : Fin 11 -> ℝ :=
  finiteCollarFinEleven
    (coeff 0)
    (- 10 * coeff 0 + 10 * coeff 1)
    (45 * coeff 0 - 90 * coeff 1 + 45 * coeff 2)
    (- 120 * coeff 0 + 360 * coeff 1 - 360 * coeff 2 + 120 * coeff 3)
    (210 * coeff 0 - 840 * coeff 1 + 1260 * coeff 2 - 840 * coeff 3 + 210 * coeff 4)
    (- 252 * coeff 0 + 1260 * coeff 1 - 2520 * coeff 2 + 2520 * coeff 3 - 1260 * coeff 4 + 252 * coeff 5)
    (210 * coeff 0 - 1260 * coeff 1 + 3150 * coeff 2 - 4200 * coeff 3 + 3150 * coeff 4 - 1260 * coeff 5 + 210 * coeff 6)
    (- 120 * coeff 0 + 840 * coeff 1 - 2520 * coeff 2 + 4200 * coeff 3 - 4200 * coeff 4 + 2520 * coeff 5 - 840 * coeff 6 + 120 * coeff 7)
    (45 * coeff 0 - 360 * coeff 1 + 1260 * coeff 2 - 2520 * coeff 3 + 3150 * coeff 4 - 2520 * coeff 5 + 1260 * coeff 6 - 360 * coeff 7 + 45 * coeff 8)
    (- 10 * coeff 0 + 90 * coeff 1 - 360 * coeff 2 + 840 * coeff 3 - 1260 * coeff 4 + 1260 * coeff 5 - 840 * coeff 6 + 360 * coeff 7 - 90 * coeff 8 + 10 * coeff 9)
    (coeff 0 - 10 * coeff 1 + 45 * coeff 2 - 120 * coeff 3 + 210 * coeff 4 - 252 * coeff 5 + 210 * coeff 6 - 120 * coeff 7 + 45 * coeff 8 - 10 * coeff 9 + coeff 10)

theorem bernsteinPowerTransformTen_reconstruct
    (coeff : Fin 11 -> ℝ) (point : ℝ) :
    (∑ k : Fin 11, coeff k *
        (bernsteinPolynomial ℝ 10 k.val).eval point)
      = ∑ q : Fin 11,
          bernsteinPowerTransformTen coeff q * point ^ q.val := by
  rw [finiteCollar_sum_fin_eleven, finiteCollar_sum_fin_eleven]
  norm_num [bernsteinPowerTransformTen, bernsteinPolynomial, Nat.choose]
  ring

noncomputable def bernsteinPowerTransformTwenty
    (coeff : Fin 21 -> ℝ) : Fin 21 -> ℝ :=
  finiteCollarFinTwentyOne
    (coeff 0)
    (- 20 * coeff 0 + 20 * coeff 1)
    (190 * coeff 0 - 380 * coeff 1 + 190 * coeff 2)
    (- 1140 * coeff 0 + 3420 * coeff 1 - 3420 * coeff 2 + 1140 * coeff 3)
    (4845 * coeff 0 - 19380 * coeff 1 + 29070 * coeff 2 - 19380 * coeff 3 + 4845 * coeff 4)
    (- 15504 * coeff 0 + 77520 * coeff 1 - 155040 * coeff 2 + 155040 * coeff 3 - 77520 * coeff 4 + 15504 * coeff 5)
    (38760 * coeff 0 - 232560 * coeff 1 + 581400 * coeff 2 - 775200 * coeff 3 + 581400 * coeff 4 - 232560 * coeff 5 + 38760 * coeff 6)
    (- 77520 * coeff 0 + 542640 * coeff 1 - 1627920 * coeff 2 + 2713200 * coeff 3 - 2713200 * coeff 4 + 1627920 * coeff 5 - 542640 * coeff 6 + 77520 * coeff 7)
    (125970 * coeff 0 - 1007760 * coeff 1 + 3527160 * coeff 2 - 7054320 * coeff 3 + 8817900 * coeff 4 - 7054320 * coeff 5 + 3527160 * coeff 6 - 1007760 * coeff 7 + 125970 * coeff 8)
    (- 167960 * coeff 0 + 1511640 * coeff 1 - 6046560 * coeff 2 + 14108640 * coeff 3 - 21162960 * coeff 4 + 21162960 * coeff 5 - 14108640 * coeff 6 + 6046560 * coeff 7 - 1511640 * coeff 8 + 167960 * coeff 9)
    (184756 * coeff 0 - 1847560 * coeff 1 + 8314020 * coeff 2 - 22170720 * coeff 3 + 38798760 * coeff 4 - 46558512 * coeff 5 + 38798760 * coeff 6 - 22170720 * coeff 7 + 8314020 * coeff 8 - 1847560 * coeff 9 + 184756 * coeff 10)
    (- 167960 * coeff 0 + 1847560 * coeff 1 - 9237800 * coeff 2 + 27713400 * coeff 3 - 55426800 * coeff 4 + 77597520 * coeff 5 - 77597520 * coeff 6 + 55426800 * coeff 7 - 27713400 * coeff 8 + 9237800 * coeff 9 - 1847560 * coeff 10 + 167960 * coeff 11)
    (125970 * coeff 0 - 1511640 * coeff 1 + 8314020 * coeff 2 - 27713400 * coeff 3 + 62355150 * coeff 4 - 99768240 * coeff 5 + 116396280 * coeff 6 - 99768240 * coeff 7 + 62355150 * coeff 8 - 27713400 * coeff 9 + 8314020 * coeff 10 - 1511640 * coeff 11 + 125970 * coeff 12)
    (- 77520 * coeff 0 + 1007760 * coeff 1 - 6046560 * coeff 2 + 22170720 * coeff 3 - 55426800 * coeff 4 + 99768240 * coeff 5 - 133024320 * coeff 6 + 133024320 * coeff 7 - 99768240 * coeff 8 + 55426800 * coeff 9 - 22170720 * coeff 10 + 6046560 * coeff 11 - 1007760 * coeff 12 + 77520 * coeff 13)
    (38760 * coeff 0 - 542640 * coeff 1 + 3527160 * coeff 2 - 14108640 * coeff 3 + 38798760 * coeff 4 - 77597520 * coeff 5 + 116396280 * coeff 6 - 133024320 * coeff 7 + 116396280 * coeff 8 - 77597520 * coeff 9 + 38798760 * coeff 10 - 14108640 * coeff 11 + 3527160 * coeff 12 - 542640 * coeff 13 + 38760 * coeff 14)
    (- 15504 * coeff 0 + 232560 * coeff 1 - 1627920 * coeff 2 + 7054320 * coeff 3 - 21162960 * coeff 4 + 46558512 * coeff 5 - 77597520 * coeff 6 + 99768240 * coeff 7 - 99768240 * coeff 8 + 77597520 * coeff 9 - 46558512 * coeff 10 + 21162960 * coeff 11 - 7054320 * coeff 12 + 1627920 * coeff 13 - 232560 * coeff 14 + 15504 * coeff 15)
    (4845 * coeff 0 - 77520 * coeff 1 + 581400 * coeff 2 - 2713200 * coeff 3 + 8817900 * coeff 4 - 21162960 * coeff 5 + 38798760 * coeff 6 - 55426800 * coeff 7 + 62355150 * coeff 8 - 55426800 * coeff 9 + 38798760 * coeff 10 - 21162960 * coeff 11 + 8817900 * coeff 12 - 2713200 * coeff 13 + 581400 * coeff 14 - 77520 * coeff 15 + 4845 * coeff 16)
    (- 1140 * coeff 0 + 19380 * coeff 1 - 155040 * coeff 2 + 775200 * coeff 3 - 2713200 * coeff 4 + 7054320 * coeff 5 - 14108640 * coeff 6 + 22170720 * coeff 7 - 27713400 * coeff 8 + 27713400 * coeff 9 - 22170720 * coeff 10 + 14108640 * coeff 11 - 7054320 * coeff 12 + 2713200 * coeff 13 - 775200 * coeff 14 + 155040 * coeff 15 - 19380 * coeff 16 + 1140 * coeff 17)
    (190 * coeff 0 - 3420 * coeff 1 + 29070 * coeff 2 - 155040 * coeff 3 + 581400 * coeff 4 - 1627920 * coeff 5 + 3527160 * coeff 6 - 6046560 * coeff 7 + 8314020 * coeff 8 - 9237800 * coeff 9 + 8314020 * coeff 10 - 6046560 * coeff 11 + 3527160 * coeff 12 - 1627920 * coeff 13 + 581400 * coeff 14 - 155040 * coeff 15 + 29070 * coeff 16 - 3420 * coeff 17 + 190 * coeff 18)
    (- 20 * coeff 0 + 380 * coeff 1 - 3420 * coeff 2 + 19380 * coeff 3 - 77520 * coeff 4 + 232560 * coeff 5 - 542640 * coeff 6 + 1007760 * coeff 7 - 1511640 * coeff 8 + 1847560 * coeff 9 - 1847560 * coeff 10 + 1511640 * coeff 11 - 1007760 * coeff 12 + 542640 * coeff 13 - 232560 * coeff 14 + 77520 * coeff 15 - 19380 * coeff 16 + 3420 * coeff 17 - 380 * coeff 18 + 20 * coeff 19)
    (coeff 0 - 20 * coeff 1 + 190 * coeff 2 - 1140 * coeff 3 + 4845 * coeff 4 - 15504 * coeff 5 + 38760 * coeff 6 - 77520 * coeff 7 + 125970 * coeff 8 - 167960 * coeff 9 + 184756 * coeff 10 - 167960 * coeff 11 + 125970 * coeff 12 - 77520 * coeff 13 + 38760 * coeff 14 - 15504 * coeff 15 + 4845 * coeff 16 - 1140 * coeff 17 + 190 * coeff 18 - 20 * coeff 19 + coeff 20)

theorem bernsteinPowerTransformTwenty_reconstruct
    (coeff : Fin 21 -> ℝ) (point : ℝ) :
    (∑ k : Fin 21, coeff k *
        (bernsteinPolynomial ℝ 20 k.val).eval point)
      = ∑ q : Fin 21,
          bernsteinPowerTransformTwenty coeff q * point ^ q.val := by
  rw [finiteCollar_sum_fin_twentyOne, finiteCollar_sum_fin_twentyOne]
  norm_num [bernsteinPowerTransformTwenty, bernsteinPolynomial, Nat.choose]
  ring

end Gtz
