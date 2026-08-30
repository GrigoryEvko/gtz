/-
# The finite Lorentz collar of the unique-circuit three-fan

The four-term identity of `CircuitThreeFanLorentzBalance` becomes quantitative
without compactness.  If all three completion weights are at least `tau`, then
their sum is at most one and hence every co-weight is at least `2 tau`.  All
four coefficients in the identity are therefore at least `2 tau^3`.

Consequently each inverse-cross excess is priced separately:

```
  2 tau^3 (q_ij^2 - 1) <= t_a+t_b+t_c,
  2 tau^3 (-q_12 q_13 q_23 - 1) <= t_a+t_b+t_c.
```

This is the promised finite-scale alternative.  A small circuit-plane weight
forces either another completion weight below `tau`, or every cleared parallel
residual into a correspondingly small PSD-energy collar.
-/
import Gtz.Wave.CircuitThreeFanLorentzBalance
import Gtz.Wave.LorentzReverseCauchyGap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-! ## 1. The scalar coefficient floors -/

/-- **ALL FOUR THREE-WEIGHT COEFFICIENTS HAVE THE SHARP `2 tau^3` FLOOR.** -/
theorem threeWeight_lorentzCoefficient_floors
    {tau tOne tTwo tThree : ℝ}
    (htau : 0 ≤ tau)
    (hOne : tau ≤ tOne) (hTwo : tau ≤ tTwo) (hThree : tau ≤ tThree)
    (hsum : tOne + tTwo + tThree ≤ 1) :
    2 * tau ^ 3 ≤ (1 - tOne) * tTwo * tThree
      ∧ 2 * tau ^ 3 ≤ (1 - tTwo) * tOne * tThree
      ∧ 2 * tau ^ 3 ≤ (1 - tThree) * tOne * tTwo
      ∧ 2 * tau ^ 3 ≤ 2 * tOne * tTwo * tThree := by
  have hOneNonneg : 0 ≤ tOne := le_trans htau hOne
  have hTwoNonneg : 0 ≤ tTwo := le_trans htau hTwo
  have hThreeNonneg : 0 ≤ tThree := le_trans htau hThree
  have htauSq : tau ^ 2 ≤ tTwo * tThree := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hTwo) (sub_nonneg.mpr hThree)]
  have htauSq13 : tau ^ 2 ≤ tOne * tThree := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hOne) (sub_nonneg.mpr hThree)]
  have htauSq12 : tau ^ 2 ≤ tOne * tTwo := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hOne) (sub_nonneg.mpr hTwo)]
  have hcoOne : 2 * tau ≤ 1 - tOne := by linarith
  have hcoTwo : 2 * tau ≤ 1 - tTwo := by linarith
  have hcoThree : 2 * tau ≤ 1 - tThree := by linarith
  have hfloorOne : 2 * tau ^ 3 ≤ (1 - tOne) * tTwo * tThree := by
    calc
      2 * tau ^ 3 = (2 * tau) * tau ^ 2 := by ring
      _ ≤ (1 - tOne) * tau ^ 2 :=
        mul_le_mul_of_nonneg_right hcoOne (sq_nonneg tau)
      _ ≤ (1 - tOne) * (tTwo * tThree) :=
        mul_le_mul_of_nonneg_left htauSq (by linarith)
      _ = (1 - tOne) * tTwo * tThree := by ring
  have hfloorTwo : 2 * tau ^ 3 ≤ (1 - tTwo) * tOne * tThree := by
    calc
      2 * tau ^ 3 = (2 * tau) * tau ^ 2 := by ring
      _ ≤ (1 - tTwo) * tau ^ 2 :=
        mul_le_mul_of_nonneg_right hcoTwo (sq_nonneg tau)
      _ ≤ (1 - tTwo) * (tOne * tThree) :=
        mul_le_mul_of_nonneg_left htauSq13 (by linarith)
      _ = (1 - tTwo) * tOne * tThree := by ring
  have hfloorThree : 2 * tau ^ 3 ≤ (1 - tThree) * tOne * tTwo := by
    calc
      2 * tau ^ 3 = (2 * tau) * tau ^ 2 := by ring
      _ ≤ (1 - tThree) * tau ^ 2 :=
        mul_le_mul_of_nonneg_right hcoThree (sq_nonneg tau)
      _ ≤ (1 - tThree) * (tOne * tTwo) :=
        mul_le_mul_of_nonneg_left htauSq12 (by linarith)
      _ = (1 - tThree) * tOne * tTwo := by ring
  have htauCube : tau ^ 3 ≤ tOne * tTwo * tThree := by
    calc
      tau ^ 3 = tau * tau ^ 2 := by ring
      _ ≤ tOne * tau ^ 2 := mul_le_mul_of_nonneg_right hOne (sq_nonneg tau)
      _ ≤ tOne * (tTwo * tThree) :=
        mul_le_mul_of_nonneg_left htauSq hOneNonneg
      _ = tOne * tTwo * tThree := by ring
  have hfloorProduct : 2 * tau ^ 3 ≤ 2 * tOne * tTwo * tThree := by
    nlinarith
  exact ⟨hfloorOne, hfloorTwo, hfloorThree, hfloorProduct⟩

/-! ## 2. The scalar collar -/

/-- **THE FOUR EXCESSES ARE EACH PRICED BY THE MISSING WEIGHT.** -/
theorem lorentzWeight_excess_caps_of_weightFloor
    {tau tOne tTwo tThree qOneTwo qOneThree qTwoThree : ℝ}
    (htau : 0 ≤ tau)
    (hOne : tau ≤ tOne) (hTwo : tau ≤ tTwo) (hThree : tau ≤ tThree)
    (hsum : tOne + tTwo + tThree ≤ 1)
    (hqOneTwo : 0 ≤ qOneTwo ^ 2 - 1)
    (hqOneThree : 0 ≤ qOneThree ^ 2 - 1)
    (hqTwoThree : 0 ≤ qTwoThree ^ 2 - 1)
    (hproduct : 0 ≤ -(qOneTwo * qOneThree * qTwoThree) - 1)
    (hidentity :
      1 - (tOne + tTwo + tThree)
        = (1 - tOne) * tTwo * tThree * (qTwoThree ^ 2 - 1)
          + (1 - tTwo) * tOne * tThree * (qOneThree ^ 2 - 1)
          + (1 - tThree) * tOne * tTwo * (qOneTwo ^ 2 - 1)
          + 2 * tOne * tTwo * tThree
              * (-(qOneTwo * qOneThree * qTwoThree) - 1)) :
    2 * tau ^ 3 * (qOneTwo ^ 2 - 1)
        ≤ 1 - (tOne + tTwo + tThree)
      ∧ 2 * tau ^ 3 * (qOneThree ^ 2 - 1)
        ≤ 1 - (tOne + tTwo + tThree)
      ∧ 2 * tau ^ 3 * (qTwoThree ^ 2 - 1)
        ≤ 1 - (tOne + tTwo + tThree)
      ∧ 2 * tau ^ 3 * (-(qOneTwo * qOneThree * qTwoThree) - 1)
        ≤ 1 - (tOne + tTwo + tThree) := by
  obtain ⟨hcoeffOne, hcoeffTwo, hcoeffThree, hcoeffProduct⟩ :=
    threeWeight_lorentzCoefficient_floors htau hOne hTwo hThree hsum
  have hcoOne : 0 ≤ 1 - tOne := by linarith
  have hcoTwo : 0 ≤ 1 - tTwo := by linarith
  have hcoThree : 0 ≤ 1 - tThree := by linarith
  have htOne : 0 ≤ tOne := le_trans htau hOne
  have htTwo : 0 ≤ tTwo := le_trans htau hTwo
  have htThree : 0 ≤ tThree := le_trans htau hThree
  have htermOne : 0 ≤ (1 - tOne) * tTwo * tThree * (qTwoThree ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hcoOne htTwo) htThree) hqTwoThree
  have htermTwo : 0 ≤ (1 - tTwo) * tOne * tThree * (qOneThree ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hcoTwo htOne) htThree) hqOneThree
  have htermThree : 0 ≤ (1 - tThree) * tOne * tTwo * (qOneTwo ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hcoThree htOne) htTwo) hqOneTwo
  have htermProduct : 0 ≤ 2 * tOne * tTwo * tThree
      * (-(qOneTwo * qOneThree * qTwoThree) - 1) := by positivity
  have hOneRaw : (1 - tThree) * tOne * tTwo * (qOneTwo ^ 2 - 1)
      ≤ 1 - (tOne + tTwo + tThree) := by nlinarith [hidentity]
  have hTwoRaw : (1 - tTwo) * tOne * tThree * (qOneThree ^ 2 - 1)
      ≤ 1 - (tOne + tTwo + tThree) := by nlinarith [hidentity]
  have hThreeRaw : (1 - tOne) * tTwo * tThree * (qTwoThree ^ 2 - 1)
      ≤ 1 - (tOne + tTwo + tThree) := by nlinarith [hidentity]
  have hProductRaw : 2 * tOne * tTwo * tThree
      * (-(qOneTwo * qOneThree * qTwoThree) - 1)
      ≤ 1 - (tOne + tTwo + tThree) := by nlinarith [hidentity]
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right hcoeffThree hqOneTwo) hOneRaw
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right hcoeffTwo hqOneThree) hTwoRaw
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right hcoeffOne hqTwoThree) hThreeRaw
  · exact le_trans (mul_le_mul_of_nonneg_right hcoeffProduct hproduct) hProductRaw

/-! ## 3. The actual circuit-plane collar -/

/-- **THE UNIQUE-CIRCUIT THREE-FAN HAS AN EXPLICIT FINITE COLLAR.** -/
theorem circuitPlane_lorentzExcess_caps_of_completionWeightFloor
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second circuit completionOne completionTwo completionThree : Fin 6}
    (hfirstSecond : first ≠ second)
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hOneTwo : completionOne ≠ completionTwo)
    (hOneThree : completionOne ≠ completionThree)
    (hTwoThree : completionTwo ≠ completionThree)
    (hcompl : ({first, second, circuit} : Finset (Fin 6))ᶜ
      = {completionOne, completionTwo, completionThree})
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hcircuitBracket :
      tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0)
    (hdomOne : Dominates D {first, second, completionOne})
    (hdomTwo : Dominates D {first, second, completionTwo})
    (hdomThree : Dominates D {first, second, completionThree})
    {tau : ℝ} (htau : 0 ≤ tau)
    (hweightOne : tau ≤ D.weight completionOne)
    (hweightTwo : tau ≤ D.weight completionTwo)
    (hweightThree : tau ≤ D.weight completionThree) :
    let pairGap := subsetSum D {first, second} - 1
    let qOneTwo := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)
    let qOneThree := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
    let qTwoThree := D.atom completionTwo ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
    2 * tau ^ 3 * (qOneTwo ^ 2 - 1)
        ≤ D.weight first + D.weight second + D.weight circuit
      ∧ 2 * tau ^ 3 * (qOneThree ^ 2 - 1)
        ≤ D.weight first + D.weight second + D.weight circuit
      ∧ 2 * tau ^ 3 * (qTwoThree ^ 2 - 1)
        ≤ D.weight first + D.weight second + D.weight circuit
      ∧ 2 * tau ^ 3 * (-(qOneTwo * qOneThree * qTwoThree) - 1)
        ≤ D.weight first + D.weight second + D.weight circuit := by
  classical
  dsimp
  let pairGap := subsetSum D {first, second} - 1
  let qOneTwo := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)
  let qOneThree := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
  let qTwoThree := D.atom completionTwo ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
  have hidentity := circuitPlane_weight_eq_threeFan_lorentzExcess
    D htie hfirstSecond hcircuitFirst hcircuitSecond hOneTwo hOneThree hTwoThree
      hcompl hminor hcircuitBracket hdomOne hdomTwo hdomThree
  have hterms := circuitPlane_threeFan_lorentzExcess_terms_pos
    D htie hprimitive hfirstSecond hOneTwo hOneThree hTwoThree hcompl hminor
      hdomOne hdomTwo hdomThree
  dsimp only at hidentity hterms
  have hplanePos : 0 < D.weight first + D.weight second + D.weight circuit := by
    nlinarith [D.weight_pos first, D.weight_pos second, D.weight_pos circuit]
  have hsumAll := D.weight_sum_one
  have hsumSplit := Finset.sum_add_sum_compl
    ({first, second, circuit} : Finset (Fin 6)) D.weight
  have hflatSum : ∑ label ∈ ({first, second, circuit} : Finset (Fin 6)), D.weight label
      = D.weight first + D.weight second + D.weight circuit := by
    rw [Finset.sum_insert (by simp [hfirstSecond, Ne.symm hcircuitFirst]),
      Finset.sum_insert (by simp [Ne.symm hcircuitSecond]), Finset.sum_singleton]
    ring
  have hcomplSum : ∑ label ∈ ({first, second, circuit} : Finset (Fin 6))ᶜ,
      D.weight label = D.weight completionOne + D.weight completionTwo
        + D.weight completionThree := by
    rw [hcompl, Finset.sum_insert (by simp [hOneTwo, hOneThree]),
      Finset.sum_insert (by simp [hTwoThree]), Finset.sum_singleton]
    ring
  have hmissing : 1 - (D.weight completionOne + D.weight completionTwo
      + D.weight completionThree)
      = D.weight first + D.weight second + D.weight circuit := by
    rw [hflatSum, hcomplSum, hsumAll] at hsumSplit
    linarith
  have hsum : D.weight completionOne + D.weight completionTwo
      + D.weight completionThree ≤ 1 := by
    linarith
  have hqOneTwo : 0 ≤ qOneTwo ^ 2 - 1 := by
    have hterm := hterms.2.2.1
    have hcoeff : 0 < (1 - D.weight completionThree)
        * D.weight completionOne * D.weight completionTwo := by
      have hco : 0 < 1 - D.weight completionThree := by
        linarith [weight_lt_one D (by norm_num) completionThree]
      exact mul_pos (mul_pos hco (D.weight_pos completionOne))
        (D.weight_pos completionTwo)
    by_contra hneg
    have := mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hneg)
    linarith
  have hqOneThree : 0 ≤ qOneThree ^ 2 - 1 := by
    have hterm := hterms.2.1
    have hcoeff : 0 < (1 - D.weight completionTwo)
        * D.weight completionOne * D.weight completionThree := by
      have hco : 0 < 1 - D.weight completionTwo := by
        linarith [weight_lt_one D (by norm_num) completionTwo]
      exact mul_pos (mul_pos hco (D.weight_pos completionOne))
        (D.weight_pos completionThree)
    by_contra hneg
    have := mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hneg)
    linarith
  have hqTwoThree : 0 ≤ qTwoThree ^ 2 - 1 := by
    have hterm := hterms.1
    have hcoeff : 0 < (1 - D.weight completionOne)
        * D.weight completionTwo * D.weight completionThree := by
      have hco : 0 < 1 - D.weight completionOne := by
        linarith [weight_lt_one D (by norm_num) completionOne]
      exact mul_pos (mul_pos hco (D.weight_pos completionTwo))
        (D.weight_pos completionThree)
    by_contra hneg
    have := mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hneg)
    linarith
  have hproduct : 0 ≤ -(qOneTwo * qOneThree * qTwoThree) - 1 := by
    have hterm := hterms.2.2.2
    have hcoeff : 0 < 2 * D.weight completionOne * D.weight completionTwo
        * D.weight completionThree := by
      exact mul_pos (mul_pos (mul_pos (by norm_num) (D.weight_pos completionOne))
        (D.weight_pos completionTwo)) (D.weight_pos completionThree)
    by_contra hneg
    have := mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hneg)
    linarith
  have hcaps := lorentzWeight_excess_caps_of_weightFloor htau hweightOne
    hweightTwo hweightThree hsum hqOneTwo hqOneThree hqTwoThree hproduct
    (by rw [hmissing]; exact hidentity)
  rw [hmissing] at hcaps
  exact hcaps

end Gtz
