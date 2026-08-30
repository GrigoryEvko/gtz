/-
# The asymmetric Lorentz collar from the quantitative excluded atom

In the unique-circuit branch, the quantitative pair theorem carries an
excluded atom of weight at least `1/6`.  If the circuit-plane weight is below
`1/6`, that atom is one of the three weak completions.  Naming it first gives
much sharper coefficients than the symmetric `2 tau^3` collar:

```
  (1-t_1)t_2t_3 >= 2 tau^3,
  (1-t_2)t_1t_3 >= tau/36,
  (1-t_3)t_1t_2 >= tau/36,
  2t_1t_2t_3     >= tau^2/3.
```

Thus only the residual between the two potentially light completions retains
the cubic loss.  Both residuals touching the quantitative heavy completion
are priced at first order in `tau`.
-/
import Gtz.Wave.CircuitThreeFanLorentzCollar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **THE ASYMMETRIC COEFFICIENT FLOORS.** -/
theorem threeWeight_lorentzCoefficient_floors_of_first_ge_sixth
    {tau tOne tTwo tThree : ℝ}
    (htau : 0 ≤ tau) (hOne : (1 / 6 : ℝ) ≤ tOne)
    (hTwo : tau ≤ tTwo) (hThree : tau ≤ tThree)
    (hsum : tOne + tTwo + tThree ≤ 1) :
    2 * tau ^ 3 ≤ (1 - tOne) * tTwo * tThree
      ∧ tau / 36 ≤ (1 - tTwo) * tOne * tThree
      ∧ tau / 36 ≤ (1 - tThree) * tOne * tTwo
      ∧ tau ^ 2 / 3 ≤ 2 * tOne * tTwo * tThree := by
  have hOneNonneg : 0 ≤ tOne := by linarith
  have hTwoNonneg : 0 ≤ tTwo := le_trans htau hTwo
  have hThreeNonneg : 0 ≤ tThree := le_trans htau hThree
  have htauSq : tau ^ 2 ≤ tTwo * tThree := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hTwo) (sub_nonneg.mpr hThree)]
  have hcoOne : 2 * tau ≤ 1 - tOne := by linarith
  have hcoTwo : (1 / 6 : ℝ) ≤ 1 - tTwo := by linarith
  have hcoThree : (1 / 6 : ℝ) ≤ 1 - tThree := by linarith
  have hfloorOne : 2 * tau ^ 3 ≤ (1 - tOne) * tTwo * tThree := by
    calc
      2 * tau ^ 3 = (2 * tau) * tau ^ 2 := by ring
      _ ≤ (1 - tOne) * tau ^ 2 :=
        mul_le_mul_of_nonneg_right hcoOne (sq_nonneg tau)
      _ ≤ (1 - tOne) * (tTwo * tThree) :=
        mul_le_mul_of_nonneg_left htauSq (by linarith)
      _ = (1 - tOne) * tTwo * tThree := by ring
  have hcoTwoOne : (1 / 36 : ℝ) ≤ (1 - tTwo) * tOne := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcoTwo) (sub_nonneg.mpr hOne)]
  have hcoThreeOne : (1 / 36 : ℝ) ≤ (1 - tThree) * tOne := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcoThree) (sub_nonneg.mpr hOne)]
  have hfloorTwo : tau / 36 ≤ (1 - tTwo) * tOne * tThree := by
    calc
      tau / 36 = (1 / 36 : ℝ) * tau := by ring
      _ ≤ ((1 - tTwo) * tOne) * tThree :=
        mul_le_mul hcoTwoOne hThree htau (by positivity)
      _ = (1 - tTwo) * tOne * tThree := rfl
  have hfloorThree : tau / 36 ≤ (1 - tThree) * tOne * tTwo := by
    calc
      tau / 36 = (1 / 36 : ℝ) * tau := by ring
      _ ≤ ((1 - tThree) * tOne) * tTwo :=
        mul_le_mul hcoThreeOne hTwo htau (by positivity)
      _ = (1 - tThree) * tOne * tTwo := rfl
  have hfloorProduct : tau ^ 2 / 3 ≤ 2 * tOne * tTwo * tThree := by
    calc
      tau ^ 2 / 3 = 2 * (1 / 6 : ℝ) * tau ^ 2 := by ring
      _ ≤ 2 * tOne * (tTwo * tThree) := by
        have htwo : (0 : ℝ) ≤ 2 := by norm_num
        have hfirst := mul_le_mul hOne htauSq (sq_nonneg tau) hOneNonneg
        nlinarith
      _ = 2 * tOne * tTwo * tThree := by ring
  exact ⟨hfloorOne, hfloorTwo, hfloorThree, hfloorProduct⟩

/-- **THE ASYMMETRIC FOUR-EXCESS COLLAR.** -/
theorem lorentzWeight_excess_caps_of_firstWeight_ge_sixth
    {tau tOne tTwo tThree qOneTwo qOneThree qTwoThree : ℝ}
    (htau : 0 ≤ tau) (hOne : (1 / 6 : ℝ) ≤ tOne)
    (hTwo : tau ≤ tTwo) (hThree : tau ≤ tThree)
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
    2 * tau ^ 3 * (qTwoThree ^ 2 - 1)
        ≤ 1 - (tOne + tTwo + tThree)
      ∧ (tau / 36) * (qOneThree ^ 2 - 1)
        ≤ 1 - (tOne + tTwo + tThree)
      ∧ (tau / 36) * (qOneTwo ^ 2 - 1)
        ≤ 1 - (tOne + tTwo + tThree)
      ∧ (tau ^ 2 / 3) * (-(qOneTwo * qOneThree * qTwoThree) - 1)
        ≤ 1 - (tOne + tTwo + tThree) := by
  obtain ⟨hcoeffOne, hcoeffTwo, hcoeffThree, hcoeffProduct⟩ :=
    threeWeight_lorentzCoefficient_floors_of_first_ge_sixth
      htau hOne hTwo hThree hsum
  have hcoOne : 0 ≤ 1 - tOne := by linarith
  have hcoTwo : 0 ≤ 1 - tTwo := by linarith
  have hcoThree : 0 ≤ 1 - tThree := by linarith
  have htOne : 0 ≤ tOne := by linarith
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
  have hOneRaw : (1 - tOne) * tTwo * tThree * (qTwoThree ^ 2 - 1)
      ≤ 1 - (tOne + tTwo + tThree) := by nlinarith [hidentity]
  have hTwoRaw : (1 - tTwo) * tOne * tThree * (qOneThree ^ 2 - 1)
      ≤ 1 - (tOne + tTwo + tThree) := by nlinarith [hidentity]
  have hThreeRaw : (1 - tThree) * tOne * tTwo * (qOneTwo ^ 2 - 1)
      ≤ 1 - (tOne + tTwo + tThree) := by nlinarith [hidentity]
  have hProductRaw : 2 * tOne * tTwo * tThree
      * (-(qOneTwo * qOneThree * qTwoThree) - 1)
      ≤ 1 - (tOne + tTwo + tThree) := by nlinarith [hidentity]
  exact ⟨
    le_trans (mul_le_mul_of_nonneg_right hcoeffOne hqTwoThree) hOneRaw,
    le_trans (mul_le_mul_of_nonneg_right hcoeffTwo hqOneThree) hTwoRaw,
    le_trans (mul_le_mul_of_nonneg_right hcoeffThree hqOneTwo) hThreeRaw,
    le_trans (mul_le_mul_of_nonneg_right hcoeffProduct hproduct) hProductRaw⟩

/-! ## The actual heavy-completion circuit collar -/

/-- **A `1/6` COMPLETION IMPROVES TWO MERGE RESIDUALS TO FIRST ORDER.** -/
theorem circuitPlane_lorentzExcess_caps_of_firstCompletion_ge_sixth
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
    (hweightOne : (1 / 6 : ℝ) ≤ D.weight completionOne)
    (hweightTwo : tau ≤ D.weight completionTwo)
    (hweightThree : tau ≤ D.weight completionThree) :
    let pairGap := subsetSum D {first, second} - 1
    let qOneTwo := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)
    let qOneThree := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
    let qTwoThree := D.atom completionTwo ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
    2 * tau ^ 3 * (qTwoThree ^ 2 - 1)
        ≤ D.weight first + D.weight second + D.weight circuit
      ∧ (tau / 36) * (qOneThree ^ 2 - 1)
        ≤ D.weight first + D.weight second + D.weight circuit
      ∧ (tau / 36) * (qOneTwo ^ 2 - 1)
        ≤ D.weight first + D.weight second + D.weight circuit
      ∧ (tau ^ 2 / 3) * (-(qOneTwo * qOneThree * qTwoThree) - 1)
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
      + D.weight completionThree ≤ 1 := by linarith
  have hqOneTwo : 0 ≤ qOneTwo ^ 2 - 1 := by
    have hterm := hterms.2.2.1
    have hco : 0 < 1 - D.weight completionThree := by
      linarith [weight_lt_one D (by norm_num) completionThree]
    have hcoeff : 0 < (1 - D.weight completionThree)
        * D.weight completionOne * D.weight completionTwo :=
      mul_pos (mul_pos hco (D.weight_pos completionOne)) (D.weight_pos completionTwo)
    by_contra hneg
    linarith [mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hneg)]
  have hqOneThree : 0 ≤ qOneThree ^ 2 - 1 := by
    have hterm := hterms.2.1
    have hco : 0 < 1 - D.weight completionTwo := by
      linarith [weight_lt_one D (by norm_num) completionTwo]
    have hcoeff : 0 < (1 - D.weight completionTwo)
        * D.weight completionOne * D.weight completionThree :=
      mul_pos (mul_pos hco (D.weight_pos completionOne)) (D.weight_pos completionThree)
    by_contra hneg
    linarith [mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hneg)]
  have hqTwoThree : 0 ≤ qTwoThree ^ 2 - 1 := by
    have hterm := hterms.1
    have hco : 0 < 1 - D.weight completionOne := by
      linarith [weight_lt_one D (by norm_num) completionOne]
    have hcoeff : 0 < (1 - D.weight completionOne)
        * D.weight completionTwo * D.weight completionThree :=
      mul_pos (mul_pos hco (D.weight_pos completionTwo)) (D.weight_pos completionThree)
    by_contra hneg
    linarith [mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hneg)]
  have hproduct : 0 ≤ -(qOneTwo * qOneThree * qTwoThree) - 1 := by
    have hterm := hterms.2.2.2
    have hcoeff : 0 < 2 * D.weight completionOne * D.weight completionTwo
        * D.weight completionThree :=
      mul_pos (mul_pos (mul_pos (by norm_num) (D.weight_pos completionOne))
        (D.weight_pos completionTwo)) (D.weight_pos completionThree)
    by_contra hneg
    linarith [mul_neg_of_pos_of_neg hcoeff (lt_of_not_ge hneg)]
  have hcaps := lorentzWeight_excess_caps_of_firstWeight_ge_sixth
    htau hweightOne hweightTwo hweightThree hsum hqOneTwo hqOneThree
      hqTwoThree hproduct (by rw [hmissing]; exact hidentity)
  rw [hmissing] at hcaps
  exact hcaps

end Gtz
