/-
# The common amplitude of the spike class moments

At the `(2,2,1)` spike shadow, the three class cross moments satisfy the
rank-two Gram-kernel equations.  The class leverage laws and the oriented
rank-two Gram identities force those moments onto one normalized Cramer ray.

This module removes the three product assumptions from
`SpikeProductMultiplierIdentity`: there is one nonnegative scalar `amplitude`
such that

```
  m_i^2   = amplitude * T_i * (1 - T_i),
  m_i m_j = -2 * amplitude * T_i * T_j * c_ij.
```

Thus the only inequality left in the product-certificate lane is the actual
physical bound `amplitude < sigma - 1/2`.
-/
import Gtz.Wave.SpikeProductMultiplierIdentity
import Gtz.Wave.RankTwoClassForceCompatibility

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- Eliminating the third class from two Gram-kernel rows gives the
weight-cleared moment ratio for the first two classes. -/
theorem rankTwoClass_kernelMoment_pair_ratio
    {firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird firstMoment secondMoment thirdMoment : ℝ}
    (hfirstExcess : 0 < firstExcess) (_hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hexcess : 4 * firstExcess * secondExcess * thirdExcess
      = firstExcess + secondExcess + thirdExcess + 1)
    (hfirstSecondSq : pairFirstSecond ^ 2 = firstExcess * secondExcess)
    (hfirstThirdSq : pairFirstThird ^ 2 = firstExcess * thirdExcess)
    (hthirdPairProduct : pairFirstThird * pairSecondThird
      = -(thirdExcess * pairFirstSecond))
    (hkernelFirst : (firstExcess + 1) * firstMoment
      + pairFirstSecond * secondMoment + pairFirstThird * thirdMoment = 0)
    (hkernelThird : pairFirstThird * firstMoment
      + pairSecondThird * secondMoment + (thirdExcess + 1) * thirdMoment = 0) :
    pairFirstSecond * (2 * firstExcess + 1) * firstMoment
        + firstExcess * (2 * secondExcess + 1) * secondMoment = 0 := by
  have heliminateRaw :
      ((thirdExcess + 1) * (firstExcess + 1) - pairFirstThird ^ 2) * firstMoment
        + ((thirdExcess + 1) * pairFirstSecond
            - pairFirstThird * pairSecondThird) * secondMoment = 0 := by
    linear_combination
      (thirdExcess + 1) * hkernelFirst - pairFirstThird * hkernelThird
  rw [hfirstThirdSq, hthirdPairProduct] at heliminateRaw
  have heliminate : (firstExcess + thirdExcess + 1) * firstMoment
      + pairFirstSecond * (2 * thirdExcess + 1) * secondMoment = 0 := by
    nlinarith [heliminateRaw]
  have hcoefficient : secondExcess * (2 * firstExcess + 1)
        * (2 * thirdExcess + 1)
      = (2 * secondExcess + 1) * (firstExcess + thirdExcess + 1) := by
    nlinarith [hexcess]
  have hfactor : (firstExcess + thirdExcess + 1)
      * (pairFirstSecond * (2 * firstExcess + 1) * firstMoment
        + firstExcess * (2 * secondExcess + 1) * secondMoment) = 0 := by
    linear_combination
      pairFirstSecond * (2 * firstExcess + 1) * heliminate
        - (2 * firstExcess + 1) * (2 * thirdExcess + 1) * secondMoment
            * hfirstSecondSq
        - firstExcess * secondMoment * hcoefficient
  have hfactorNe : firstExcess + thirdExcess + 1 ≠ 0 := by
    nlinarith
  exact (mul_eq_zero.mp hfactor).resolve_left hfactorNe

/-- The three cyclic moment ratios follow from the oriented rank-two Gram
product. -/
theorem rankTwoClass_kernelMoment_ratios
    {firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird firstMoment secondMoment thirdMoment : ℝ}
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hexcess : 4 * firstExcess * secondExcess * thirdExcess
      = firstExcess + secondExcess + thirdExcess + 1)
    (hfirstSecondSq : pairFirstSecond ^ 2 = firstExcess * secondExcess)
    (hfirstThirdSq : pairFirstThird ^ 2 = firstExcess * thirdExcess)
    (hsecondThirdSq : pairSecondThird ^ 2 = secondExcess * thirdExcess)
    (hpairProduct : pairFirstSecond * pairFirstThird * pairSecondThird
      = -(firstExcess * secondExcess * thirdExcess))
    (hkernelFirst : (firstExcess + 1) * firstMoment
      + pairFirstSecond * secondMoment + pairFirstThird * thirdMoment = 0)
    (hkernelSecond : pairFirstSecond * firstMoment
      + (secondExcess + 1) * secondMoment + pairSecondThird * thirdMoment = 0)
    (hkernelThird : pairFirstThird * firstMoment
      + pairSecondThird * secondMoment + (thirdExcess + 1) * thirdMoment = 0) :
    pairFirstSecond * (2 * firstExcess + 1) * firstMoment
          + firstExcess * (2 * secondExcess + 1) * secondMoment = 0
      ∧ pairFirstThird * (2 * firstExcess + 1) * firstMoment
          + firstExcess * (2 * thirdExcess + 1) * thirdMoment = 0
      ∧ pairSecondThird * (2 * secondExcess + 1) * secondMoment
          + secondExcess * (2 * thirdExcess + 1) * thirdMoment = 0 := by
  have hthirdPairProduct := rankTwoClass_pairing_pair_product
    hfirstExcess hsecondExcess hfirstSecondSq hpairProduct
  have hsecondPairProduct : pairFirstSecond * pairSecondThird
      = -(secondExcess * pairFirstThird) := by
    have hproductReordered : pairFirstThird * pairFirstSecond * pairSecondThird
        = -(firstExcess * thirdExcess * secondExcess) := by
      nlinarith [hpairProduct]
    exact rankTwoClass_pairing_pair_product
      hfirstExcess hthirdExcess hfirstThirdSq hproductReordered
  have hfirstPairProduct : pairFirstSecond * pairFirstThird
      = -(firstExcess * pairSecondThird) := by
    have hproductReordered : pairSecondThird * pairFirstSecond * pairFirstThird
        = -(secondExcess * thirdExcess * firstExcess) := by
      nlinarith [hpairProduct]
    exact rankTwoClass_pairing_pair_product
      hsecondExcess hthirdExcess hsecondThirdSq hproductReordered
  have hkernelFirstForFirstThird : (firstExcess + 1) * firstMoment
      + pairFirstThird * thirdMoment + pairFirstSecond * secondMoment = 0 := by
    linarith [hkernelFirst]
  have hkernelSecondAsThird : pairFirstSecond * firstMoment
      + pairSecondThird * thirdMoment + (secondExcess + 1) * secondMoment = 0 := by
    linarith [hkernelSecond]
  have hkernelSecondForSecondThird : (secondExcess + 1) * secondMoment
      + pairSecondThird * thirdMoment + pairFirstSecond * firstMoment = 0 := by
    linarith [hkernelSecond]
  have hkernelFirstAsThird : pairFirstSecond * secondMoment
      + pairFirstThird * thirdMoment + (firstExcess + 1) * firstMoment = 0 := by
    linarith [hkernelFirst]
  constructor
  · exact rankTwoClass_kernelMoment_pair_ratio
      hfirstExcess hsecondExcess hthirdExcess hexcess hfirstSecondSq
      hfirstThirdSq hthirdPairProduct hkernelFirst hkernelThird
  constructor
  · exact rankTwoClass_kernelMoment_pair_ratio
      hfirstExcess hthirdExcess hsecondExcess (by nlinarith [hexcess])
      hfirstThirdSq hfirstSecondSq hsecondPairProduct
      hkernelFirstForFirstThird hkernelSecondAsThird
  · exact rankTwoClass_kernelMoment_pair_ratio
      hsecondExcess hthirdExcess hfirstExcess (by nlinarith [hexcess])
      hsecondThirdSq (by nlinarith [hfirstSecondSq]) hfirstPairProduct
      hkernelSecondForSecondThird hkernelFirstAsThird

/-- One cleared moment ratio transports a normalized squared amplitude from
one class to the other and fixes their signed product. -/
theorem rankTwoClass_momentPair_of_amplitude
    {firstWeight secondWeight firstExcess secondExcess pairing
      firstMoment secondMoment amplitude : ℝ}
    (hfirstWeight : 0 < firstWeight) (_hsecondWeight : 0 < secondWeight)
    (hfirstExcess : 0 < firstExcess) (_hsecondExcess : 0 < secondExcess)
    (hfirstClass : (2 * firstExcess + 1) * firstWeight = 1)
    (hsecondClass : (2 * secondExcess + 1) * secondWeight = 1)
    (hpairingSq : pairing ^ 2 = firstExcess * secondExcess)
    (hratio : pairing * (2 * firstExcess + 1) * firstMoment
      + firstExcess * (2 * secondExcess + 1) * secondMoment = 0)
    (hfirstAmplitude : firstMoment ^ 2
      = amplitude * firstWeight * (1 - firstWeight)) :
    firstMoment * secondMoment
        = -2 * amplitude * firstWeight * secondWeight * pairing
      ∧ secondMoment ^ 2
        = amplitude * secondWeight * (1 - secondWeight) := by
  have hfirstScaled : 1 - firstWeight = 2 * firstExcess * firstWeight := by
    nlinarith [hfirstClass]
  have hsecondScaled : 1 - secondWeight = 2 * secondExcess * secondWeight := by
    nlinarith [hsecondClass]
  have hratioWeighted : pairing * secondWeight * firstMoment
      + firstExcess * firstWeight * secondMoment = 0 := by
    linear_combination firstWeight * secondWeight * hratio
      - pairing * secondWeight * firstMoment * hfirstClass
      - firstExcess * firstWeight * secondMoment * hsecondClass
  have hfirstMomentSq : firstMoment ^ 2
      = 2 * amplitude * firstExcess * firstWeight ^ 2 := by
    rw [hfirstAmplitude, hfirstScaled]
    ring
  have hmomentProductEq : pairing * secondWeight * firstMoment ^ 2
      + firstExcess * firstWeight * (firstMoment * secondMoment) = 0 := by
    linear_combination firstMoment * hratioWeighted
  have hproductFactor : firstExcess * firstWeight
      * (firstMoment * secondMoment
        + 2 * amplitude * firstWeight * secondWeight * pairing) = 0 := by
    calc
      firstExcess * firstWeight
          * (firstMoment * secondMoment
            + 2 * amplitude * firstWeight * secondWeight * pairing)
          = firstExcess * firstWeight * (firstMoment * secondMoment)
            + pairing * secondWeight
                * (2 * amplitude * firstExcess * firstWeight ^ 2) := by ring
      _ = firstExcess * firstWeight * (firstMoment * secondMoment)
            + pairing * secondWeight * firstMoment ^ 2 := by rw [hfirstMomentSq]
      _ = 0 := by linarith [hmomentProductEq]
  have hfactorNe : firstExcess * firstWeight ≠ 0 :=
    mul_ne_zero (ne_of_gt hfirstExcess) (ne_of_gt hfirstWeight)
  have hproductZero := (mul_eq_zero.mp hproductFactor).resolve_left hfactorNe
  have hmomentProduct : firstMoment * secondMoment
      = -2 * amplitude * firstWeight * secondWeight * pairing := by
    linarith
  have hsecondMomentEq : pairing * secondWeight * (firstMoment * secondMoment)
      + firstExcess * firstWeight * secondMoment ^ 2 = 0 := by
    linear_combination secondMoment * hratioWeighted
  have hsecondFactor : firstExcess * firstWeight
      * (secondMoment ^ 2 - 2 * amplitude * secondExcess * secondWeight ^ 2) = 0 := by
    calc
      firstExcess * firstWeight
          * (secondMoment ^ 2 - 2 * amplitude * secondExcess * secondWeight ^ 2)
          = firstExcess * firstWeight * secondMoment ^ 2
            + pairing * secondWeight
                * (-2 * amplitude * firstWeight * secondWeight * pairing) := by
                  linear_combination
                    2 * amplitude * firstWeight * secondWeight ^ 2 * hpairingSq
      _ = firstExcess * firstWeight * secondMoment ^ 2
            + pairing * secondWeight * (firstMoment * secondMoment) := by
                  rw [hmomentProduct]
      _ = 0 := by linarith [hsecondMomentEq]
  have hsecondZero := (mul_eq_zero.mp hsecondFactor).resolve_left hfactorNe
  constructor
  · exact hmomentProduct
  · rw [hsecondScaled]
    nlinarith [hsecondZero]

/-- The normalized squared amplitude, using the first class as a harmless
coordinate choice. -/
noncomputable def spikeClassMomentAmplitude
    (firstWeight firstMoment : ℝ) : ℝ :=
  firstMoment ^ 2 / (firstWeight * (1 - firstWeight))

/-- **THE CROSS-PARSEVAL MOMENTS HAVE ONE COMMON AMPLITUDE.** -/
theorem exists_spikeClassMomentAmplitude
    {firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      pairFirstSecond pairFirstThird pairSecondThird
      firstMoment secondMoment thirdMoment : ℝ}
    (hfirstWeight : 0 < firstWeight) (hsecondWeight : 0 < secondWeight)
    (hthirdWeight : 0 < thirdWeight)
    (hweightSum : firstWeight + secondWeight + thirdWeight = 1)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hfirstClass : (2 * firstExcess + 1) * firstWeight = 1)
    (hsecondClass : (2 * secondExcess + 1) * secondWeight = 1)
    (hthirdClass : (2 * thirdExcess + 1) * thirdWeight = 1)
    (hfirstSecondSq : pairFirstSecond ^ 2 = firstExcess * secondExcess)
    (hfirstThirdSq : pairFirstThird ^ 2 = firstExcess * thirdExcess)
    (hsecondThirdSq : pairSecondThird ^ 2 = secondExcess * thirdExcess)
    (hgramDet : (firstExcess + 1) * (secondExcess + 1) * (thirdExcess + 1)
        + 2 * pairFirstSecond * pairFirstThird * pairSecondThird
        - (firstExcess + 1) * pairSecondThird ^ 2
        - (secondExcess + 1) * pairFirstThird ^ 2
        - (thirdExcess + 1) * pairFirstSecond ^ 2 = 0)
    (hkernelFirst : (firstExcess + 1) * firstMoment
      + pairFirstSecond * secondMoment + pairFirstThird * thirdMoment = 0)
    (hkernelSecond : pairFirstSecond * firstMoment
      + (secondExcess + 1) * secondMoment + pairSecondThird * thirdMoment = 0)
    (hkernelThird : pairFirstThird * firstMoment
      + pairSecondThird * secondMoment + (thirdExcess + 1) * thirdMoment = 0) :
    ∃ amplitude : ℝ,
      0 ≤ amplitude
        ∧ firstMoment ^ 2 = amplitude * firstWeight * (1 - firstWeight)
        ∧ secondMoment ^ 2 = amplitude * secondWeight * (1 - secondWeight)
        ∧ thirdMoment ^ 2 = amplitude * thirdWeight * (1 - thirdWeight)
        ∧ firstMoment * secondMoment
            = -2 * amplitude * firstWeight * secondWeight * pairFirstSecond
        ∧ firstMoment * thirdMoment
            = -2 * amplitude * firstWeight * thirdWeight * pairFirstThird
        ∧ secondMoment * thirdMoment
            = -2 * amplitude * secondWeight * thirdWeight * pairSecondThird := by
  have hfirstLt : firstWeight < 1 := by linarith
  have hsecondLt : secondWeight < 1 := by linarith
  have hthirdLt : thirdWeight < 1 := by linarith
  have hfirstDenom : 0 < firstWeight * (1 - firstWeight) :=
    mul_pos hfirstWeight (sub_pos.mpr hfirstLt)
  have hexcess := rankTwoClass_excess_relation hfirstExcess hsecondExcess
    hthirdExcess hfirstClass hsecondClass hthirdClass hweightSum
  have hpairProduct := rankTwoClass_pairing_product hexcess hfirstSecondSq
    hfirstThirdSq hsecondThirdSq hgramDet
  have hratios := rankTwoClass_kernelMoment_ratios hfirstExcess hsecondExcess
    hthirdExcess hexcess hfirstSecondSq hfirstThirdSq hsecondThirdSq
    hpairProduct hkernelFirst hkernelSecond hkernelThird
  rcases hratios with ⟨hratioFirstSecond, hratioFirstThird, hratioSecondThird⟩
  let amplitude := spikeClassMomentAmplitude firstWeight firstMoment
  have hamplitudeNonneg : 0 ≤ amplitude := by
    exact div_nonneg (sq_nonneg firstMoment) hfirstDenom.le
  have hfirstAmplitude : firstMoment ^ 2
      = amplitude * firstWeight * (1 - firstWeight) := by
    dsimp only [amplitude, spikeClassMomentAmplitude]
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hfirstDenom)]
  have hfirstSecond := rankTwoClass_momentPair_of_amplitude
    hfirstWeight hsecondWeight hfirstExcess hsecondExcess hfirstClass
    hsecondClass hfirstSecondSq hratioFirstSecond hfirstAmplitude
  have hfirstThird := rankTwoClass_momentPair_of_amplitude
    hfirstWeight hthirdWeight hfirstExcess hthirdExcess hfirstClass
    hthirdClass hfirstThirdSq hratioFirstThird hfirstAmplitude
  rcases hfirstSecond with ⟨hmomentFirstSecond, hsecondAmplitude⟩
  rcases hfirstThird with ⟨hmomentFirstThird, hthirdAmplitude⟩
  have hsecondThird := rankTwoClass_momentPair_of_amplitude
    hsecondWeight hthirdWeight hsecondExcess hthirdExcess hsecondClass
    hthirdClass hsecondThirdSq hratioSecondThird hsecondAmplitude
  rcases hsecondThird with ⟨hmomentSecondThird, _⟩
  exact ⟨amplitude, hamplitudeNonneg, hfirstAmplitude, hsecondAmplitude,
    hthirdAmplitude, hmomentFirstSecond, hmomentFirstThird, hmomentSecondThird⟩

end Gtz
