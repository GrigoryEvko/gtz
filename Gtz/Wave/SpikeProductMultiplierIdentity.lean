/-
# The product-multiplier spike pairing

The class cross-moment vector lies on the one-dimensional kernel of the
three-line Gram.  Write its squared amplitude as `amplitude`.  Then

```
  m_i m_j = -2 amplitude T_i T_j c_ij.
```

In the weight-product KKT multiplier, the three cross corrections collapse
to `2 * amplitude`.  Since the spike energy is `1-sigma`, the whole weighted
Schur numerator is

```
  1 - sigma + 2 * amplitude.
```

Thus positivity of the product certificate is the single scalar inequality
`amplitude < sigma - 1/2`.
-/
import Gtz.Wave.ClassPairProductTransportation
import Gtz.Wave.RankTwoClassPairMultiplier

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The cyclic cross correction in the product-multiplier Schur numerator. -/
noncomputable def spikeProductCrossCorrection
    (firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      pairFirstSecond pairFirstThird pairSecondThird
      firstMoment secondMoment thirdMoment : ℝ) : ℝ :=
  -(thirdWeight * pairFirstSecond * firstMoment * secondMoment
      / (firstWeight * secondWeight * firstExcess * secondExcess)
    + secondWeight * pairFirstThird * firstMoment * thirdMoment
      / (firstWeight * thirdWeight * firstExcess * thirdExcess)
    + firstWeight * pairSecondThird * secondMoment * thirdMoment
      / (secondWeight * thirdWeight * secondExcess * thirdExcess))

/-- **THE THREE CROSS TERMS ARE TWICE THE KERNEL AMPLITUDE.** -/
theorem spikeProductCrossCorrection_eq_two_mul_amplitude
    {firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      pairFirstSecond pairFirstThird pairSecondThird
      firstMoment secondMoment thirdMoment amplitude : ℝ}
    (hfirstWeight : 0 < firstWeight) (hsecondWeight : 0 < secondWeight)
    (hthirdWeight : 0 < thirdWeight)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hweightSum : firstWeight + secondWeight + thirdWeight = 1)
    (hfirstSecondSq : pairFirstSecond ^ 2 = firstExcess * secondExcess)
    (hfirstThirdSq : pairFirstThird ^ 2 = firstExcess * thirdExcess)
    (hsecondThirdSq : pairSecondThird ^ 2 = secondExcess * thirdExcess)
    (hmomentFirstSecond : firstMoment * secondMoment
      = -2 * amplitude * firstWeight * secondWeight * pairFirstSecond)
    (hmomentFirstThird : firstMoment * thirdMoment
      = -2 * amplitude * firstWeight * thirdWeight * pairFirstThird)
    (hmomentSecondThird : secondMoment * thirdMoment
      = -2 * amplitude * secondWeight * thirdWeight * pairSecondThird) :
    spikeProductCrossCorrection firstWeight secondWeight thirdWeight
      firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird firstMoment secondMoment thirdMoment = 2 * amplitude := by
  have ht1 : firstWeight ≠ 0 := ne_of_gt hfirstWeight
  have ht2 : secondWeight ≠ 0 := ne_of_gt hsecondWeight
  have ht3 : thirdWeight ≠ 0 := ne_of_gt hthirdWeight
  have he1 : firstExcess ≠ 0 := ne_of_gt hfirstExcess
  have he2 : secondExcess ≠ 0 := ne_of_gt hsecondExcess
  have he3 : thirdExcess ≠ 0 := ne_of_gt hthirdExcess
  have hreplaceFirstSecond : thirdWeight * pairFirstSecond
      * firstMoment * secondMoment
        = thirdWeight * pairFirstSecond
          * (-2 * amplitude * firstWeight * secondWeight * pairFirstSecond) := by
    calc
      thirdWeight * pairFirstSecond * firstMoment * secondMoment
          = thirdWeight * pairFirstSecond * (firstMoment * secondMoment) := by ring
      _ = _ := by rw [hmomentFirstSecond]
  have hreplaceFirstThird : secondWeight * pairFirstThird
      * firstMoment * thirdMoment
        = secondWeight * pairFirstThird
          * (-2 * amplitude * firstWeight * thirdWeight * pairFirstThird) := by
    calc
      secondWeight * pairFirstThird * firstMoment * thirdMoment
          = secondWeight * pairFirstThird * (firstMoment * thirdMoment) := by ring
      _ = _ := by rw [hmomentFirstThird]
  have hreplaceSecondThird : firstWeight * pairSecondThird
      * secondMoment * thirdMoment
        = firstWeight * pairSecondThird
          * (-2 * amplitude * secondWeight * thirdWeight * pairSecondThird) := by
    calc
      firstWeight * pairSecondThird * secondMoment * thirdMoment
          = firstWeight * pairSecondThird * (secondMoment * thirdMoment) := by ring
      _ = _ := by rw [hmomentSecondThird]
  rw [spikeProductCrossCorrection, hreplaceFirstSecond, hreplaceFirstThird,
    hreplaceSecondThird]
  field_simp [ht1, ht2, ht3, he1, he2, he3]
  rw [hfirstSecondSq, hfirstThirdSq, hsecondThirdSq]
  linear_combination
    amplitude * firstExcess * secondExcess * thirdExcess * hweightSum

/-- The whole product-multiplier numerator: class energies plus the cross
correction. -/
noncomputable def spikeProductCrossCost
    (firstEnergy secondEnergy thirdEnergy firstWeight secondWeight thirdWeight
      firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird firstMoment secondMoment thirdMoment : ℝ) : ℝ :=
  firstEnergy + secondEnergy + thirdEnergy
    + spikeProductCrossCorrection firstWeight secondWeight thirdWeight
      firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird firstMoment secondMoment thirdMoment

/-- **THE PRODUCT COST IS `1-sigma+2 amplitude`.** -/
theorem spikeProductCrossCost_eq_one_sub_sigma_add_two_mul_amplitude
    {firstEnergy secondEnergy thirdEnergy firstWeight secondWeight thirdWeight
      firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird firstMoment secondMoment thirdMoment amplitude sigma : ℝ}
    (henergy : firstEnergy + secondEnergy + thirdEnergy = 1 - sigma)
    (hcorrection : spikeProductCrossCorrection firstWeight secondWeight thirdWeight
      firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird firstMoment secondMoment thirdMoment = 2 * amplitude) :
    spikeProductCrossCost firstEnergy secondEnergy thirdEnergy
      firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      pairFirstSecond pairFirstThird pairSecondThird firstMoment secondMoment
      thirdMoment = 1 - sigma + 2 * amplitude := by
  rw [spikeProductCrossCost, hcorrection, henergy]

/-- The amplitude bound is exactly what makes the product certificate fire. -/
theorem spikeProductCrossCost_lt_sigma_of_amplitude_lt
    {cost amplitude sigma : ℝ}
    (hcost : cost = 1 - sigma + 2 * amplitude)
    (hamplitude : amplitude < sigma - 1 / 2) :
    cost < sigma := by
  rw [hcost]
  linarith

end Gtz
