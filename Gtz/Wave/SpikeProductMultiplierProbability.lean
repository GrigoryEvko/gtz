/-
# The individual product multiplier is a probability distribution

The classified spike boundary has three cross-class multiplier blocks.  A
class-pair mass is distributed to individual labels by the product of their
within-class weights.  This module proves, without coordinates or tangent
hypotheses, that all individual coefficients are strictly positive and that
their total mass is one.

The last two lemmas record the exact cost/slope dictionary used by the finite
wedge: for any probability multiplier and positive share, the weighted mean
of the resolution slopes `1 - cost/share` is positive whenever the weighted
cost is below the share.
-/
import Gtz.Wave.SpikeProductTangentAnnihilation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Finset

/-- The individual coefficient obtained by product-splitting one class-pair
multiplier block. -/
noncomputable def productClassPairCoefficient
    {firstLabel secondLabel : Type*}
    (blockMass firstTotal secondTotal : ℝ)
    (firstWeight : firstLabel → ℝ) (secondWeight : secondLabel → ℝ)
    (firstIndex : firstLabel) (secondIndex : secondLabel) : ℝ :=
  blockMass * firstWeight firstIndex * secondWeight secondIndex
    / (firstTotal * secondTotal)

/-- Every coefficient of a positive product block is strictly positive. -/
theorem productClassPairCoefficient_pos
    {firstLabel secondLabel : Type*}
    {blockMass firstTotal secondTotal : ℝ}
    {firstWeight : firstLabel → ℝ} {secondWeight : secondLabel → ℝ}
    (hblock : 0 < blockMass) (hfirstTotal : 0 < firstTotal)
    (hsecondTotal : 0 < secondTotal)
    (hfirstWeight : ∀ i, 0 < firstWeight i)
    (hsecondWeight : ∀ j, 0 < secondWeight j)
    (i : firstLabel) (j : secondLabel) :
    0 < productClassPairCoefficient blockMass firstTotal secondTotal
      firstWeight secondWeight i j := by
  rw [productClassPairCoefficient]
  exact div_pos (mul_pos (mul_pos hblock (hfirstWeight i)) (hsecondWeight j))
    (mul_pos hfirstTotal hsecondTotal)

/-- Product splitting preserves the total mass of one block. -/
theorem sum_productClassPairCoefficient
    {firstLabel secondLabel : Type*} [Fintype firstLabel] [Fintype secondLabel]
    {blockMass firstTotal secondTotal : ℝ}
    (firstWeight : firstLabel → ℝ) (secondWeight : secondLabel → ℝ)
    (hfirstSum : ∑ i, firstWeight i = firstTotal)
    (hsecondSum : ∑ j, secondWeight j = secondTotal)
    (hfirstNe : firstTotal ≠ 0) (hsecondNe : secondTotal ≠ 0) :
    ∑ i, ∑ j, productClassPairCoefficient blockMass firstTotal secondTotal
      firstWeight secondWeight i j = blockMass := by
  calc
    ∑ i, ∑ j, productClassPairCoefficient blockMass firstTotal secondTotal
          firstWeight secondWeight i j
        = ∑ i, ∑ j, (blockMass / (firstTotal * secondTotal))
            * (firstWeight i * secondWeight j) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              rw [productClassPairCoefficient]
              ring
    _ = (blockMass / (firstTotal * secondTotal)) *
          (∑ i, ∑ j, firstWeight i * secondWeight j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
    _ = (blockMass / (firstTotal * secondTotal)) *
          ((∑ i, firstWeight i) * ∑ j, secondWeight j) := by
            rw [Finset.sum_mul_sum]
    _ = blockMass := by
          rw [hfirstSum, hsecondSum]
          field_simp [hfirstNe, hsecondNe]

/-- **THE THREE INDIVIDUAL PRODUCT BLOCKS FORM A STRICT PROBABILITY
DISTRIBUTION.** -/
theorem productSpikeMultiplier_probability
    {firstLabel secondLabel thirdLabel : Type*}
    [Fintype firstLabel] [Fintype secondLabel] [Fintype thirdLabel]
    (firstLabelWeight : firstLabel → ℝ)
    (secondLabelWeight : secondLabel → ℝ)
    (thirdLabelWeight : thirdLabel → ℝ)
    (firstWeight secondWeight thirdWeight : ℝ)
    (hfirstLabelWeight : ∑ i, firstLabelWeight i = firstWeight)
    (hsecondLabelWeight : ∑ i, secondLabelWeight i = secondWeight)
    (hthirdLabelWeight : ∑ i, thirdLabelWeight i = thirdWeight)
    (hfirstLabelPos : ∀ i, 0 < firstLabelWeight i)
    (hsecondLabelPos : ∀ i, 0 < secondLabelWeight i)
    (hthirdLabelPos : ∀ i, 0 < thirdLabelWeight i)
    (hfirstWeight : 0 < firstWeight) (hsecondWeight : 0 < secondWeight)
    (hthirdWeight : 0 < thirdWeight)
    (hweightSum : firstWeight + secondWeight + thirdWeight = 1) :
    (∀ i j, 0 < productClassPairCoefficient
        (rankTwoClassPairMultiplier firstWeight secondWeight thirdWeight)
        firstWeight secondWeight firstLabelWeight secondLabelWeight i j)
      ∧ (∀ i k, 0 < productClassPairCoefficient
        (rankTwoClassPairMultiplier firstWeight thirdWeight secondWeight)
        firstWeight thirdWeight firstLabelWeight thirdLabelWeight i k)
      ∧ (∀ j k, 0 < productClassPairCoefficient
        (rankTwoClassPairMultiplier secondWeight thirdWeight firstWeight)
        secondWeight thirdWeight secondLabelWeight thirdLabelWeight j k)
      ∧ (∑ i, ∑ j, productClassPairCoefficient
            (rankTwoClassPairMultiplier firstWeight secondWeight thirdWeight)
            firstWeight secondWeight firstLabelWeight secondLabelWeight i j)
        + (∑ i, ∑ k, productClassPairCoefficient
            (rankTwoClassPairMultiplier firstWeight thirdWeight secondWeight)
            firstWeight thirdWeight firstLabelWeight thirdLabelWeight i k)
        + (∑ j, ∑ k, productClassPairCoefficient
            (rankTwoClassPairMultiplier secondWeight thirdWeight firstWeight)
            secondWeight thirdWeight secondLabelWeight thirdLabelWeight j k) = 1 := by
  have hfirstNe : firstWeight ≠ 0 := ne_of_gt hfirstWeight
  have hsecondNe : secondWeight ≠ 0 := ne_of_gt hsecondWeight
  have hthirdNe : thirdWeight ≠ 0 := ne_of_gt hthirdWeight
  have hmass12 : 0 < rankTwoClassPairMultiplier
      firstWeight secondWeight thirdWeight :=
    rankTwoClassPairMultiplier_pos hfirstWeight hsecondWeight hthirdWeight hweightSum
  have hmass13 : 0 < rankTwoClassPairMultiplier
      firstWeight thirdWeight secondWeight :=
    rankTwoClassPairMultiplier_pos hfirstWeight hthirdWeight hsecondWeight (by linarith)
  have hmass23 : 0 < rankTwoClassPairMultiplier
      secondWeight thirdWeight firstWeight :=
    rankTwoClassPairMultiplier_pos hsecondWeight hthirdWeight hfirstWeight (by linarith)
  refine ⟨fun i j => productClassPairCoefficient_pos hmass12 hfirstWeight
      hsecondWeight hfirstLabelPos hsecondLabelPos i j,
    fun i k => productClassPairCoefficient_pos hmass13 hfirstWeight
      hthirdWeight hfirstLabelPos hthirdLabelPos i k,
    fun j k => productClassPairCoefficient_pos hmass23 hsecondWeight
      hthirdWeight hsecondLabelPos hthirdLabelPos j k, ?_⟩
  rw [sum_productClassPairCoefficient firstLabelWeight secondLabelWeight
      hfirstLabelWeight hsecondLabelWeight hfirstNe hsecondNe,
    sum_productClassPairCoefficient firstLabelWeight thirdLabelWeight
      hfirstLabelWeight hthirdLabelWeight hfirstNe hthirdNe,
    sum_productClassPairCoefficient secondLabelWeight thirdLabelWeight
      hsecondLabelWeight hthirdLabelWeight hsecondNe hthirdNe]
  exact sum_rankTwoClassPairMultiplier_eq_one
    hfirstWeight hsecondWeight hthirdWeight hweightSum

/-- The weighted mean of slopes `1 - cost/share` is exactly one minus the
weighted cost divided by the share. -/
theorem weightedResolutionSlopeAverage_eq
    {index : Type*} [Fintype index]
    (multiplier cost : index → ℝ) {share : ℝ}
    (hmass : ∑ i, multiplier i = 1) :
    ∑ i, multiplier i * (1 - cost i / share)
      = 1 - (∑ i, multiplier i * cost i) / share := by
  calc
    ∑ i, multiplier i * (1 - cost i / share)
        = ∑ i, (multiplier i - (multiplier i * cost i) / share) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
    _ = (∑ i, multiplier i) - ∑ i, (multiplier i * cost i) / share := by
          rw [Finset.sum_sub_distrib]
    _ = 1 - (∑ i, multiplier i * cost i) / share := by
          rw [← Finset.sum_div, hmass]

/-- **COST BELOW SHARE GIVES A POSITIVE AVERAGED RESOLUTION SLOPE.** -/
theorem weightedResolutionSlopeAverage_pos_of_cost_lt_share
    {index : Type*} [Fintype index]
    (multiplier cost : index → ℝ) {share : ℝ}
    (hshare : 0 < share) (hmass : ∑ i, multiplier i = 1)
    (hcost : ∑ i, multiplier i * cost i < share) :
    0 < ∑ i, multiplier i * (1 - cost i / share) := by
  rw [weightedResolutionSlopeAverage_eq multiplier cost hmass]
  exact sub_pos.mpr (div_lt_one hshare |>.mpr hcost)

end Gtz
