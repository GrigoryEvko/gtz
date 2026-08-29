/-
# The product multiplier annihilates every spike-class tangent

The class-level KKT force is already known to annihilate every linearized
Parseval tangent.  The missing interface is the individual-label refinement:
inside a class pair, distribute its multiplier by the product of the two
label weights.  Summing over the opposite class makes the force at a label
proportional to that label's weight, so the individual forces collapse exactly
to the landed class force.

This is K1 of the spike-face program.  It contains no sign or margin claim;
the remaining K2 input is the scalar product-cost bound.
-/
import Gtz.Wave.ClassPairProductTransportation
import Gtz.Wave.RankTwoClassTangentAnnihilation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- The denominator-free closed force at the first endpoint of one active
cross-class pair. -/
noncomputable def rankTwoClosedPairForce
    (firstVec secondVec : Fin 2 → ℝ) (firstExcess secondExcess : ℝ) :
    Fin 2 → ℝ :=
  (firstExcess + secondExcess)⁻¹ •
    (secondExcess • firstVec - (firstVec ⬝ᵥ secondVec) • secondVec)

/-- The closed class-pair multiplier in excess coordinates. -/
theorem rankTwoClassPairMultiplier_eq_excess
    {firstWeight secondWeight thirdWeight firstExcess secondExcess : ℝ}
    (hfirstWeight : 0 < firstWeight) (hsecondWeight : 0 < secondWeight)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hfirstClass : (2 * firstExcess + 1) * firstWeight = 1)
    (hsecondClass : (2 * secondExcess + 1) * secondWeight = 1) :
    rankTwoClassPairMultiplier firstWeight secondWeight thirdWeight
      = thirdWeight * (firstExcess + secondExcess)
          / (2 * firstExcess * secondExcess) := by
  have hfirstGap : 1 - firstWeight = 2 * firstExcess * firstWeight := by
    nlinarith [hfirstClass]
  have hsecondGap : 1 - secondWeight = 2 * secondExcess * secondWeight := by
    nlinarith [hsecondClass]
  have hpairDenom : rankTwoClassPairDenom firstWeight secondWeight
      = 2 * firstWeight * secondWeight * (firstExcess + secondExcess) := by
    rw [rankTwoClassPairDenom]
    linear_combination
      -(secondWeight * hfirstClass + firstWeight * hsecondClass)
  have hfirstNe : firstWeight ≠ 0 := ne_of_gt hfirstWeight
  have hsecondNe : secondWeight ≠ 0 := ne_of_gt hsecondWeight
  have hfirstExcessNe : firstExcess ≠ 0 := ne_of_gt hfirstExcess
  have hsecondExcessNe : secondExcess ≠ 0 := ne_of_gt hsecondExcess
  rw [rankTwoClassPairMultiplier, hpairDenom, hfirstGap, hsecondGap]
  field_simp [hfirstNe, hsecondNe, hfirstExcessNe, hsecondExcessNe]

/-- **THE TWO INCIDENT PRODUCT BLOCKS ASSEMBLE TO THE LANDED CLASS FORCE.** -/
theorem rankTwoProductClassForce_eq
    (firstVec secondVec thirdVec : Fin 2 → ℝ)
    (firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess : ℝ)
    (hfirstWeight : 0 < firstWeight) (hsecondWeight : 0 < secondWeight)
    (hthirdWeight : 0 < thirdWeight)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hfirstClass : (2 * firstExcess + 1) * firstWeight = 1)
    (hsecondClass : (2 * secondExcess + 1) * secondWeight = 1)
    (hthirdClass : (2 * thirdExcess + 1) * thirdWeight = 1) :
    rankTwoClassPairMultiplier firstWeight secondWeight thirdWeight •
          rankTwoClosedPairForce firstVec secondVec firstExcess secondExcess
      + rankTwoClassPairMultiplier firstWeight thirdWeight secondWeight •
          rankTwoClosedPairForce firstVec thirdVec firstExcess thirdExcess
      = rankTwoExcessClassForce firstVec secondVec thirdVec
          firstExcess secondExcess thirdExcess := by
  have hfirstSecond :
      rankTwoClassPairMultiplier firstWeight secondWeight thirdWeight
        = thirdWeight * (firstExcess + secondExcess)
            / (2 * firstExcess * secondExcess) :=
    rankTwoClassPairMultiplier_eq_excess hfirstWeight hsecondWeight
      hfirstExcess hsecondExcess hfirstClass hsecondClass
  have hfirstThird :
      rankTwoClassPairMultiplier firstWeight thirdWeight secondWeight
        = secondWeight * (firstExcess + thirdExcess)
            / (2 * firstExcess * thirdExcess) :=
    rankTwoClassPairMultiplier_eq_excess hfirstWeight hthirdWeight
      hfirstExcess hthirdExcess hfirstClass hthirdClass
  have hfirstNe : firstExcess ≠ 0 := ne_of_gt hfirstExcess
  have hsecondNe : secondExcess ≠ 0 := ne_of_gt hsecondExcess
  have hthirdNe : thirdExcess ≠ 0 := ne_of_gt hthirdExcess
  have hfirstSecondNe : firstExcess + secondExcess ≠ 0 :=
    ne_of_gt (add_pos hfirstExcess hsecondExcess)
  have hfirstThirdNe : firstExcess + thirdExcess ≠ 0 :=
    ne_of_gt (add_pos hfirstExcess hthirdExcess)
  have hsecondLevel : 2 * secondExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  have hthirdLevel : 2 * thirdExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  have hsecondWeightEq : secondWeight = 1 / (2 * secondExcess + 1) := by
    rw [eq_div_iff hsecondLevel]
    nlinarith [hsecondClass]
  have hthirdWeightEq : thirdWeight = 1 / (2 * thirdExcess + 1) := by
    rw [eq_div_iff hthirdLevel]
    nlinarith [hthirdClass]
  funext coordinate
  rw [hfirstSecond, hfirstThird, hsecondWeightEq, hthirdWeightEq]
  simp only [rankTwoClosedPairForce, rankTwoExcessClassForce,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hfirstNe, hsecondNe, hthirdNe, hfirstSecondNe, hfirstThirdNe,
    hsecondLevel, hthirdLevel]
  ring

/-- The weight-normalized average tangent of one parallel class. -/
noncomputable def productClassDelta {label : Type*} [Fintype label]
    (weight : label → ℝ) (delta : label → Fin 2 → ℝ) (total : ℝ) :
    Fin 2 → ℝ :=
  total⁻¹ • ∑ index, weight index • delta index

/-- A force reads the normalized class tangent as the corresponding weighted
average of its individual readings. -/
theorem dot_productClassDelta {label : Type*} [Fintype label]
    (force : Fin 2 → ℝ) (weight : label → ℝ)
    (delta : label → Fin 2 → ℝ) (total : ℝ) :
    force ⬝ᵥ productClassDelta weight delta total
      = total⁻¹ * ∑ index, weight index * (force ⬝ᵥ delta index) := by
  rw [productClassDelta, dotProduct_smul, dotProduct_sum]
  simp only [smul_eq_mul, dotProduct_smul]

/-- The individual weight-product pairing carried by one class pair. -/
noncomputable def productClassPairForcePairing
    {firstLabel secondLabel : Type*} [Fintype firstLabel] [Fintype secondLabel]
    (blockMass firstTotal secondTotal : ℝ)
    (firstWeight : firstLabel → ℝ) (secondWeight : secondLabel → ℝ)
    (firstForce secondForce : Fin 2 → ℝ)
    (firstDelta : firstLabel → Fin 2 → ℝ)
    (secondDelta : secondLabel → Fin 2 → ℝ) : ℝ :=
  (∑ firstIndex, ∑ secondIndex,
      blockMass * firstWeight firstIndex * secondWeight secondIndex
        / (firstTotal * secondTotal)
        * (firstForce ⬝ᵥ firstDelta firstIndex))
    + ∑ firstIndex, ∑ secondIndex,
      blockMass * firstWeight firstIndex * secondWeight secondIndex
        / (firstTotal * secondTotal)
        * (secondForce ⬝ᵥ secondDelta secondIndex)

/-- Product weights collapse one class-pair block to its two class-average
force readings. -/
theorem productClassPairForcePairing_eq
    {firstLabel secondLabel : Type*} [Fintype firstLabel] [Fintype secondLabel]
    {blockMass firstTotal secondTotal : ℝ}
    (firstWeight : firstLabel → ℝ) (secondWeight : secondLabel → ℝ)
    (firstForce secondForce : Fin 2 → ℝ)
    (firstDelta : firstLabel → Fin 2 → ℝ)
    (secondDelta : secondLabel → Fin 2 → ℝ)
    (hfirstTotal : ∑ index, firstWeight index = firstTotal)
    (hsecondTotal : ∑ index, secondWeight index = secondTotal)
    (hfirstNe : firstTotal ≠ 0) (hsecondNe : secondTotal ≠ 0) :
    productClassPairForcePairing blockMass firstTotal secondTotal
        firstWeight secondWeight firstForce secondForce firstDelta secondDelta
      = blockMass *
          (firstForce ⬝ᵥ productClassDelta firstWeight firstDelta firstTotal)
        + blockMass *
          (secondForce ⬝ᵥ productClassDelta secondWeight secondDelta secondTotal) := by
  have hfirstPart :
      (∑ firstIndex, ∑ secondIndex,
        blockMass * firstWeight firstIndex * secondWeight secondIndex
          / (firstTotal * secondTotal)
          * (firstForce ⬝ᵥ firstDelta firstIndex))
        = blockMass * (firstTotal⁻¹
            * ∑ firstIndex, firstWeight firstIndex
                * (firstForce ⬝ᵥ firstDelta firstIndex)) := by
    calc
      (∑ firstIndex, ∑ secondIndex,
          blockMass * firstWeight firstIndex * secondWeight secondIndex
            / (firstTotal * secondTotal)
            * (firstForce ⬝ᵥ firstDelta firstIndex))
          = ∑ firstIndex,
              (blockMass * firstWeight firstIndex
                / (firstTotal * secondTotal)
                * (firstForce ⬝ᵥ firstDelta firstIndex))
                * ∑ secondIndex, secondWeight secondIndex := by
                    apply Finset.sum_congr rfl
                    intro firstIndex _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro secondIndex _
                    ring
      _ = ∑ firstIndex,
          blockMass * firstWeight firstIndex / firstTotal
            * (firstForce ⬝ᵥ firstDelta firstIndex) := by
              apply Finset.sum_congr rfl
              intro firstIndex _
              rw [hsecondTotal]
              field_simp [hsecondNe]
      _ = blockMass * (firstTotal⁻¹
          * ∑ firstIndex, firstWeight firstIndex
              * (firstForce ⬝ᵥ firstDelta firstIndex)) := by
              simp only [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro firstIndex _
              field_simp [hfirstNe]
  have hsecondPart :
      (∑ firstIndex, ∑ secondIndex,
        blockMass * firstWeight firstIndex * secondWeight secondIndex
          / (firstTotal * secondTotal)
          * (secondForce ⬝ᵥ secondDelta secondIndex))
        = blockMass * (secondTotal⁻¹
            * ∑ secondIndex, secondWeight secondIndex
                * (secondForce ⬝ᵥ secondDelta secondIndex)) := by
    calc
      (∑ firstIndex, ∑ secondIndex,
          blockMass * firstWeight firstIndex * secondWeight secondIndex
            / (firstTotal * secondTotal)
            * (secondForce ⬝ᵥ secondDelta secondIndex))
          = ∑ secondIndex,
              (blockMass * secondWeight secondIndex
                / (firstTotal * secondTotal)
                * (secondForce ⬝ᵥ secondDelta secondIndex))
                * ∑ firstIndex, firstWeight firstIndex := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl
                    intro secondIndex _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro firstIndex _
                    ring
      _ = ∑ secondIndex,
          blockMass * secondWeight secondIndex / secondTotal
            * (secondForce ⬝ᵥ secondDelta secondIndex) := by
              apply Finset.sum_congr rfl
              intro secondIndex _
              rw [hfirstTotal]
              field_simp [hfirstNe]
      _ = blockMass * (secondTotal⁻¹
          * ∑ secondIndex, secondWeight secondIndex
              * (secondForce ⬝ᵥ secondDelta secondIndex)) := by
              simp only [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro secondIndex _
              field_simp [hsecondNe]
  rw [productClassPairForcePairing, hfirstPart, hsecondPart,
    dot_productClassDelta, dot_productClassDelta]

/-- The sum of the three individual-label product blocks on a three-class
rank-two shadow. -/
noncomputable def productSpikeClassForcePairing
    {firstLabel secondLabel thirdLabel : Type*}
    [Fintype firstLabel] [Fintype secondLabel] [Fintype thirdLabel]
    (firstVec secondVec thirdVec : Fin 2 → ℝ)
    (firstWeight secondWeight thirdWeight : ℝ)
    (firstExcess secondExcess thirdExcess : ℝ)
    (firstLabelWeight : firstLabel → ℝ)
    (secondLabelWeight : secondLabel → ℝ)
    (thirdLabelWeight : thirdLabel → ℝ)
    (firstDelta : firstLabel → Fin 2 → ℝ)
    (secondDelta : secondLabel → Fin 2 → ℝ)
    (thirdDelta : thirdLabel → Fin 2 → ℝ) : ℝ :=
  productClassPairForcePairing
      (rankTwoClassPairMultiplier firstWeight secondWeight thirdWeight)
      firstWeight secondWeight firstLabelWeight secondLabelWeight
      (rankTwoClosedPairForce firstVec secondVec firstExcess secondExcess)
      (rankTwoClosedPairForce secondVec firstVec secondExcess firstExcess)
      firstDelta secondDelta
    + productClassPairForcePairing
      (rankTwoClassPairMultiplier firstWeight thirdWeight secondWeight)
      firstWeight thirdWeight firstLabelWeight thirdLabelWeight
      (rankTwoClosedPairForce firstVec thirdVec firstExcess thirdExcess)
      (rankTwoClosedPairForce thirdVec firstVec thirdExcess firstExcess)
      firstDelta thirdDelta
    + productClassPairForcePairing
      (rankTwoClassPairMultiplier secondWeight thirdWeight firstWeight)
      secondWeight thirdWeight secondLabelWeight thirdLabelWeight
      (rankTwoClosedPairForce secondVec thirdVec secondExcess thirdExcess)
      (rankTwoClosedPairForce thirdVec secondVec thirdExcess secondExcess)
      secondDelta thirdDelta

/-- **K1: THE INDIVIDUAL WEIGHT-PRODUCT MULTIPLIER ANNIHILATES EVERY
PARSEVAL TANGENT.**  The product distribution first collapses each block to
the normalized tangent of its two classes; the three incident force sums are
the landed classified class forces, whose common conic normalizer annihilates
the tangent. -/
theorem productSpikeClassForcePairing_eq_zero
    {firstLabel secondLabel thirdLabel : Type*}
    [Fintype firstLabel] [Fintype secondLabel] [Fintype thirdLabel]
    (firstVec secondVec thirdVec : Fin 2 → ℝ)
    (firstLabelWeight : firstLabel → ℝ)
    (secondLabelWeight : secondLabel → ℝ)
    (thirdLabelWeight : thirdLabel → ℝ)
    (firstDelta : firstLabel → Fin 2 → ℝ)
    (secondDelta : secondLabel → Fin 2 → ℝ)
    (thirdDelta : thirdLabel → Fin 2 → ℝ)
    (firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      firstWeightDelta secondWeightDelta thirdWeightDelta : ℝ)
    (hfirstWeight : 0 < firstWeight) (hsecondWeight : 0 < secondWeight)
    (hthirdWeight : 0 < thirdWeight)
    (hweightSum : firstWeight + secondWeight + thirdWeight = 1)
    (hfirstLabelWeight : ∑ index, firstLabelWeight index = firstWeight)
    (hsecondLabelWeight : ∑ index, secondLabelWeight index = secondWeight)
    (hthirdLabelWeight : ∑ index, thirdLabelWeight index = thirdWeight)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hfirstNorm : firstVec ⬝ᵥ firstVec = firstExcess + 1)
    (hsecondNorm : secondVec ⬝ᵥ secondVec = secondExcess + 1)
    (hthirdNorm : thirdVec ⬝ᵥ thirdVec = thirdExcess + 1)
    (hfirstSecondSq : (firstVec ⬝ᵥ secondVec) ^ 2
      = firstExcess * secondExcess)
    (hfirstThirdSq : (firstVec ⬝ᵥ thirdVec) ^ 2
      = firstExcess * thirdExcess)
    (hsecondThirdSq : (secondVec ⬝ᵥ thirdVec) ^ 2
      = secondExcess * thirdExcess)
    (hgramDet : (firstExcess + 1) * (secondExcess + 1) * (thirdExcess + 1)
        + 2 * (firstVec ⬝ᵥ secondVec) * (firstVec ⬝ᵥ thirdVec)
          * (secondVec ⬝ᵥ thirdVec)
        - (firstExcess + 1) * (secondVec ⬝ᵥ thirdVec) ^ 2
        - (secondExcess + 1) * (firstVec ⬝ᵥ thirdVec) ^ 2
        - (thirdExcess + 1) * (firstVec ⬝ᵥ secondVec) ^ 2 = 0)
    (hwedge : planeWedge firstVec secondVec ≠ 0)
    (hfirstClass : (2 * firstExcess + 1) * firstWeight = 1)
    (hsecondClass : (2 * secondExcess + 1) * secondWeight = 1)
    (hthirdClass : (2 * thirdExcess + 1) * thirdWeight = 1)
    (hweightTangent : firstWeightDelta + secondWeightDelta + thirdWeightDelta = 0)
    (hparsevalTangent :
      firstWeightDelta • atomMatrix firstVec
        + secondWeightDelta • atomMatrix secondVec
        + thirdWeightDelta • atomMatrix thirdVec
        + firstWeight •
            (Matrix.vecMulVec
                (productClassDelta firstLabelWeight firstDelta firstWeight) firstVec
              + Matrix.vecMulVec firstVec
                (productClassDelta firstLabelWeight firstDelta firstWeight))
        + secondWeight •
            (Matrix.vecMulVec
                (productClassDelta secondLabelWeight secondDelta secondWeight) secondVec
              + Matrix.vecMulVec secondVec
                (productClassDelta secondLabelWeight secondDelta secondWeight))
        + thirdWeight •
            (Matrix.vecMulVec
                (productClassDelta thirdLabelWeight thirdDelta thirdWeight) thirdVec
              + Matrix.vecMulVec thirdVec
                (productClassDelta thirdLabelWeight thirdDelta thirdWeight)) = 0) :
    productSpikeClassForcePairing firstVec secondVec thirdVec
      firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      firstLabelWeight secondLabelWeight thirdLabelWeight
      firstDelta secondDelta thirdDelta = 0 := by
  let firstClassDelta := productClassDelta firstLabelWeight firstDelta firstWeight
  let secondClassDelta := productClassDelta secondLabelWeight secondDelta secondWeight
  let thirdClassDelta := productClassDelta thirdLabelWeight thirdDelta thirdWeight
  let forceFirstSecondFirst :=
    rankTwoClosedPairForce firstVec secondVec firstExcess secondExcess
  let forceFirstSecondSecond :=
    rankTwoClosedPairForce secondVec firstVec secondExcess firstExcess
  let forceFirstThirdFirst :=
    rankTwoClosedPairForce firstVec thirdVec firstExcess thirdExcess
  let forceFirstThirdThird :=
    rankTwoClosedPairForce thirdVec firstVec thirdExcess firstExcess
  let forceSecondThirdSecond :=
    rankTwoClosedPairForce secondVec thirdVec secondExcess thirdExcess
  let forceSecondThirdThird :=
    rankTwoClosedPairForce thirdVec secondVec thirdExcess secondExcess
  let multiplierFirstSecond :=
    rankTwoClassPairMultiplier firstWeight secondWeight thirdWeight
  let multiplierFirstThird :=
    rankTwoClassPairMultiplier firstWeight thirdWeight secondWeight
  let multiplierSecondThird :=
    rankTwoClassPairMultiplier secondWeight thirdWeight firstWeight
  have hfirstNe : firstWeight ≠ 0 := ne_of_gt hfirstWeight
  have hsecondNe : secondWeight ≠ 0 := ne_of_gt hsecondWeight
  have hthirdNe : thirdWeight ≠ 0 := ne_of_gt hthirdWeight
  have hpairFirstSecond :
      productClassPairForcePairing multiplierFirstSecond firstWeight secondWeight
          firstLabelWeight secondLabelWeight forceFirstSecondFirst
          forceFirstSecondSecond firstDelta secondDelta
        = multiplierFirstSecond * (forceFirstSecondFirst ⬝ᵥ firstClassDelta)
          + multiplierFirstSecond * (forceFirstSecondSecond ⬝ᵥ secondClassDelta) :=
    productClassPairForcePairing_eq (blockMass := multiplierFirstSecond)
      firstLabelWeight secondLabelWeight forceFirstSecondFirst forceFirstSecondSecond
      firstDelta secondDelta hfirstLabelWeight hsecondLabelWeight hfirstNe hsecondNe
  have hpairFirstThird :
      productClassPairForcePairing multiplierFirstThird firstWeight thirdWeight
          firstLabelWeight thirdLabelWeight forceFirstThirdFirst
          forceFirstThirdThird firstDelta thirdDelta
        = multiplierFirstThird * (forceFirstThirdFirst ⬝ᵥ firstClassDelta)
          + multiplierFirstThird * (forceFirstThirdThird ⬝ᵥ thirdClassDelta) :=
    productClassPairForcePairing_eq (blockMass := multiplierFirstThird)
      firstLabelWeight thirdLabelWeight forceFirstThirdFirst forceFirstThirdThird
      firstDelta thirdDelta hfirstLabelWeight hthirdLabelWeight hfirstNe hthirdNe
  have hpairSecondThird :
      productClassPairForcePairing multiplierSecondThird secondWeight thirdWeight
          secondLabelWeight thirdLabelWeight forceSecondThirdSecond
          forceSecondThirdThird secondDelta thirdDelta
        = multiplierSecondThird * (forceSecondThirdSecond ⬝ᵥ secondClassDelta)
          + multiplierSecondThird * (forceSecondThirdThird ⬝ᵥ thirdClassDelta) :=
    productClassPairForcePairing_eq (blockMass := multiplierSecondThird)
      secondLabelWeight thirdLabelWeight forceSecondThirdSecond forceSecondThirdThird
      secondDelta thirdDelta hsecondLabelWeight hthirdLabelWeight hsecondNe hthirdNe
  have hforceFirst := rankTwoProductClassForce_eq
    firstVec secondVec thirdVec firstWeight secondWeight thirdWeight
      firstExcess secondExcess thirdExcess hfirstWeight hsecondWeight hthirdWeight
      hfirstExcess hsecondExcess hthirdExcess hfirstClass hsecondClass hthirdClass
  have hforceSecond := rankTwoProductClassForce_eq
    secondVec firstVec thirdVec secondWeight firstWeight thirdWeight
      secondExcess firstExcess thirdExcess hsecondWeight hfirstWeight hthirdWeight
      hsecondExcess hfirstExcess hthirdExcess hsecondClass hfirstClass hthirdClass
  have hforceThird := rankTwoProductClassForce_eq
    thirdVec firstVec secondVec thirdWeight firstWeight secondWeight
      thirdExcess firstExcess secondExcess hthirdWeight hfirstWeight hsecondWeight
      hthirdExcess hfirstExcess hsecondExcess hthirdClass hfirstClass hsecondClass
  rw [rankTwoClassPairMultiplier_comm secondWeight firstWeight thirdWeight] at hforceSecond
  rw [rankTwoClassPairMultiplier_comm thirdWeight firstWeight secondWeight,
    rankTwoClassPairMultiplier_comm thirdWeight secondWeight firstWeight] at hforceThird
  have hforceFirstDot := congrArg (fun force => force ⬝ᵥ firstClassDelta) hforceFirst
  have hforceSecondDot := congrArg (fun force => force ⬝ᵥ secondClassDelta) hforceSecond
  have hforceThirdDot := congrArg (fun force => force ⬝ᵥ thirdClassDelta) hforceThird
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hforceFirstDot hforceSecondDot hforceThirdDot
  have hexcess := rankTwoClass_excess_relation hfirstExcess hsecondExcess
    hthirdExcess hfirstClass hsecondClass hthirdClass hweightSum
  have hannihilate := sum_rankTwoExcessClassForce_dot_tangent_eq_zero
    firstVec secondVec thirdVec firstClassDelta secondClassDelta thirdClassDelta
      firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      firstWeightDelta secondWeightDelta thirdWeightDelta
      hfirstExcess hsecondExcess hthirdExcess hfirstNorm hsecondNorm hthirdNorm
      hfirstSecondSq hfirstThirdSq hsecondThirdSq hgramDet hexcess hwedge
      hfirstClass hsecondClass hthirdClass hweightTangent
      (by simpa [firstClassDelta, secondClassDelta, thirdClassDelta]
        using hparsevalTangent)
  rw [productSpikeClassForcePairing, hpairFirstSecond, hpairFirstThird,
    hpairSecondThird]
  change multiplierFirstSecond * (forceFirstSecondFirst ⬝ᵥ firstClassDelta)
      + multiplierFirstSecond * (forceFirstSecondSecond ⬝ᵥ secondClassDelta)
      + (multiplierFirstThird * (forceFirstThirdFirst ⬝ᵥ firstClassDelta)
        + multiplierFirstThird * (forceFirstThirdThird ⬝ᵥ thirdClassDelta))
      + (multiplierSecondThird * (forceSecondThirdSecond ⬝ᵥ secondClassDelta)
        + multiplierSecondThird * (forceSecondThirdThird ⬝ᵥ thirdClassDelta)) = 0
  change multiplierFirstSecond * (forceFirstSecondFirst ⬝ᵥ firstClassDelta)
        + multiplierFirstThird * (forceFirstThirdFirst ⬝ᵥ firstClassDelta)
      = rankTwoExcessClassForce firstVec secondVec thirdVec
          firstExcess secondExcess thirdExcess ⬝ᵥ firstClassDelta at hforceFirstDot
  change multiplierFirstSecond * (forceFirstSecondSecond ⬝ᵥ secondClassDelta)
        + multiplierSecondThird * (forceSecondThirdSecond ⬝ᵥ secondClassDelta)
      = rankTwoExcessClassForce secondVec firstVec thirdVec
          secondExcess firstExcess thirdExcess ⬝ᵥ secondClassDelta at hforceSecondDot
  change multiplierFirstThird * (forceFirstThirdThird ⬝ᵥ thirdClassDelta)
        + multiplierSecondThird * (forceSecondThirdThird ⬝ᵥ thirdClassDelta)
      = rankTwoExcessClassForce thirdVec firstVec secondVec
          thirdExcess firstExcess secondExcess ⬝ᵥ thirdClassDelta at hforceThirdDot
  linarith [hforceFirstDot, hforceSecondDot, hforceThirdDot, hannihilate]

end Gtz
