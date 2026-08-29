/-
# The weight-product point of the class-pair transportation cone

For paired classes with internal weights `a0,a1` and `b0,b1`, the natural
distribution of a class-pair multiplier `L` is

```
  m_ij = L * a_i * b_j / (A B),
  A=a0+a1, B=b0+b1.
```

It is nonnegative and has the row/column marginals required by the class-force
stationarity.  Hence the larger greedy endpoint cost is at least this symmetric
weight-product cost.
-/
import Gtz.Wave.TwoByTwoTransportationEndpoints

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

noncomputable def classPairProductTransportation
    (blockMass firstWeight0 firstWeight1 secondWeight0 secondWeight1
      firstTotal secondTotal : ℝ) : TransportationTwo where
  northwest := blockMass * firstWeight0 * secondWeight0 / (firstTotal * secondTotal)
  northeast := blockMass * firstWeight0 * secondWeight1 / (firstTotal * secondTotal)
  southwest := blockMass * firstWeight1 * secondWeight0 / (firstTotal * secondTotal)
  southeast := blockMass * firstWeight1 * secondWeight1 / (firstTotal * secondTotal)

theorem classPairProductTransportation_nonnegative
    {blockMass firstWeight0 firstWeight1 secondWeight0 secondWeight1
      firstTotal secondTotal : ℝ}
    (hblock : 0 ≤ blockMass)
    (ha0 : 0 ≤ firstWeight0) (ha1 : 0 ≤ firstWeight1)
    (hb0 : 0 ≤ secondWeight0) (hb1 : 0 ≤ secondWeight1)
    (hfirstTotal : 0 < firstTotal) (hsecondTotal : 0 < secondTotal) :
    (classPairProductTransportation blockMass firstWeight0 firstWeight1
      secondWeight0 secondWeight1 firstTotal secondTotal).Nonnegative := by
  simp only [TransportationTwo.Nonnegative, classPairProductTransportation]
  have hdenom : 0 < firstTotal * secondTotal := mul_pos hfirstTotal hsecondTotal
  constructor
  · positivity
  constructor
  · positivity
  constructor <;> positivity

theorem classPairProductTransportation_hasMarginals
    {blockMass firstWeight0 firstWeight1 secondWeight0 secondWeight1
      firstTotal secondTotal : ℝ}
    (hfirst : firstWeight0 + firstWeight1 = firstTotal)
    (hsecond : secondWeight0 + secondWeight1 = secondTotal)
    (hfirstTotal : 0 < firstTotal) (hsecondTotal : 0 < secondTotal) :
    (classPairProductTransportation blockMass firstWeight0 firstWeight1
      secondWeight0 secondWeight1 firstTotal secondTotal).HasMarginals
        (blockMass * firstWeight0 / firstTotal)
        (blockMass * firstWeight1 / firstTotal)
        (blockMass * secondWeight0 / secondTotal)
        (blockMass * secondWeight1 / secondTotal) := by
  simp only [TransportationTwo.HasMarginals, classPairProductTransportation]
  have hfirstNe : firstTotal ≠ 0 := ne_of_gt hfirstTotal
  have hsecondNe : secondTotal ≠ 0 := ne_of_gt hsecondTotal
  constructor
  · field_simp [hfirstNe, hsecondNe]
    linear_combination blockMass * firstWeight0 * hsecond
  constructor
  · field_simp [hfirstNe, hsecondNe]
    linear_combination blockMass * firstWeight1 * hsecond
  constructor
  · field_simp [hfirstNe, hsecondNe]
    linear_combination blockMass * secondWeight0 * hfirst
  · field_simp [hfirstNe, hsecondNe]
    linear_combination blockMass * secondWeight1 * hfirst

/-- The four prescribed row/column marginals have the same total block mass. -/
theorem classPairProductMarginals_total
    {blockMass firstWeight0 firstWeight1 secondWeight0 secondWeight1
      firstTotal secondTotal : ℝ}
    (hfirst : firstWeight0 + firstWeight1 = firstTotal)
    (hsecond : secondWeight0 + secondWeight1 = secondTotal)
    (hfirstTotal : 0 < firstTotal) (hsecondTotal : 0 < secondTotal) :
    blockMass * firstWeight0 / firstTotal
        + blockMass * firstWeight1 / firstTotal
      = blockMass * secondWeight0 / secondTotal
        + blockMass * secondWeight1 / secondTotal := by
  have hfirstNe : firstTotal ≠ 0 := ne_of_gt hfirstTotal
  have hsecondNe : secondTotal ≠ 0 := ne_of_gt hsecondTotal
  field_simp [hfirstNe, hsecondNe]
  linear_combination blockMass * secondTotal * hfirst
    - blockMass * firstTotal * hsecond

/-- **THE BETTER ENDPOINT DOMINATES THE WEIGHT-PRODUCT COST.** -/
theorem classPairProductCost_le_endpoint_max
    (cost : TransportationTwo)
    {blockMass firstWeight0 firstWeight1 secondWeight0 secondWeight1
      firstTotal secondTotal : ℝ}
    (hblock : 0 ≤ blockMass)
    (ha0 : 0 ≤ firstWeight0) (ha1 : 0 ≤ firstWeight1)
    (hb0 : 0 ≤ secondWeight0) (hb1 : 0 ≤ secondWeight1)
    (hfirst : firstWeight0 + firstWeight1 = firstTotal)
    (hsecond : secondWeight0 + secondWeight1 = secondTotal)
    (hfirstTotal : 0 < firstTotal) (hsecondTotal : 0 < secondTotal) :
    (classPairProductTransportation blockMass firstWeight0 firstWeight1
      secondWeight0 secondWeight1 firstTotal secondTotal).linearCost cost
      ≤ max
        ((transportationDirectEndpoint
          (blockMass * firstWeight0 / firstTotal)
          (blockMass * firstWeight1 / firstTotal)
          (blockMass * secondWeight0 / secondTotal)
          (blockMass * secondWeight1 / secondTotal)).linearCost cost)
        ((transportationCrossEndpoint
          (blockMass * firstWeight0 / firstTotal)
          (blockMass * firstWeight1 / firstTotal)
          (blockMass * secondWeight0 / secondTotal)
          (blockMass * secondWeight1 / secondTotal)).linearCost cost) := by
  apply transportationTwo_linearCost_le_endpoint_max
  · exact classPairProductTransportation_nonnegative hblock ha0 ha1 hb0 hb1
      hfirstTotal hsecondTotal
  · exact classPairProductTransportation_hasMarginals hfirst hsecond
      hfirstTotal hsecondTotal
  · exact classPairProductMarginals_total hfirst hsecond hfirstTotal hsecondTotal

end Gtz
