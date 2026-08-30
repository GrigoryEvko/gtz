/-
# The normalization-free physical slope cost at five-three

The physical multiplier is now a strict probability distribution.  This
module defines the corresponding erased-atom cost directly on each nonzero
raw null ray:

```
  cost(v,uRaw) = (v.uRaw)^2 / |uRaw|^2.
```

The quotient is invariant under every nonzero rescaling of `uRaw`; when
`uRaw` is a nonzero multiple of a unit null `u`, it is exactly `(v.u)^2`.
Thus the finite-deflation slope is canonically `1-cost`, with no sign or
normalization choice.  Its positive-multiplier average is positive precisely
when one explicit weighted cost is below one.
-/
import Gtz.Wave.FiveThreePhysicalNullMultiplier
import Gtz.Wave.SpikeProductMultiplierProbability

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

noncomputable section

/-- The squared reading of a vector on a nonzero null ray, normalized by the
ray's squared length. -/
def physicalNullRayCost (inserted rawNull : Fin 3 → ℝ) : ℝ :=
  (inserted ⬝ᵥ rawNull) ^ 2 / leverageOf rawNull

/-- The ray cost is invariant under replacing the raw null by a nonzero
multiple of a unit representative. -/
theorem physicalNullRayCost_eq_sq_unitReading
    {inserted rawNull unitNull : Fin 3 → ℝ} {coefficient : ℝ}
    (hraw : rawNull = coefficient • unitNull)
    (hcoefficient : coefficient ≠ 0)
    (hunit : unitNull ⬝ᵥ unitNull = 1) :
    physicalNullRayCost inserted rawNull = (inserted ⬝ᵥ unitNull) ^ 2 := by
  have hunitLeverage : leverageOf unitNull = 1 := by
    rw [leverageOf_eq_dotProduct, hunit]
  rw [physicalNullRayCost, hraw, dotProduct_smul, leverageOf_smul,
    hunitLeverage, mul_one]
  simp only [smul_eq_mul]
  field_simp [hcoefficient]

/-- The physical cost of one active triple, read on the raw null transported
from its explicit chart-tight row. -/
def fiveThreePhysicalActiveCost
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (tightRow : Fin 8 → Fin 5 → ℝ) (inserted : Fin 3 → ℝ)
    (active : Fin 8) : ℝ :=
  physicalNullRayCost inserted
    (chartTightDesignRawNull design
      (relabeledFiveThreeActiveTriple relabel active)
      (relabeledFiveThreeActiveTriple_card_three relabel active)
      (tightRow active))

/-- The physical probability-weighted cost. -/
def fiveThreePhysicalCost
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (chartMultiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (inserted : Fin 3 → ℝ) : ℝ :=
  ∑ active : Fin 8,
    fiveThreePhysicalNullMultiplier design relabel chartMultiplier tightRow active
      * fiveThreePhysicalActiveCost design relabel tightRow inserted active

/-- The physical probability-weighted first-order resolution slope. -/
def fiveThreePhysicalSlopeAverage
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (chartMultiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (inserted : Fin 3 → ℝ) : ℝ :=
  ∑ active : Fin 8,
    fiveThreePhysicalNullMultiplier design relabel chartMultiplier tightRow active
      * (1 - fiveThreePhysicalActiveCost design relabel tightRow inserted active)

/-- **THE PHYSICAL SLOPE AVERAGE IS EXACTLY ONE MINUS THE PHYSICAL COST.** -/
theorem fiveThreePhysicalSlopeAverage_eq_one_sub_cost
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (chartMultiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (inserted : Fin 3 → ℝ)
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) chartMultiplier tightRow)
    (hpositive : ∀ active : Fin 8, 0 < chartMultiplier active) :
    fiveThreePhysicalSlopeAverage design relabel chartMultiplier tightRow inserted
      = 1 - fiveThreePhysicalCost design relabel chartMultiplier tightRow inserted := by
  obtain ⟨_hphysicalPos, hmass⟩ :=
    fiveThreePhysicalNullMultiplier_probability design relabel
      chartMultiplier tightRow hstationary hpositive
  have hidentity := weightedResolutionSlopeAverage_eq
    (fiveThreePhysicalNullMultiplier design relabel chartMultiplier tightRow)
    (fiveThreePhysicalActiveCost design relabel tightRow inserted)
    (share := 1) hmass
  simpa [fiveThreePhysicalSlopeAverage, fiveThreePhysicalCost] using hidentity

/-- **COST BELOW ONE IS THE EXACT POSITIVE-SLOPE TARGET.** -/
theorem fiveThreePhysicalSlopeAverage_pos_of_cost_lt_one
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (chartMultiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (inserted : Fin 3 → ℝ)
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) chartMultiplier tightRow)
    (hpositive : ∀ active : Fin 8, 0 < chartMultiplier active)
    (hcost : fiveThreePhysicalCost design relabel chartMultiplier tightRow inserted < 1) :
    0 < fiveThreePhysicalSlopeAverage design relabel chartMultiplier tightRow inserted := by
  rw [fiveThreePhysicalSlopeAverage_eq_one_sub_cost
    design relabel chartMultiplier tightRow inserted hstationary hpositive]
  exact sub_pos.mpr hcost

end

end Gtz
