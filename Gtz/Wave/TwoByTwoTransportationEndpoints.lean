/-
# The two endpoints of a `2 x 2` transportation interval

A nonnegative `2 x 2` table with prescribed row and column marginals has one
degree of freedom, its northwest entry.  Every linear cost is affine in that
entry, hence is maximized at one of two greedy endpoints.  This is the exact
finite selection used to choose between the two spike-face KKT rays.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

structure TransportationTwo where
  northwest : ℝ
  northeast : ℝ
  southwest : ℝ
  southeast : ℝ

def TransportationTwo.Nonnegative (mass : TransportationTwo) : Prop :=
  0 ≤ mass.northwest ∧ 0 ≤ mass.northeast
    ∧ 0 ≤ mass.southwest ∧ 0 ≤ mass.southeast

def TransportationTwo.HasMarginals (mass : TransportationTwo)
    (rowFirst rowSecond colFirst colSecond : ℝ) : Prop :=
  mass.northwest + mass.northeast = rowFirst
    ∧ mass.southwest + mass.southeast = rowSecond
    ∧ mass.northwest + mass.southwest = colFirst
    ∧ mass.northeast + mass.southeast = colSecond

def TransportationTwo.linearCost (mass cost : TransportationTwo) : ℝ :=
  mass.northwest * cost.northwest + mass.northeast * cost.northeast
    + mass.southwest * cost.southwest + mass.southeast * cost.southeast

/-- Greedy endpoint concentrating mass on the northwest/southeast diagonal. -/
noncomputable def transportationDirectEndpoint
    (rowFirst rowSecond colFirst _colSecond : ℝ) : TransportationTwo where
  northwest := min rowFirst colFirst
  northeast := rowFirst - min rowFirst colFirst
  southwest := colFirst - min rowFirst colFirst
  southeast := rowSecond - colFirst + min rowFirst colFirst

/-- Greedy endpoint concentrating mass on the northeast/southwest diagonal. -/
noncomputable def transportationCrossEndpoint
    (rowFirst rowSecond _colFirst colSecond : ℝ) : TransportationTwo where
  northwest := rowFirst - min rowFirst colSecond
  northeast := min rowFirst colSecond
  southwest := rowSecond - colSecond + min rowFirst colSecond
  southeast := colSecond - min rowFirst colSecond

theorem transportationDirectEndpoint_nonnegative
    {rowFirst rowSecond colFirst colSecond : ℝ}
    (hr0 : 0 ≤ rowFirst) (hr1 : 0 ≤ rowSecond)
    (hc0 : 0 ≤ colFirst) (hc1 : 0 ≤ colSecond)
    (htotal : rowFirst + rowSecond = colFirst + colSecond) :
    (transportationDirectEndpoint rowFirst rowSecond colFirst colSecond).Nonnegative := by
  rcases le_total rowFirst colFirst with hle | hle
  · simp only [TransportationTwo.Nonnegative, transportationDirectEndpoint,
      min_eq_left hle]
    constructor
    · exact hr0
    constructor
    · linarith
    constructor <;> linarith
  · simp only [TransportationTwo.Nonnegative, transportationDirectEndpoint,
      min_eq_right hle]
    constructor
    · exact hc0
    constructor
    · linarith
    constructor <;> linarith

theorem transportationCrossEndpoint_nonnegative
    {rowFirst rowSecond colFirst colSecond : ℝ}
    (hr0 : 0 ≤ rowFirst) (hr1 : 0 ≤ rowSecond)
    (hc0 : 0 ≤ colFirst) (hc1 : 0 ≤ colSecond)
    (htotal : rowFirst + rowSecond = colFirst + colSecond) :
    (transportationCrossEndpoint rowFirst rowSecond colFirst colSecond).Nonnegative := by
  rcases le_total rowFirst colSecond with hle | hle
  · simp only [TransportationTwo.Nonnegative, transportationCrossEndpoint,
      min_eq_left hle]
    constructor
    · linarith
    constructor
    · exact hr0
    constructor <;> linarith
  · simp only [TransportationTwo.Nonnegative, transportationCrossEndpoint,
      min_eq_right hle]
    constructor
    · linarith
    constructor
    · exact hc1
    constructor <;> linarith

theorem transportationDirectEndpoint_hasMarginals
    {rowFirst rowSecond colFirst colSecond : ℝ}
    (htotal : rowFirst + rowSecond = colFirst + colSecond) :
    (transportationDirectEndpoint rowFirst rowSecond colFirst colSecond).HasMarginals
      rowFirst rowSecond colFirst colSecond := by
  simp only [TransportationTwo.HasMarginals, transportationDirectEndpoint]
  constructor
  · ring
  constructor
  · linarith
  constructor
  · ring
  · linarith

theorem transportationCrossEndpoint_hasMarginals
    {rowFirst rowSecond colFirst colSecond : ℝ}
    (htotal : rowFirst + rowSecond = colFirst + colSecond) :
    (transportationCrossEndpoint rowFirst rowSecond colFirst colSecond).HasMarginals
      rowFirst rowSecond colFirst colSecond := by
  simp only [TransportationTwo.HasMarginals, transportationCrossEndpoint]
  constructor
  · ring
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- Every feasible table has affine cost in its northwest entry. -/
theorem transportationTwo_linearCost_affine
    (mass cost : TransportationTwo)
    {rowFirst rowSecond colFirst colSecond : ℝ}
    (hmarg : mass.HasMarginals rowFirst rowSecond colFirst colSecond) :
    mass.linearCost cost
      = rowFirst * cost.northeast + colFirst * cost.southwest
          + (colSecond - rowFirst) * cost.southeast
          + mass.northwest *
            (cost.northwest - cost.northeast - cost.southwest + cost.southeast) := by
  rcases hmarg with ⟨hrowFirst, -, hcolFirst, hcolSecond⟩
  rw [TransportationTwo.linearCost]
  have hnortheast : mass.northeast = rowFirst - mass.northwest := by linarith
  have hsouthwest : mass.southwest = colFirst - mass.northwest := by linarith
  have hsoutheast : mass.southeast = colSecond - rowFirst + mass.northwest := by
    linarith
  rw [hnortheast, hsouthwest, hsoutheast]
  ring

/-- Every feasible northwest entry lies between the two greedy endpoints. -/
theorem transportationTwo_northwest_between_endpoints
    (mass : TransportationTwo)
    {rowFirst rowSecond colFirst colSecond : ℝ}
    (hnonneg : mass.Nonnegative)
    (hmarg : mass.HasMarginals rowFirst rowSecond colFirst colSecond) :
    (transportationCrossEndpoint rowFirst rowSecond colFirst colSecond).northwest
      ≤ mass.northwest
      ∧ mass.northwest
        ≤ (transportationDirectEndpoint rowFirst rowSecond colFirst colSecond).northwest := by
  rcases hnonneg with ⟨hnw, hne, hsw, hse⟩
  rcases hmarg with ⟨hrowFirst, -, hcolFirst, hcolSecond⟩
  constructor
  · simp only [transportationCrossEndpoint]
    rcases le_total rowFirst colSecond with hle | hle
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hle]
      linarith
  · simp only [transportationDirectEndpoint]
    exact le_min (by linarith) (by linarith)

/-- **EVERY LINEAR COST IS MAXIMIZED AT ONE OF THE TWO ENDPOINTS.** -/
theorem transportationTwo_linearCost_le_endpoint_max
    (mass cost : TransportationTwo)
    {rowFirst rowSecond colFirst colSecond : ℝ}
    (hnonneg : mass.Nonnegative)
    (hmarg : mass.HasMarginals rowFirst rowSecond colFirst colSecond)
    (htotal : rowFirst + rowSecond = colFirst + colSecond) :
    mass.linearCost cost ≤ max
      ((transportationDirectEndpoint rowFirst rowSecond colFirst colSecond).linearCost cost)
      ((transportationCrossEndpoint rowFirst rowSecond colFirst colSecond).linearCost cost) := by
  let direct := transportationDirectEndpoint rowFirst rowSecond colFirst colSecond
  let cross := transportationCrossEndpoint rowFirst rowSecond colFirst colSecond
  let slope := cost.northwest - cost.northeast - cost.southwest + cost.southeast
  have hmass := transportationTwo_linearCost_affine mass cost hmarg
  have hdirectMarg := transportationDirectEndpoint_hasMarginals htotal
  have hcrossMarg := transportationCrossEndpoint_hasMarginals htotal
  have hdirect := transportationTwo_linearCost_affine direct cost hdirectMarg
  have hcross := transportationTwo_linearCost_affine cross cost hcrossMarg
  have hbetween := transportationTwo_northwest_between_endpoints mass hnonneg hmarg
  by_cases hslope : 0 ≤ slope
  · have hle : mass.linearCost cost ≤ direct.linearCost cost := by
      dsimp only [direct, cross, slope] at hmass hdirect hcross hbetween ⊢
      nlinarith
    exact hle.trans (le_max_left _ _)
  · have hslopeNeg : slope ≤ 0 := le_of_not_ge hslope
    have hle : mass.linearCost cost ≤ cross.linearCost cost := by
      dsimp only [direct, cross, slope] at hmass hdirect hcross hbetween ⊢
      nlinarith
    exact hle.trans (le_max_right _ _)

end Gtz
