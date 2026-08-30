/-
# The actual oriented checkerboard shift at every primitive five-three tie

The endpoint interval theorem is purely scalar.  This module retains the
objects that the positive five-three construction previously discarded: the
canonical bracket pattern, the explicit four-projector relation, and its
assembly direction.  After a possible global sign flip, the four coefficients
have orientation `+,-,-,+`.

The resulting bundle contains one strictly positive stationary multiplier and
one zero-mass, zero-diagonal, commuting checkerboard shift on the same eight
tight rows.  It is the design-specific input needed to construct the two
endpoint multipliers.
-/
import Gtz.Wave.CheckerboardEndpointInterval
import Gtz.Wave.FiveThreePhysicalCostAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- The oriented checkerboard data retained at one primitive five-three tie. -/
structure FiveThreeOrientedCheckerboardData (design : WeightedDesign 5 3) where
  relabel : Equiv.Perm (Fin 5)
  multiplier : Fin 8 → ℝ
  tightRow : Fin 8 → Fin 5 → ℝ
  isTie : IsTie design
  isPrimitive : IsPrimitiveDesign design
  dual : NaimarkDual design 2
  frame : SharpFrame dual
  alphaClass : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
    = {relabel 0}
  betaClass : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
    = {relabel 1, relabel 2}
  gammaClass : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
    = {relabel 3, relabel 4}
  explicitRows : FiveThreeExplicitTightRowsData design dual frame relabel
  tightRow_eq_explicit : tightRow = fiveThreeExplicitTightRow explicitRows
  dNW : ℝ
  dNE : ℝ
  dSW : ℝ
  dSE : ℝ
  stationary : IsChartStationaryData 3 (projectionOfDesign design)
    design.weight 0 (Finset.univ : Finset (Fin 8))
    (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
  multiplier_pos : ∀ active : Fin 8, 0 < multiplier active
  dNW_pos : 0 < dNW
  dNE_neg : dNE < 0
  dSW_neg : dSW < 0
  dSE_pos : 0 < dSE
  delta_sum_zero : ∑ active : Fin 8,
    fiveThreeCheckerboardCoeff dNW dNE dSW dSE active = 0
  deltaAssembly_diagonal_zero : ∀ label : Fin 5,
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      (fiveThreeCheckerboardCoeff dNW dNE dSW dSE) tightRow label label = 0
  projection_mul_deltaAssembly :
    projectionOfDesign design *
        chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (fiveThreeCheckerboardCoeff dNW dNE dSW dSE) tightRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (fiveThreeCheckerboardCoeff dNW dNE dSW dSE) tightRow
  deltaAssembly_mul_projection :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (fiveThreeCheckerboardCoeff dNW dNE dSW dSE) tightRow
        * projectionOfDesign design
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (fiveThreeCheckerboardCoeff dNW dNE dSW dSE) tightRow

/-- **EVERY PRIMITIVE FIVE-THREE TIE CARRIES THE ACTUAL ORIENTED
CHECKERBOARD SHIFT.** -/
theorem exists_fiveThreeOrientedCheckerboardData
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    Nonempty (FiveThreeOrientedCheckerboardData design) := by
  obtain ⟨dual⟩ : Nonempty (NaimarkDual design 2) :=
    exists_naimarkDual design (by norm_num)
  obtain ⟨frame⟩ := exists_sharpFrame dual (by norm_num)
  obtain ⟨relabel, halpha, hbeta1, hbeta2, hgamma3, _hgamma4⟩ :=
    exists_two_two_one_tieClassPermutation_naimarkSharp
      design htie hprimitive dual frame (by norm_num)
  let pattern := canonicalFiveThreeBracketPattern_of_sharpClasses
    design htie dual frame (by norm_num) relabel
      halpha hbeta1 hbeta2 hgamma3
  obtain ⟨data⟩ := exists_fiveThreeExplicitTightRowsData
    design htie dual frame relabel halpha hbeta1 hgamma3
  obtain ⟨stationary⟩ := exists_fiveThreeRawStationaryData
    design htie hprimitive dual frame relabel pattern data
  obtain ⟨multiplier, hstationary, hpositive⟩ :=
    exists_positive_fiveThreeStationary_of_rawStationary
      design htie hprimitive dual frame relabel pattern
      halpha hbeta1 hgamma3 data stationary
  obtain ⟨direction, cNW, cNE, cSW, cSE, _hdirectionNe, hdiag,
      hrange, hrangeRight, hrelation, hcoeffSum, hrow, hcol, hfar⟩ :=
    exists_strict_checkerboard_relation_explicitFiveThreeRows
      design htie hprimitive dual frame relabel pattern data
  obtain ⟨dNW, dNE, dSW, dSE, horientation,
      hdNW, hdNE, hdSW, hdSE⟩ :=
    exists_oriented_strict_checkerboard hrow hcol hfar
  let rows := fiveThreeExplicitTightRow data
  let delta := fiveThreeCheckerboardCoeff dNW dNE dSW dSE
  have hdeltaSum : ∑ active : Fin 8, delta active = 0 := by
    rcases horientation with horientation | horientation
    · rcases horientation with ⟨rfl, rfl, rfl, rfl⟩
      simp [delta, fiveThreeCheckerboardCoeff, Fin.sum_univ_eight]
      linarith
    · rcases horientation with ⟨rfl, rfl, rfl, rfl⟩
      simp [delta, fiveThreeCheckerboardCoeff, Fin.sum_univ_eight]
      linarith
  have hdeltaAssembly :
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) delta rows
        = direction ∨
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) delta rows
        = -direction := by
    rcases horientation with horientation | horientation
    · rcases horientation with ⟨rfl, rfl, rfl, rfl⟩
      left
      rw [chartMultiplierAssembly_fiveThreeCheckerboardCoeff]
      exact hrelation.symm
    · rcases horientation with ⟨rfl, rfl, rfl, rfl⟩
      right
      rw [chartMultiplierAssembly_fiveThreeCheckerboardCoeff, hrelation]
      module
  have hdeltaDiag : ∀ label : Fin 5,
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) delta rows
        label label = 0 := by
    intro label
    rcases hdeltaAssembly with hdeltaAssembly | hdeltaAssembly
    · rw [hdeltaAssembly, hdiag label]
    · rw [hdeltaAssembly, Matrix.neg_apply, hdiag label, neg_zero]
  have hdeltaLeft : projectionOfDesign design *
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) delta rows
        = chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) delta rows := by
    rcases hdeltaAssembly with hdeltaAssembly | hdeltaAssembly
    · rw [hdeltaAssembly, hrange]
    · rw [hdeltaAssembly, Matrix.mul_neg, hrange]
  have hdeltaRight :
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) delta rows
          * projectionOfDesign design
        = chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) delta rows := by
    rcases hdeltaAssembly with hdeltaAssembly | hdeltaAssembly
    · rw [hdeltaAssembly, hrangeRight]
    · rw [hdeltaAssembly, Matrix.neg_mul, hrangeRight]
  exact ⟨{
    relabel := relabel
    multiplier := multiplier
    tightRow := rows
    isTie := htie
    isPrimitive := hprimitive
    dual := dual
    frame := frame
    alphaClass := halpha
    betaClass := hbeta1
    gammaClass := hgamma3
    explicitRows := data
    tightRow_eq_explicit := rfl
    dNW := dNW
    dNE := dNE
    dSW := dSW
    dSE := dSE
    stationary := hstationary
    multiplier_pos := hpositive
    dNW_pos := hdNW
    dNE_neg := hdNE
    dSW_neg := hdSW
    dSE_pos := hdSE
    delta_sum_zero := hdeltaSum
    deltaAssembly_diagonal_zero := hdeltaDiag
    projection_mul_deltaAssembly := hdeltaLeft
    deltaAssembly_mul_projection := hdeltaRight }⟩

namespace FiveThreeOrientedCheckerboardData

/-- The oriented checkerboard coefficient vector. -/
def delta {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 8 → ℝ :=
  fiveThreeCheckerboardCoeff data.dNW data.dNE data.dSW data.dSE

/-- A multiplier shifted along the oriented checkerboard direction. -/
def shiftedMultiplier {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (shift : ℝ) :
    Fin 8 → ℝ :=
  fun active => data.multiplier active + shift * data.delta active

/-- The lower feasible shift. -/
def lowerShift {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : ℝ :=
  checkerboardLowerShift (data.multiplier 0) (data.multiplier 3)
    data.dNW data.dSE

/-- The upper feasible shift. -/
def upperShift {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : ℝ :=
  checkerboardUpperShift (data.multiplier 1) (data.multiplier 2)
    data.dNE data.dSW

/-- The lower endpoint multiplier. -/
def lowerMultiplier {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 8 → ℝ :=
  data.shiftedMultiplier data.lowerShift

/-- The upper endpoint multiplier. -/
def upperMultiplier {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 8 → ℝ :=
  data.shiftedMultiplier data.upperShift

/-- Zero lies strictly inside the actual shift interval. -/
theorem lower_neg_and_upper_pos {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.lowerShift < 0 ∧ 0 < data.upperShift := by
  exact checkerboard_lower_neg_and_upper_pos
    (data.multiplier_pos 0) (data.multiplier_pos 1)
    (data.multiplier_pos 2) (data.multiplier_pos 3)
    data.dNW_pos data.dNE_neg data.dSW_neg data.dSE_pos

/-- Both actual endpoint multipliers are nonnegative on all eight labels. -/
theorem endpointMultipliers_nonneg {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    (∀ active : Fin 8, 0 ≤ data.lowerMultiplier active)
      ∧ (∀ active : Fin 8, 0 ≤ data.upperMultiplier active) := by
  obtain ⟨hlower, hupper⟩ := checkerboard_endpoints_nonneg
    (data.multiplier_pos 0) (data.multiplier_pos 1)
    (data.multiplier_pos 2) (data.multiplier_pos 3)
    data.dNW_pos data.dNE_neg data.dSW_neg data.dSE_pos
  constructor
  · intro active
    fin_cases active
    · simpa [lowerMultiplier, shiftedMultiplier, delta, lowerShift,
        fiveThreeCheckerboardCoeff] using hlower.1
    · simpa [lowerMultiplier, shiftedMultiplier, delta, lowerShift,
        fiveThreeCheckerboardCoeff] using hlower.2.1
    · simpa [lowerMultiplier, shiftedMultiplier, delta, lowerShift,
        fiveThreeCheckerboardCoeff] using hlower.2.2.1
    · simpa [lowerMultiplier, shiftedMultiplier, delta, lowerShift,
        fiveThreeCheckerboardCoeff] using hlower.2.2.2
    · simp [lowerMultiplier, shiftedMultiplier, delta, fiveThreeCheckerboardCoeff,
        (data.multiplier_pos 4).le]
    · simp [lowerMultiplier, shiftedMultiplier, delta, fiveThreeCheckerboardCoeff,
        (data.multiplier_pos 5).le]
    · simp [lowerMultiplier, shiftedMultiplier, delta, fiveThreeCheckerboardCoeff,
        (data.multiplier_pos 6).le]
    · simp [lowerMultiplier, shiftedMultiplier, delta, fiveThreeCheckerboardCoeff,
        (data.multiplier_pos 7).le]
  · intro active
    fin_cases active
    · simpa [upperMultiplier, shiftedMultiplier, delta, upperShift,
        fiveThreeCheckerboardCoeff] using hupper.1
    · simpa [upperMultiplier, shiftedMultiplier, delta, upperShift,
        fiveThreeCheckerboardCoeff] using hupper.2.1
    · simpa [upperMultiplier, shiftedMultiplier, delta, upperShift,
        fiveThreeCheckerboardCoeff] using hupper.2.2.1
    · simpa [upperMultiplier, shiftedMultiplier, delta, upperShift,
        fiveThreeCheckerboardCoeff] using hupper.2.2.2
    · simp [upperMultiplier, shiftedMultiplier, delta, fiveThreeCheckerboardCoeff,
        (data.multiplier_pos 4).le]
    · simp [upperMultiplier, shiftedMultiplier, delta, fiveThreeCheckerboardCoeff,
        (data.multiplier_pos 5).le]
    · simp [upperMultiplier, shiftedMultiplier, delta, fiveThreeCheckerboardCoeff,
        (data.multiplier_pos 6).le]
    · simp [upperMultiplier, shiftedMultiplier, delta, fiveThreeCheckerboardCoeff,
        (data.multiplier_pos 7).le]

/-- Each actual endpoint kills one moving coefficient of its parity. -/
theorem endpointMultipliers_zero {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    (data.lowerMultiplier 0 = 0 ∨ data.lowerMultiplier 3 = 0)
      ∧ (data.upperMultiplier 1 = 0 ∨ data.upperMultiplier 2 = 0) := by
  constructor
  · simpa [lowerMultiplier, shiftedMultiplier, delta, lowerShift,
      fiveThreeCheckerboardCoeff] using
        checkerboard_lower_endpoint_zero data.dNW_pos.ne' data.dSE_pos.ne'
  · simpa [upperMultiplier, shiftedMultiplier, delta, upperShift,
      fiveThreeCheckerboardCoeff] using
        checkerboard_upper_endpoint_zero data.dNE_neg.ne data.dSW_neg.ne

/-- Shifting anywhere along the homogeneous checkerboard direction preserves
stationarity whenever the shifted multiplier is nonnegative. -/
theorem stationary_shiftedMultiplier {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (shift : ℝ)
    (hnonneg : ∀ active : Fin 8, 0 ≤ data.shiftedMultiplier shift active) :
    IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
      (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple data.relabel)
      (data.shiftedMultiplier shift) data.tightRow := by
  have hassembly := chartMultiplierAssembly_checkerboardShift
    data.multiplier data.tightRow data.dNW data.dNE data.dSW data.dSE shift
  have hshifted : data.shiftedMultiplier shift = fun active =>
      data.multiplier active
        + shift * fiveThreeCheckerboardCoeff data.dNW data.dNE data.dSW data.dSE active := rfl
  have hdelta : data.delta =
      fiveThreeCheckerboardCoeff data.dNW data.dNE data.dSW data.dSE := rfl
  have hassembly' : chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      (data.shiftedMultiplier shift) data.tightRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.multiplier data.tightRow
        + shift • chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            data.delta data.tightRow := by
    rw [hshifted, hdelta]
    exact hassembly
  have hdeltaSum : ∑ active : Fin 8, data.delta active = 0 := by
    rw [hdelta]
    exact data.delta_sum_zero
  have hdeltaDiag : ∀ label : Fin 5,
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        data.delta data.tightRow label label = 0 := by
    intro label
    rw [hdelta]
    exact data.deltaAssembly_diagonal_zero label
  have hdeltaLeft : projectionOfDesign design *
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        data.delta data.tightRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        data.delta data.tightRow := by
    rw [hdelta]
    exact data.projection_mul_deltaAssembly
  have hdeltaRight :
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        data.delta data.tightRow * projectionOfDesign design
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        data.delta data.tightRow := by
    rw [hdelta]
    exact data.deltaAssembly_mul_projection
  exact
    { isSymmetric := data.stationary.isSymmetric
      isIdempotent := data.stationary.isIdempotent
      hasTraceRank := data.stationary.hasTraceRank
      weight_pos := data.stationary.weight_pos
      weight_sum_one := data.stationary.weight_sum_one
      activeWeight_nonneg := fun active _ => hnonneg active
      activeWeight_sum_one := by
        have hbase : ∑ active : Fin 8, data.multiplier active = 1 := by
          simpa using data.stationary.activeWeight_sum_one
        change ∑ active : Fin 8, data.shiftedMultiplier shift active = 1
        simp only [shiftedMultiplier]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        change (∑ active : Fin 8, data.multiplier active)
            + shift * (∑ active : Fin 8, data.delta active) = 1
        rw [hbase, hdeltaSum, mul_zero, add_zero]
      activeSubset_card := data.stationary.activeSubset_card
      tightDir_unit := data.stationary.tightDir_unit
      tightDir_support := data.stationary.tightDir_support
      tightDir_isTight := data.stationary.tightDir_isTight
      assembly_diagonal := by
        intro label
        rw [hassembly', Matrix.add_apply, Matrix.smul_apply,
          data.stationary.assembly_diagonal label,
          hdeltaDiag label]
        simp
      assembly_commutes := by
        rw [hassembly', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, data.stationary.assembly_commutes,
          hdeltaLeft, hdeltaRight] }

/-- The lower endpoint is a nonnegative stationary multiplier. -/
theorem stationary_lowerMultiplier {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
      (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple data.relabel)
      data.lowerMultiplier data.tightRow := by
  exact stationary_shiftedMultiplier data data.lowerShift
    (endpointMultipliers_nonneg data).1

/-- The upper endpoint is a nonnegative stationary multiplier. -/
theorem stationary_upperMultiplier {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
      (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple data.relabel)
      data.upperMultiplier data.tightRow := by
  exact stationary_shiftedMultiplier data data.upperShift
    (endpointMultipliers_nonneg data).2

/-- The physical-cost velocity along the oriented checkerboard shift. -/
def physicalCostVelocity {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) : ℝ :=
  let scaled := scaledAtomRows design *ᵥ inserted
  5 * (scaled ⬝ᵥ
    (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      data.delta data.tightRow *ᵥ scaled))

/-- The physical cost is affine along every feasible checkerboard shift. -/
theorem physicalCost_shiftedMultiplier
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) (shift : ℝ)
    (hnonneg : ∀ active : Fin 8, 0 ≤ data.shiftedMultiplier shift active) :
    fiveThreePhysicalCost design data.relabel
        (data.shiftedMultiplier shift) data.tightRow inserted
      = fiveThreePhysicalCost design data.relabel
          data.multiplier data.tightRow inserted
        + shift * data.physicalCostVelocity inserted := by
  let scaled := scaledAtomRows design *ᵥ inserted
  have hshiftStationary := stationary_shiftedMultiplier data shift hnonneg
  have hshiftCost := fiveThreePhysicalCost_eq_five_mul_assemblyForm
    design data.relabel (data.shiftedMultiplier shift) data.tightRow inserted
    hshiftStationary
  have hbaseCost := fiveThreePhysicalCost_eq_five_mul_assemblyForm
    design data.relabel data.multiplier data.tightRow inserted data.stationary
  have hassembly := chartMultiplierAssembly_checkerboardShift
    data.multiplier data.tightRow data.dNW data.dNE data.dSW data.dSE shift
  have hshifted : data.shiftedMultiplier shift = fun active =>
      data.multiplier active
        + shift * fiveThreeCheckerboardCoeff data.dNW data.dNE data.dSW data.dSE active := rfl
  have hdelta : data.delta =
      fiveThreeCheckerboardCoeff data.dNW data.dNE data.dSW data.dSE := rfl
  have hassembly' : chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      (data.shiftedMultiplier shift) data.tightRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.multiplier data.tightRow
        + shift • chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            data.delta data.tightRow := by
    rw [hshifted, hdelta]
    exact hassembly
  rw [hshiftCost, hbaseCost, hassembly']
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, physicalCostVelocity]
  ring

/-- **THE TWO ACTUAL ENDPOINT COSTS DOMINATE THE KKT MINIMUM.**

At least one nonnegative balanced endpoint multiplier has physical cost no
larger than the strictly positive interior multiplier. -/
theorem min_endpointPhysicalCost_le_base
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    min
      (fiveThreePhysicalCost design data.relabel
        data.lowerMultiplier data.tightRow inserted)
      (fiveThreePhysicalCost design data.relabel
        data.upperMultiplier data.tightRow inserted)
      ≤ fiveThreePhysicalCost design data.relabel
        data.multiplier data.tightRow inserted := by
  have hlowerCost := physicalCost_shiftedMultiplier data inserted data.lowerShift
    (endpointMultipliers_nonneg data).1
  have hupperCost := physicalCost_shiftedMultiplier data inserted data.upperShift
    (endpointMultipliers_nonneg data).2
  obtain ⟨hlowerNeg, hupperPos⟩ := lower_neg_and_upper_pos data
  have hendpoint := min_affine_endpoint_le
    (baseCost := fiveThreePhysicalCost design data.relabel
      data.multiplier data.tightRow inserted)
    (velocityCost := data.physicalCostVelocity inserted)
    (lower := data.lowerShift) (shift := 0) (upper := data.upperShift)
    hlowerNeg.le hupperPos.le
  rw [zero_mul, add_zero] at hendpoint
  rwa [← hlowerCost, ← hupperCost] at hendpoint

end FiveThreeOrientedCheckerboardData

end

end Gtz
