/-
# The explicit product point is an actual strict stationary multiplier

The raw product table is a strict interior point of the segment joining the
two actual checkerboard endpoints.  This module transports that convex fact
back through row normalization and constructs the corresponding unit-row
stationary datum at every primitive `(5,3)` tie.

Thus the product quadratic is not merely an upper comparison form: it is the
physical-null cost of one explicit strictly positive KKT multiplier.
-/
import Gtz.Wave.FiveThreeProductCostExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- Assembly is affine in its multiplier. -/
theorem chartMultiplierAssembly_convex
    {size : ℕ} (ratio : ℝ) (lower upper : Fin 8 → ℝ)
    (rows : Fin 8 → Fin size → ℝ) :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        (fun active => (1-ratio)*lower active+ratio*upper active) rows
      = (1-ratio) • chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          lower rows
        + ratio • chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          upper rows := by
  ext first second
  simp only [chartMultiplierAssembly_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro active _
  ring

namespace FiveThreeOrientedCheckerboardData

/-- The datum's explicit raw product multiplier. -/
noncomputable def rawProductMultiplier {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 8 → ℝ :=
  fiveThreeRawProductMultiplier
    (design.weight (data.relabel 0))
    (design.weight (data.relabel 1))
    (design.weight (data.relabel 2))
    (design.weight (data.relabel 3))
    (design.weight (data.relabel 4))

/-- Undo raw-row rescaling to obtain the unit-row product multiplier. -/
noncomputable def unitProductMultiplier {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 8 → ℝ :=
  fun active => data.rawProductMultiplier active
    * (data.rawRow active ⬝ᵥ data.rawRow active)

theorem unitProductMultiplier_pos {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (active : Fin 8) :
    0 < data.unitProductMultiplier active := by
  have hraw := fiveThreeRawProductMultiplier_pos
    (design.weight_pos (data.relabel 0))
    (design.weight_pos (data.relabel 1))
    (design.weight_pos (data.relabel 2))
    (design.weight_pos (data.relabel 3))
    (design.weight_pos (data.relabel 4)) active
  exact mul_pos hraw (dotProduct_self_pos (data.rawRow_ne active))

/-- Rescaling the unit product multiplier recovers the prescribed raw table. -/
theorem rescaled_unitProductMultiplier_eq_rawProductMultiplier
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    rescaledTightMultiplier data.unitProductMultiplier data.rawRow
      = data.rawProductMultiplier := by
  funext active
  have hnorm : data.rawRow active ⬝ᵥ data.rawRow active ≠ 0 :=
    ne_of_gt (dotProduct_self_pos (data.rawRow_ne active))
  rw [rescaledTightMultiplier, unitProductMultiplier]
  field_simp [hnorm]

/-- **THE RAW PRODUCT TABLE IS A STRICT CONVEX COMBINATION OF THE TWO ACTUAL
ENDPOINT TABLES.** -/
theorem exists_rawProductMultiplier_convex_endpoints
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    ∃ ratio : ℝ, 0 < ratio ∧ ratio < 1
      ∧ data.rawProductMultiplier = fun active =>
          (1-ratio)*data.lowerRawStationary.rawMultiplier active
            +ratio*data.upperRawStationary.rawMultiplier active := by
  let t0 := design.weight (data.relabel 0)
  let t1 := design.weight (data.relabel 1)
  let t2 := design.weight (data.relabel 2)
  let t3 := design.weight (data.relabel 3)
  let t4 := design.weight (data.relabel 4)
  have ht1 : 0 < t1 := design.weight_pos (data.relabel 1)
  have ht2 : 0 < t2 := design.weight_pos (data.relabel 2)
  have ht3 : 0 < t3 := design.weight_pos (data.relabel 3)
  have ht4 : 0 < t4 := design.weight_pos (data.relabel 4)
  rcases data.lowerRawStationary_eq_explicit with hlow0 | hlow3 <;>
    rcases data.upperRawStationary_eq_explicit with hup1 | hup2
  · refine ⟨t4/(t3+t4), div_pos ht4 (add_pos ht3 ht4),
      (div_lt_one (add_pos ht3 ht4)).2 (by linarith), ?_⟩
    rw [hlow0, hup1]
    simpa only [rawProductMultiplier] using
      fiveThreeRawProduct_eq_zero0_zero1_convex
        (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
        (add_pos ht3 ht4).ne'
  · refine ⟨t2/(t1+t2), div_pos ht2 (add_pos ht1 ht2),
      (div_lt_one (add_pos ht1 ht2)).2 (by linarith), ?_⟩
    rw [hlow0, hup2]
    simpa only [rawProductMultiplier] using
      fiveThreeRawProduct_eq_zero0_zero2_convex
        (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
        (add_pos ht1 ht2).ne'
  · refine ⟨t1/(t1+t2), div_pos ht1 (add_pos ht1 ht2),
      (div_lt_one (add_pos ht1 ht2)).2 (by linarith), ?_⟩
    rw [hlow3, hup1]
    simpa only [rawProductMultiplier] using
      fiveThreeRawProduct_eq_zero3_zero1_convex
        (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
        (add_pos ht1 ht2).ne'
  · refine ⟨t3/(t3+t4), div_pos ht3 (add_pos ht3 ht4),
      (div_lt_one (add_pos ht3 ht4)).2 (by linarith), ?_⟩
    rw [hlow3, hup2]
    simpa only [rawProductMultiplier] using
      fiveThreeRawProduct_eq_zero3_zero2_convex
        (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
        (add_pos ht3 ht4).ne'

/-- Raw rescaling can be inverted pointwise by multiplying by the raw squared
norm. -/
theorem rawStationary_mul_norm_eq_unit
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (unitMultiplier : Fin 8 → ℝ)
    (stationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple data.relabel)
      unitMultiplier data.tightRow) (active : Fin 8) :
    (data.rawStationaryOf unitMultiplier stationary).rawMultiplier active
        * (data.rawRow active ⬝ᵥ data.rawRow active)
      = unitMultiplier active := by
  change rescaledTightMultiplier unitMultiplier data.rawRow active
      * (data.rawRow active ⬝ᵥ data.rawRow active) = unitMultiplier active
  have hnorm : data.rawRow active ⬝ᵥ data.rawRow active ≠ 0 :=
    ne_of_gt (dotProduct_self_pos (data.rawRow_ne active))
  rw [rescaledTightMultiplier]
  field_simp [hnorm]

/-- The unit product multiplier is the same strict convex combination of the
two unit endpoint multipliers. -/
theorem exists_unitProductMultiplier_convex_endpoints
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    ∃ ratio : ℝ, 0 < ratio ∧ ratio < 1
      ∧ data.unitProductMultiplier = fun active =>
          (1-ratio)*data.lowerMultiplier active
            +ratio*data.upperMultiplier active := by
  obtain ⟨ratio, hratioPos, hratioLt, hraw⟩ :=
    data.exists_rawProductMultiplier_convex_endpoints
  refine ⟨ratio, hratioPos, hratioLt, ?_⟩
  funext active
  rw [unitProductMultiplier, hraw]
  change ((1-ratio)*data.lowerRawStationary.rawMultiplier active
      +ratio*data.upperRawStationary.rawMultiplier active)
        * (data.rawRow active ⬝ᵥ data.rawRow active)
      = (1-ratio)*data.lowerMultiplier active+ratio*data.upperMultiplier active
  have hlower : data.lowerRawStationary.rawMultiplier active
        * (data.rawRow active ⬝ᵥ data.rawRow active)
      = data.lowerMultiplier active := by
    simpa only [lowerRawStationary] using
      data.rawStationary_mul_norm_eq_unit data.lowerMultiplier
        data.stationary_lowerMultiplier active
  have hupper : data.upperRawStationary.rawMultiplier active
        * (data.rawRow active ⬝ᵥ data.rawRow active)
      = data.upperMultiplier active := by
    simpa only [upperRawStationary] using
      data.rawStationary_mul_norm_eq_unit data.upperMultiplier
        data.stationary_upperMultiplier active
  rw [add_mul, mul_assoc, mul_assoc, hlower, hupper]

/-- The raw product assembly has the stationary diagonal. -/
theorem rawProductAssembly_diagonal {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (label : Fin 5) :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      data.rawProductMultiplier data.rawRow label label = ((5 : ℕ) : ℝ)⁻¹ := by
  obtain ⟨ratio, _hratioPos, _hratioLt, hconvex⟩ :=
    data.exists_rawProductMultiplier_convex_endpoints
  have hlower : chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      data.lowerRawStationary.rawMultiplier data.rawRow label label
        = ((5 : ℕ) : ℝ)⁻¹ := by
    simpa only [rawRow] using data.lowerRawStationary.raw_diagonal label
  have hupper : chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      data.upperRawStationary.rawMultiplier data.rawRow label label
        = ((5 : ℕ) : ℝ)⁻¹ := by
    simpa only [rawRow] using data.upperRawStationary.raw_diagonal label
  rw [hconvex, chartMultiplierAssembly_convex]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hlower, hupper]
  ring

/-- The raw product assembly commutes with the design projection. -/
theorem rawProductAssembly_commutes {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    projectionOfDesign design *
        chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.rawProductMultiplier data.rawRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.rawProductMultiplier data.rawRow * projectionOfDesign design := by
  obtain ⟨ratio, _hratioPos, _hratioLt, hconvex⟩ :=
    data.exists_rawProductMultiplier_convex_endpoints
  have hlower : projectionOfDesign design *
        chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.lowerRawStationary.rawMultiplier data.rawRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.lowerRawStationary.rawMultiplier data.rawRow
          * projectionOfDesign design := by
    simpa only [rawRow] using data.lowerRawStationary.raw_commutes
  have hupper : projectionOfDesign design *
        chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.upperRawStationary.rawMultiplier data.rawRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.upperRawStationary.rawMultiplier data.rawRow
          * projectionOfDesign design := by
    simpa only [rawRow] using data.upperRawStationary.raw_commutes
  rw [hconvex, chartMultiplierAssembly_convex]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, hlower, hupper]

/-- Normalized and raw product assemblies are identical. -/
theorem unitProductAssembly_eq_rawProductAssembly
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        data.unitProductMultiplier data.tightRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          data.rawProductMultiplier data.rawRow := by
  rw [data.tightRow_eq_explicit]
  change chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      data.unitProductMultiplier
        (fun active => normalizedDirection (data.rawRow active))
    = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        data.rawProductMultiplier data.rawRow
  rw [chartMultiplierAssembly_normalized_eq_rescaled_raw
    (Finset.univ : Finset (Fin 8)) data.unitProductMultiplier data.rawRow
    (fun active _ => data.rawRow_ne active),
    data.rescaled_unitProductMultiplier_eq_rawProductMultiplier]

/-- **THE EXPLICIT PRODUCT MULTIPLIER IS STRICT STATIONARY DATA.** -/
theorem stationary_unitProductMultiplier
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
      (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple data.relabel)
      data.unitProductMultiplier data.tightRow := by
  have hdiag : ∀ label : Fin 5,
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        data.unitProductMultiplier data.tightRow label label = ((5 : ℕ) : ℝ)⁻¹ := by
    intro label
    rw [data.unitProductAssembly_eq_rawProductAssembly]
    exact data.rawProductAssembly_diagonal label
  have hmass : ∑ active : Fin 8, data.unitProductMultiplier active = 1 := by
    obtain ⟨ratio, _hratioPos, _hratioLt, hconvex⟩ :=
      data.exists_unitProductMultiplier_convex_endpoints
    rw [hconvex, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlower : ∑ active : Fin 8, data.lowerMultiplier active = 1 := by
      simpa using data.stationary_lowerMultiplier.activeWeight_sum_one
    have hupper : ∑ active : Fin 8, data.upperMultiplier active = 1 := by
      simpa using data.stationary_upperMultiplier.activeWeight_sum_one
    rw [hlower, hupper]
    ring
  exact
    { isSymmetric := data.stationary.isSymmetric
      isIdempotent := data.stationary.isIdempotent
      hasTraceRank := data.stationary.hasTraceRank
      weight_pos := data.stationary.weight_pos
      weight_sum_one := data.stationary.weight_sum_one
      activeWeight_nonneg := fun active _ => (data.unitProductMultiplier_pos active).le
      activeWeight_sum_one := by simpa using hmass
      activeSubset_card := data.stationary.activeSubset_card
      tightDir_unit := data.stationary.tightDir_unit
      tightDir_support := data.stationary.tightDir_support
      tightDir_isTight := data.stationary.tightDir_isTight
      assembly_diagonal := hdiag
      assembly_commutes := by
        rw [data.unitProductAssembly_eq_rawProductAssembly,
          data.rawProductAssembly_commutes] }

/-- **THE RAW PRODUCT FORM IS AN ACTUAL PHYSICAL-NULL COST.** -/
theorem physicalCost_unitProductMultiplier_eq_rawProductForm
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    fiveThreePhysicalCost design data.relabel data.unitProductMultiplier
        data.tightRow inserted = data.rawProductForm inserted := by
  have hcost := data.physicalCost_eq_five_mul_rawAssemblyForm
    data.unitProductMultiplier data.stationary_unitProductMultiplier inserted
  have hraw :
      (data.rawStationaryOf data.unitProductMultiplier
        data.stationary_unitProductMultiplier).rawMultiplier
        = data.rawProductMultiplier := by
    change rescaledTightMultiplier data.unitProductMultiplier data.rawRow
      = data.rawProductMultiplier
    exact data.rescaled_unitProductMultiplier_eq_rawProductMultiplier
  rw [hraw] at hcost
  simpa only [rawProductForm, rawMultiplierForm, rawProductMultiplier] using hcost

end FiveThreeOrientedCheckerboardData

end

end Gtz
