/-
# The physical-null probability multiplier at five-three

The stationary multiplier is normalized on unit chart-tight rows.  The
finite-deflation slope is read on unit nulls in the physical three-dimensional
design space.  Transport through the positive diagonal Gram congruence changes
the row norm, so the chart multiplier cannot be reused without rescaling.

For an active triple `T`, let `uRaw_T` be the design null transported from its
unit chart row.  The correct physical coefficient is

```
  nu_T = 5 * mu_T * |uRaw_T|^2.
```

This module proves that the eight `nu_T` are strictly positive and sum to one.
The factor five is forced by the stationary diagonal and the design weight
normalization; it is not a convention.
-/
import Gtz.Wave.FiveThreeChartDesignNullTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- Entrywise action of the selected square-root weight diagonal. -/
theorem sqrtWeightDiagonal_mulVec_apply
    {size rank : ℕ} (design : WeightedDesign size rank)
    (pick : Fin rank → Fin size) (probe : Fin rank → ℝ)
    (localIndex : Fin rank) :
    (sqrtWeightDiagonal design pick *ᵥ probe) localIndex
      = Real.sqrt (design.weight (pick localIndex)) * probe localIndex := by
  simp only [sqrtWeightDiagonal, Matrix.mulVec, Matrix.diagonal_apply]
  rw [dotProduct]
  rw [Finset.sum_eq_single_of_mem localIndex (Finset.mem_univ _)
    (fun other _ hother => by simp [Ne.symm hother])]
  simp

/-- The norm of the raw transported design null is the norm of the weighted
local Gram-kernel row. -/
theorem leverage_chartTightDesignRawNull_eq_weightedLocalRow
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    leverageOf (chartTightDesignRawNull design selected hcard tightRow)
      = leverageOf (chartTightWeightedLocalRow design selected hcard tightRow) := by
  let pick := selected.orderEmbOfFin hcard
  let weighted := chartTightWeightedLocalRow design selected hcard tightRow
  let rows := selectedAtomRows design pick
  let rawNull := chartTightDesignRawNull design selected hcard tightRow
  have hgramNull :=
    selectedGramGap_mulVec_chartTightWeightedLocalRow_eq_zero
      design selected hcard tightRow htight
  have hfixed : rows *ᵥ (rowsᵀ *ᵥ weighted) = weighted := by
    change (rows * rowsᵀ - 1) *ᵥ weighted = 0 at hgramNull
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hgramNull
    simpa only [Matrix.mulVec_mulVec] using sub_eq_zero.mp hgramNull
  have hpairing := mulVec_dotProduct_transpose rowsᵀ weighted rawNull
  have hraw : rawNull = rowsᵀ *ᵥ weighted := rfl
  rw [hraw, Matrix.transpose_transpose, hfixed] at hpairing
  rw [leverageOf, leverageOf, ← dotProduct_self_eq_sum_sq,
    ← dotProduct_self_eq_sum_sq]
  exact hpairing

/-- The weighted local-row norm is the ambient design-weighted square sum of
the chart-tight row. -/
theorem leverage_chartTightWeightedLocalRow_eq_sum_weight_mul_sq
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    leverageOf (chartTightWeightedLocalRow design selected hcard tightRow)
      = ∑ label : Fin size, design.weight label * tightRow label ^ 2 := by
  let pick := selected.orderEmbOfFin hcard
  let localRow := chartTightLocalRow selected hcard tightRow
  let weighted := chartTightWeightedLocalRow design selected hcard tightRow
  have hlocalSum : leverageOf weighted
      = ∑ localIndex : Fin rank,
          design.weight (pick localIndex) * tightRow (pick localIndex) ^ 2 := by
    rw [leverageOf]
    apply Finset.sum_congr rfl
    intro localIndex _
    have hweighted : weighted localIndex
        = Real.sqrt (design.weight (pick localIndex)) * localRow localIndex := by
      exact sqrtWeightDiagonal_mulVec_apply design pick localRow localIndex
    rw [hweighted, mul_pow,
      Real.sq_sqrt (design.weight_pos (pick localIndex)).le]
    rfl
  rw [hlocalSum]
  have hselected := sum_selected_eq_sum_pick pick pick.injective
    (image_orderEmbOfFin hcard)
    (fun label => design.weight label * tightRow label ^ 2)
  rw [← hselected]
  symm
  exact sum_eq_sum_of_vanishes_offSubset
    (fun label => design.weight label * tightRow label ^ 2)
    (fun label hnotMem => by
      rw [htight.hasSupport label hnotMem, zero_pow (by norm_num), mul_zero])

/-- The raw physical-null norm is therefore the ambient weighted square sum
of its chart-tight row. -/
theorem leverage_chartTightDesignRawNull_eq_sum_weight_mul_sq
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    leverageOf (chartTightDesignRawNull design selected hcard tightRow)
      = ∑ label : Fin size, design.weight label * tightRow label ^ 2 := by
  rw [leverage_chartTightDesignRawNull_eq_weightedLocalRow
    design selected hcard tightRow htight,
    leverage_chartTightWeightedLocalRow_eq_sum_weight_mul_sq
      design selected hcard tightRow htight]

/-- The physical-null multiplier obtained from a chart multiplier. -/
noncomputable def fiveThreePhysicalNullMultiplier
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (chartMultiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (active : Fin 8) : ℝ :=
  5 * chartMultiplier active *
    leverageOf (chartTightDesignRawNull design
      (relabeledFiveThreeActiveTriple relabel active)
      (relabeledFiveThreeActiveTriple_card_three relabel active)
      (tightRow active))

/-- **THE CHART MULTIPLIER'S RAW PHYSICAL-NULL MASS IS EXACTLY `1/5`.** -/
theorem sum_chartMultiplier_mul_physicalNullLeverage_eq_one_fifth
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (chartMultiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) chartMultiplier tightRow) :
    ∑ active : Fin 8, chartMultiplier active *
        leverageOf (chartTightDesignRawNull design
          (relabeledFiveThreeActiveTriple relabel active)
          (relabeledFiveThreeActiveTriple_card_three relabel active)
          (tightRow active)) = 1 / 5 := by
  have htight : ∀ active : Fin 8,
      IsChartTightDirection (projectionOfDesign design) design.weight 0
        (relabeledFiveThreeActiveTriple relabel active) (tightRow active) :=
    fun active =>
      { isUnit := hstationary.tightDir_unit active (Finset.mem_univ active)
        hasSupport := hstationary.tightDir_support active (Finset.mem_univ active)
        isTight := hstationary.tightDir_isTight active (Finset.mem_univ active) }
  simp_rw [leverage_chartTightDesignRawNull_eq_sum_weight_mul_sq
    design _ _ _ (htight _)]
  calc
    ∑ active : Fin 8, chartMultiplier active *
        ∑ label : Fin 5, design.weight label * tightRow active label ^ 2
        = ∑ label : Fin 5, design.weight label *
            ∑ active : Fin 8,
              chartMultiplier active * tightRow active label ^ 2 := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro label _
                apply Finset.sum_congr rfl
                intro active _
                ring
    _ = ∑ label : Fin 5, design.weight label * (1 / 5) := by
          apply Finset.sum_congr rfl
          intro label _
          rw [← chartMultiplierAssembly_diagonal]
          rw [hstationary.assembly_diagonal label]
          norm_num
    _ = 1 / 5 := by
          rw [← Finset.sum_mul, hstationary.weight_sum_one, one_mul]

/-- **THE PHYSICAL-NULL COEFFICIENTS FORM A STRICT PROBABILITY
DISTRIBUTION.** -/
theorem fiveThreePhysicalNullMultiplier_probability
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (chartMultiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) chartMultiplier tightRow)
    (hpositive : ∀ active : Fin 8, 0 < chartMultiplier active) :
    (∀ active : Fin 8,
      0 < fiveThreePhysicalNullMultiplier design relabel
        chartMultiplier tightRow active)
      ∧ ∑ active : Fin 8,
        fiveThreePhysicalNullMultiplier design relabel
          chartMultiplier tightRow active = 1 := by
  constructor
  · intro active
    have htight : IsChartTightDirection (projectionOfDesign design)
        design.weight 0 (relabeledFiveThreeActiveTriple relabel active)
        (tightRow active) :=
      { isUnit := hstationary.tightDir_unit active (Finset.mem_univ active)
        hasSupport := hstationary.tightDir_support active (Finset.mem_univ active)
        isTight := hstationary.tightDir_isTight active (Finset.mem_univ active) }
    have hrawNe := chartTightDesignRawNull_ne_zero design
      (relabeledFiveThreeActiveTriple relabel active)
      (relabeledFiveThreeActiveTriple_card_three relabel active)
      (tightRow active) htight
    have hrawPos : 0 < leverageOf (chartTightDesignRawNull design
        (relabeledFiveThreeActiveTriple relabel active)
        (relabeledFiveThreeActiveTriple_card_three relabel active)
        (tightRow active)) := by
      rw [leverageOf, ← dotProduct_self_eq_sum_sq]
      exact dotProduct_self_pos hrawNe
    exact mul_pos (mul_pos (by norm_num) (hpositive active)) hrawPos
  · have hmass :=
      sum_chartMultiplier_mul_physicalNullLeverage_eq_one_fifth
        design relabel chartMultiplier tightRow hstationary
    calc
      ∑ active : Fin 8,
          fiveThreePhysicalNullMultiplier design relabel
            chartMultiplier tightRow active
          = 5 * ∑ active : Fin 8, chartMultiplier active *
              leverageOf (chartTightDesignRawNull design
                (relabeledFiveThreeActiveTriple relabel active)
                (relabeledFiveThreeActiveTriple_card_three relabel active)
                (tightRow active)) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro active _
                  rw [fiveThreePhysicalNullMultiplier]
                  ring
      _ = 1 := by rw [hmass]; norm_num

/-- Every primitive five-three tie carries the physical-null probability
multiplier on the same explicit active family. -/
theorem exists_fiveThreePhysicalNullMultiplier_probability
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5)) (chartMultiplier : Fin 8 → ℝ)
      (tightRow : Fin 8 → Fin 5 → ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) chartMultiplier tightRow
      ∧ (∀ active : Fin 8, 0 < chartMultiplier active)
      ∧ (∀ active : Fin 8, 0 < fiveThreePhysicalNullMultiplier design relabel
          chartMultiplier tightRow active)
      ∧ ∑ active : Fin 8, fiveThreePhysicalNullMultiplier design relabel
          chartMultiplier tightRow active = 1 := by
  obtain ⟨relabel, chartMultiplier, tightRow, hstationary, hpositive⟩ :=
    exists_positive_finEight_stationary_fiveThree design htie hprimitive
  obtain ⟨hphysicalPos, hphysicalMass⟩ :=
    fiveThreePhysicalNullMultiplier_probability design relabel
      chartMultiplier tightRow hstationary hpositive
  exact ⟨relabel, chartMultiplier, tightRow, hstationary, hpositive,
    hphysicalPos, hphysicalMass⟩

end

end Gtz
