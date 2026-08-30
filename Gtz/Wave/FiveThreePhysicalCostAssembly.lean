/-
# The physical cost is one chart-assembly quadratic form

The raw physical null transported from a chart-tight row is

```
  uRaw_T = M_T^T D_T x_T.
```

For an inserted vector `v`, put `z_c = sqrt(t_c) (g_c.v)`, equivalently
`z = scaledAtomRows D * v`.  Support of `x_T` gives

```
  v.uRaw_T = x_T.z.
```

After multiplying the ray cost by the correctly normalized physical
multiplier, the raw-null norm cancels.  Summing over the eight triples yields

```
  PhysicalCost(v) = 5 z^T Xi z,
```

where `Xi` is the chart multiplier assembly.  This is the exact interface for
the checkerboard endpoint analysis.
-/
import Gtz.Wave.FiveThreePhysicalSlopeCost
import Gtz.Quantitative.PrivateAtomQuantization

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

noncomputable section

/-- The raw transported design-null reading is the chart-tight row's reading
of the scaled inserted vector. -/
theorem dot_chartTightDesignRawNull_eq_dot_tightRow_scaledAtomRows
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ) (inserted : Fin rank → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    inserted ⬝ᵥ chartTightDesignRawNull design selected hcard tightRow
      = tightRow ⬝ᵥ (scaledAtomRows design *ᵥ inserted) := by
  let pick := selected.orderEmbOfFin hcard
  let localRow := chartTightLocalRow selected hcard tightRow
  let weighted := chartTightWeightedLocalRow design selected hcard tightRow
  let rows := selectedAtomRows design pick
  let rawNull := chartTightDesignRawNull design selected hcard tightRow
  change inserted ⬝ᵥ rawNull = tightRow ⬝ᵥ (scaledAtomRows design *ᵥ inserted)
  have hmatrixPairing := mulVec_dotProduct_transpose rowsᵀ weighted inserted
  rw [Matrix.transpose_transpose] at hmatrixPairing
  have hlocal : weighted ⬝ᵥ (rows *ᵥ inserted)
      = ∑ localIndex : Fin rank,
          tightRow (pick localIndex)
            * (scaledAtomRows design *ᵥ inserted) (pick localIndex) := by
    rw [dotProduct]
    apply Finset.sum_congr rfl
    intro localIndex _
    have hweighted : weighted localIndex
        = Real.sqrt (design.weight (pick localIndex)) * localRow localIndex :=
      sqrtWeightDiagonal_mulVec_apply design pick localRow localIndex
    have hscaled : (scaledAtomRows design *ᵥ inserted) (pick localIndex)
        = Real.sqrt (design.weight (pick localIndex))
            * (rows *ᵥ inserted) localIndex := by
      dsimp only [rows]
      simp only [scaledAtomRows, selectedAtomRows, Matrix.mulVec, Matrix.of_apply,
        dotProduct]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro coordinate _
      ring
    rw [hweighted, hscaled]
    dsimp only [localRow, chartTightLocalRow]
    ring
  have hambient : tightRow ⬝ᵥ (scaledAtomRows design *ᵥ inserted)
      = ∑ localIndex : Fin rank,
          tightRow (pick localIndex)
            * (scaledAtomRows design *ᵥ inserted) (pick localIndex) := by
    rw [dotProduct]
    rw [sum_eq_sum_of_vanishes_offSubset
      (fun label => tightRow label * (scaledAtomRows design *ᵥ inserted) label)
      (fun label hnotMem => by
        rw [htight.hasSupport label hnotMem, zero_mul])]
    exact sum_selected_eq_sum_pick pick pick.injective
      (image_orderEmbOfFin hcard)
      (fun label => tightRow label * (scaledAtomRows design *ᵥ inserted) label)
  have hraw : rawNull = rowsᵀ *ᵥ weighted := rfl
  rw [dotProduct_comm inserted rawNull, hraw, hmatrixPairing, hlocal, ← hambient]

/-- **THE PHYSICAL COST IS FIVE TIMES THE ASSEMBLY FORM.** -/
theorem fiveThreePhysicalCost_eq_five_mul_assemblyForm
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (chartMultiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (inserted : Fin 3 → ℝ)
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) chartMultiplier tightRow) :
    fiveThreePhysicalCost design relabel chartMultiplier tightRow inserted
      = 5 * ((scaledAtomRows design *ᵥ inserted) ⬝ᵥ
          (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            chartMultiplier tightRow *ᵥ (scaledAtomRows design *ᵥ inserted))) := by
  let scaled := scaledAtomRows design *ᵥ inserted
  have htight : ∀ active : Fin 8,
      IsChartTightDirection (projectionOfDesign design) design.weight 0
        (relabeledFiveThreeActiveTriple relabel active) (tightRow active) :=
    fun active =>
      { isUnit := hstationary.tightDir_unit active (Finset.mem_univ active)
        hasSupport := hstationary.tightDir_support active (Finset.mem_univ active)
        isTight := hstationary.tightDir_isTight active (Finset.mem_univ active) }
  have hterm : ∀ active : Fin 8,
      fiveThreePhysicalNullMultiplier design relabel chartMultiplier tightRow active
          * fiveThreePhysicalActiveCost design relabel tightRow inserted active
        = 5 * chartMultiplier active * (tightRow active ⬝ᵥ scaled) ^ 2 := by
    intro active
    let selected := relabeledFiveThreeActiveTriple relabel active
    let hcard := relabeledFiveThreeActiveTriple_card_three relabel active
    let rawNull := chartTightDesignRawNull design selected hcard (tightRow active)
    have hrawNe : rawNull ≠ 0 :=
      chartTightDesignRawNull_ne_zero design selected hcard
        (tightRow active) (htight active)
    have hleverageNe : leverageOf rawNull ≠ 0 := by
      rw [leverageOf, ← dotProduct_self_eq_sum_sq]
      exact ne_of_gt (dotProduct_self_pos hrawNe)
    have hreading : inserted ⬝ᵥ rawNull = tightRow active ⬝ᵥ scaled :=
      dot_chartTightDesignRawNull_eq_dot_tightRow_scaledAtomRows
        design selected hcard (tightRow active) inserted (htight active)
    rw [fiveThreePhysicalNullMultiplier, fiveThreePhysicalActiveCost,
      physicalNullRayCost]
    change 5 * chartMultiplier active * leverageOf rawNull
        * ((inserted ⬝ᵥ rawNull) ^ 2 / leverageOf rawNull)
      = 5 * chartMultiplier active * (tightRow active ⬝ᵥ scaled) ^ 2
    rw [hreading]
    field_simp [hleverageNe]
  rw [fiveThreePhysicalCost]
  simp_rw [hterm]
  rw [dotProduct_mulVec_chartMultiplierAssembly]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro active _
  ring

end

end Gtz
