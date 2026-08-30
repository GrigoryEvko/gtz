/-
# Transporting a chart-tight row to the design null line

For a rank-sized selection, the weighted projection block and the selected
Gram gap are related by a positive diagonal congruence.  A chart-tight row at
value zero therefore determines a Gram-kernel vector.  Applying the transpose
of the selected atom-row matrix turns that Gram-kernel vector into an actual
null vector of the design triple gap.

This module makes that kernel transport explicit.  It is the missing literal
bridge between the `Fin 8` chart rows carrying the positive multiplier and the
three-dimensional null probes used by finite deflation slopes.
-/
import Gtz.Wave.FiveThreeUniformActiveFloor
import Gtz.Quantitative.ElementaryValueFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- Restrict an ambient chart row to a rank-sized selected block. -/
def chartTightLocalRow
    {size rank : ℕ} (selected : Finset (Fin size))
    (hcard : selected.card = rank) (tightRow : Fin size → ℝ) :
    Fin rank → ℝ :=
  fun localIndex => tightRow (selected.orderEmbOfFin hcard localIndex)

/-- Multiply the local chart row by the positive square-root weight diagonal. -/
def chartTightWeightedLocalRow
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ) : Fin rank → ℝ :=
  sqrtWeightDiagonal design (selected.orderEmbOfFin hcard) *ᵥ
    chartTightLocalRow selected hcard tightRow

/-- The raw design-space null transported from one chart-tight row. -/
def chartTightDesignRawNull
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ) : Fin rank → ℝ :=
  (selectedAtomRows design (selected.orderEmbOfFin hcard))ᵀ *ᵥ
    chartTightWeightedLocalRow design selected hcard tightRow

/-- A chart-tight row at value zero gives a kernel vector of its weighted
projection block. -/
theorem projectionBlock_mulVec_chartTightLocalRow_eq_zero
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    ((projectionOfDesign design).submatrix
        (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
      - Matrix.diagonal
        (fun localIndex => design.weight (selected.orderEmbOfFin hcard localIndex)))
      *ᵥ chartTightLocalRow selected hcard tightRow = 0 := by
  let pick := selected.orderEmbOfFin hcard
  let localRow := chartTightLocalRow selected hcard tightRow
  have hspread : tightRow = selectionInjection pick *ᵥ localRow := by
    exact eq_selectionInjection_mulVec_of_support selected hcard htight.hasSupport
  have hblockShape :
      (chartStationaryGap (projectionOfDesign design) design.weight).submatrix pick pick
        = (projectionOfDesign design).submatrix pick pick
            - Matrix.diagonal (fun localIndex => design.weight (pick localIndex)) := by
    ext left right
    by_cases heq : left = right
    · subst right
      simp [chartStationaryGap]
    · have hpick : pick left ≠ pick right := fun h => heq (pick.injective h)
      simp [chartStationaryGap, heq, hpick]
  funext localIndex
  rw [← hblockShape]
  rw [← mulVec_selectionInjection_apply
    (chartStationaryGap (projectionOfDesign design) design.weight)
    pick localRow localIndex]
  rw [← hspread]
  change (chartStationaryGap (projectionOfDesign design) design.weight *ᵥ tightRow)
    (pick localIndex) = 0
  simpa only [zero_mul] using htight.isTight (pick localIndex)
    (selected.orderEmbOfFin_mem hcard localIndex)

/-- The positive diagonal congruence transports the chart kernel to the
selected Gram kernel. -/
theorem selectedGramGap_mulVec_chartTightWeightedLocalRow_eq_zero
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    (selectedAtomRows design (selected.orderEmbOfFin hcard)
        * (selectedAtomRows design (selected.orderEmbOfFin hcard))ᵀ - 1)
      *ᵥ chartTightWeightedLocalRow design selected hcard tightRow = 0 := by
  let pick := selected.orderEmbOfFin hcard
  let localRow := chartTightLocalRow selected hcard tightRow
  let weighted := chartTightWeightedLocalRow design selected hcard tightRow
  have hblock := projectionBlock_mulVec_chartTightLocalRow_eq_zero
    design selected hcard tightRow htight
  rw [projectionBlock_sub_weightDiagonal] at hblock
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hblock
  change (sqrtWeightDiagonal design pick)ᵀ *ᵥ
      ((selectedAtomRows design pick * (selectedAtomRows design pick)ᵀ - 1)
        *ᵥ weighted) = 0 at hblock
  let residue :=
    (selectedAtomRows design pick * (selectedAtomRows design pick)ᵀ - 1)
      *ᵥ weighted
  funext localIndex
  have hcoordinate := congrFun hblock localIndex
  have hsqrtPos : 0 < Real.sqrt (design.weight (pick localIndex)) :=
    Real.sqrt_pos.mpr (design.weight_pos (pick localIndex))
  have hdiagonal :
      ((sqrtWeightDiagonal design pick)ᵀ *ᵥ residue) localIndex
        = Real.sqrt (design.weight (pick localIndex)) * residue localIndex := by
    simp only [sqrtWeightDiagonal, Matrix.mulVec, Matrix.transpose_apply,
      Matrix.diagonal_apply]
    rw [dotProduct]
    rw [Finset.sum_eq_single_of_mem localIndex (Finset.mem_univ _)
      (fun other _ hother => by simp [hother])]
    simp
  rw [hdiagonal] at hcoordinate
  exact (mul_eq_zero.mp hcoordinate).resolve_left (ne_of_gt hsqrtPos)

/-- The raw transported design null is genuinely nonzero. -/
theorem chartTightDesignRawNull_ne_zero
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    chartTightDesignRawNull design selected hcard tightRow ≠ 0 := by
  let pick := selected.orderEmbOfFin hcard
  let localRow := chartTightLocalRow selected hcard tightRow
  let weighted := chartTightWeightedLocalRow design selected hcard tightRow
  let rows := selectedAtomRows design pick
  have hlocalUnit : localRow ⬝ᵥ localRow = 1 := by
    have hlength := dotProduct_self_pick_eq_of_support pick pick.injective
      (image_orderEmbOfFin hcard) htight.hasSupport
    change localRow ⬝ᵥ localRow = tightRow ⬝ᵥ tightRow at hlength
    rw [htight.isUnit] at hlength
    exact hlength
  have hlocalNe : localRow ≠ 0 := ne_zero_of_dotProduct_self_eq_one hlocalUnit
  have hweightedNe : weighted ≠ 0 := by
    intro hzero
    apply hlocalNe
    funext localIndex
    have hcoordinate := congrFun hzero localIndex
    have hsqrtNe : Real.sqrt (design.weight (pick localIndex)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (design.weight_pos (pick localIndex)))
    have hdiagonal : weighted localIndex
        = Real.sqrt (design.weight (pick localIndex)) * localRow localIndex := by
      dsimp only [weighted, localRow, pick]
      simp [chartTightWeightedLocalRow, sqrtWeightDiagonal, Matrix.mulVec]
    rw [hdiagonal] at hcoordinate
    exact (mul_eq_zero.mp hcoordinate).resolve_left hsqrtNe
  have hgramNull :=
    selectedGramGap_mulVec_chartTightWeightedLocalRow_eq_zero
      design selected hcard tightRow htight
  have hfixed : rows *ᵥ (rowsᵀ *ᵥ weighted) = weighted := by
    change (rows * rowsᵀ - 1) *ᵥ weighted = 0 at hgramNull
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hgramNull
    simpa only [Matrix.mulVec_mulVec] using sub_eq_zero.mp hgramNull
  intro hrawZero
  change rowsᵀ *ᵥ weighted = 0 at hrawZero
  rw [hrawZero, Matrix.mulVec_zero] at hfixed
  exact hweightedNe hfixed.symm

/-- **THE CHART-TIGHT / DESIGN-NULL TRANSPORT.** -/
theorem chartTightDesignRawNull_isNull
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    (subsetSum design selected - 1) *ᵥ
      chartTightDesignRawNull design selected hcard tightRow = 0 := by
  let pick := selected.orderEmbOfFin hcard
  let weighted := chartTightWeightedLocalRow design selected hcard tightRow
  let rows := selectedAtomRows design pick
  have hgramNull :=
    selectedGramGap_mulVec_chartTightWeightedLocalRow_eq_zero
      design selected hcard tightRow htight
  have hsum : rowsᵀ * rows = subsetSum design selected := by
    have hraw := transpose_mul_selectedAtomRows design pick pick.injective
    rwa [image_orderEmbOfFin hcard] at hraw
  rw [← hsum]
  change (rowsᵀ * rows - 1) *ᵥ (rowsᵀ *ᵥ weighted) = 0
  have hfixed : rows *ᵥ (rowsᵀ *ᵥ weighted) = weighted := by
    change (rows * rowsᵀ - 1) *ᵥ weighted = 0 at hgramNull
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hgramNull
    simpa only [Matrix.mulVec_mulVec] using sub_eq_zero.mp hgramNull
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec]
  rw [hfixed, sub_self]

/-- The normalized transported row is an actual unit null of the selected
design gap. -/
theorem exists_unit_designNull_on_chartTightRay
    {size : ℕ} (design : WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow) :
    ∃ scale : ℝ, scale ≠ 0
      ∧ (subsetSum design selected - 1) *ᵥ
          (scale • chartTightDesignRawNull design selected hcard tightRow) = 0
      ∧ (scale • chartTightDesignRawNull design selected hcard tightRow) ⬝ᵥ
          (scale • chartTightDesignRawNull design selected hcard tightRow) = 1 := by
  exact exists_unit_null_of_mulVec_eq_zero
    (chartTightDesignRawNull_isNull design selected hcard tightRow htight)
    (chartTightDesignRawNull_ne_zero design selected hcard tightRow htight)

/-- Every relabeled canonical active triple has cardinality three. -/
theorem relabeledFiveThreeActiveTriple_card_three
    (relabel : Equiv.Perm (Fin 5)) (active : Fin 8) :
    (relabeledFiveThreeActiveTriple relabel active).card = 3 := by
  fin_cases active <;>
    simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple]

/-- **THE POSITIVE MULTIPLIER, COMMON FLOOR, AND CHART-TRANSPORTED DESIGN
NULLS SHARE ONE LITERAL `Fin 8` INDEXING.**

For each active label, the raw design null transported from the explicit
chart-tight row is a nonzero multiple of the unit design null carrying the
common transverse floor.  Hence every orientation-insensitive null reading
(in particular every squared erased-atom slope) may be moved between the two
representatives without another selection choice. -/
theorem exists_positive_finEight_commonFloor_chartNullRays_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5)) (multiplier : Fin 8 → ℝ)
      (tightRow : Fin 8 → Fin 5 → ℝ)
      (nullProbe : Fin 8 → Fin 3 → ℝ) (commonFloor : ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
      ∧ (∀ active : Fin 8, 0 < multiplier active)
      ∧ 0 < commonFloor
      ∧ ∀ active : Fin 8,
          nullProbe active ⬝ᵥ nullProbe active = 1
          ∧ (subsetSum design (relabeledFiveThreeActiveTriple relabel active) - 1)
              *ᵥ nullProbe active = 0
          ∧ KernelIsLine
              (subsetSum design (relabeledFiveThreeActiveTriple relabel active) - 1)
              (nullProbe active)
          ∧ (∀ probe : Fin 3 → ℝ,
              probe ⬝ᵥ nullProbe active = 0 →
                commonFloor * (probe ⬝ᵥ probe)
                  ≤ probe ⬝ᵥ
                    ((subsetSum design
                      (relabeledFiveThreeActiveTriple relabel active) - 1) *ᵥ probe))
          ∧ ∃ coefficient : ℝ, coefficient ≠ 0
              ∧ chartTightDesignRawNull design
                  (relabeledFiveThreeActiveTriple relabel active)
                  (relabeledFiveThreeActiveTriple_card_three relabel active)
                  (tightRow active)
                = coefficient • nullProbe active := by
  obtain ⟨relabel, multiplier, tightRow, nullProbe, commonFloor,
      hstationary, hpositive, hcommonFloorPos, hactive⟩ :=
    exists_positive_finEight_stationary_commonTransverseFloor_fiveThree
      design htie hprimitive
  refine ⟨relabel, multiplier, tightRow, nullProbe, commonFloor,
    hstationary, hpositive, hcommonFloorPos, fun active => ?_⟩
  rcases hactive active with ⟨hunit, hnull, hkernelLine, hfloor⟩
  let selected := relabeledFiveThreeActiveTriple relabel active
  let hcard : selected.card = 3 :=
    relabeledFiveThreeActiveTriple_card_three relabel active
  have htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected (tightRow active) :=
    { isUnit := hstationary.tightDir_unit active (Finset.mem_univ active)
      hasSupport := hstationary.tightDir_support active (Finset.mem_univ active)
      isTight := hstationary.tightDir_isTight active (Finset.mem_univ active) }
  have hrawNull : (subsetSum design selected - 1) *ᵥ
      chartTightDesignRawNull design selected hcard (tightRow active) = 0 :=
    chartTightDesignRawNull_isNull design selected hcard (tightRow active) htight
  have hrawNe : chartTightDesignRawNull design selected hcard (tightRow active) ≠ 0 :=
    chartTightDesignRawNull_ne_zero design selected hcard (tightRow active) htight
  obtain ⟨coefficient, hcoefficient⟩ :=
    hkernelLine (chartTightDesignRawNull design selected hcard (tightRow active))
      hrawNull
  have hcoefficientNe : coefficient ≠ 0 := by
    intro hzero
    apply hrawNe
    rw [hcoefficient, hzero, zero_smul]
  refine ⟨hunit, hnull, hkernelLine, hfloor,
    ⟨coefficient, hcoefficientNe, ?_⟩⟩
  simpa only [selected, hcard] using hcoefficient

end

end Gtz
