/-
# Floor atoms of a crux, and the level cell with at most one zero weight

## The floor atoms

An atom of a chart stationary datum is a floor atom when its weight is `-value`.
The kernel theorem `Gtz.false_of_two_floorAtoms` says that a datum on the chart of
a parallel-free rank-three design, strictly inside the value window, has no two
distinct floor atoms.  A crux has no parallel pair, its value is negative, and
its value is strictly above `-1/6` by (E7).  So a crux has at most one floor atom
(`SixThreeCrux.false_of_two_floor_atoms`).

## The cell with at most one zero weight

A zero weight of the shifted chart point of `Gtz/Wave/EllipticLevelChartCell.lean`
is a floor atom.  So the shifted point of a crux has at most one zero weight, and
the level cell needs only the elliptic chart points with at most one zero weight.
The capstone is `gtzWeighted_six_three_of_ellipticStrictLevelChartCellAtMostOneZero`.
On the positive-weight part of this cell the target already gives the strict
dominator (`Gtz.exists_posDef_chartLevelGap_submatrix_of_gtzWeighted_six_three`).
What is open is the face of exactly one zero weight.
-/
import Gtz.Wave.EllipticLevelChartCell
import Gtz.Quantitative.ZeroLeakClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size : ℕ} {activeIndex : Type*}

/-! ## The crux has at most one floor atom -/

/-- **A CRUX HAS AT MOST ONE FLOOR ATOM.**  Two distinct atoms of a crux cannot
both sit at the weight floor of a chart stationary datum at the crux value. -/
theorem SixThreeCrux.false_of_two_floor_atoms (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    {firstAtom secondAtom : Fin 6} (hdistinct : firstAtom ≠ secondAtom)
    (hfirst : crux.design.weight firstAtom = -chartObjective (chartPointOfDesign crux.design))
    (hsecond : crux.design.weight secondAtom
      = -chartObjective (chartPointOfDesign crux.design)) : False := by
  have hdata' : IsChartStationaryData 3 (projectionOfDesign crux.design) crux.design.weight
      (chartObjective (chartPointOfDesign crux.design)) activeSet activeSubset activeWeight
      tightDir := hdata
  have hinterior := neg_inv_size_lt_value_of_isChartStationaryData crux.design rfl
    (isChartArgmaxValue_chartObjective (chartPointOfDesign crux.design)) hdata
  exact false_of_two_floorAtoms crux.design crux.hasNoParallelPair hdata'
    crux.hasNegativeChartValue hinterior hdistinct hfirst hsecond

/-! ## The level cell with at most one zero weight -/

/-- A chart point has at most one zero weight. -/
def HasAtMostOneZeroWeight {rank : ℕ} (point : ChartPoint size rank) : Prop :=
  ∀ firstAtom secondAtom : Fin size, firstAtom ≠ secondAtom →
    point.weight firstAtom = 0 → point.weight secondAtom = 0 → False

/-- **THE ELLIPTIC STRICT LEVEL CELL WITH AT MOST ONE ZERO WEIGHT.**  Each
elliptic chart point with at most one zero weight has a strict dominator at each
level in `(0, 1)`. -/
def EllipticStrictLevelChartCellAtMostOneZero (size rank : ℕ) : Prop :=
  ∀ point : ChartPoint size rank, IsEllipticChartPoint point → HasAtMostOneZeroWeight point →
    ∀ level : ℝ, 0 < level → level < 1 →
      ∃ (selected : Finset (Fin size)) (hcard : selected.card = rank),
        ((chartLevelGap point level).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard)).PosDef

/-- The full cell gives the cell with at most one zero weight. -/
theorem ellipticStrictLevelChartCellAtMostOneZero_of_ellipticStrictLevelChartCell
    {rank : ℕ} (hcell : EllipticStrictLevelChartCell size rank) :
    EllipticStrictLevelChartCellAtMostOneZero size rank :=
  fun point helliptic _ level hpos hlt => hcell point helliptic level hpos hlt

/-- A zero shifted weight is a floor atom. -/
theorem weight_eq_neg_value_of_shiftedChartPoint_weight_eq_zero {rank : ℕ}
    (point : ChartPoint size rank) (value : ℝ)
    (hfloor : ∀ atomIndex, 0 ≤ point.weight atomIndex + value)
    (htotal : 0 < 1 + (size : ℝ) * value) {atomIndex : Fin size}
    (hzero : (shiftedChartPoint point value hfloor htotal).weight atomIndex = 0) :
    point.weight atomIndex = -value := by
  have hshifted : (point.weight atomIndex + value) / (1 + (size : ℝ) * value) = 0 := hzero
  rcases div_eq_zero_iff.mp hshifted with hnumerator | hdenominator
  · linarith
  · exact absurd hdenominator htotal.ne'

/-- **THE SHIFTED POINT OF A CRUX HAS AT MOST ONE ZERO WEIGHT.** -/
theorem SixThreeCrux.hasAtMostOneZeroWeight_shiftedChartPoint (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (htotal : 0 < 1 + ((6 : ℕ) : ℝ) * chartObjective (chartPointOfDesign crux.design)) :
    HasAtMostOneZeroWeight (shiftedChartPoint (chartPointOfDesign crux.design)
      (chartObjective (chartPointOfDesign crux.design))
      (weight_add_value_nonneg_of_isChartStationaryData hdata) htotal) := by
  intro firstAtom secondAtom hdistinct hfirst hsecond
  exact crux.false_of_two_floor_atoms hdata hdistinct
    (weight_eq_neg_value_of_shiftedChartPoint_weight_eq_zero _ _ _ _ hfirst)
    (weight_eq_neg_value_of_shiftedChartPoint_weight_eq_zero _ _ _ _ hsecond)

/-- **THE REFINED CELL EMPTIES THE CRUX.** -/
theorem SixThreeCrux.false_of_ellipticStrictLevelChartCellAtMostOneZero (crux : SixThreeCrux)
    (hcell : EllipticStrictLevelChartCellAtMostOneZero 6 3) : False := by
  have hstrong := crux.isChartStrongStationaryData
  set point := chartPointOfDesign crux.design with hpoint
  let selection : Finset (Fin 6) → (Fin 6 → ℝ) := fun activeLabel =>
    if hmem : activeLabel ∈ chartArgmaxFamily point
      then Classical.choose (hstrong.exists_tightDir activeLabel hmem) else 0
  have hselection : ∀ activeLabel ∈ chartArgmaxFamily point,
      IsChartTightDirection point.chart point.weight (chartObjective point)
        (id activeLabel) (selection activeLabel) := by
    intro activeLabel hmem
    simp only [selection, hmem, ↓reduceDIte]
    exact Classical.choose_spec (hstrong.exists_tightDir activeLabel hmem)
  obtain ⟨multiplier, hdata⟩ :=
    exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData hstrong selection
      hselection
  have hlower := neg_inv_size_lt_value_of_isChartStationaryData crux.design rfl
    (isChartArgmaxValue_chartObjective point) hdata
  have htotal : 0 < 1 + ((6 : ℕ) : ℝ) * chartObjective point := by
    norm_num at hlower ⊢
    linarith
  have hlevelLt : 1 + ((6 : ℕ) : ℝ) * chartObjective point < 1 := by
    have hnegative := crux.hasNegativeChartValue
    norm_num
    linarith
  obtain ⟨selected, hcard, hpd⟩ := hcell
    (shiftedChartPoint point (chartObjective point)
      (weight_add_value_nonneg_of_isChartStationaryData hdata) htotal)
    (isEllipticChartPoint_shiftedChartPoint_of_isChartStationaryData point hdata htotal)
    (crux.hasAtMostOneZeroWeight_shiftedChartPoint hdata htotal)
    (1 + ((6 : ℕ) : ℝ) * chartObjective point) htotal hlevelLt
  rw [chartLevelGap_shiftedChartPoint,
    submatrix_sub_smul_one_of_injective (selected.orderEmbOfFin hcard).injective] at hpd
  have hlt := value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul point hcard hpd
  exact lt_irrefl _ hlt

/-- The refined cell empties the crux structure. -/
theorem isEmpty_sixThreeCrux_of_ellipticStrictLevelChartCellAtMostOneZero
    (hcell : EllipticStrictLevelChartCellAtMostOneZero 6 3) : IsEmpty SixThreeCrux :=
  ⟨fun crux => crux.false_of_ellipticStrictLevelChartCellAtMostOneZero hcell⟩

/-- **THE REFINED CAPSTONE.**  The elliptic strict level cell with at most one zero
weight gives weighted GTZ at `(6,3)`. -/
theorem gtzWeighted_six_three_of_ellipticStrictLevelChartCellAtMostOneZero
    (hcell : EllipticStrictLevelChartCellAtMostOneZero 6 3) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_isEmpty_sixThreeCrux
    (isEmpty_sixThreeCrux_of_ellipticStrictLevelChartCellAtMostOneZero hcell)

end Gtz
