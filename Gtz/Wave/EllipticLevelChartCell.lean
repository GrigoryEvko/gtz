/-
# The elliptic strict level cell in the projection chart

## The shift

A chart stationary datum of value `v` on the chart point `(P, t)` gives a
second chart point on the SAME chart: the shifted weights
`(t_c + v) / (1 + size * v)`.  The weight floor (E5) makes the shifted weights
nonnegative, and the sum is one by construction.  The shifted point is
`shiftedChartPoint`.  Its level gap at the level `W = 1 + size * v` is the gap
of the source point minus `v` times the identity
(`chartLevelGap_shiftedChartPoint`).  The identity is entrywise, and it needs no
atom, no square root, and no positive weight.

## The chart quadric

The multiplier assembly `Xi` of the datum, compressed to the chart, is a
positive semidefinite matrix with range in the chart and with diagonal
`(v + t_c) / size` (kernel: `Gtz.diagonal_projection_mul_multiplier_of_isChartStationaryData`).
Scaled by `size / W` it has diagonal equal to the shifted weights.  A chart
point with such a matrix is `IsEllipticChartPoint`.  At positive weights this is
the chart form of `Gtz.IsEllipticDesign`: the matrix is `S F Sᵀ` for the
unit-reading quadric `F` of the design, and the converse construction is
`isEllipticChartPoint_chartPointOfDesign_of_isEllipticDesign`.

## The cell

`EllipticStrictLevelChartCell size rank` says that each elliptic chart point has
a strict dominator at each level in `(0, 1)`.  A crux gives a chart stationary
datum at its own value `v < 0`, and its shifted point is elliptic at the level
`W = 1 + 6 v`.  A strict level-`W` dominator of the shifted point is a block whose
gap is strictly above `v`.  Then the chart objective is strictly above `v`, but
it is `v`.  The capstone is `gtzWeighted_six_three_of_ellipticStrictLevelChartCell`.

## The converse on positive weights

The cell is not stronger than the target away from the zero-weight face.  At a
chart point with positive weights the chart form of weighted GTZ gives a weak
dominator at level one, and the level gap adds a positive diagonal
(`exists_posDef_chartLevelGap_submatrix_of_chartGtz`).  On the zero-weight face
the diagonal has zeros, and there the cell can be stronger.  The zero-weight face
of a shifted crux point is the face of the floor atoms `t_c = -v`, and the tree
does not exclude one floor atom at a crux.
-/
import Gtz.Quantitative.ChartStationary
import Gtz.Quantitative.ChartStrongStationary
import Gtz.Quantitative.SixThreeCrux
import Gtz.Quantitative.DeformationAndCurvature
import Gtz.Quantitative.HollowInvolution
import Gtz.Wave.ChartBlockCeiling
import Gtz.Wave.FiveThreeNormalProjectionWedge
import Gtz.Wave.CriticalQuadricDetermination
import Gtz.Reduction.ChartPointFactorisation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size rank : ℕ} {activeIndex : Type*}

/-! ## The chart quadric and the cell -/

/-- A chart quadric of a chart point: a positive semidefinite matrix with range in
the chart and with the weights on its diagonal. -/
def IsChartQuadric (point : ChartPoint size rank) (form : Matrix (Fin size) (Fin size) ℝ) :
    Prop :=
  form.PosSemidef ∧ point.chart * form * point.chart = form
    ∧ ∀ atomIndex, form atomIndex atomIndex = point.weight atomIndex

/-- An elliptic chart point carries a chart quadric. -/
def IsEllipticChartPoint (point : ChartPoint size rank) : Prop :=
  ∃ form, IsChartQuadric point form

/-- The gap of a chart point at a level: `P - level * diag t`. -/
noncomputable def chartLevelGap (point : ChartPoint size rank) (level : ℝ) :
    Matrix (Fin size) (Fin size) ℝ :=
  point.chart - level • Matrix.diagonal point.weight

/-- At level one the level gap is the chart gap. -/
theorem chartLevelGap_one (point : ChartPoint size rank) :
    chartLevelGap point 1 = chartPointGap point := by
  rw [chartLevelGap, chartPointGap, one_smul]

/-- **THE ELLIPTIC STRICT LEVEL CELL.**  Each elliptic chart point has a strict
dominator at each level in `(0, 1)`. -/
def EllipticStrictLevelChartCell (size rank : ℕ) : Prop :=
  ∀ point : ChartPoint size rank, IsEllipticChartPoint point →
    ∀ level : ℝ, 0 < level → level < 1 →
      ∃ (selected : Finset (Fin size)) (hcard : selected.card = rank),
        ((chartLevelGap point level).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard)).PosDef

/-! ## The shifted chart point -/

/-- The chart point with the same chart and the shifted weights
`(t_c + value) / (1 + size * value)`. -/
noncomputable def shiftedChartPoint (point : ChartPoint size rank) (value : ℝ)
    (hfloor : ∀ atomIndex, 0 ≤ point.weight atomIndex + value)
    (htotal : 0 < 1 + (size : ℝ) * value) : ChartPoint size rank where
  chart := point.chart
  weight := fun atomIndex => (point.weight atomIndex + value) / (1 + (size : ℝ) * value)
  isSymmetric := point.isSymmetric
  isIdempotent := point.isIdempotent
  hasTraceRank := point.hasTraceRank
  weight_nonneg := fun atomIndex => div_nonneg (hfloor atomIndex) htotal.le
  weight_sum_one := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, point.weight_sum_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self htotal.ne'

/-- **THE SHIFT IDENTITY.**  The level gap of the shifted point at the level
`1 + size * value` is the chart gap of the source point minus `value` times the
identity. -/
theorem chartLevelGap_shiftedChartPoint (point : ChartPoint size rank) (value : ℝ)
    (hfloor : ∀ atomIndex, 0 ≤ point.weight atomIndex + value)
    (htotal : 0 < 1 + (size : ℝ) * value) :
    chartLevelGap (shiftedChartPoint point value hfloor htotal) (1 + (size : ℝ) * value)
      = chartPointGap point - value • (1 : Matrix (Fin size) (Fin size) ℝ) := by
  ext rowIndex colIndex
  simp only [chartLevelGap, shiftedChartPoint, chartPointGap, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  rcases eq_or_ne rowIndex colIndex with rfl | hrc
  · simp only [↓reduceIte]
    field_simp
    ring
  · simp only [hrc, ↓reduceIte, mul_zero, sub_zero]

/-- A principal compression along an injection commutes with a shift by a scaled
identity. -/
theorem submatrix_sub_smul_one_of_injective {pick : Fin rank → Fin size}
    (hinjective : Function.Injective pick) (target : Matrix (Fin size) (Fin size) ℝ)
    (scale : ℝ) :
    (target - scale • (1 : Matrix (Fin size) (Fin size) ℝ)).submatrix pick pick
      = target.submatrix pick pick - scale • (1 : Matrix (Fin rank) (Fin rank) ℝ) := by
  ext leftIndex rightIndex
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    hinjective.eq_iff, smul_eq_mul]

/-- A principal compression along an injection commutes with the sum of a scaled
diagonal. -/
theorem submatrix_add_smul_diagonal_of_injective {pick : Fin rank → Fin size}
    (hinjective : Function.Injective pick) (target : Matrix (Fin size) (Fin size) ℝ)
    (scale : ℝ) (entries : Fin size → ℝ) :
    (target + scale • Matrix.diagonal entries).submatrix pick pick
      = target.submatrix pick pick
        + Matrix.diagonal (fun selectedIndex => scale * entries (pick selectedIndex)) := by
  ext leftIndex rightIndex
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    hinjective.eq_iff, smul_eq_mul]
  rcases eq_or_ne leftIndex rightIndex with rfl | hne
  · simp only [↓reduceIte]
  · simp only [hne, ↓reduceIte, mul_zero]

/-! ## A strict block above the value beats the objective -/

/-- **A BLOCK STRICTLY ABOVE THE VALUE.**  If the gap block at a selection minus
`value` times the identity is positive definite, the chart objective is strictly
above `value`. -/
theorem value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul [Nonempty (Fin rank)]
    (point : ChartPoint size rank) {selected : Finset (Fin size)}
    (hcard : selected.card = rank) {value : ℝ}
    (hpd : ((chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
        (selected.orderEmbOfFin hcard)
      - value • (1 : Matrix (Fin rank) (Fin rank) ℝ)).PosDef) :
    value < chartObjective point := by
  set block := (chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
    (selected.orderEmbOfFin hcard) with hblock
  have hsymmetric : blockᵀ = block := by
    rw [hblock, Matrix.transpose_submatrix, chartPointGap_transpose]
  have hshiftedSymmetric : (block - value • (1 : Matrix (Fin rank) (Fin rank) ℝ))ᵀ
      = block - value • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hsymmetric]
  have hpos : 0 < lambdaMinMat (block - value • 1) := lambdaMinMat_pos_of_posDef hpd
  have hshifted : (block - value • (1 : Matrix (Fin rank) (Fin rank) ℝ)
      - lambdaMinMat (block - value • 1) • 1).PosSemidef :=
    (le_lambdaMinMat_iff_posSemidef_sub_smul_one (block - value • 1) hshiftedSymmetric
      (lambdaMinMat (block - value • 1))).mp le_rfl
  have hrewrite : block - value • (1 : Matrix (Fin rank) (Fin rank) ℝ)
      - lambdaMinMat (block - value • 1) • 1
      = block - (value + lambdaMinMat (block - value • 1)) • 1 := by
    rw [add_smul, sub_sub]
  rw [hrewrite] at hshifted
  have hle : value + lambdaMinMat (block - value • 1) ≤ lambdaMinMat block :=
    (le_lambdaMinMat_iff_posSemidef_sub_smul_one block hsymmetric _).mpr hshifted
  have hceiling := lambdaMinMat_gap_submatrix_le_chartObjective point hcard
  rw [chartGapRaw_chartConfig] at hceiling
  linarith

/-! ## The chart quadric of a stationary datum -/

/-- The weight floor of a datum, in the shifted form. -/
theorem weight_add_value_nonneg_of_isChartStationaryData
    {projection : Matrix (Fin size) (Fin size) ℝ} {weight : Fin size → ℝ} {value : ℝ}
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin size)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin size → ℝ}
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) (atomIndex : Fin size) :
    0 ≤ weight atomIndex + value := by
  have hfloor := weight_ge_neg_value_of_isChartStationaryData hdata atomIndex
  linarith

/-- **THE COMPRESSED ASSEMBLY IS A CHART QUADRIC OF THE SHIFTED POINT.**  The
matrix `(size / W) * P Xi P` is positive semidefinite, has range in the chart, and
has the shifted weights on its diagonal. -/
theorem isChartQuadric_shiftedChartPoint_of_isChartStationaryData
    (point : ChartPoint size rank) {value : ℝ}
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin size)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin size → ℝ}
    (hdata : IsChartStationaryData rank point.chart point.weight value activeSet activeSubset
      activeWeight tightDir)
    (htotal : 0 < 1 + (size : ℝ) * value) :
    IsChartQuadric
      (shiftedChartPoint point value (weight_add_value_nonneg_of_isChartStationaryData hdata)
        htotal)
      (((size : ℝ) / (1 + (size : ℝ) * value))
        • (point.chart * chartMultiplierAssembly activeSet activeWeight tightDir
          * point.chart)) := by
  have hsizePos : (0 : ℝ) < (size : ℝ) := size_cast_pos_of_isChartStationaryData hdata
  have hscaleNonneg : 0 ≤ (size : ℝ) / (1 + (size : ℝ) * value) :=
    div_nonneg hsizePos.le htotal.le
  refine ⟨?_, ?_, ?_⟩
  · have hsandwich :=
      (posSemidef_chartMultiplierAssembly_of_isChartStationaryData hdata).conjTranspose_mul_mul_same
        point.chart
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, point.isSymmetric] at hsandwich
    exact hsandwich.smul hscaleNonneg
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc point.chart * (point.chart * chartMultiplierAssembly activeSet activeWeight tightDir
          * point.chart) * point.chart
        = (point.chart * point.chart) * chartMultiplierAssembly activeSet activeWeight tightDir
          * (point.chart * point.chart) := by
          simp only [Matrix.mul_assoc]
      _ = point.chart * chartMultiplierAssembly activeSet activeWeight tightDir
          * point.chart := by
          rw [point.isIdempotent]
  · intro atomIndex
    rw [Matrix.smul_apply, smul_eq_mul,
      ← projection_mul_multiplier_eq_sandwich_of_isChartStationaryData hdata,
      diagonal_projection_mul_multiplier_of_isChartStationaryData hdata atomIndex]
    show (size : ℝ) / (1 + (size : ℝ) * value) * ((value + point.weight atomIndex) * (size : ℝ)⁻¹)
      = (point.weight atomIndex + value) / (1 + (size : ℝ) * value)
    field_simp
    ring

/-- The shifted point of a stationary datum is elliptic. -/
theorem isEllipticChartPoint_shiftedChartPoint_of_isChartStationaryData
    (point : ChartPoint size rank) {value : ℝ}
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin size)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin size → ℝ}
    (hdata : IsChartStationaryData rank point.chart point.weight value activeSet activeSubset
      activeWeight tightDir)
    (htotal : 0 < 1 + (size : ℝ) * value) :
    IsEllipticChartPoint
      (shiftedChartPoint point value (weight_add_value_nonneg_of_isChartStationaryData hdata)
        htotal) :=
  ⟨_, isChartQuadric_shiftedChartPoint_of_isChartStationaryData point hdata htotal⟩

/-! ## The reduction -/

/-- **THE CELL EXCLUDES A NEGATIVE STATIONARY VALUE.**  A chart stationary datum
at the chart objective, with a negative value and a positive shifted total, cannot
coexist with the elliptic strict level cell. -/
theorem false_of_ellipticStrictLevelChartCell_of_isChartStationaryData [Nonempty (Fin rank)]
    (hcell : EllipticStrictLevelChartCell size rank) (point : ChartPoint size rank) {value : ℝ}
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin size)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin size → ℝ}
    (hdata : IsChartStationaryData rank point.chart point.weight value activeSet activeSubset
      activeWeight tightDir)
    (hvalue : value = chartObjective point) (hnegative : value < 0)
    (htotal : 0 < 1 + (size : ℝ) * value) : False := by
  have hsizePos : (0 : ℝ) < (size : ℝ) := size_cast_pos_of_isChartStationaryData hdata
  have hlevelLt : 1 + (size : ℝ) * value < 1 := by nlinarith
  obtain ⟨selected, hcard, hpd⟩ := hcell
    (shiftedChartPoint point value (weight_add_value_nonneg_of_isChartStationaryData hdata)
      htotal)
    (isEllipticChartPoint_shiftedChartPoint_of_isChartStationaryData point hdata htotal)
    (1 + (size : ℝ) * value) htotal hlevelLt
  rw [chartLevelGap_shiftedChartPoint,
    submatrix_sub_smul_one_of_injective (selected.orderEmbOfFin hcard).injective] at hpd
  have hlt := value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul point hcard hpd
  rw [← hvalue] at hlt
  exact lt_irrefl value hlt

/-- **THE CELL EMPTIES THE CRUX.**  A `(6,3)` crux carries a strong chart
stationarity datum at its own value, and its shifted total `1 + 6 v` is positive by
(E7).  The cell then contradicts the crux value. -/
theorem SixThreeCrux.false_of_ellipticStrictLevelChartCell (crux : SixThreeCrux)
    (hcell : EllipticStrictLevelChartCell 6 3) : False := by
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
  exact false_of_ellipticStrictLevelChartCell_of_isChartStationaryData hcell point hdata rfl
    crux.hasNegativeChartValue htotal

/-- The cell empties the crux structure. -/
theorem isEmpty_sixThreeCrux_of_ellipticStrictLevelChartCell
    (hcell : EllipticStrictLevelChartCell 6 3) : IsEmpty SixThreeCrux :=
  ⟨fun crux => crux.false_of_ellipticStrictLevelChartCell hcell⟩

/-- **THE CAPSTONE.**  The elliptic strict level cell in the chart gives weighted
GTZ at `(6,3)`. -/
theorem gtzWeighted_six_three_of_ellipticStrictLevelChartCell
    (hcell : EllipticStrictLevelChartCell 6 3) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_isEmpty_sixThreeCrux
    (isEmpty_sixThreeCrux_of_ellipticStrictLevelChartCell hcell)

/-! ## The converse on positive weights -/

/-- **THE CONVERSE AT POSITIVE WEIGHTS.**  The chart form of weighted GTZ gives a
strict dominator at each level below one to each chart point with positive
weights, elliptic or not. -/
theorem exists_posDef_chartLevelGap_submatrix_of_chartGtz
    (hchart : ChartGtz size rank) (point : ChartPoint size rank)
    (hpositive : ∀ atomIndex, 0 < point.weight atomIndex) {level : ℝ} (hlevel : level < 1) :
    ∃ (selected : Finset (Fin size)) (hcard : selected.card = rank),
      ((chartLevelGap point level).submatrix (selected.orderEmbOfFin hcard)
        (selected.orderEmbOfFin hcard)).PosDef := by
  obtain ⟨selected, hcard, hdominates⟩ := hchart point
  refine ⟨selected, hcard, ?_⟩
  have hweak := (chartDominates_iff_posSemidef_submatrix point selected hcard).mp hdominates
  have hsplit : chartLevelGap point level
      = chartPointGap point + (1 - level) • Matrix.diagonal point.weight := by
    rw [chartLevelGap, chartPointGap, sub_smul, one_smul]
    abel
  rw [hsplit, submatrix_add_smul_diagonal_of_injective (selected.orderEmbOfFin hcard).injective]
  refine Matrix.PosDef.posSemidef_add hweak ?_
  exact Matrix.posDef_diagonal_iff.mpr fun selectedIndex =>
    mul_pos (by linarith) (hpositive _)

/-- On positive weights the cell follows from weighted GTZ itself. -/
theorem exists_posDef_chartLevelGap_submatrix_of_gtzWeighted_six_three
    (hgtz : GtzWeighted 6 3) (point : ChartPoint 6 3)
    (hpositive : ∀ atomIndex, 0 < point.weight atomIndex) {level : ℝ} (hlevel : level < 1) :
    ∃ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
      ((chartLevelGap point level).submatrix (selected.orderEmbOfFin hcard)
        (selected.orderEmbOfFin hcard)).PosDef :=
  exists_posDef_chartLevelGap_submatrix_of_chartGtz ((chartGtz_iff_gtzWeighted 6 3).mpr hgtz)
    point hpositive hlevel

/-! ## The chart form of an elliptic design -/

/-- **AN ELLIPTIC DESIGN HAS AN ELLIPTIC CHART POINT.**  The unit-reading quadric
`F` of the design lifts to the chart quadric `S F Sᵀ` of its chart point. -/
theorem isEllipticChartPoint_chartPointOfDesign_of_isEllipticDesign
    {design : WeightedDesign 6 3} (helliptic : IsEllipticDesign design) :
    IsEllipticChartPoint (chartPointOfDesign design) := by
  obtain ⟨form, ⟨_hsymmetric, hreading⟩, hpsd⟩ := helliptic
  refine ⟨scaledAtomRows design * form * (scaledAtomRows design)ᵀ, ?_, ?_, ?_⟩
  · have hsandwich := hpsd.mul_mul_conjTranspose_same (scaledAtomRows design)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hsandwich
  · show projectionOfDesign design * (scaledAtomRows design * form * (scaledAtomRows design)ᵀ)
        * projectionOfDesign design
      = scaledAtomRows design * form * (scaledAtomRows design)ᵀ
    rw [projectionOfDesign]
    calc scaledAtomRows design * (scaledAtomRows design)ᵀ
          * (scaledAtomRows design * form * (scaledAtomRows design)ᵀ)
          * (scaledAtomRows design * (scaledAtomRows design)ᵀ)
        = scaledAtomRows design * ((scaledAtomRows design)ᵀ * scaledAtomRows design) * form
          * ((scaledAtomRows design)ᵀ * scaledAtomRows design) * (scaledAtomRows design)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = scaledAtomRows design * form * (scaledAtomRows design)ᵀ := by
          rw [transpose_mul_scaledAtomRows, Matrix.mul_one, Matrix.mul_one]
  · intro atomIndex
    show (scaledAtomRows design * form * (scaledAtomRows design)ᵀ) atomIndex atomIndex
      = design.weight atomIndex
    have hentry : (scaledAtomRows design * form * (scaledAtomRows design)ᵀ) atomIndex atomIndex
        = scaledAtomRows design atomIndex ⬝ᵥ (form *ᵥ scaledAtomRows design atomIndex) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun coord _ => Finset.sum_congr rfl fun other _ => by ring
    rw [hentry, scaledAtomRows_row, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      hreading atomIndex, smul_eq_mul, smul_eq_mul, mul_one,
      Real.mul_self_sqrt (design.weight_pos atomIndex).le]

end Gtz
