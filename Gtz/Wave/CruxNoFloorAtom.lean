/-
# The strict weight floor at a crux, and the positive-weight level cell

## The planar system at a floor atom

Fix an atom `c₀` of a rank-three design and the plane orthogonal to its atom
vector.  The other five atoms project onto that plane.  With the weights `t_c`
the projected atoms are Parseval on the plane, because the Parseval identity of
the design compresses to the plane and the axis atom drops out.  So the matrix
`planarChart` with entries `sqrt(t_c t_d) ⟨π g_c, π g_d⟩` is a symmetric
idempotent of trace two on five labels.  With the shifted weights
`(t_c - t₀) / (1 - 6 t₀)` it is a chart point of size five and rank two
(`planarChartPoint`).

## The corner Schur complement

For a triple `{c₀, a, b}` the gap block plus `t₀` times the identity has the
corner entry `t₀ l₀ > 0`.  Its Schur complement is the planar level gap of the
pair `{a, b}` at the level `1 - 6 t₀`.  The identity `corner_schur_identity`
completes the square, so a strictly dominating planar pair gives a triple
strictly above `-t₀` (`posDef_gap_triple_sub_smul_of_planar_pair`).

## The strict floor

Rank-two GTZ on the closed chart domain (`Gtz.chartGtz_five_two`) gives the
planar point a weak dominator at level one, which is a strict dominator at the
level `1 - 6 t₀ < 1` when the shifted weights are positive.  So each design
with a unique lightest atom has chart objective strictly above minus that
weight (`neg_weight_lt_chartObjective_of_unique_lightest`).  At a crux a floor
atom is the unique lightest atom, because two floor atoms are excluded.  So
each shifted weight of a crux is positive (`SixThreeCrux.weight_add_value_pos`).

## The equivalence

The elliptic strict level cell on positive weights gives weighted GTZ at
`(6,3)`, and weighted GTZ gives the cell.  The two directions make
`gtzWeighted_six_three_iff_ellipticStrictLevelChartCellPositive`.
-/
import Gtz.Wave.CruxFloorAtoms
import Gtz.Reduction.ChartRealization
import Gtz.Quantitative.PhaseFreeNoGo
import Gtz.Design.LeverageBound
import Gtz.LinAlg.LambdaMinReindex

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {activeIndex : Type*}

/-! ## The plane orthogonal to an axis -/

/-- The projection of a vector onto the plane orthogonal to `axis`. -/
noncomputable def planeProject (axis probe : Fin 3 → ℝ) : Fin 3 → ℝ :=
  probe - ((axis ⬝ᵥ probe) / (axis ⬝ᵥ axis)) • axis

theorem dotProduct_planeProject (axis left right : Fin 3 → ℝ) :
    left ⬝ᵥ planeProject axis right
      = left ⬝ᵥ right - (axis ⬝ᵥ left) * (axis ⬝ᵥ right) / (axis ⬝ᵥ axis) := by
  rw [planeProject, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm left axis]
  ring

theorem axis_dotProduct_planeProject (axis probe : Fin 3 → ℝ) (haxis : axis ⬝ᵥ axis ≠ 0) :
    axis ⬝ᵥ planeProject axis probe = 0 := by
  rw [dotProduct_planeProject]
  field_simp
  ring

theorem planeProject_dotProduct_planeProject (axis left right : Fin 3 → ℝ)
    (haxis : axis ⬝ᵥ axis ≠ 0) :
    planeProject axis left ⬝ᵥ planeProject axis right
      = left ⬝ᵥ right - (axis ⬝ᵥ left) * (axis ⬝ᵥ right) / (axis ⬝ᵥ axis) := by
  rw [dotProduct_planeProject, axis_dotProduct_planeProject axis left haxis, zero_mul, zero_div,
    sub_zero, dotProduct_comm (planeProject axis left) right, dotProduct_planeProject,
    dotProduct_comm right left]
  ring

/-- The reading of a projected vector against a projected vector is its reading
against the plain vector. -/
theorem planeProject_dotProduct_planeProject_eq (axis left right : Fin 3 → ℝ)
    (haxis : axis ⬝ᵥ axis ≠ 0) :
    planeProject axis left ⬝ᵥ planeProject axis right = right ⬝ᵥ planeProject axis left := by
  rw [planeProject_dotProduct_planeProject axis left right haxis, dotProduct_planeProject,
    dotProduct_comm right left]
  ring

/-! ## Parseval on the plane -/

/-- **PARSEVAL ON THE PLANE.**  The five atoms other than the axis, with the design
weights, resolve the identity of the plane orthogonal to the axis. -/
theorem sum_weight_mul_dotProduct_planeProject_pair (design : WeightedDesign 6 3)
    (axisIndex : Fin 6) (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (left right : Fin 3 → ℝ) :
    ∑ index : Fin 5, design.weight (axisIndex.succAbove index)
        * ((design.atom (axisIndex.succAbove index)
            ⬝ᵥ planeProject (design.atom axisIndex) left)
          * (design.atom (axisIndex.succAbove index)
            ⬝ᵥ planeProject (design.atom axisIndex) right))
      = planeProject (design.atom axisIndex) left ⬝ᵥ planeProject (design.atom axisIndex) right := by
  have hparseval := dotProduct_eq_sum_weight_mul_pair design
    (planeProject (design.atom axisIndex) left) (planeProject (design.atom axisIndex) right)
  rw [Fin.sum_univ_succAbove _ axisIndex, axis_dotProduct_planeProject _ _ haxis, zero_mul,
    mul_zero, zero_add] at hparseval
  exact hparseval.symm

/-! ## The planar chart point -/

/-- The planar chart entry: `sqrt(t_c) sqrt(t_d) ⟨π g_c, π g_d⟩`. -/
noncomputable def planarEntry (design : WeightedDesign 6 3)
    (axisIndex leftIndex rightIndex : Fin 6) : ℝ :=
  Real.sqrt (design.weight leftIndex) * Real.sqrt (design.weight rightIndex)
    * (planeProject (design.atom axisIndex) (design.atom leftIndex)
      ⬝ᵥ planeProject (design.atom axisIndex) (design.atom rightIndex))

/-- The planar chart on the five labels other than the axis. -/
noncomputable def planarChart (design : WeightedDesign 6 3) (axisIndex : Fin 6) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun leftIndex rightIndex =>
    planarEntry design axisIndex (axisIndex.succAbove leftIndex) (axisIndex.succAbove rightIndex)

/-- The planar total weight `1 - 6 t₀`. -/
noncomputable def planarTotal (design : WeightedDesign 6 3) (axisIndex : Fin 6) : ℝ :=
  1 - 6 * design.weight axisIndex

/-- The planar weight `(t_c - t₀) / (1 - 6 t₀)`. -/
noncomputable def planarWeight (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (index : Fin 5) : ℝ :=
  (design.weight (axisIndex.succAbove index) - design.weight axisIndex)
    / planarTotal design axisIndex

theorem planarChart_transpose (design : WeightedDesign 6 3) (axisIndex : Fin 6) :
    (planarChart design axisIndex)ᵀ = planarChart design axisIndex := by
  ext leftIndex rightIndex
  simp only [Matrix.transpose_apply, planarChart, Matrix.of_apply, planarEntry]
  rw [dotProduct_comm]
  ring

/-- The planar chart is idempotent, by Parseval on the plane. -/
theorem planarChart_mul_self (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) :
    planarChart design axisIndex * planarChart design axisIndex = planarChart design axisIndex := by
  ext leftIndex rightIndex
  rw [Matrix.mul_apply]
  have hterm : ∀ index : Fin 5,
      planarChart design axisIndex leftIndex index * planarChart design axisIndex index rightIndex
        = Real.sqrt (design.weight (axisIndex.succAbove leftIndex))
          * Real.sqrt (design.weight (axisIndex.succAbove rightIndex))
          * (design.weight (axisIndex.succAbove index)
            * ((design.atom (axisIndex.succAbove index)
                ⬝ᵥ planeProject (design.atom axisIndex) (design.atom (axisIndex.succAbove leftIndex)))
              * (design.atom (axisIndex.succAbove index)
                ⬝ᵥ planeProject (design.atom axisIndex)
                  (design.atom (axisIndex.succAbove rightIndex))))) := by
    intro index
    simp only [planarChart, Matrix.of_apply, planarEntry]
    rw [planeProject_dotProduct_planeProject_eq _ (design.atom (axisIndex.succAbove leftIndex))
        (design.atom (axisIndex.succAbove index)) haxis,
      dotProduct_comm (planeProject _ (design.atom (axisIndex.succAbove index)))
        (planeProject _ (design.atom (axisIndex.succAbove rightIndex))),
      planeProject_dotProduct_planeProject_eq _ (design.atom (axisIndex.succAbove rightIndex))
        (design.atom (axisIndex.succAbove index)) haxis]
    conv_rhs => rw [← Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove index)).le]
    ring
  rw [Finset.sum_congr rfl fun index _ => hterm index, ← Finset.mul_sum,
    sum_weight_mul_dotProduct_planeProject_pair design axisIndex haxis]
  simp only [planarChart, Matrix.of_apply, planarEntry]

/-- The planar chart has trace two. -/
theorem trace_planarChart (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) :
    Matrix.trace (planarChart design axisIndex) = 2 := by
  have hdiag : ∀ index : Fin 5, planarChart design axisIndex index index
      = design.weight (axisIndex.succAbove index)
        * (design.atom (axisIndex.succAbove index) ⬝ᵥ design.atom (axisIndex.succAbove index))
        - design.weight (axisIndex.succAbove index)
          * ((design.atom (axisIndex.succAbove index) ⬝ᵥ design.atom axisIndex)
            * (design.atom (axisIndex.succAbove index) ⬝ᵥ design.atom axisIndex))
          / (design.atom axisIndex ⬝ᵥ design.atom axisIndex) := by
    intro index
    simp only [planarChart, Matrix.of_apply, planarEntry]
    rw [planeProject_dotProduct_planeProject _ _ _ haxis,
      dotProduct_comm (design.atom axisIndex) (design.atom (axisIndex.succAbove index)),
      Real.mul_self_sqrt (design.weight_pos _).le]
    ring
  have hleverage : ∑ index : Fin 5, design.weight (axisIndex.succAbove index)
      * (design.atom (axisIndex.succAbove index) ⬝ᵥ design.atom (axisIndex.succAbove index))
      = 3 - design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex) := by
    have hsum := sum_weight_mul_leverage design
    simp only [leverageOf_eq_dotProduct] at hsum
    rw [Fin.sum_univ_succAbove _ axisIndex] at hsum
    norm_num at hsum
    linarith
  have haxisSum : ∑ index : Fin 5, design.weight (axisIndex.succAbove index)
      * ((design.atom (axisIndex.succAbove index) ⬝ᵥ design.atom axisIndex)
        * (design.atom (axisIndex.succAbove index) ⬝ᵥ design.atom axisIndex))
      = design.atom axisIndex ⬝ᵥ design.atom axisIndex
        - design.weight axisIndex * ((design.atom axisIndex ⬝ᵥ design.atom axisIndex)
          * (design.atom axisIndex ⬝ᵥ design.atom axisIndex)) := by
    have hsum := dotProduct_eq_sum_weight_mul_pair design (design.atom axisIndex)
      (design.atom axisIndex)
    rw [Fin.sum_univ_succAbove _ axisIndex] at hsum
    linarith
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.sum_congr rfl fun index _ => hdiag index, Finset.sum_sub_distrib, hleverage,
    ← Finset.sum_div, haxisSum]
  field_simp
  ring

/-- The planar weights sum to one. -/
theorem sum_planarWeight (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (htotal : planarTotal design axisIndex ≠ 0) :
    ∑ index : Fin 5, planarWeight design axisIndex index = 1 := by
  simp only [planarWeight]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_eq_one_iff_eq htotal, planarTotal]
  have hsum := design.weight_sum_one
  rw [Fin.sum_univ_succAbove _ axisIndex] at hsum
  push_cast
  linarith

/-- **THE PLANAR CHART POINT** of a design at an axis atom that is not heavier than
any other atom. -/
noncomputable def planarChartPoint (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hlight : ∀ index : Fin 5, design.weight axisIndex ≤ design.weight (axisIndex.succAbove index))
    (htotal : 0 < planarTotal design axisIndex) : ChartPoint 5 2 where
  chart := planarChart design axisIndex
  weight := planarWeight design axisIndex
  isSymmetric := planarChart_transpose design axisIndex
  isIdempotent := planarChart_mul_self design axisIndex haxis
  hasTraceRank := by
    rw [trace_planarChart design axisIndex haxis]
    norm_num
  weight_nonneg := fun index => div_nonneg (by linarith [hlight index]) htotal.le
  weight_sum_one := sum_planarWeight design axisIndex htotal.ne'

/-! ## The corner Schur complement -/

/-- **THE CORNER IDENTITY.**  The gap form of a triple through the axis, multiplied
by the corner entry, is a square plus the corner entry times the planar level
form of the pair. -/
theorem corner_schur_identity (axisNorm axisRoot leftRoot rightRoot axisLeft axisRight leftRight
    leftNorm rightNorm corner leftCoord rightCoord : ℝ) (hnorm : axisNorm ≠ 0) :
    (axisRoot * axisRoot) * axisNorm
        * ((axisRoot * axisRoot) * axisNorm * corner ^ 2
          + 2 * corner * (axisRoot * leftRoot * axisLeft * leftCoord
            + axisRoot * rightRoot * axisRight * rightCoord)
          + ((leftRoot * leftRoot) * leftNorm - (leftRoot * leftRoot) + (axisRoot * axisRoot))
            * leftCoord ^ 2
          + 2 * (leftRoot * rightRoot * leftRight) * leftCoord * rightCoord
          + ((rightRoot * rightRoot) * rightNorm - (rightRoot * rightRoot)
            + (axisRoot * axisRoot)) * rightCoord ^ 2)
      = ((axisRoot * axisRoot) * axisNorm * corner + axisRoot * leftRoot * axisLeft * leftCoord
          + axisRoot * rightRoot * axisRight * rightCoord) ^ 2
        + (axisRoot * axisRoot) * axisNorm
          * (((leftRoot * leftRoot) * (leftNorm - axisLeft * axisLeft / axisNorm)
              - ((leftRoot * leftRoot) - (axisRoot * axisRoot))) * leftCoord ^ 2
            + 2 * (leftRoot * rightRoot * (leftRight - axisLeft * axisRight / axisNorm))
              * leftCoord * rightCoord
            + ((rightRoot * rightRoot) * (rightNorm - axisRight * axisRight / axisNorm)
              - ((rightRoot * rightRoot) - (axisRoot * axisRoot))) * rightCoord ^ 2) := by
  field_simp
  ring

/-- The quadratic form of a two-by-two matrix, expanded. -/
theorem dotProduct_mulVec_two (form : Matrix (Fin 2) (Fin 2) ℝ) (probe : Fin 2 → ℝ) :
    probe ⬝ᵥ (form *ᵥ probe)
      = probe 0 * (form 0 0 * probe 0 + form 0 1 * probe 1)
        + probe 1 * (form 1 0 * probe 0 + form 1 1 * probe 1) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- The quadratic form of a three-by-three matrix, expanded. -/
theorem dotProduct_mulVec_three (form : Matrix (Fin 3) (Fin 3) ℝ) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (form *ᵥ probe)
      = probe 0 * (form 0 0 * probe 0 + form 0 1 * probe 1 + form 0 2 * probe 2)
        + probe 1 * (form 1 0 * probe 0 + form 1 1 * probe 1 + form 1 2 * probe 2)
        + probe 2 * (form 2 0 * probe 0 + form 2 1 * probe 1 + form 2 2 * probe 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]

/-- The gap entry of a design chart point. -/
theorem chartPointGap_chartPointOfDesign_apply (design : WeightedDesign 6 3)
    (leftIndex rightIndex : Fin 6) :
    chartPointGap (chartPointOfDesign design) leftIndex rightIndex
      = Real.sqrt (design.weight leftIndex) * Real.sqrt (design.weight rightIndex)
          * (design.atom leftIndex ⬝ᵥ design.atom rightIndex)
        - if leftIndex = rightIndex then design.weight leftIndex else 0 := by
  rw [chartPointGap, Matrix.sub_apply, Matrix.diagonal_apply]
  show projectionOfDesign design leftIndex rightIndex - _ = _
  rw [projectionOfDesign_apply]
  rfl

/-- The gap form of a triple through the axis, expanded. -/
theorem quadForm_gap_triple_sub_smul (design : WeightedDesign 6 3)
    {axisIndex leftIndex rightIndex : Fin 6} (haxisLeft : axisIndex ≠ leftIndex)
    (haxisRight : axisIndex ≠ rightIndex) (hleftRight : leftIndex ≠ rightIndex) (value : ℝ)
    (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (((chartPointGap (chartPointOfDesign design)).submatrix
        ![axisIndex, leftIndex, rightIndex] ![axisIndex, leftIndex, rightIndex]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ probe)
      = (design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
          - design.weight axisIndex - value) * probe 0 ^ 2
        + 2 * probe 0 * (Real.sqrt (design.weight axisIndex) * Real.sqrt (design.weight leftIndex)
            * (design.atom axisIndex ⬝ᵥ design.atom leftIndex) * probe 1
          + Real.sqrt (design.weight axisIndex) * Real.sqrt (design.weight rightIndex)
            * (design.atom axisIndex ⬝ᵥ design.atom rightIndex) * probe 2)
        + (design.weight leftIndex * (design.atom leftIndex ⬝ᵥ design.atom leftIndex)
          - design.weight leftIndex - value) * probe 1 ^ 2
        + 2 * (Real.sqrt (design.weight leftIndex) * Real.sqrt (design.weight rightIndex)
            * (design.atom leftIndex ⬝ᵥ design.atom rightIndex)) * probe 1 * probe 2
        + (design.weight rightIndex * (design.atom rightIndex ⬝ᵥ design.atom rightIndex)
          - design.weight rightIndex - value) * probe 2 ^ 2 := by
  have hsymmLeft : design.atom leftIndex ⬝ᵥ design.atom axisIndex
      = design.atom axisIndex ⬝ᵥ design.atom leftIndex := dotProduct_comm _ _
  have hsymmRight : design.atom rightIndex ⬝ᵥ design.atom axisIndex
      = design.atom axisIndex ⬝ᵥ design.atom rightIndex := dotProduct_comm _ _
  have hsymmPair : design.atom rightIndex ⬝ᵥ design.atom leftIndex
      = design.atom leftIndex ⬝ᵥ design.atom rightIndex := dotProduct_comm _ _
  have hzeroOne : (0 : Fin 3) ≠ 1 := by decide
  have hzeroTwo : (0 : Fin 3) ≠ 2 := by decide
  have honeTwo : (1 : Fin 3) ≠ 2 := by decide
  rw [dotProduct_mulVec_three]
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    chartPointGap_chartPointOfDesign_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, smul_eq_mul, haxisLeft, haxisRight,
    hleftRight, haxisLeft.symm, haxisRight.symm, hleftRight.symm, hzeroOne, hzeroTwo, honeTwo,
    hzeroOne.symm, hzeroTwo.symm, honeTwo.symm, ↓reduceIte,
    Real.mul_self_sqrt (design.weight_pos axisIndex).le,
    Real.mul_self_sqrt (design.weight_pos leftIndex).le,
    Real.mul_self_sqrt (design.weight_pos rightIndex).le, hsymmLeft, hsymmRight, hsymmPair]
  ring

/-- The planar level form of a pair, expanded. -/
theorem quadForm_planar_pair (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hlight : ∀ index : Fin 5, design.weight axisIndex ≤ design.weight (axisIndex.succAbove index))
    (htotal : 0 < planarTotal design axisIndex) {pick : Fin 2 → Fin 5}
    (hinjective : Function.Injective pick) (probe : Fin 2 → ℝ) :
    probe ⬝ᵥ (((chartLevelGap (planarChartPoint design axisIndex haxis hlight htotal)
        (planarTotal design axisIndex)).submatrix pick pick) *ᵥ probe)
      = (design.weight (axisIndex.succAbove (pick 0))
            * ((design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
              - (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
                * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
                / (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
          - (design.weight (axisIndex.succAbove (pick 0)) - design.weight axisIndex)) * probe 0 ^ 2
        + 2 * (Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
            * Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
            * ((design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
              - (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
                * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
                / (design.atom axisIndex ⬝ᵥ design.atom axisIndex))) * probe 0 * probe 1
        + (design.weight (axisIndex.succAbove (pick 1))
            * ((design.atom (axisIndex.succAbove (pick 1)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
              - (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
                * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
                / (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
          - (design.weight (axisIndex.succAbove (pick 1)) - design.weight axisIndex)) * probe 1 ^ 2 := by
  have hzeroOne : (0 : Fin 2) ≠ 1 := by decide
  have hscale : ∀ index : Fin 5, planarTotal design axisIndex * planarWeight design axisIndex index
      = design.weight (axisIndex.succAbove index) - design.weight axisIndex := by
    intro index
    rw [planarWeight, mul_div_cancel₀ _ htotal.ne']
  have hsymmPair : design.atom (axisIndex.succAbove (pick 1)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))
      = design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)) :=
    dotProduct_comm _ _
  rw [dotProduct_mulVec_two]
  simp only [chartLevelGap, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, planarChartPoint, planarChart, Matrix.of_apply, planarEntry,
    hinjective.eq_iff, hzeroOne, hzeroOne.symm, ↓reduceIte, smul_eq_mul, mul_zero, sub_zero, hscale,
    planeProject_dotProduct_planeProject _ _ _ haxis, hsymmPair,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 0))).le,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 1))).le]
  ring

/-- **A STRICT PLANAR PAIR GIVES A TRIPLE STRICTLY ABOVE `-t₀`.** -/
theorem posDef_gap_triple_sub_smul_of_planar_pair (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hlight : ∀ index : Fin 5, design.weight axisIndex ≤ design.weight (axisIndex.succAbove index))
    (htotal : 0 < planarTotal design axisIndex) {pick : Fin 2 → Fin 5}
    (hinjective : Function.Injective pick)
    (hplanar : (((chartLevelGap (planarChartPoint design axisIndex haxis hlight htotal)
        (planarTotal design axisIndex)).submatrix pick pick)).PosDef) :
    (((chartPointGap (chartPointOfDesign design)).submatrix
        ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
        ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
      - (-design.weight axisIndex) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  have haxisLeft : axisIndex ≠ axisIndex.succAbove (pick 0) := (Fin.succAbove_ne _ _).symm
  have haxisRight : axisIndex ≠ axisIndex.succAbove (pick 1) := (Fin.succAbove_ne _ _).symm
  have hleftRight : axisIndex.succAbove (pick 0) ≠ axisIndex.succAbove (pick 1) := by
    intro heq
    have h01 := hinjective (Fin.succAbove_right_injective heq)
    exact absurd h01 (by decide)
  have hcorner : 0 < design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex) :=
    mul_pos (design.weight_pos axisIndex)
      (lt_of_le_of_ne (dotProduct_self_nonneg _) (Ne.symm haxis))
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe hprobe => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_submatrix, chartPointGap_transpose]
  rw [star_trivial, quadForm_gap_triple_sub_smul design haxisLeft haxisRight hleftRight]
  set planarProbe : Fin 2 → ℝ := ![probe 1, probe 2] with hplanarProbe
  have hplanarForm := quadForm_planar_pair design axisIndex haxis hlight htotal hinjective
    planarProbe
  simp only [hplanarProbe, Matrix.cons_val_zero, Matrix.cons_val_one] at hplanarForm
  have hidentity := corner_schur_identity (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
    (Real.sqrt (design.weight axisIndex)) (Real.sqrt (design.weight (axisIndex.succAbove (pick 0))))
    (Real.sqrt (design.weight (axisIndex.succAbove (pick 1))))
    (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
    (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    (design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    (design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
    (design.atom (axisIndex.succAbove (pick 1)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    (probe 0) (probe 1) (probe 2) haxis
  rw [Real.mul_self_sqrt (design.weight_pos axisIndex).le,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 0))).le,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 1))).le] at hidentity
  rw [← hplanarForm] at hidentity
  have hplanarNonneg : 0 ≤ planarProbe ⬝ᵥ (((chartLevelGap
      (planarChartPoint design axisIndex haxis hlight htotal) (planarTotal design axisIndex)).submatrix
        pick pick) *ᵥ planarProbe) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hplanar.posSemidef).2 planarProbe
    rwa [star_trivial] at h
  have hsquare : 0 ≤ (design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
      * probe 0 + Real.sqrt (design.weight axisIndex)
        * Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))) * probe 1
      + Real.sqrt (design.weight axisIndex) * Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))) * probe 2) ^ 2 :=
    sq_nonneg _
  by_cases hplanarZero : planarProbe = 0
  · have hone : probe 1 = 0 := by
      have := congrFun hplanarZero 0
      simpa [hplanarProbe] using this
    have htwo : probe 2 = 0 := by
      have := congrFun hplanarZero 1
      simpa [hplanarProbe] using this
    have hzero : probe 0 ≠ 0 := by
      intro hzero
      apply hprobe
      funext index
      fin_cases index
      · simpa using hzero
      · simpa using hone
      · simpa using htwo
    rw [hone, htwo] at hidentity ⊢
    have hpos : 0 < (design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
        * probe 0) ^ 2 := by positivity
    nlinarith [hidentity, hplanarNonneg, hpos, hcorner]
  · have hplanarPos : 0 < planarProbe ⬝ᵥ (((chartLevelGap
        (planarChartPoint design axisIndex haxis hlight htotal) (planarTotal design axisIndex)).submatrix
          pick pick) *ᵥ planarProbe) := by
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hplanar).2 hplanarZero
      rwa [star_trivial] at h
    nlinarith [hidentity, hsquare, hplanarPos, hcorner]

/-! ## The value bound along any injective triple -/

/-- A block strictly above the value along any injective enumeration puts the
chart objective strictly above the value. -/
theorem value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective
    (point : ChartPoint 6 3) {pick : Fin 3 → Fin 6} (hinjective : Function.Injective pick)
    {value : ℝ}
    (hpd : ((chartPointGap point).submatrix pick pick
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef) :
    value < chartObjective point := by
  set selected : Finset (Fin 6) := Finset.image pick Finset.univ with hselected
  have hcard : selected.card = 3 := by
    rw [hselected, Finset.card_image_of_injective _ hinjective, Finset.card_univ, Fintype.card_fin]
  have hrange : Set.range pick = Set.range (selected.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin, hselected, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  set block := (chartPointGap point).submatrix pick pick with hblock
  have hsymmetric : blockᵀ = block := by
    rw [hblock, Matrix.transpose_submatrix, chartPointGap_transpose]
  have hshiftedSymmetric : (block - value • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ
      = block - value • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hsymmetric]
  have hpos : 0 < lambdaMinMat (block - value • 1) := lambdaMinMat_pos_of_posDef hpd
  have hshifted : (block - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - lambdaMinMat (block - value • 1) • 1).PosSemidef :=
    (le_lambdaMinMat_iff_posSemidef_sub_smul_one (block - value • 1) hshiftedSymmetric
      (lambdaMinMat (block - value • 1))).mp le_rfl
  have hrewrite : block - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - lambdaMinMat (block - value • 1) • 1
      = block - (value + lambdaMinMat (block - value • 1)) • 1 := by
    rw [add_smul, sub_sub]
  rw [hrewrite] at hshifted
  have hle : value + lambdaMinMat (block - value • 1) ≤ lambdaMinMat block :=
    (le_lambdaMinMat_iff_posSemidef_sub_smul_one block hsymmetric _).mpr hshifted
  have hreindex := lambdaMinMat_submatrix_eq_of_range_eq (chartPointGap point) pick
    (selected.orderEmbOfFin hcard) hinjective (selected.orderEmbOfFin hcard).injective hrange
  have hceiling := lambdaMinMat_gap_submatrix_le_chartObjective point hcard
  rw [chartGapRaw_chartConfig] at hceiling
  rw [hblock] at hle
  linarith

/-! ## The strict floor law -/

/-- **THE STRICT FLOOR LAW.**  A `(6,3)` design with a unique lightest atom, whose
atom vector is nonzero, has chart objective strictly above minus that weight. -/
theorem neg_weight_lt_chartObjective_of_unique_lightest (design : WeightedDesign 6 3)
    (axisIndex : Fin 6) (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hlight : ∀ other, other ≠ axisIndex → design.weight axisIndex < design.weight other) :
    -design.weight axisIndex < chartObjective (chartPointOfDesign design) := by
  have hlightWeak : ∀ index : Fin 5,
      design.weight axisIndex ≤ design.weight (axisIndex.succAbove index) :=
    fun index => (hlight _ (Fin.succAbove_ne _ _)).le
  have htotal : 0 < planarTotal design axisIndex := by
    have hsum := design.weight_sum_one
    rw [Fin.sum_univ_succAbove _ axisIndex] at hsum
    have hfive : ∑ index : Fin 5, design.weight axisIndex
        < ∑ index : Fin 5, design.weight (axisIndex.succAbove index) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun index _ => hlight _ (Fin.succAbove_ne _ _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hfive
    rw [planarTotal]
    push_cast at hfive
    linarith
  have hlevel : planarTotal design axisIndex < 1 := by
    rw [planarTotal]
    linarith [design.weight_pos axisIndex]
  have hpositive : ∀ index : Fin 5,
      0 < (planarChartPoint design axisIndex haxis hlightWeak htotal).weight index := by
    intro index
    show 0 < planarWeight design axisIndex index
    exact div_pos (by linarith [hlight _ (Fin.succAbove_ne axisIndex index)]) htotal
  obtain ⟨selected, hcard, hpd⟩ := exists_posDef_chartLevelGap_submatrix_of_chartGtz
    chartGtz_five_two (planarChartPoint design axisIndex haxis hlightWeak htotal) hpositive hlevel
  have htriple := posDef_gap_triple_sub_smul_of_planar_pair design axisIndex haxis hlightWeak
    htotal (selected.orderEmbOfFin hcard).injective hpd
  have hpickInjective : Function.Injective
      ![axisIndex, axisIndex.succAbove (selected.orderEmbOfFin hcard 0),
        axisIndex.succAbove (selected.orderEmbOfFin hcard 1)] := by
    have hne : selected.orderEmbOfFin hcard 0 ≠ selected.orderEmbOfFin hcard 1 :=
      fun heq => absurd ((selected.orderEmbOfFin hcard).injective heq) (by decide)
    have hleftRight : axisIndex.succAbove (selected.orderEmbOfFin hcard 0)
        ≠ axisIndex.succAbove (selected.orderEmbOfFin hcard 1) :=
      fun heq => hne (Fin.succAbove_right_injective heq)
    intro first second hfirstSecond
    fin_cases first <;> fin_cases second <;>
      simp [Fin.succAbove_ne, (Fin.succAbove_ne _ _).symm, hleftRight, hleftRight.symm]
        at hfirstSecond ⊢
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective _ hpickInjective
    htriple

/-! ## A crux has no floor atom -/

/-- **THE STRICT WEIGHT FLOOR AT A CRUX.**  Every shifted weight `t_c + v` of a
crux is strictly positive. -/
theorem SixThreeCrux.weight_add_value_pos (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (atomIndex : Fin 6) :
    0 < crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design) := by
  have hfloor : 0 ≤ crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design) :=
    weight_add_value_nonneg_of_isChartStationaryData hdata atomIndex
  rcases lt_or_eq_of_le hfloor with hpos | hzero
  · exact hpos
  exfalso
  have hfloorAtom : crux.design.weight atomIndex
      = -chartObjective (chartPointOfDesign crux.design) := by linarith
  rcases em (∃ other, other ≠ atomIndex
      ∧ crux.design.weight other = -chartObjective (chartPointOfDesign crux.design))
    with ⟨other, hother, hotherFloor⟩ | hnone
  · exact crux.false_of_two_floor_atoms hdata hother hotherFloor hfloorAtom
  have hlight : ∀ other, other ≠ atomIndex →
      crux.design.weight atomIndex < crux.design.weight other := by
    intro other hother
    have hotherFloor : 0 ≤ crux.design.weight other
        + chartObjective (chartPointOfDesign crux.design) :=
      weight_add_value_nonneg_of_isChartStationaryData hdata other
    have hne : crux.design.weight other ≠ -chartObjective (chartPointOfDesign crux.design) :=
      fun heq => hnone ⟨other, hother, heq⟩
    rw [hfloorAtom]
    rcases lt_or_eq_of_le hotherFloor with hlt | heq
    · linarith
    · exact absurd (by linarith) hne
  have hatomNe : crux.design.atom atomIndex ≠ 0 := by
    intro hzero
    obtain ⟨other, hother⟩ := Fintype.exists_ne_of_one_lt_card (by simp) atomIndex
    exact crux.hasNoParallelPair ⟨other, atomIndex, 0, hother, by rw [hzero, zero_smul]⟩
  have haxis : crux.design.atom atomIndex ⬝ᵥ crux.design.atom atomIndex ≠ 0 :=
    fun hnorm => hatomNe (dotProduct_self_eq_zero.mp hnorm)
  have hlaw := neg_weight_lt_chartObjective_of_unique_lightest crux.design atomIndex haxis hlight
  rw [hfloorAtom, neg_neg] at hlaw
  exact lt_irrefl _ hlaw

/-- The shifted point of a crux has positive weights. -/
theorem SixThreeCrux.shiftedChartPoint_weight_pos (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (htotal : 0 < 1 + ((6 : ℕ) : ℝ) * chartObjective (chartPointOfDesign crux.design))
    (atomIndex : Fin 6) :
    0 < (shiftedChartPoint (chartPointOfDesign crux.design)
      (chartObjective (chartPointOfDesign crux.design))
      (weight_add_value_nonneg_of_isChartStationaryData hdata) htotal).weight atomIndex :=
  div_pos (crux.weight_add_value_pos hdata atomIndex) htotal

/-! ## The positive-weight level cell, and the equivalence -/

/-- **THE ELLIPTIC STRICT LEVEL CELL ON POSITIVE WEIGHTS.** -/
def EllipticStrictLevelChartCellPositive (size rank : ℕ) : Prop :=
  ∀ point : ChartPoint size rank, IsEllipticChartPoint point →
    (∀ atomIndex, 0 < point.weight atomIndex) →
    ∀ level : ℝ, 0 < level → level < 1 →
      ∃ (selected : Finset (Fin size)) (hcard : selected.card = rank),
        ((chartLevelGap point level).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard)).PosDef

/-- **THE POSITIVE-WEIGHT CELL EMPTIES THE CRUX.** -/
theorem SixThreeCrux.false_of_ellipticStrictLevelChartCellPositive (crux : SixThreeCrux)
    (hcell : EllipticStrictLevelChartCellPositive 6 3) : False := by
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
    (crux.shiftedChartPoint_weight_pos hdata htotal)
    (1 + ((6 : ℕ) : ℝ) * chartObjective point) htotal hlevelLt
  rw [chartLevelGap_shiftedChartPoint,
    submatrix_sub_smul_one_of_injective (selected.orderEmbOfFin hcard).injective] at hpd
  have hlt := value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul point hcard hpd
  exact lt_irrefl _ hlt

/-- The positive-weight cell empties the crux structure. -/
theorem isEmpty_sixThreeCrux_of_ellipticStrictLevelChartCellPositive
    (hcell : EllipticStrictLevelChartCellPositive 6 3) : IsEmpty SixThreeCrux :=
  ⟨fun crux => crux.false_of_ellipticStrictLevelChartCellPositive hcell⟩

/-- **THE CAPSTONE.**  The positive-weight cell gives weighted GTZ at `(6,3)`. -/
theorem gtzWeighted_six_three_of_ellipticStrictLevelChartCellPositive
    (hcell : EllipticStrictLevelChartCellPositive 6 3) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_isEmpty_sixThreeCrux
    (isEmpty_sixThreeCrux_of_ellipticStrictLevelChartCellPositive hcell)

/-- **THE CONVERSE.**  Weighted GTZ at `(6,3)` gives the positive-weight cell. -/
theorem ellipticStrictLevelChartCellPositive_of_gtzWeighted_six_three (hgtz : GtzWeighted 6 3) :
    EllipticStrictLevelChartCellPositive 6 3 :=
  fun point _ hpositive _level _hpos hlevel =>
    exists_posDef_chartLevelGap_submatrix_of_gtzWeighted_six_three hgtz point hpositive hlevel

/-- **THE EQUIVALENCE.**  Weighted GTZ at `(6,3)` is the elliptic strict level cell
on positive weights. -/
theorem gtzWeighted_six_three_iff_ellipticStrictLevelChartCellPositive :
    GtzWeighted 6 3 ↔ EllipticStrictLevelChartCellPositive 6 3 :=
  ⟨ellipticStrictLevelChartCellPositive_of_gtzWeighted_six_three,
    gtzWeighted_six_three_of_ellipticStrictLevelChartCellPositive⟩

end Gtz
