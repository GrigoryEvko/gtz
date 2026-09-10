import Gtz.Wave.SingleAtomTraceForm
import Gtz.Wave.InactiveBlockGap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The pseudo-inverse mass of the single-atom trace form, block by block

The trace form of law nine at count six is the one inequality `1/3 - v < mass`
(`Gtz/Wave/SingleAtomTraceForm.lean`).  The mass is a sum over the six atoms and the argmax
blocks of the pseudo-inverse forms of the slope images.  This module opens that sum.

## What is here

* `chartSlopeMatrix_single_mulVec_apply`, `singleAtomSlopeImage_apply_of_mem`,
  `singleAtomSlopeImage_apply_of_notMem`: the slope image of the single-atom skew of atom `c`
  at a tight direction, entry by entry.  On a block that contains `c` it is
  `2 w_c (1 - w_c) y_c e_c + (1 - 2 w_c) y_c (G e_c) - dt ∘ y`, with `G` the shifted gap.  On a
  block that does not contain `c` it is `- 2 (P y)_c (P e_c) - dt ∘ y` on the block.
* `dotProduct_chartStraightCurvatureMatrix_single`: the curvature form of one single-atom skew
  at one direction is `P_cc (y_c - (P y)_c)^2 - (1 - P_cc) (P y)_c^2`.
* `sum_multiplier_mul_spill_sq_eq`: the multiplier sum of the spill squares of one atom is
  `w_c (1 - w_c) / 6`, from the two diagonal laws of the assembly.
* `dotProduct_closedFormPseudoInverse_mulVec`, `pseudoInverseMass_closedForm_eq`: the mass with
  the closed-form pseudo-inverses is a rational function of the block data,
  `sum_c sum_T mu_T (tr M_T |u|^2 - u^T M_T u) / e_2(M_T)`.
* `le_dotProduct_inv_mulVec_of_support`, `sum_testVec_le_pseudoInverseMass`: the variational
  floor.  Every family of test vectors supported on the blocks gives an inverse-free lower bound
  on the mass.
* `rayleigh_le_dotProduct_inv_mulVec`, `ownEntry_le_dotProduct_inv_mulVec`,
  `sum_ownEntryFloor_eq`, `ownEntryFloor_sub_threshold_eq`: two closed-form floors, the
  Rayleigh floor `|u|^4 / (u^T M u)` and the own-entry floor, whose atom total is
  `(A_c - dt_c(c))^2 / (6 (P_cc - w_c))` with `A_c = 2 w_c (1 - w_c) + (1 - 2 w_c) (P_cc - w_c)`.
* `SingleAtomTestVectorLawSixThree`, `singleAtomTraceLaw_of_testVectorLaw`,
  `testVectorLaw_of_singleAtomTrace`, `isSixThreeActiveCountExcluded_six_of_testVectorLaw`: the
  inverse-free form of the trace law, equivalent to it under pseudo-inverse data, with the rung.

## What is not here

The inequality.  The measured record is `scratchpad/fakecrux/logs/xg_decomp.log`: at the 22
stationary count-six level points of ledger 7z-av the mass exceeds `1/3 - v` by `0.10` to
`91.7`, the per-atom form `mass_c > (P_cc - w_c)/6` fails at seven of them, and the best
closed-form floor fails at the level flip of one of them.
-/

namespace Gtz

open Matrix

/-! ## 1. Single-atom vectors -/

/-- The single-atom diagonal keeps one entry of a vector. -/
theorem diagonal_single_mulVec_eq_single (atomIndex : Fin 6) (vec : Fin 6 → ℝ) :
    Matrix.diagonal (Pi.single atomIndex (1 : ℝ)) *ᵥ vec = Pi.single atomIndex (vec atomIndex) := by
  ext rowIndex
  rw [Matrix.mulVec_diagonal]
  by_cases hrow : rowIndex = atomIndex
  · subst hrow
    simp
  · simp [hrow]

/-- A matrix applied to a scaled single-atom vector is the scaled column.  The unit case is the
landed `Gtz.mulVec_single_one_apply`. -/
theorem mulVec_single_eq_smul_mulVec_single (M : Matrix (Fin 6) (Fin 6) ℝ) (atomIndex : Fin 6)
    (scale : ℝ) :
    M *ᵥ Pi.single atomIndex scale = scale • (M *ᵥ Pi.single atomIndex 1) := by
  ext rowIndex
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_one_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

/-- An idempotent chart fixes its column. -/
theorem mulVec_mulVec_single_of_idempotent {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection) (atomIndex : Fin 6) :
    projection *ᵥ (projection *ᵥ Pi.single atomIndex (1 : ℝ))
      = projection *ᵥ Pi.single atomIndex 1 := by
  rw [Matrix.mulVec_mulVec, hidem]

/-- The pairing of a vector with a column of a symmetric matrix is the image entry. -/
theorem dotProduct_mulVec_single_eq {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) (vec : Fin 6 → ℝ) (atomIndex : Fin 6) :
    vec ⬝ᵥ (projection *ᵥ Pi.single atomIndex (1 : ℝ)) = (projection *ᵥ vec) atomIndex := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_single_one]

/-- The squared length of a column of a symmetric idempotent is its diagonal entry. -/
theorem dotProduct_mulVec_single_self {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) (hidem : projection * projection = projection)
    (atomIndex : Fin 6) :
    (projection *ᵥ Pi.single atomIndex (1 : ℝ)) ⬝ᵥ (projection *ᵥ Pi.single atomIndex 1)
      = projection atomIndex atomIndex := by
  rw [dotProduct_mulVec_single_eq hsymm, mulVec_mulVec_single_of_idempotent hidem,
    mulVec_single_one_apply]

/-! ## 2. The slope image of a single-atom skew -/

/-- The slope matrix at a weight direction is the slope matrix at zero minus the diagonal. -/
theorem chartSlopeMatrix_eq_zero_sub_diagonal (projection skew : Matrix (Fin 6) (Fin 6) ℝ)
    (weightDir : Fin 6 → ℝ) :
    chartSlopeMatrix projection skew weightDir
      = chartSlopeMatrix projection skew 0 - Matrix.diagonal weightDir := by
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  rw [chartSlopeMatrix, chartSlopeMatrix, hdiagonalZero, sub_zero]

/-- **THE SLOPE IMAGE OF A SINGLE-ATOM SKEW**, entry by entry, at an idempotent chart:
`(P y)_c (e_c - P e_c) + (y_c - (P y)_c) P e_c - dt ∘ y`. -/
theorem chartSlopeMatrix_single_mulVec_apply {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection) (weightDir tightVec : Fin 6 → ℝ)
    (atomIndex rowIndex : Fin 6) :
    (chartSlopeMatrix projection (diagonalInducedSkew projection (Pi.single atomIndex 1)) weightDir
        *ᵥ tightVec) rowIndex
      = (projection *ᵥ tightVec) atomIndex
          * ((Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) rowIndex - projection rowIndex atomIndex)
        + (tightVec atomIndex - (projection *ᵥ tightVec) atomIndex) * projection rowIndex atomIndex
        - weightDir rowIndex * tightVec rowIndex := by
  have hfirst : (Matrix.diagonal (Pi.single atomIndex (1 : ℝ)) * projection) *ᵥ tightVec
      = Pi.single atomIndex ((projection *ᵥ tightVec) atomIndex) := by
    rw [← Matrix.mulVec_mulVec, diagonal_single_mulVec_eq_single]
  have hsecond : (projection * Matrix.diagonal (Pi.single atomIndex (1 : ℝ))) *ᵥ tightVec
      = tightVec atomIndex • (projection *ᵥ Pi.single atomIndex 1) := by
    rw [← Matrix.mulVec_mulVec, diagonal_single_mulVec_eq_single,
      mulVec_single_eq_smul_mulVec_single]
  have hthird : (projection * Matrix.diagonal (Pi.single atomIndex (1 : ℝ)) * projection)
        *ᵥ tightVec
      = (projection *ᵥ tightVec) atomIndex • (projection *ᵥ Pi.single atomIndex 1) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diagonal_single_mulVec_eq_single,
      mulVec_single_eq_smul_mulVec_single]
  rw [chartSlopeMatrix_eq_zero_sub_diagonal, chartSlopeMatrix_diagonalInducedSkew hidem,
    Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hfirst, hsecond,
    hthird]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    mulVec_single_one_apply]
  by_cases hrow : rowIndex = atomIndex
  · subst hrow
    simp only [Pi.single_eq_same]
    ring
  · simp only [Pi.single_eq_of_ne hrow]
    ring

/-- The shifted gap column, entry by entry. -/
theorem chartShiftedGap_apply_col (projection : Matrix (Fin 6) (Fin 6) ℝ) (weight : Fin 6 → ℝ)
    (value : ℝ) (rowIndex atomIndex : Fin 6) :
    chartShiftedGap projection weight value rowIndex atomIndex
      = projection rowIndex atomIndex
        - (weight atomIndex + value) * (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) rowIndex := by
  rw [chartShiftedGap, chartStationaryGap, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hrow : rowIndex = atomIndex
  · subst hrow
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.single_eq_same]
    ring
  · rw [Matrix.diagonal_apply_ne _ hrow, Matrix.one_apply_ne hrow, Pi.single_eq_of_ne hrow]
    ring

/-- The chart image of a tight direction at an atom of its block is the level weight times the
entry. -/
theorem chart_mulVec_tight_apply_of_mem {projection : Matrix (Fin 6) (Fin 6) ℝ}
    {weight : Fin 6 → ℝ} {value : ℝ} {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec) {atomIndex : Fin 6}
    (hmem : atomIndex ∈ triple) :
    (projection *ᵥ tightVec) atomIndex = (weight atomIndex + value) * tightVec atomIndex := by
  have hrow := htight.isTight atomIndex hmem
  rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal] at hrow
  linarith

/-- **THE ON-BLOCK SLOPE IMAGE.**  For an atom of the block, the slope image of its single-atom
skew is `2 w_c (1 - w_c) y_c e_c + (1 - 2 w_c) y_c (G e_c) - dt ∘ y`, with `G` the shifted gap and
`w_c` the level weight. -/
theorem singleAtomSlopeImage_apply_of_mem {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec) {atomIndex : Fin 6}
    (hmem : atomIndex ∈ triple) (weightDir : Fin 6 → ℝ) (rowIndex : Fin 6) :
    (chartSlopeMatrix projection (diagonalInducedSkew projection (Pi.single atomIndex 1)) weightDir
        *ᵥ tightVec) rowIndex
      = 2 * (weight atomIndex + value) * (1 - (weight atomIndex + value)) * tightVec atomIndex
          * (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) rowIndex
        + (1 - 2 * (weight atomIndex + value)) * tightVec atomIndex
          * chartShiftedGap projection weight value rowIndex atomIndex
        - weightDir rowIndex * tightVec rowIndex := by
  rw [chartSlopeMatrix_single_mulVec_apply hidem, chartShiftedGap_apply_col,
    chart_mulVec_tight_apply_of_mem htight hmem]
  ring

/-- **THE OFF-BLOCK SLOPE IMAGE.**  For an atom outside the block, the slope image of its
single-atom skew is `(P y)_c (e_c - 2 P e_c) - dt ∘ y`. -/
theorem singleAtomSlopeImage_apply_of_notMem {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec) {atomIndex : Fin 6}
    (hnot : atomIndex ∉ triple) (weightDir : Fin 6 → ℝ) (rowIndex : Fin 6) :
    (chartSlopeMatrix projection (diagonalInducedSkew projection (Pi.single atomIndex 1)) weightDir
        *ᵥ tightVec) rowIndex
      = (projection *ᵥ tightVec) atomIndex
          * ((Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) rowIndex - 2 * projection rowIndex atomIndex)
        - weightDir rowIndex * tightVec rowIndex := by
  rw [chartSlopeMatrix_single_mulVec_apply hidem, htight.hasSupport atomIndex hnot]
  ring

/-! ## 3. The curvature form of a single-atom skew -/

/-- The single-atom skew applied to a vector. -/
theorem diagonalInducedSkew_single_mulVec (projection : Matrix (Fin 6) (Fin 6) ℝ)
    (atomIndex : Fin 6) (vec : Fin 6 → ℝ) :
    diagonalInducedSkew projection (Pi.single atomIndex 1) *ᵥ vec
      = (1 / 2 : ℝ) • (Pi.single atomIndex ((projection *ᵥ vec) atomIndex)
          - vec atomIndex • (projection *ᵥ Pi.single atomIndex 1)) := by
  rw [diagonalInducedSkew, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, diagonal_single_mulVec_eq_single, diagonal_single_mulVec_eq_single,
    mulVec_single_eq_smul_mulVec_single]

/-- **THE CURVATURE FORM OF A SINGLE-ATOM SKEW** at a symmetric idempotent chart:
`P_cc (y_c - (P y)_c)^2 - (1 - P_cc) (P y)_c^2`. -/
theorem dotProduct_chartStraightCurvatureMatrix_single {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) (hidem : projection * projection = projection)
    (tightVec : Fin 6 → ℝ) (atomIndex : Fin 6) :
    tightVec ⬝ᵥ (chartStraightCurvatureMatrix projection
        (diagonalInducedSkew projection (Pi.single atomIndex 1)) *ᵥ tightVec)
      = projection atomIndex atomIndex * (tightVec atomIndex - (projection *ᵥ tightVec) atomIndex) ^ 2
        - (1 - projection atomIndex atomIndex) * ((projection *ᵥ tightVec) atomIndex) ^ 2 := by
  have hKt := diagonalInducedSkew_transpose hsymm (Pi.single atomIndex (1 : ℝ))
  have hadj : ∀ w u : Fin 6 → ℝ,
      w ⬝ᵥ (diagonalInducedSkew projection (Pi.single atomIndex 1) *ᵥ u)
        = -((diagonalInducedSkew projection (Pi.single atomIndex 1) *ᵥ w) ⬝ᵥ u) := by
    intro w u
    rw [← dotProduct_mulVec_transpose, hKt, Matrix.neg_mulVec, neg_dotProduct]
  have hsymDot : ∀ w u : Fin 6 → ℝ, w ⬝ᵥ (projection *ᵥ u) = (projection *ᵥ w) ⬝ᵥ u := by
    intro w u
    rw [← dotProduct_mulVec_transpose, hsymm]
  have hPPy : projection *ᵥ (projection *ᵥ tightVec) = projection *ᵥ tightVec := by
    rw [Matrix.mulVec_mulVec, hidem]
  have hcol := mulVec_mulVec_single_of_idempotent hidem atomIndex
  have hcolc := mulVec_single_one_apply projection atomIndex atomIndex
  have hcolcol := dotProduct_mulVec_single_self hsymm hidem atomIndex
  have hterm1 : tightVec ⬝ᵥ ((projection * diagonalInducedSkew projection (Pi.single atomIndex 1)
        * diagonalInducedSkew projection (Pi.single atomIndex 1)) *ᵥ tightVec)
      = -((diagonalInducedSkew projection (Pi.single atomIndex 1) *ᵥ (projection *ᵥ tightVec))
          ⬝ᵥ (diagonalInducedSkew projection (Pi.single atomIndex 1) *ᵥ tightVec)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsymDot, hadj]
  have hterm2 : tightVec ⬝ᵥ ((diagonalInducedSkew projection (Pi.single atomIndex 1) * projection
        * diagonalInducedSkew projection (Pi.single atomIndex 1)) *ᵥ tightVec)
      = -((diagonalInducedSkew projection (Pi.single atomIndex 1) *ᵥ tightVec)
          ⬝ᵥ (projection *ᵥ (diagonalInducedSkew projection (Pi.single atomIndex 1) *ᵥ tightVec))) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hadj]
  have hPK : projection *ᵥ (diagonalInducedSkew projection (Pi.single atomIndex 1) *ᵥ tightVec)
      = (1 / 2 : ℝ) • ((projection *ᵥ tightVec) atomIndex • (projection *ᵥ Pi.single atomIndex 1)
          - tightVec atomIndex • (projection *ᵥ Pi.single atomIndex 1)) := by
    rw [diagonalInducedSkew_single_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
      mulVec_single_eq_smul_mulVec_single, Matrix.mulVec_smul, hcol]
  rw [chartStraightCurvatureMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, hterm1, hterm2, hPK,
    diagonalInducedSkew_single_mulVec, diagonalInducedSkew_single_mulVec, hPPy]
  simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, single_dotProduct,
    dotProduct_single, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul, hcolc,
    hcolcol]
  ring

/-! ## 4. The spill sum of one atom -/

/-- The chart conjugate of the assembly is the assembly of the chart images. -/
theorem chart_mul_assembly_mul_chart_eq_sum (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart
      = ∑ triple ∈ family, multiplier triple • atomMatrix (point.chart *ᵥ tightDir triple) := by
  rw [chartAssemblyMatrix, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, atomMatrix, atomMatrix, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, point.isSymmetric]

/-- **THE SPILL SUM OF ONE ATOM.**  The multiplier sum of `(P y_T)_c^2 - w_c^2 y_{T,c}^2` over
the family is `w_c (1 - w_c) / 6`, from the diagonal law `(Xi P)_cc = w_c / 6`, the commutation,
and the weight equations.  On a block that contains `c` the summand vanishes by tightness, so
only the blocks that do not contain `c` have a nonzero term. -/
theorem sum_multiplier_mul_spill_sq_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) atomIndex ^ 2
          - (point.weight atomIndex + chartObjective point) ^ 2 * tightDir triple atomIndex ^ 2)
      = (point.weight atomIndex + chartObjective point)
          * (1 - (point.weight atomIndex + chartObjective point)) * (6 : ℝ)⁻¹ := by
  have hentry : (point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
        atomIndex atomIndex
      = ∑ triple ∈ family, multiplier triple * (point.chart *ᵥ tightDir triple) atomIndex ^ 2 := by
    rw [chart_mul_assembly_mul_chart_eq_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hdiag := assembly_mul_chart_diag_eq point htight hassembly atomIndex
  rw [chart_mul_assembly_mul_chart_eq point.isIdempotent hcommute, hdiag] at hentry
  have hsq : ∑ triple ∈ family, multiplier triple
        * ((point.weight atomIndex + chartObjective point) ^ 2 * tightDir triple atomIndex ^ 2)
      = (point.weight atomIndex + chartObjective point) ^ 2 * (6 : ℝ)⁻¹ := by
    rw [← hassembly atomIndex, Finset.mul_sum]
    exact Finset.sum_congr rfl fun triple _ => by ring
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← hentry, hsq]
  ring

/-- **THE PER-ATOM CURVATURE SPLIT.**  The multiplier sum of the single-atom curvature forms of
atom `c` reads `(P_cc - w_c) / 6`, and each term is the closed form of section 3. -/
theorem sum_multiplier_mul_curvature_single_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, multiplier triple
        * (point.chart atomIndex atomIndex
            * (tightDir triple atomIndex - (point.chart *ᵥ tightDir triple) atomIndex) ^ 2
          - (1 - point.chart atomIndex atomIndex) * ((point.chart *ᵥ tightDir triple) atomIndex) ^ 2)
      = (point.chart atomIndex atomIndex - (point.weight atomIndex + chartObjective point))
          * (6 : ℝ)⁻¹ := by
  have hcurv := averageCurvature_single_eq point htight hassembly hcommute atomIndex
  rw [averageCurvature, chartAssemblyMatrix_diagonal_eq, hassembly atomIndex] at hcurv
  have hsplit : (point.chart atomIndex atomIndex - (point.weight atomIndex + chartObjective point))
        * (6 : ℝ)⁻¹
      = (6 : ℝ)⁻¹ * point.chart atomIndex atomIndex
        - (6 : ℝ)⁻¹ * (point.weight atomIndex + chartObjective point) := by
    ring
  rw [hsplit, ← hcurv]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [dotProduct_chartStraightCurvatureMatrix_single point.isSymmetric point.isIdempotent]

/-! ## 5. The restriction to a block and the closed-form mass -/

/-- The restriction of a vector to a block: the entries on the block, and zero off it. -/
def tripleRestrict (triple : Finset (Fin 6)) (vec : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun atomIndex => if atomIndex ∈ triple then vec atomIndex else 0

theorem tripleRestrict_apply_of_mem {triple : Finset (Fin 6)} (vec : Fin 6 → ℝ)
    {atomIndex : Fin 6} (hmem : atomIndex ∈ triple) :
    tripleRestrict triple vec atomIndex = vec atomIndex := by
  simp [tripleRestrict, hmem]

theorem tripleRestrict_apply_of_not {triple : Finset (Fin 6)} (vec : Fin 6 → ℝ)
    {atomIndex : Fin 6} (hnot : atomIndex ∉ triple) :
    tripleRestrict triple vec atomIndex = 0 := by
  simp [tripleRestrict, hnot]

/-- The restriction is supported on the block. -/
theorem tripleRestrict_support (triple : Finset (Fin 6)) (vec : Fin 6 → ℝ) :
    ∀ atomIndex : Fin 6, atomIndex ∉ triple → tripleRestrict triple vec atomIndex = 0 :=
  fun _ hnot => tripleRestrict_apply_of_not vec hnot

/-- A vector supported on the block has the same pairing with a vector and with its restriction. -/
theorem dotProduct_tripleRestrict_of_support {triple : Finset (Fin 6)} {probe : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) (vec : Fin 6 → ℝ) :
    probe ⬝ᵥ tripleRestrict triple vec = probe ⬝ᵥ vec := by
  rw [dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  by_cases hmem : atomIndex ∈ triple
  · rw [tripleRestrict_apply_of_mem vec hmem]
  · rw [hsupp atomIndex hmem, zero_mul, zero_mul]

/-- The restriction pairs with the vector as with itself. -/
theorem tripleRestrict_dotProduct_self (triple : Finset (Fin 6)) (vec : Fin 6 → ℝ) :
    tripleRestrict triple vec ⬝ᵥ vec = tripleRestrict triple vec ⬝ᵥ tripleRestrict triple vec := by
  rw [dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  by_cases hmem : atomIndex ∈ triple
  · rw [tripleRestrict_apply_of_mem vec hmem]
  · rw [tripleRestrict_apply_of_not vec hmem, zero_mul, zero_mul]

/-- A pseudo-inverse form reads only the restriction of its argument to the block. -/
theorem dotProduct_inv_mulVec_eq_tripleRestrict {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) (vec : Fin 6 → ℝ) :
    vec ⬝ᵥ (inv *ᵥ vec)
      = tripleRestrict triple vec ⬝ᵥ (inv *ᵥ tripleRestrict triple vec) := by
  have hread : inv *ᵥ vec = inv *ᵥ tripleRestrict triple vec :=
    mulVec_congr_of_support hpi.support fun atomIndex hmem =>
      (tripleRestrict_apply_of_mem vec hmem).symm
  rw [hread, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  by_cases hmem : atomIndex ∈ triple
  · rw [tripleRestrict_apply_of_mem vec hmem]
  · rw [hpi.mulVec_support _ atomIndex hmem, mul_zero, mul_zero]

/-- **THE CLOSED-FORM PSEUDO-INVERSE FORM**, with no inverse in the formula: for a probe on the
block orthogonal to the tight vector it is `(tr g |probe|^2 - probe^T g probe) / e`. -/
theorem dotProduct_closedFormPseudoInverse_mulVec {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} (secondInvariant : ℝ) {probe : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0)
    (horth : tightVec ⬝ᵥ probe = 0) :
    probe ⬝ᵥ (closedFormPseudoInverse gap triple tightVec secondInvariant *ᵥ probe)
      = (Matrix.trace (tripleMask gap triple) * (probe ⬝ᵥ probe) - probe ⬝ᵥ (gap *ᵥ probe))
        / secondInvariant := by
  rw [closedFormPseudoInverse, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    tripleProjector_mulVec_of_orthogonal hsupp horth, dotProduct_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_tripleMask_mulVec hsupp, smul_eq_mul, smul_eq_mul,
    div_eq_inv_mul]

/-- **THE MASS IS A RATIONAL FUNCTION OF THE BLOCK DATA.**  With the closed-form pseudo-inverses
and flat single-atom pairs, the mass is
`sum_c sum_T mu_T (tr M_T |u_{T,c}|^2 - u_{T,c}^T M_T u_{T,c}) / e_T`, with `u_{T,c}` the slope
image restricted to the block. -/
theorem pseudoInverseMass_closedForm_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} (multiplier : Finset (Fin 6) → ℝ)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} (weightDir : Fin 6 → Fin 6 → ℝ)
    (secondInvariant : Finset (Fin 6) → ℝ)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hflat : ∀ atomIndex : Fin 6, ∀ triple ∈ family,
      chartFlatFunctional point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
        (weightDir atomIndex) (tightDir triple) = 0)
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple)
        (closedFormPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
          triple (tightDir triple) (secondInvariant triple))) :
    pseudoInverseMass point family multiplier tightDir
        (fun triple => closedFormPseudoInverse
          (chartShiftedGap point.chart point.weight (chartObjective point)) triple
          (tightDir triple) (secondInvariant triple)) weightDir
      = ∑ atomIndex, ∑ triple ∈ family, multiplier triple
          * ((Matrix.trace (tripleMask (chartShiftedGap point.chart point.weight
                (chartObjective point)) triple)
              * (tripleRestrict triple (chartSlopeMatrix point.chart
                  (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)
                  *ᵥ tightDir triple)
                ⬝ᵥ tripleRestrict triple (chartSlopeMatrix point.chart
                  (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)
                  *ᵥ tightDir triple))
              - tripleRestrict triple (chartSlopeMatrix point.chart
                  (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)
                  *ᵥ tightDir triple)
                ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point)
                  *ᵥ tripleRestrict triple (chartSlopeMatrix point.chart
                    (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)
                    *ᵥ tightDir triple)))
            / secondInvariant triple) := by
  unfold pseudoInverseMass
  refine Finset.sum_congr rfl fun atomIndex _ => Finset.sum_congr rfl fun triple hmem => ?_
  rw [dotProduct_inv_mulVec_eq_tripleRestrict (hpi triple hmem)]
  congr 1
  refine dotProduct_closedFormPseudoInverse_mulVec (secondInvariant triple)
    (tripleRestrict_support _ _) ?_
  rw [dotProduct_tripleRestrict_of_support (htight triple hmem).hasSupport]
  exact hflat atomIndex triple hmem

/-! ## 6. The variational floor -/

/-- **THE VARIATIONAL FLOOR.**  For a test vector on the block and an image orthogonal to the
tight direction, `2 x^T u - x^T G x` is at most the pseudo-inverse form of `u`.  The difference
is the gap form of `x - N u`, which is nonnegative when the gap is positive on the block. -/
theorem le_dotProduct_inv_mulVec_of_support {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv)
    (hpsd : ∀ probe : Fin 6 → ℝ, (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) →
      0 ≤ probe ⬝ᵥ (chartShiftedGap projection weight value *ᵥ probe))
    {testVec : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec atomIndex = 0)
    (image : Fin 6 → ℝ) (horth : tightVec ⬝ᵥ image = 0) :
    2 * (testVec ⬝ᵥ image) - testVec ⬝ᵥ (chartShiftedGap projection weight value *ᵥ testVec)
      ≤ image ⬝ᵥ (inv *ᵥ image) := by
  have hdiffSupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      (testVec - inv *ᵥ image) atomIndex = 0 := by
    intro atomIndex hnot
    rw [Pi.sub_apply, hsupp atomIndex hnot, hpi.mulVec_support image atomIndex hnot, sub_zero]
  have hform := hpsd _ hdiffSupp
  have hcross : testVec ⬝ᵥ (chartShiftedGap projection weight value *ᵥ (inv *ᵥ image))
      = testVec ⬝ᵥ image := by
    rw [dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    by_cases hmem : atomIndex ∈ triple
    · rw [hpi.shiftedGap_mulVec_mulVec_apply hsymm htight hmem, horth, mul_zero, sub_zero]
    · rw [hsupp atomIndex hmem, zero_mul, zero_mul]
  have hswap : (inv *ᵥ image) ⬝ᵥ (chartShiftedGap projection weight value *ᵥ testVec)
      = testVec ⬝ᵥ (chartShiftedGap projection weight value *ᵥ (inv *ᵥ image)) := by
    rw [← dotProduct_mulVec_transpose, transpose_chartShiftedGap hsymm, dotProduct_comm]
  have hself := hpi.dotProduct_gap_mulVec image
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross, hswap, hcross,
    hself] at hform
  linarith

/-- **THE RAYLEIGH FLOOR**: the pseudo-inverse form of an image orthogonal to the tight direction
is at least `|u_T|^4 / (u_T^T G u_T)`, with `u_T` the restriction of the image to the block. -/
theorem rayleigh_le_dotProduct_inv_mulVec {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv)
    (hpsd : ∀ probe : Fin 6 → ℝ, (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) →
      0 ≤ probe ⬝ᵥ (chartShiftedGap projection weight value *ᵥ probe))
    (image : Fin 6 → ℝ) (horth : tightVec ⬝ᵥ image = 0) :
    (tripleRestrict triple image ⬝ᵥ tripleRestrict triple image) ^ 2
        / (tripleRestrict triple image
          ⬝ᵥ (chartShiftedGap projection weight value *ᵥ tripleRestrict triple image))
      ≤ image ⬝ᵥ (inv *ᵥ image) := by
  have hnonneg := hpsd _ (tripleRestrict_support triple image)
  by_cases hzero : tripleRestrict triple image
      ⬝ᵥ (chartShiftedGap projection weight value *ᵥ tripleRestrict triple image) = 0
  · rw [hzero, div_zero]
    have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpi.psd).2 image
    rwa [star_trivial] at hform
  · have hpos := lt_of_le_of_ne hnonneg (Ne.symm hzero)
    have hbound := le_dotProduct_inv_mulVec_of_support hsymm htight hpi hpsd
      (testVec := ((tripleRestrict triple image ⬝ᵥ tripleRestrict triple image)
        / (tripleRestrict triple image
          ⬝ᵥ (chartShiftedGap projection weight value *ᵥ tripleRestrict triple image)))
        • tripleRestrict triple image)
      (fun atomIndex hnot => by
        rw [Pi.smul_apply, tripleRestrict_apply_of_not image hnot, smul_zero])
      image horth
    rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      tripleRestrict_dotProduct_self, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hbound
    refine le_trans (le_of_eq ?_) hbound
    field_simp
    ring

/-- **THE OWN-ENTRY FLOOR.**  For an atom of the block, the pseudo-inverse form of an image
orthogonal to the tight direction is at least `u_c^2 / G_cc`, from the test vector
`e_c - y_c y`.  The gap form of that test vector is the diagonal entry `G_cc`. -/
theorem ownEntry_le_dotProduct_inv_mulVec {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv)
    (hpsd : ∀ probe : Fin 6 → ℝ, (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) →
      0 ≤ probe ⬝ᵥ (chartShiftedGap projection weight value *ᵥ probe))
    {atomIndex : Fin 6} (hmem : atomIndex ∈ triple) (image : Fin 6 → ℝ)
    (horth : tightVec ⬝ᵥ image = 0) :
    image atomIndex ^ 2 / chartShiftedGap projection weight value atomIndex atomIndex
      ≤ image ⬝ᵥ (inv *ᵥ image) := by
  -- the test vector `e_c - y_c y` and its two pairings
  have htestSupp : ∀ index : Fin 6, index ∉ triple →
      ((Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) - tightVec atomIndex • tightVec) index = 0 := by
    intro index hnot
    have hne : index ≠ atomIndex := fun h => hnot (h ▸ hmem)
    rw [Pi.sub_apply, Pi.single_eq_of_ne hne, Pi.smul_apply, htight.hasSupport index hnot,
      smul_zero, sub_zero]
  have hgapTight : chartShiftedGap projection weight value *ᵥ tightVec ⬝ᵥ tightVec = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun index _ => ?_
    by_cases hin : index ∈ triple
    · rw [shiftedGap_mulVec_tight_apply htight hin, zero_mul]
    · rw [htight.hasSupport index hin, mul_zero]
  have hgapTightSingle : (chartShiftedGap projection weight value *ᵥ tightVec) atomIndex = 0 :=
    shiftedGap_mulVec_tight_apply htight hmem
  have hpair : ((Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) - tightVec atomIndex • tightVec) ⬝ᵥ image
      = image atomIndex := by
    rw [sub_dotProduct, single_dotProduct, one_mul, smul_dotProduct, horth, smul_zero, sub_zero]
  have hgapForm : ((Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) - tightVec atomIndex • tightVec)
        ⬝ᵥ (chartShiftedGap projection weight value
          *ᵥ ((Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) - tightVec atomIndex • tightVec))
      = chartShiftedGap projection weight value atomIndex atomIndex := by
    have hsingleGap : (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ)
          ⬝ᵥ (chartShiftedGap projection weight value *ᵥ tightVec) = 0 := by
      rw [single_dotProduct, one_mul, hgapTightSingle]
    have htightGapSingle : tightVec ⬝ᵥ (chartShiftedGap projection weight value
          *ᵥ (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ)) = 0 := by
      rw [← dotProduct_mulVec_transpose, transpose_chartShiftedGap hsymm, dotProduct_comm,
        hsingleGap]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, hsingleGap,
      htightGapSingle, dotProduct_comm tightVec, hgapTight, single_dotProduct, one_mul,
      mulVec_single_one_apply]
    simp
  have hdiagNonneg : 0 ≤ chartShiftedGap projection weight value atomIndex atomIndex := by
    rw [← hgapForm]
    exact hpsd _ htestSupp
  by_cases hzero : chartShiftedGap projection weight value atomIndex atomIndex = 0
  · rw [hzero, div_zero]
    have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpi.psd).2 image
    rwa [star_trivial] at hform
  · have hpos := lt_of_le_of_ne hdiagNonneg (Ne.symm hzero)
    have hbound := le_dotProduct_inv_mulVec_of_support hsymm htight hpi hpsd
      (testVec := (image atomIndex / chartShiftedGap projection weight value atomIndex atomIndex)
        • ((Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) - tightVec atomIndex • tightVec))
      (fun index hnot => by rw [Pi.smul_apply, htestSupp index hnot, smul_zero]) image horth
    rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hpair, hgapForm,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hbound
    refine le_trans (le_of_eq ?_) hbound
    field_simp
    ring

/-! ## 7. The mass floors -/

/-- **THE MASS FLOOR WITH TEST VECTORS.**  Every family of test vectors on the argmax blocks
gives an inverse-free lower bound on the mass, under flat single-atom pairs, nonnegative
multipliers, positivity of the gap on the blocks, and pseudo-inverse data. -/
theorem sum_testVec_le_pseudoInverseMass (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (weightDir : Fin 6 → Fin 6 → ℝ)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (hpsd : ∀ triple ∈ family, ∀ probe : Fin 6 → ℝ,
      (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) →
      0 ≤ probe ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point) *ᵥ probe))
    (hflat : ∀ atomIndex : Fin 6, ∀ triple ∈ family,
      chartFlatFunctional point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
        (weightDir atomIndex) (tightDir triple) = 0)
    (testVec : Fin 6 → Finset (Fin 6) → (Fin 6 → ℝ))
    (hsupp : ∀ atomIndex : Fin 6, ∀ triple ∈ family, ∀ index : Fin 6, index ∉ triple →
      testVec atomIndex triple index = 0) :
    ∑ atomIndex, ∑ triple ∈ family, multiplier triple
        * (2 * (testVec atomIndex triple ⬝ᵥ (chartSlopeMatrix point.chart
              (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)
              *ᵥ tightDir triple))
          - testVec atomIndex triple ⬝ᵥ (chartShiftedGap point.chart point.weight
              (chartObjective point) *ᵥ testVec atomIndex triple))
      ≤ pseudoInverseMass point family multiplier tightDir inv weightDir := by
  unfold pseudoInverseMass
  refine Finset.sum_le_sum fun atomIndex _ => Finset.sum_le_sum fun triple hmem => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hnonneg triple hmem)
  exact le_dotProduct_inv_mulVec_of_support point.isSymmetric (htight triple hmem)
    (hpi triple hmem) (hpsd triple hmem) (hsupp atomIndex triple hmem) _
    (hflat atomIndex triple hmem)

/-- **THE OWN ENTRY OF THE SLOPE IMAGE** on a block that contains the atom is
`y_c (A_c - dt_c(c))`, with `A_c = 2 w_c (1 - w_c) + (1 - 2 w_c) G_cc`. -/
theorem singleAtomSlopeImage_own_apply {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec) {atomIndex : Fin 6}
    (hmem : atomIndex ∈ triple) (weightDir : Fin 6 → ℝ) :
    (chartSlopeMatrix projection (diagonalInducedSkew projection (Pi.single atomIndex 1)) weightDir
        *ᵥ tightVec) atomIndex
      = tightVec atomIndex * (2 * (weight atomIndex + value) * (1 - (weight atomIndex + value))
          + (1 - 2 * (weight atomIndex + value))
            * chartShiftedGap projection weight value atomIndex atomIndex
          - weightDir atomIndex) := by
  rw [singleAtomSlopeImage_apply_of_mem hidem htight hmem, Pi.single_eq_same]
  ring

/-- **THE OWN-ENTRY FLOOR OF ONE ATOM IN CLOSED FORM.**  Weighted by the tight squares, the
own-entry floors of one atom sum to `(A_c - dt_c(c))^2 / (6 G_cc)`, with
`A_c = 2 w_c (1 - w_c) + (1 - 2 w_c) G_cc` and `G_cc = P_cc - w_c`, by the weight equations. -/
theorem sum_ownEntryFloor_eq {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (atomIndex : Fin 6) (shift gapDiag : ℝ) :
    ∑ triple ∈ family, multiplier triple * (tightDir triple atomIndex ^ 2 * shift ^ 2 / gapDiag)
      = shift ^ 2 / gapDiag * (6 : ℝ)⁻¹ := by
  rw [← hassembly atomIndex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- **THE OWN-ENTRY FLOOR OF THE MASS**: the mass is at least
`sum_c (A_c - dt_c(c))^2 / (6 (P_cc - w_c))`. -/
theorem sum_ownEntryFloor_le_pseudoInverseMass (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (weightDir : Fin 6 → Fin 6 → ℝ)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (hpsd : ∀ triple ∈ family, ∀ probe : Fin 6 → ℝ,
      (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) →
      0 ≤ probe ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point) *ᵥ probe))
    (hflat : ∀ atomIndex : Fin 6, ∀ triple ∈ family,
      chartFlatFunctional point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
        (weightDir atomIndex) (tightDir triple) = 0) :
    ∑ atomIndex, (2 * (point.weight atomIndex + chartObjective point)
            * (1 - (point.weight atomIndex + chartObjective point))
          + (1 - 2 * (point.weight atomIndex + chartObjective point))
            * chartShiftedGap point.chart point.weight (chartObjective point) atomIndex atomIndex
          - weightDir atomIndex atomIndex) ^ 2
        / chartShiftedGap point.chart point.weight (chartObjective point) atomIndex atomIndex
        * (6 : ℝ)⁻¹
      ≤ pseudoInverseMass point family multiplier tightDir inv weightDir := by
  unfold pseudoInverseMass
  refine Finset.sum_le_sum fun atomIndex _ => ?_
  rw [← sum_ownEntryFloor_eq hassembly atomIndex]
  refine Finset.sum_le_sum fun triple hmem => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hnonneg triple hmem)
  by_cases hin : atomIndex ∈ triple
  · have hown := ownEntry_le_dotProduct_inv_mulVec point.isSymmetric (htight triple hmem)
      (hpi triple hmem) (hpsd triple hmem) hin _ (hflat atomIndex triple hmem)
    rw [singleAtomSlopeImage_own_apply point.isIdempotent (htight triple hmem) hin] at hown
    refine le_trans (le_of_eq ?_) hown
    ring
  · rw [(htight triple hmem).hasSupport atomIndex hin]
    have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpi triple hmem).psd).2
      (chartSlopeMatrix point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
        (weightDir atomIndex) *ᵥ tightDir triple)
    rw [star_trivial] at hform
    refine le_trans (le_of_eq ?_) hform
    ring

/-- **THE OWN-ENTRY FLOOR AGAINST THE PER-ATOM THRESHOLD.**  With `G = P_cc - w_c` positive the
difference between the own-entry floor of an atom and its share `G / 6` of the threshold is
`(2 w_c (1 - P_cc) - dt) (2 P_cc (1 - w_c) - dt) / (6 G)`. -/
theorem ownEntryFloor_sub_threshold_eq {chartDiag levelWeight weightEntry : ℝ}
    (hgap : chartDiag - levelWeight ≠ 0) :
    (2 * levelWeight * (1 - levelWeight) + (1 - 2 * levelWeight) * (chartDiag - levelWeight)
          - weightEntry) ^ 2 / (chartDiag - levelWeight) * (6 : ℝ)⁻¹
        - (chartDiag - levelWeight) * (6 : ℝ)⁻¹
      = (2 * levelWeight * (1 - chartDiag) - weightEntry)
          * (2 * chartDiag * (1 - levelWeight) - weightEntry) / (6 * (chartDiag - levelWeight)) := by
  field_simp
  ring

/-! ## 8. The inverse-free form of the trace law -/

/-- **THE TEST-VECTOR LAW.**  At every count-six crux with the annihilator package and every flat
single-atom family, some family of test vectors on the argmax blocks has an inverse-free total
above `1/3 - v`. -/
def SingleAtomTestVectorLawSixThree : Prop :=
  ∀ crux : SixThreeCrux, (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      ∀ weightDir : Fin 6 → Fin 6 → ℝ,
        (∀ atomIndex : Fin 6,
          IsChartFlatPair crux tightDir (Pi.single atomIndex 1) (weightDir atomIndex)) →
        ∃ testVec : Fin 6 → Finset (Fin 6) → (Fin 6 → ℝ),
          (∀ atomIndex : Fin 6, ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            ∀ index : Fin 6, index ∉ triple → testVec atomIndex triple index = 0)
          ∧ 1 / 3 - chartObjective (chartPointOfDesign crux.design)
            < ∑ atomIndex, ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                multiplier triple
                  * (2 * (testVec atomIndex triple ⬝ᵥ (chartSlopeMatrix
                        (chartPointOfDesign crux.design).chart
                        (diagonalInducedSkew (chartPointOfDesign crux.design).chart
                          (Pi.single atomIndex 1)) (weightDir atomIndex) *ᵥ tightDir triple))
                    - testVec atomIndex triple ⬝ᵥ (chartShiftedGap
                        (chartPointOfDesign crux.design).chart
                        (chartPointOfDesign crux.design).weight
                        (chartObjective (chartPointOfDesign crux.design))
                        *ᵥ testVec atomIndex triple))

/-- **THE TEST-VECTOR LAW GIVES THE TRACE LAW**, with no hypothesis: every pseudo-inverse data
obeys the floor. -/
theorem singleAtomTraceLaw_of_testVectorLaw (hlaw : SingleAtomTestVectorLawSixThree) :
    SingleAtomTraceLawSixThree := by
  intro crux hcount tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute weightDir hflatPair inv hpi
  obtain ⟨testVec, hsupp, hbound⟩ := hlaw crux hcount tightDir multiplier htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute weightDir hflatPair
  have hflat : ∀ atomIndex : Fin 6,
      ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        chartFlatFunctional (chartPointOfDesign crux.design).chart
          (diagonalInducedSkew (chartPointOfDesign crux.design).chart (Pi.single atomIndex 1))
          (weightDir atomIndex) (tightDir triple) = 0 :=
    fun atomIndex => crux.chartFlatFunctional_diagonalInducedSkew_eq_zero_of_chartFlatPair htight
      (hflatPair atomIndex)
  have hmass := sum_testVec_le_pseudoInverseMass (chartPointOfDesign crux.design) weightDir htight
    hnonneg hpi (fun triple hmem probe hprobe =>
      crux.nonneg_chartShiftedGap_form_of_mem_chartArgmaxFamily hmem hprobe) hflat testVec hsupp
  rw [singleAtomTotal_neg_iff (chartPointOfDesign crux.design) htight hassembly hcommute]
  linarith

/-- **THE TRACE LAW GIVES THE TEST-VECTOR LAW** under pseudo-inverse data: the pseudo-inverse
images of the slope images are test vectors that give the mass exactly. -/
theorem testVectorLaw_of_singleAtomTrace (hlaw : SingleAtomTraceLawSixThree)
    (hdata : PseudoInverseDataSixThree) : SingleAtomTestVectorLawSixThree := by
  intro crux hcount tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute weightDir hflatPair
  obtain ⟨inv, hpi⟩ := hdata crux tightDir htight
  have htotal := hlaw crux hcount tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute weightDir hflatPair inv hpi
  rw [singleAtomTotal_neg_iff (chartPointOfDesign crux.design) htight hassembly hcommute] at htotal
  refine ⟨fun atomIndex triple => inv triple *ᵥ (chartSlopeMatrix
    (chartPointOfDesign crux.design).chart
    (diagonalInducedSkew (chartPointOfDesign crux.design).chart (Pi.single atomIndex 1))
    (weightDir atomIndex) *ᵥ tightDir triple),
    fun atomIndex triple hmem index hnot => (hpi triple hmem).mulVec_support _ index hnot, ?_⟩
  refine lt_of_lt_of_eq htotal ?_
  unfold pseudoInverseMass
  refine Finset.sum_congr rfl fun atomIndex _ => Finset.sum_congr rfl fun triple hmem => ?_
  congr 1
  rw [(hpi triple hmem).dotProduct_gap_mulVec, dotProduct_comm]
  ring

/-- **THE TWO LAWS ARE THE SAME STATEMENT** under pseudo-inverse data. -/
theorem singleAtomTestVectorLaw_iff_singleAtomTrace (hdata : PseudoInverseDataSixThree) :
    SingleAtomTestVectorLawSixThree ↔ SingleAtomTraceLawSixThree :=
  ⟨singleAtomTraceLaw_of_testVectorLaw, fun hlaw => testVectorLaw_of_singleAtomTrace hlaw hdata⟩

/-- **THE COUNT-SIX RUNG FROM THE TEST-VECTOR LAW**, under pseudo-inverse data. -/
theorem isSixThreeActiveCountExcluded_six_of_testVectorLaw
    (hlaw : SingleAtomTestVectorLawSixThree) (hdata : PseudoInverseDataSixThree) :
    IsSixThreeActiveCountExcluded 6 :=
  isSixThreeActiveCountExcluded_six_of_singleAtomTrace (singleAtomTraceLaw_of_testVectorLaw hlaw)
    hdata

/-! ## 9. The floors at a crux -/

/-- **THE OWN-ENTRY FLOOR AT A COUNT-SIX CRUX**, in the level weights and the level gap.  The
diagonal of the level gap is positive there. -/
theorem SixThreeCrux.sum_ownEntryFloor_le_pseudoInverseMass (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ} (weightDir : Fin 6 → Fin 6 → ℝ)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple)
    (hpi : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design)))
        triple (tightDir triple) (inv triple))
    (hflatPair : ∀ atomIndex : Fin 6,
      IsChartFlatPair crux tightDir (Pi.single atomIndex 1) (weightDir atomIndex)) :
    ∑ atomIndex, (2 * levelWeight crux atomIndex * (1 - levelWeight crux atomIndex)
          + (1 - 2 * levelWeight crux atomIndex) * levelGap crux atomIndex atomIndex
          - weightDir atomIndex atomIndex) ^ 2
        / levelGap crux atomIndex atomIndex * (6 : ℝ)⁻¹
      ≤ pseudoInverseMass (chartPointOfDesign crux.design)
          (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv weightDir := by
  have hgap : levelGap crux = chartShiftedGap (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design)) := by
    ext rowIndex colIndex
    rw [levelGap, chartShiftedGap, chartStationaryGap, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hrow : rowIndex = colIndex
    · subst hrow
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, levelWeight]
      ring
    · rw [Matrix.diagonal_apply_ne _ hrow, Matrix.diagonal_apply_ne _ hrow, Matrix.one_apply_ne hrow]
      ring
  have hweight : ∀ atomIndex : Fin 6, levelWeight crux atomIndex
      = (chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design) := fun _ => rfl
  simp only [hgap, hweight]
  exact Gtz.sum_ownEntryFloor_le_pseudoInverseMass (chartPointOfDesign crux.design) weightDir htight
    hassembly hnonneg hpi (fun triple hmem probe hprobe =>
      crux.nonneg_chartShiftedGap_form_of_mem_chartArgmaxFamily hmem hprobe)
    (fun atomIndex => crux.chartFlatFunctional_diagonalInducedSkew_eq_zero_of_chartFlatPair htight
      (hflatPair atomIndex))

/-- **THE OWN-ENTRY FLOOR AGAINST THE THRESHOLD AT A CRUX.**  The own-entry total minus
`1/3 - v` is the sum of the per-atom differences of section 7, each with the positive level gap
diagonal in its denominator. -/
theorem SixThreeCrux.sum_ownEntryFloor_sub_threshold_eq (crux : SixThreeCrux)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (weightDir : Fin 6 → Fin 6 → ℝ) :
    ∑ atomIndex, (2 * levelWeight crux atomIndex * (1 - levelWeight crux atomIndex)
          + (1 - 2 * levelWeight crux atomIndex) * levelGap crux atomIndex atomIndex
          - weightDir atomIndex atomIndex) ^ 2
        / levelGap crux atomIndex atomIndex * (6 : ℝ)⁻¹
      - (1 / 3 - chartObjective (chartPointOfDesign crux.design))
      = ∑ atomIndex, (2 * levelWeight crux atomIndex
            * (1 - (chartPointOfDesign crux.design).chart atomIndex atomIndex)
          - weightDir atomIndex atomIndex)
          * (2 * (chartPointOfDesign crux.design).chart atomIndex atomIndex
            * (1 - levelWeight crux atomIndex) - weightDir atomIndex atomIndex)
          / (6 * levelGap crux atomIndex atomIndex) := by
  have hdiag : ∀ atomIndex : Fin 6, levelGap crux atomIndex atomIndex
      = (chartPointOfDesign crux.design).chart atomIndex atomIndex - levelWeight crux atomIndex := by
    intro atomIndex
    rw [levelGap, Matrix.sub_apply, Matrix.diagonal_apply_eq]
  have htrace : ∑ atomIndex, (chartPointOfDesign crux.design).chart atomIndex atomIndex = 3 := by
    have hrank := (chartPointOfDesign crux.design).hasTraceRank
    simp only [Matrix.trace, Matrix.diag_apply, Nat.cast_ofNat] at hrank
    exact hrank
  have hthreshold : ∑ atomIndex, levelGap crux atomIndex atomIndex * (6 : ℝ)⁻¹
      = 1 / 3 - chartObjective (chartPointOfDesign crux.design) := by
    simp only [hdiag, levelWeight]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, htrace, hweightSum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [← hthreshold, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  have hpos := crux.levelGap_diag_pos atomIndex
  rw [hdiag] at hpos ⊢
  exact ownEntryFloor_sub_threshold_eq hpos.ne'

end Gtz
