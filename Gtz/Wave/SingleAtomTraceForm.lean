import Gtz.Wave.TrueSecondCoefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The single-atom trace form of law nine at count six

Law nine is the true multiplier-averaged second coefficient of the chart along a flat pair
(`Gtz/Wave/TrueSecondCoefficient.lean`).  This module sums it over the six single-atom flat
pairs: the diagonal-induced skew of the unit vector of each atom, with the weight direction that
makes the pair flat at every argmax triple.  The constant direction lies in the kernel of the
form in the frame direction, so this total is the trace of the form on the zero-sum plane.

## What is here

* `sum_averageCurvature_single_eq`: the curvature trace over the six single-atom skews is one
  sixth of the trace of the chart minus one sixth of the level weight total.  With a chart of
  rank three and design weights of sum one it is `1/3 - v`.  The measured record is
  `scratchpad/fakecrux/logs/xf_resid.log`, where it holds to `1e-74` at 24 points.
* `singleAtomTotal`, `pseudoInverseMass`, `singleAtomTotal_eq_third_sub_sub`: the total is
  `1/3 - v` minus the pseudo-inverse mass of the slope images.
* `SingleAtomTraceLawSixThree`, `singleAtomTotal_neg_iff`: the law, and its mass form
  `1/3 - v < mass`.
* `isSixThreeActiveCountExcluded_six_of_singleAtomTrace`: the count-six rung from the law
  under pseudo-inverse data.

## What is not here

The inequality `1/3 - v < mass`.  At the 22 stationary count-six level points of ledger 7z-av
the mass exceeds the threshold by at least `0.10`, and at the trine and the count-14 crux,
both strict minima, the mass is about half of the threshold.  No mechanism is known.
-/

namespace Gtz

open Matrix

/-! ## The single-atom skew and its sums -/

/-- The double sum of a kernel against one single-atom direction is one diagonal entry. -/
theorem sum_sum_single_mul_single_mul (atomIndex : Fin 6) (entry : Fin 6 → Fin 6 → ℝ) :
    ∑ rowIndex, ∑ colIndex, (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) rowIndex
        * (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) colIndex * entry rowIndex colIndex
      = entry atomIndex atomIndex := by
  simp [Pi.single_apply]

/-- The weighted square sum of one single-atom direction is that weight. -/
theorem sum_mul_single_sq (atomIndex : Fin 6) (weight : Fin 6 → ℝ) :
    ∑ index, weight index * (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) index ^ 2
      = weight atomIndex := by
  simp [Pi.single_apply]

/-- The diagonal of the assembly is one sixth under the weight equations, through the landed
entry law `chartAssemblyMatrix_diagonal_eq`. -/
private theorem chartAssemblyMatrix_diag_eq_sixth {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (atomIndex : Fin 6) :
    chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex = (6 : ℝ)⁻¹ := by
  rw [chartAssemblyMatrix_diagonal_eq]
  exact hassembly atomIndex

/-- **THE CONSTANT DIRECTION HAS NO SKEW.**  The diagonal of a constant commutes with the chart,
so the six single-atom skews sum to zero and their total is a trace on the zero-sum plane. -/
theorem diagonalInducedSkew_const_eq_zero (projection : Matrix (Fin 6) (Fin 6) ℝ) (scale : ℝ) :
    diagonalInducedSkew projection (fun _ => scale) = 0 := by
  have hdiag : Matrix.diagonal (fun _ : Fin 6 => scale) = scale • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    ext rowIndex colIndex
    by_cases heq : rowIndex = colIndex
    · subst heq
      simp
    · simp [heq]
  rw [diagonalInducedSkew, hdiag, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, sub_self, smul_zero]

/-- **THE CURVATURE OF ONE SINGLE-ATOM SKEW**: the diagonal entry of `Xi ∘ P` at that atom
minus one sixth of its level weight. -/
theorem averageCurvature_single_eq (point : ChartPoint 6 3)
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
    averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex
          * point.chart atomIndex atomIndex
        - (6 : ℝ)⁻¹ * (point.weight atomIndex + chartObjective point) := by
  rw [averageCurvature_diagonalInduced_eq point htight hassembly hcommute,
    sum_sum_single_mul_single_mul, sum_mul_single_sq]

/-- **THE CURVATURE TRACE OVER THE SIX SINGLE-ATOM SKEWS** is one sixth of the trace of the
chart minus one sixth of the level weight total. -/
theorem sum_averageCurvature_single_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart) :
    ∑ atomIndex, averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = (6 : ℝ)⁻¹ * Matrix.trace point.chart
        - (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point) := by
  simp_rw [averageCurvature_single_eq point htight hassembly hcommute,
    chartAssemblyMatrix_diag_eq_sixth hassembly]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2

/-- **THE CURVATURE TRACE IS ONE THIRD MINUS THE VALUE** at a chart point of rank three whose
design weights sum to one. -/
theorem sum_averageCurvature_single_eq_third_sub (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart) :
    ∑ atomIndex, averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = 1 / 3 - chartObjective point := by
  rw [sum_averageCurvature_single_eq point htight hassembly hcommute, point.hasTraceRank,
    Finset.sum_add_distrib, point.weight_sum_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ## The single-atom total and the pseudo-inverse mass -/

/-- **THE SINGLE-ATOM TOTAL**: the sum over the six atoms of the true average at the
single-atom skew of that atom and its weight direction. -/
noncomputable def singleAtomTotal (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ atomIndex, trueAverage point family multiplier tightDir inv
    (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)

/-- **THE PSEUDO-INVERSE MASS**: the multiplier-weighted pseudo-inverse forms of the slope
images over the six single-atom pairs. -/
noncomputable def pseudoInverseMass (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ atomIndex, ∑ triple ∈ family, multiplier triple
    * ((chartSlopeMatrix point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
          (weightDir atomIndex) *ᵥ tightDir triple)
        ⬝ᵥ (inv triple *ᵥ (chartSlopeMatrix point.chart
          (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)
            *ᵥ tightDir triple)))

/-- **THE DECOMPOSITION**: the single-atom total is the curvature trace minus the mass. -/
theorem singleAtomTotal_eq_sub (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir
      = (∑ atomIndex, averageCurvature point family multiplier tightDir
          (diagonalInducedSkew point.chart (Pi.single atomIndex 1)))
        - pseudoInverseMass point family multiplier tightDir inv weightDir := by
  unfold singleAtomTotal pseudoInverseMass averageCurvature trueAverage trueSecondCoefficient
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun triple _ => ?_
  ring

/-- **THE SINGLE-ATOM TOTAL IN CLOSED FORM**: one third minus the value minus the mass. -/
theorem singleAtomTotal_eq_third_sub_sub (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir
      = 1 / 3 - chartObjective point
        - pseudoInverseMass point family multiplier tightDir inv weightDir := by
  rw [singleAtomTotal_eq_sub, sum_averageCurvature_single_eq_third_sub point htight hassembly
    hcommute]

/-- The mass is nonnegative under nonnegative multipliers and pseudo-inverse data. -/
theorem pseudoInverseMass_nonneg (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (weightDir : Fin 6 → Fin 6 → ℝ) :
    0 ≤ pseudoInverseMass point family multiplier tightDir inv weightDir := by
  refine Finset.sum_nonneg fun atomIndex _ => Finset.sum_nonneg fun triple hmem => ?_
  refine mul_nonneg (hnonneg triple hmem) ?_
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpi triple hmem).psd).2
    (chartSlopeMatrix point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      (weightDir atomIndex) *ᵥ tightDir triple)
  rwa [star_trivial] at hform

/-- **THE TOTAL IS AT MOST ONE THIRD MINUS THE VALUE.** -/
theorem singleAtomTotal_le_third_sub (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir
      ≤ 1 / 3 - chartObjective point := by
  rw [singleAtomTotal_eq_third_sub_sub point htight hassembly hcommute]
  linarith [pseudoInverseMass_nonneg point hnonneg hpi weightDir]

/-! ## The single-atom trace law and the count-six rung -/

/-- **THE SINGLE-ATOM TRACE LAW.**  At every count-six crux with the annihilator package, every
family of six weight directions that makes the single-atom pairs flat, and every pseudo-inverse
data at the argmax blocks, the single-atom total is negative.  The measured record is
`scratchpad/fakecrux/logs/xf_trace.log`: negative at the 22 stationary count-six level points
of ledger 7z-av, least `-0.10`, and positive at the two strict minima. -/
def SingleAtomTraceLawSixThree : Prop :=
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
        ∀ inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ,
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight
              (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
              (inv triple)) →
          singleAtomTotal (chartPointOfDesign crux.design)
            (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv
            weightDir < 0

/-- **THE MASS FORM OF THE LAW.**  Under the hypotheses the negativity of the total is the
inequality `1/3 - v < mass`. -/
theorem singleAtomTotal_neg_iff (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir < 0
      ↔ 1 / 3 - chartObjective point
          < pseudoInverseMass point family multiplier tightDir inv weightDir := by
  rw [singleAtomTotal_eq_third_sub_sub point htight hassembly hcommute]
  constructor <;> intro h <;> linarith

/-- **THE COUNT-SIX RUNG FROM THE SINGLE-ATOM TRACE LAW**, under pseudo-inverse data.  The six
flat pairs exist at count six, a member of the family with a negative true average is a
witness of the average law at the optimal test vectors, and the landed kill of the count-six
stratum closes. -/
theorem isSixThreeActiveCountExcluded_six_of_singleAtomTrace (hlaw : SingleAtomTraceLawSixThree)
    (hdata : PseudoInverseDataSixThree) : IsSixThreeActiveCountExcluded 6 := by
  intro crux hcount
  refine crux.false_of_neg_average_of_card_eq_six hcount ?_
  intro tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨inv, hpi⟩ := hdata crux tightDir htight
  have hex : ∀ atomIndex : Fin 6, ∃ dt : Fin 6 → ℝ,
      IsChartFlatPair crux tightDir (Pi.single atomIndex 1) dt
        ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          tightRow tightDir triple dt = 2 * leakRow crux tightDir triple (Pi.single atomIndex 1) :=
    fun atomIndex => exists_chartFlatPair_of_card_eq_six crux hcommute htight hassembly
      hannihilator hcount (Pi.single atomIndex 1)
  choose weightDir hweightDir using hex
  have hflatPair : ∀ atomIndex : Fin 6,
      IsChartFlatPair crux tightDir (Pi.single atomIndex 1) (weightDir atomIndex) :=
    fun atomIndex => (hweightDir atomIndex).1
  have htotal := hlaw crux hcount tightDir multiplier htight hassembly hannihilator hnonneg
    hmulSum hweightSum hcommute weightDir hflatPair inv hpi
  unfold singleAtomTotal at htotal
  have hsumZero : ∑ _atomIndex : Fin 6, (0 : ℝ) = 0 := by simp
  rw [← hsumZero] at htotal
  obtain ⟨atomIndex, -, hneg⟩ := Finset.exists_lt_of_sum_lt htotal
  have hskew := diagonalInducedSkew_transpose (chartPointOfDesign crux.design).isSymmetric
    (Pi.single atomIndex (1 : ℝ))
  refine ⟨diagonalInducedSkew (chartPointOfDesign crux.design).chart (Pi.single atomIndex 1),
    weightDir atomIndex,
    fun triple => optimalTestVec (chartPointOfDesign crux.design).chart
      (diagonalInducedSkew (chartPointOfDesign crux.design).chart (Pi.single atomIndex 1))
      (inv triple) (weightDir atomIndex) (tightDir triple),
    hskew, (hflatPair atomIndex).1,
    fun triple hmem => optimalTestVec_support _ (hpi triple hmem),
    crux.chartFlatFunctional_diagonalInducedSkew_eq_zero_of_chartFlatPair htight
      (hflatPair atomIndex), ?_⟩
  have hrw := trueAverage_eq_averageStraightCoefficient_optimalTestVec
    (chartPointOfDesign crux.design) (chartArgmaxFamily (chartPointOfDesign crux.design))
    multiplier tightDir inv hskew (weightDir atomIndex) hpi
  unfold averageStraightCoefficient at hrw
  rw [← hrw]
  exact hneg

end Gtz
