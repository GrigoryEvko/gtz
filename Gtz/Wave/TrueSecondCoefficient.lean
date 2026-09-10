import Gtz.Wave.GradientSpanCrossLaw
import Gtz.Wave.TransferPairLaw
import Gtz.Wave.TightSpillKernels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The true second coefficient of an active block, and law nine as a Prop

The second-order module `Gtz/Wave/ChartSecondOrderDescent.lean` carries the straight second
coefficient of an active block at a free test vector, and the average law
`AverageDescentLawSixThree` quantifies that test vector existentially.  The row-sum module
`Gtz/Wave/EBRowSumTraceLaw.lean` carries the optimal test vector `z* = - N (S y)` of a block at a
weight direction of zero.  This module joins the two at a general weight direction and names the
result.

## What is here

* `IsEBRowPseudoInverse.shiftedGap_mul_apply`, `shiftedGap_mulVec_mulVec_apply`: the gap inverts
  the pseudo-inverse on the rows of the triple, by the symmetry of both factors and the landed
  column law.  This is the normal equation of the block.
* `optimalTestVec`, `optimalTestVec_support`, `optimalTestVec_normal`: the optimal test vector
  `x* = - N (S y)` at a skew and a weight direction, supported on the triple, and a solution of
  the normal equation at a flat direction.
* `straightSecondCoefficient_optimalTestVec_eq`: `c2(K, dt, x*) = y^T C y - u^T N u`, the
  closed form with `u = S y` the slope image.
* `straightSecondCoefficient_optimalTestVec_le`: at an argmax triple of a crux the optimal test
  vector gives the least straight coefficient.
* `trueSecondCoefficient`, `trueAverage`: the closed form and its multiplier average, which is
  the measured quantity called law nine.
* `trueAverage_eq_averageStraightCoefficient_sub`, `trueAverage_le_averageStraightCoefficient`:
  law nine is any straight average minus a nonnegative correction, so it is at most the diagonal
  test-vector average of law eight.
* `TrueAverageDescentLawSixThree`, `averageDescentLawSixThree_of_trueAverage`,
  `trueAverageDescentLaw_of_averageDescentLaw`: law nine as a Prop, with the two-way bridge to the
  average law under the existence of pseudo-inverse data.
* `closedFormPseudoInverse`, `isEBRowPseudoInverse_closedForm`: the level pseudo-inverse in
  closed form on the triple, and the proof that it satisfies the pseudo-inverse predicate under
  the Cayley-Hamilton relation of the block.  No other module constructs one.

## What is not here

The inequality itself.  At every count-six crux some flat pair has a negative true average, and
that statement is the count-six rung.  The measured record is ledger section 7z-ay.
-/

namespace Gtz

open Matrix

/-! ## The normal equation of a pseudo-inverse -/

/-- **THE GAP INVERTS THE PSEUDO-INVERSE ON THE ROWS OF THE TRIPLE.**  The product `G N` is the
transpose of `N G`, and the column law of `N G` on the triple reads the projector off the tight
vector. -/
theorem IsEBRowPseudoInverse.shiftedGap_mul_apply {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv)
    {rowIndex : Fin 6} (hrow : rowIndex ∈ triple) (colIndex : Fin 6) :
    (chartShiftedGap projection weight value * inv) rowIndex colIndex
      = (if rowIndex = colIndex then 1 else 0) - tightVec rowIndex * tightVec colIndex := by
  have htranspose : (chartShiftedGap projection weight value * inv)ᵀ
      = inv * chartShiftedGap projection weight value := by
    rw [Matrix.transpose_mul, hpi.symm, transpose_chartShiftedGap hsymm]
  have hentry : (chartShiftedGap projection weight value * inv) rowIndex colIndex
      = (inv * chartShiftedGap projection weight value) colIndex rowIndex := by
    rw [← htranspose, Matrix.transpose_apply]
  rw [hentry, hpi.mul_shiftedGap_apply htight hrow colIndex]
  have hswap : (if colIndex = rowIndex then (1 : ℝ) else 0)
      = if rowIndex = colIndex then 1 else 0 := by
    by_cases heq : rowIndex = colIndex
    · subst heq
      rfl
    · have hne : colIndex ≠ rowIndex := fun h => heq h.symm
      simp only [hne, heq]
  rw [hswap, mul_comm]

/-- **THE NORMAL EQUATION.**  On a row of the triple, the gap applied to the pseudo-inverse image
of a vector reads that vector minus its tight component. -/
theorem IsEBRowPseudoInverse.shiftedGap_mulVec_mulVec_apply {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv)
    {rowIndex : Fin 6} (hrow : rowIndex ∈ triple) (vec : Fin 6 → ℝ) :
    (chartShiftedGap projection weight value *ᵥ (inv *ᵥ vec)) rowIndex
      = vec rowIndex - tightVec rowIndex * (tightVec ⬝ᵥ vec) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp_rw [hpi.shiftedGap_mul_apply hsymm htight hrow]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum, dotProduct]

/-! ## The optimal test vector at a skew and a weight direction -/

/-- **THE OPTIMAL TEST VECTOR** `x* = - N (S y)` of a block, with `S` the slope matrix of the skew
and the weight direction. -/
def optimalTestVec (projection skew inv : Matrix (Fin 6) (Fin 6) ℝ) (weightDir tightVec : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  -(inv *ᵥ (chartSlopeMatrix projection skew weightDir *ᵥ tightVec))

/-- The optimal test vector is supported on the triple. -/
theorem optimalTestVec_support {gap projection skew inv : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} (weightDir : Fin 6 → ℝ)
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) :
    ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      optimalTestVec projection skew inv weightDir tightVec atomIndex = 0 := by
  intro atomIndex hnot
  rw [optimalTestVec, Pi.neg_apply, hpi.mulVec_support _ atomIndex hnot, neg_zero]

/-- **THE OPTIMAL TEST VECTOR SOLVES THE NORMAL EQUATION** on the triple, at a direction that is
flat at the block. -/
theorem optimalTestVec_normal {projection skew : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) {weight weightDir : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv)
    (hflat : chartFlatFunctional projection skew weightDir tightVec = 0) :
    ∀ atomIndex ∈ triple,
      (chartShiftedGap projection weight value
          *ᵥ optimalTestVec projection skew inv weightDir tightVec) atomIndex
        + (chartSlopeMatrix projection skew weightDir *ᵥ tightVec) atomIndex = 0 := by
  intro atomIndex hmem
  rw [optimalTestVec, Matrix.mulVec_neg, Pi.neg_apply,
    hpi.shiftedGap_mulVec_mulVec_apply hsymm htight hmem]
  rw [chartFlatFunctional] at hflat
  rw [hflat, mul_zero, sub_zero, neg_add_cancel]

/-- **THE STRAIGHT COEFFICIENT AT THE OPTIMAL TEST VECTOR** is the curvature form minus the
pseudo-inverse form of the slope image: `c2(K, dt, x*) = y^T C y - u^T N u` with `u = S y`. -/
theorem straightSecondCoefficient_optimalTestVec_eq (point : ChartPoint 6 3)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew) (weightDir : Fin 6 → ℝ)
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
      triple tightVec inv) :
    straightSecondCoefficient point skew weightDir tightVec
        (optimalTestVec point.chart skew inv weightDir tightVec)
      = tightVec ⬝ᵥ (chartStraightCurvatureMatrix point.chart skew *ᵥ tightVec)
        - (chartSlopeMatrix point.chart skew weightDir *ᵥ tightVec)
          ⬝ᵥ (inv *ᵥ (chartSlopeMatrix point.chart skew weightDir *ᵥ tightVec)) := by
  obtain ⟨slopeImage, hslope⟩ :
      ∃ w : Fin 6 → ℝ, w = chartSlopeMatrix point.chart skew weightDir *ᵥ tightVec := ⟨_, rfl⟩
  have hgapForm : (-(inv *ᵥ slopeImage)) ⬝ᵥ (chartShiftedGap point.chart point.weight
        (chartObjective point) *ᵥ (-(inv *ᵥ slopeImage)))
      = slopeImage ⬝ᵥ (inv *ᵥ slopeImage) := by
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, hpi.dotProduct_gap_mulVec]
  have hleftForm : (-(inv *ᵥ slopeImage)) ⬝ᵥ slopeImage
      = -(slopeImage ⬝ᵥ (inv *ᵥ slopeImage)) := by
    rw [neg_dotProduct, dotProduct_comm]
  have hrightForm : tightVec ⬝ᵥ (chartSlopeMatrix point.chart skew weightDir
        *ᵥ (-(inv *ᵥ slopeImage)))
      = -(slopeImage ⬝ᵥ (inv *ᵥ slopeImage)) := by
    rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_chartSlopeMatrix hskew point.isSymmetric, ← hslope]
  rw [straightSecondCoefficient, rayleighCoefficientTwo, optimalTestVec, ← hslope, hgapForm,
    hleftForm, hrightForm]
  ring

/-- **THE OPTIMAL TEST VECTOR GIVES THE LEAST STRAIGHT COEFFICIENT** at an argmax triple of a
crux: every other test vector supported on the triple adds the shifted gap form of the
difference, which is nonnegative there. -/
theorem SixThreeCrux.straightSecondCoefficient_optimalTestVec_le (crux : SixThreeCrux)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew) (weightDir : Fin 6 → ℝ)
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      triple tightVec)
    {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design)))
      triple tightVec inv)
    (hflat : chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir tightVec = 0)
    {testVec : Fin 6 → ℝ} (hsupport : ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec atomIndex = 0) :
    straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir tightVec
        (optimalTestVec (chartPointOfDesign crux.design).chart skew inv weightDir tightVec)
      ≤ straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir tightVec testVec := by
  have hsplit := rayleighCoefficientTwo_eq_add_of_normal
    (curvature := chartStraightCurvatureMatrix (chartPointOfDesign crux.design).chart skew)
    (transpose_chartShiftedGap (chartPointOfDesign crux.design).isSymmetric
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design)))
    (transpose_chartSlopeMatrix hskew (chartPointOfDesign crux.design).isSymmetric weightDir)
    hsupport (optimalTestVec_support weightDir hpi)
    (optimalTestVec_normal (chartPointOfDesign crux.design).isSymmetric htight hpi hflat)
  have hdiffSupport : ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      (testVec - optimalTestVec (chartPointOfDesign crux.design).chart skew inv weightDir tightVec)
        atomIndex = 0 := by
    intro atomIndex hnot
    rw [Pi.sub_apply, hsupport atomIndex hnot, optimalTestVec_support weightDir hpi atomIndex hnot,
      sub_zero]
  have hnonneg := crux.nonneg_chartShiftedGap_form_of_mem_chartArgmaxFamily hmem hdiffSupport
  unfold straightSecondCoefficient
  linarith

/-! ## The true second coefficient and its multiplier average -/

/-- **THE TRUE SECOND COEFFICIENT** of a block: the curvature form of the tight direction minus
the pseudo-inverse form of the slope image.  It is the straight coefficient at the optimal test
vector. -/
def trueSecondCoefficient (point : ChartPoint 6 3) (skew inv : Matrix (Fin 6) (Fin 6) ℝ)
    (weightDir tightVec : Fin 6 → ℝ) : ℝ :=
  tightVec ⬝ᵥ (chartStraightCurvatureMatrix point.chart skew *ᵥ tightVec)
    - (chartSlopeMatrix point.chart skew weightDir *ᵥ tightVec)
      ⬝ᵥ (inv *ᵥ (chartSlopeMatrix point.chart skew weightDir *ᵥ tightVec))

/-- The true coefficient is the straight coefficient at the optimal test vector. -/
theorem trueSecondCoefficient_eq_straight_optimalTestVec (point : ChartPoint 6 3)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew) (weightDir : Fin 6 → ℝ)
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
      triple tightVec inv) :
    trueSecondCoefficient point skew inv weightDir tightVec
      = straightSecondCoefficient point skew weightDir tightVec
          (optimalTestVec point.chart skew inv weightDir tightVec) :=
  (straightSecondCoefficient_optimalTestVec_eq point hskew weightDir hpi).symm

/-- **THE TRUE AVERAGE**, the multiplier average of the true second coefficients over a family.
This is the measured quantity called law nine. -/
def trueAverage (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (skew : Matrix (Fin 6) (Fin 6) ℝ)
    (weightDir : Fin 6 → ℝ) : ℝ :=
  ∑ triple ∈ family,
    multiplier triple * trueSecondCoefficient point skew (inv triple) weightDir (tightDir triple)

/-- The true average is the straight average at the optimal test vectors. -/
theorem trueAverage_eq_averageStraightCoefficient_optimalTestVec (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew) (weightDir : Fin 6 → ℝ)
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple)) :
    trueAverage point family multiplier tightDir inv skew weightDir
      = averageStraightCoefficient point family multiplier tightDir
          (fun triple => optimalTestVec point.chart skew (inv triple) weightDir (tightDir triple))
          skew weightDir := by
  unfold trueAverage averageStraightCoefficient
  refine Finset.sum_congr rfl fun triple hmem => ?_
  rw [trueSecondCoefficient_eq_straight_optimalTestVec point hskew weightDir (hpi triple hmem)]

/-- **EVERY STRAIGHT AVERAGE IS THE TRUE AVERAGE PLUS A CORRECTION**: the multiplier average of
the shifted gap forms of the differences to the optimal test vectors. -/
theorem averageStraightCoefficient_eq_trueAverage_add (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew) (weightDir : Fin 6 → ℝ)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple (tightDir triple))
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (hflat : ∀ triple ∈ family,
      chartFlatFunctional point.chart skew weightDir (tightDir triple) = 0)
    (hsupport : ∀ triple ∈ family,
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0) :
    averageStraightCoefficient point family multiplier tightDir testVec skew weightDir
      = trueAverage point family multiplier tightDir inv skew weightDir
        + ∑ triple ∈ family, multiplier triple
            * ((testVec triple - optimalTestVec point.chart skew (inv triple) weightDir (tightDir triple))
              ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point)
                *ᵥ (testVec triple
                  - optimalTestVec point.chart skew (inv triple) weightDir (tightDir triple)))) := by
  unfold averageStraightCoefficient trueAverage
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  rw [trueSecondCoefficient_eq_straight_optimalTestVec point hskew weightDir (hpi triple hmem),
    ← mul_add]
  congr 1
  unfold straightSecondCoefficient
  exact rayleighCoefficientTwo_eq_add_of_normal
    (curvature := chartStraightCurvatureMatrix point.chart skew)
    (transpose_chartShiftedGap point.isSymmetric point.weight (chartObjective point))
    (transpose_chartSlopeMatrix hskew point.isSymmetric weightDir)
    (hsupport triple hmem) (optimalTestVec_support weightDir (hpi triple hmem))
    (optimalTestVec_normal point.isSymmetric (htight triple hmem) (hpi triple hmem)
      (hflat triple hmem))

/-- **LAW NINE IS AT MOST EVERY STRAIGHT AVERAGE** at a crux with nonnegative multipliers, in
particular at most the diagonal test-vector average of law eight. -/
theorem SixThreeCrux.trueAverage_le_averageStraightCoefficient (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ}
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew) (weightDir : Fin 6 → ℝ)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
        triple (tightDir triple))
    (hpi : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design)))
        triple (tightDir triple) (inv triple))
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir (tightDir triple) = 0)
    (hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0) :
    trueAverage (chartPointOfDesign crux.design) (chartArgmaxFamily (chartPointOfDesign crux.design))
        multiplier tightDir inv skew weightDir
      ≤ averageStraightCoefficient (chartPointOfDesign crux.design)
          (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir testVec skew
          weightDir := by
  rw [averageStraightCoefficient_eq_trueAverage_add (chartPointOfDesign crux.design) _ multiplier inv
    hskew weightDir htight hpi hflat hsupport]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun triple hmem => ?_)
  refine mul_nonneg (hnonneg triple hmem) ?_
  refine crux.nonneg_chartShiftedGap_form_of_mem_chartArgmaxFamily hmem fun atomIndex hnot => ?_
  rw [Pi.sub_apply, hsupport triple hmem atomIndex hnot,
    optimalTestVec_support weightDir (hpi triple hmem) atomIndex hnot, sub_zero]


/-! ## The affine flat pairs are second-order flat -/

/-- **AN AFFINE FLAT PAIR IS SECOND-ORDER FLAT** at the diagonal-induced skew.  The flat functional
at weight direction `dt` is the one at weight direction zero minus the tight row, and the pair
relation `2 L' h = Y' dt` makes that difference vanish at every argmax triple. -/
theorem SixThreeCrux.chartFlatFunctional_diagonalInducedSkew_eq_zero_of_chartFlatPair
    (crux : SixThreeCrux) {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
        triple (tightDir triple))
    {h dt : Fin 6 → ℝ} (hflat : IsChartFlatPair crux tightDir h dt) :
    ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart
        (diagonalInducedSkew (chartPointOfDesign crux.design).chart h) dt (tightDir triple) = 0 := by
  intro triple hmem
  have hzero := chartFlatFunctional_diagonalInducedSkew_eq_leakRow crux htight hmem h
  rw [chartFlatFunctional_eq] at hzero ⊢
  have hrow : ∑ atomIndex, dt atomIndex * tightDir triple atomIndex ^ 2
      = tightRow tightDir triple dt := by
    unfold tightRow tightSquare
    rfl
  rw [hrow, ← hflat.2 triple hmem]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hzero
  linarith

/-! ## Law nine as a Prop -/

/-- **THE TRUE AVERAGE DESCENT LAW**, law nine: at every crux with the annihilator package, some
skew direction, some weight direction of sum zero and some pseudo-inverse data at the argmax
blocks are first-order flat on every argmax block with a negative true average.  The measured
record is ledger section 7z-ay, at the 22 stationary count-six level points of 7z-av with the
window hypothesis dropped. -/
def TrueAverageDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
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
      ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ)
        (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ),
        skewᵀ = -skew
          ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight
                (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
                (inv triple))
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
                (tightDir triple) = 0)
          ∧ trueAverage (chartPointOfDesign crux.design)
              (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv skew
              weightDir < 0

/-- **LAW NINE GIVES THE AVERAGE LAW.**  The optimal test vectors are the witnesses. -/
theorem averageDescentLawSixThree_of_trueAverage (hlaw : TrueAverageDescentLawSixThree) :
    AverageDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨skew, weightDir, inv, hskew, hdirSum, hpi, hflat, hneg⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  refine ⟨skew, weightDir,
    fun triple => optimalTestVec (chartPointOfDesign crux.design).chart skew (inv triple) weightDir
      (tightDir triple),
    hskew, hdirSum, fun triple hmem => optimalTestVec_support weightDir (hpi triple hmem), hflat, ?_⟩
  rw [trueAverage_eq_averageStraightCoefficient_optimalTestVec _ _ multiplier tightDir inv hskew
    weightDir hpi] at hneg
  exact hneg

/-- **THE COUNT-SIX RUNG FROM LAW NINE.** -/
theorem isSixThreeActiveCountExcluded_six_of_trueAverageDescentLaw
    (hlaw : TrueAverageDescentLawSixThree) : IsSixThreeActiveCountExcluded 6 :=
  isSixThreeActiveCountExcluded_six_of_averageDescentLaw (averageDescentLawSixThree_of_trueAverage hlaw)

/-- **PSEUDO-INVERSE DATA AT EVERY ARGMAX BLOCK.**  At every crux and every tight selection, some
family of matrices is a pseudo-inverse of the shifted gap at every argmax block.  This is the
simple-kernel hypothesis of ledger section 7z-z in the form the chain modules consume. -/
def PseudoInverseDataSixThree : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)),
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
    ∃ inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ,
      ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
          (inv triple)

/-- **THE AVERAGE LAW GIVES LAW NINE** under pseudo-inverse data: the true average is at most
the straight average that the average law supplies. -/
theorem trueAverageDescentLaw_of_averageDescentLaw (hlaw : AverageDescentLawSixThree)
    (hdata : PseudoInverseDataSixThree) : TrueAverageDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨skew, weightDir, testVec, hskew, hdirSum, hsupport, hflat, hneg⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨inv, hpi⟩ := hdata crux tightDir htight
  refine ⟨skew, weightDir, inv, hskew, hdirSum, hpi, hflat, ?_⟩
  have hle := crux.trueAverage_le_averageStraightCoefficient hnonneg inv hskew weightDir htight hpi
    hflat hsupport
  unfold averageStraightCoefficient at hle
  linarith

/-- **LAW EIGHT GIVES LAW NINE** under pseudo-inverse data. -/
theorem trueAverageDescentLaw_of_diagonalTestAverage (hlaw : DiagonalTestAverageLawSixThree)
    (hdata : PseudoInverseDataSixThree) : TrueAverageDescentLawSixThree :=
  trueAverageDescentLaw_of_averageDescentLaw (averageDescentLawSixThree_of_diagonalTestAverage hlaw)
    hdata

/-- **LAW NINE AND THE AVERAGE LAW ARE THE SAME STATEMENT** under pseudo-inverse data. -/
theorem trueAverageDescentLaw_iff_averageDescentLaw (hdata : PseudoInverseDataSixThree) :
    TrueAverageDescentLawSixThree ↔ AverageDescentLawSixThree :=
  ⟨averageDescentLawSixThree_of_trueAverage,
    fun hlaw => trueAverageDescentLaw_of_averageDescentLaw hlaw hdata⟩

/-! ## The family form of law nine -/

/-- **THE FAMILY FORM OF LAW NINE.**  At every crux with the annihilator package, some finite
family of first-order flat directions, with one set of pseudo-inverse data, has a negative total
true average.  The trace of the true averaged form on the diagonal-induced flat family is such a
total, and the measured record is in `scratchpad/fakecrux/logs/xe_decomp.log`: negative at every
one of the 22 stationary count-six level points, positive at the two strict minima. -/
def TrueTraceDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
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
      ∃ (count : ℕ) (skew : Fin count → Matrix (Fin 6) (Fin 6) ℝ)
        (weightDir : Fin count → (Fin 6 → ℝ)) (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ),
        (∀ dirIndex : Fin count, (skew dirIndex)ᵀ = -skew dirIndex)
          ∧ (∀ dirIndex : Fin count, ∑ atomIndex : Fin 6, weightDir dirIndex atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight
                (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
                (inv triple))
          ∧ (∀ dirIndex : Fin count,
              ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                chartFlatFunctional (chartPointOfDesign crux.design).chart (skew dirIndex)
                  (weightDir dirIndex) (tightDir triple) = 0)
          ∧ ∑ dirIndex : Fin count,
              trueAverage (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv
                (skew dirIndex) (weightDir dirIndex) < 0

/-- **THE FAMILY FORM GIVES LAW NINE.**  A finite family with a negative total has a member with a
negative value. -/
theorem trueAverageDescentLaw_of_trueTrace (hlaw : TrueTraceDescentLawSixThree) :
    TrueAverageDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨count, skew, weightDir, inv, hskew, hdirSum, hpi, hflat, htotal⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  have hsumZero : ∑ _dirIndex : Fin count, (0 : ℝ) = 0 := by simp
  rw [← hsumZero] at htotal
  obtain ⟨dirIndex, -, hneg⟩ := Finset.exists_lt_of_sum_lt htotal
  exact ⟨skew dirIndex, weightDir dirIndex, inv, hskew dirIndex, hdirSum dirIndex, hpi,
    hflat dirIndex, hneg⟩

/-- **THE COUNT-SIX RUNG FROM THE FAMILY FORM OF LAW NINE.** -/
theorem isSixThreeActiveCountExcluded_six_of_trueTraceDescentLaw
    (hlaw : TrueTraceDescentLawSixThree) : IsSixThreeActiveCountExcluded 6 :=
  isSixThreeActiveCountExcluded_six_of_trueAverageDescentLaw (trueAverageDescentLaw_of_trueTrace hlaw)


/-! ## The level pseudo-inverse in closed form on a triple

The second-order module carries the closed form `e⁻¹ (tr M (1 - y yᵀ) - M)` of the pseudo-inverse
of a three-by-three block.  The chain modules consume a six-by-six predicate on a triple, and no
module constructs one.  This section does, in six-by-six form, from the Cayley-Hamilton relation
of the block masked to the triple. -/

/-- **THE MASKED BLOCK**: the entries of a matrix on a triple, and zero off it. -/
def tripleMask (gap : Matrix (Fin 6) (Fin 6) ℝ) (triple : Finset (Fin 6)) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  fun rowIndex colIndex => if rowIndex ∈ triple ∧ colIndex ∈ triple then gap rowIndex colIndex else 0

/-- **THE PROJECTOR OFF THE TIGHT VECTOR INSIDE THE TRIPLE**, `diag(1_T) - y yᵀ`. -/
def tripleProjector (triple : Finset (Fin 6)) (tightVec : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0) - atomMatrix tightVec

/-- **THE CLOSED-FORM PSEUDO-INVERSE** `e⁻¹ (tr g • Π - g)` of the masked block `g`, with `Π` the
projector off the tight vector inside the triple and `e` the second invariant of the block. -/
noncomputable def closedFormPseudoInverse (gap : Matrix (Fin 6) (Fin 6) ℝ) (triple : Finset (Fin 6))
    (tightVec : Fin 6 → ℝ) (secondInvariant : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  secondInvariant⁻¹ • (Matrix.trace (tripleMask gap triple) • tripleProjector triple tightVec
    - tripleMask gap triple)

theorem tripleMask_apply_of_not {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    {rowIndex colIndex : Fin 6} (hout : rowIndex ∉ triple ∨ colIndex ∉ triple) :
    tripleMask gap triple rowIndex colIndex = 0 := by
  unfold tripleMask
  rcases hout with hrow | hcol
  · simp [hrow]
  · simp [hcol]

theorem tripleMask_apply_of_mem {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    {rowIndex colIndex : Fin 6} (hrow : rowIndex ∈ triple) (hcol : colIndex ∈ triple) :
    tripleMask gap triple rowIndex colIndex = gap rowIndex colIndex := by
  unfold tripleMask
  simp [hrow, hcol]

theorem tripleMask_transpose {gap : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : gapᵀ = gap)
    (triple : Finset (Fin 6)) : (tripleMask gap triple)ᵀ = tripleMask gap triple := by
  ext rowIndex colIndex
  have hentry : gap colIndex rowIndex = gap rowIndex colIndex := by
    have := congrFun (congrFun hsymm rowIndex) colIndex
    rwa [Matrix.transpose_apply] at this
  simp only [Matrix.transpose_apply, tripleMask, hentry, and_comm]

theorem tripleProjector_transpose (triple : Finset (Fin 6)) (tightVec : Fin 6 → ℝ) :
    (tripleProjector triple tightVec)ᵀ = tripleProjector triple tightVec := by
  rw [tripleProjector, Matrix.transpose_sub, Matrix.diagonal_transpose, atomMatrix_transpose]

theorem tripleProjector_apply_of_not {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    {rowIndex colIndex : Fin 6} (hout : rowIndex ∉ triple ∨ colIndex ∉ triple) :
    tripleProjector triple tightVec rowIndex colIndex = 0 := by
  rw [tripleProjector, Matrix.sub_apply, Matrix.diagonal_apply, atomMatrix, Matrix.vecMulVec_apply]
  rcases hout with hrow | hcol
  · rw [hsupp rowIndex hrow, zero_mul, sub_zero]
    by_cases heq : rowIndex = colIndex
    · subst heq
      simp [hrow]
    · simp [heq]
  · rw [hsupp colIndex hcol, mul_zero, sub_zero]
    by_cases heq : rowIndex = colIndex
    · subst heq
      simp [hcol]
    · simp [heq]

/-- The masked block reads the block on the rows of the triple for a probe supported there. -/
theorem tripleMask_mulVec_apply_of_mem {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    {rowIndex : Fin 6} (hrow : rowIndex ∈ triple) {probe : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) :
    (tripleMask gap triple *ᵥ probe) rowIndex = (gap *ᵥ probe) rowIndex := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun colIndex _ => ?_
  by_cases hcol : colIndex ∈ triple
  · rw [tripleMask_apply_of_mem hrow hcol]
  · rw [hsupp colIndex hcol, mul_zero, mul_zero]

theorem tripleMask_mulVec_apply_of_not {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    {rowIndex : Fin 6} (hrow : rowIndex ∉ triple) (probe : Fin 6 → ℝ) :
    (tripleMask gap triple *ᵥ probe) rowIndex = 0 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun colIndex _ => by
    rw [tripleMask_apply_of_not (Or.inl hrow), zero_mul]

/-- The image of the masked block is supported on the triple. -/
private theorem tripleMask_mulVec_support {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    (probe : Fin 6 → ℝ) :
    ∀ atomIndex : Fin 6, atomIndex ∉ triple → (tripleMask gap triple *ᵥ probe) atomIndex = 0 :=
  fun _ hnot => tripleMask_mulVec_apply_of_not hnot probe

/-- The masked block annihilates the tight vector when the block does on the triple. -/
theorem tripleMask_mulVec_tight {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    {tightVec : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    (hkernel : ∀ atomIndex ∈ triple, (gap *ᵥ tightVec) atomIndex = 0) :
    tripleMask gap triple *ᵥ tightVec = 0 := by
  funext rowIndex
  by_cases hrow : rowIndex ∈ triple
  · rw [tripleMask_mulVec_apply_of_mem hrow hsupp, hkernel rowIndex hrow, Pi.zero_apply]
  · rw [tripleMask_mulVec_apply_of_not hrow, Pi.zero_apply]

/-- The quadratic form of the masked block agrees with that of the block on a supported probe. -/
theorem dotProduct_tripleMask_mulVec {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    {probe : Fin 6 → ℝ} (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) :
    probe ⬝ᵥ (tripleMask gap triple *ᵥ probe) = probe ⬝ᵥ (gap *ᵥ probe) := by
  rw [dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun rowIndex _ => ?_
  by_cases hrow : rowIndex ∈ triple
  · rw [tripleMask_mulVec_apply_of_mem hrow hsupp]
  · rw [hsupp rowIndex hrow, zero_mul, zero_mul]

/-- The triple diagonal fixes a vector supported on the triple. -/
theorem diagonal_indicator_mulVec_of_support {triple : Finset (Fin 6)} {probe : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) :
    Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0) *ᵥ probe
      = probe := by
  funext rowIndex
  rw [Matrix.mulVec_diagonal]
  by_cases hrow : rowIndex ∈ triple
  · simp [hrow]
  · simp [hrow, hsupp rowIndex hrow]

/-- The projector annihilates the tight vector. -/
theorem tripleProjector_mulVec_tight {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0) :
    tripleProjector triple tightVec *ᵥ tightVec = 0 := by
  rw [tripleProjector, Matrix.sub_mulVec, diagonal_indicator_mulVec_of_support hsupp,
    atomMatrix_mulVec_eq_dotProduct_smul, hunit, one_smul, sub_self]

/-- The projector fixes a supported probe orthogonal to the tight vector. -/
theorem tripleProjector_mulVec_of_orthogonal {triple : Finset (Fin 6)} {tightVec probe : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0)
    (horth : tightVec ⬝ᵥ probe = 0) :
    tripleProjector triple tightVec *ᵥ probe = probe := by
  rw [tripleProjector, Matrix.sub_mulVec, diagonal_indicator_mulVec_of_support hsupp,
    atomMatrix_mulVec_eq_dotProduct_smul, horth, zero_smul, sub_zero]

/-- The projector absorbs the masked block on the left. -/
theorem tripleProjector_mul_tripleMask {gap : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : gapᵀ = gap)
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    (hkernel : ∀ atomIndex ∈ triple, (gap *ᵥ tightVec) atomIndex = 0) :
    tripleProjector triple tightVec * tripleMask gap triple = tripleMask gap triple := by
  have hmaskTight := tripleMask_mulVec_tight hsupp hkernel
  have hmaskSymm := tripleMask_transpose hsymm triple
  ext rowIndex colIndex
  rw [tripleProjector, Matrix.sub_mul, Matrix.sub_apply, Matrix.diagonal_mul]
  have hatom : (atomMatrix tightVec * tripleMask gap triple) rowIndex colIndex = 0 := by
    rw [Matrix.mul_apply]
    have hcol : ∑ k, atomMatrix tightVec rowIndex k * tripleMask gap triple k colIndex
        = tightVec rowIndex * (tripleMask gap triple *ᵥ tightVec) colIndex := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hentry : tripleMask gap triple k colIndex = tripleMask gap triple colIndex k := by
        have := congrFun (congrFun hmaskSymm colIndex) k
        rwa [Matrix.transpose_apply] at this
      rw [atomMatrix, Matrix.vecMulVec_apply, hentry]
      ring
    rw [hcol, hmaskTight, Pi.zero_apply, mul_zero]
  rw [hatom, sub_zero]
  by_cases hrow : rowIndex ∈ triple
  · simp [hrow]
  · simp [hrow, tripleMask_apply_of_not (Or.inl hrow)]

/-- The projector absorbs the masked block on the right. -/
theorem tripleMask_mul_tripleProjector {gap : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : gapᵀ = gap)
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    (hkernel : ∀ atomIndex ∈ triple, (gap *ᵥ tightVec) atomIndex = 0) :
    tripleMask gap triple * tripleProjector triple tightVec = tripleMask gap triple := by
  have hleft := tripleProjector_mul_tripleMask hsymm hsupp hkernel
  have htranspose := congrArg Matrix.transpose hleft
  rw [Matrix.transpose_mul, tripleProjector_transpose, tripleMask_transpose hsymm] at htranspose
  exact htranspose

/-- The projector is idempotent. -/
theorem tripleProjector_mul_self {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0) :
    tripleProjector triple tightVec * tripleProjector triple tightVec
      = tripleProjector triple tightVec := by
  have hDy : Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0) *ᵥ tightVec
      = tightVec := diagonal_indicator_mulVec_of_support hsupp
  have hyD : tightVec ᵥ* Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0)
      = tightVec := by
    rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
    exact hDy
  have hDD : Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0)
        * Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0)
      = Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext atomIndex
    by_cases hmem : atomIndex ∈ triple <;> simp [hmem]
  have hDY : Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0)
        * atomMatrix tightVec = atomMatrix tightVec := by
    rw [atomMatrix, Matrix.mul_vecMulVec, hDy]
  have hYD : atomMatrix tightVec
        * Matrix.diagonal (fun atomIndex => if atomIndex ∈ triple then (1 : ℝ) else 0)
      = atomMatrix tightVec := by
    rw [atomMatrix, Matrix.vecMulVec_mul, hyD]
  have hYy : Matrix.vecMulVec tightVec tightVec *ᵥ tightVec = tightVec := by
    rw [← atomMatrix, atomMatrix_mulVec_eq_dotProduct_smul, hunit, one_smul]
  have hYY : atomMatrix tightVec * atomMatrix tightVec = atomMatrix tightVec := by
    rw [atomMatrix, Matrix.mul_vecMulVec, hYy]
  rw [tripleProjector, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hDD, hDY, hYD, hYY, sub_self,
    sub_zero]

/-- A matrix supported on the triple reads a vector only on the triple. -/
theorem mulVec_congr_of_support {inv : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    (hsupport : ∀ rowIndex colIndex : Fin 6, (rowIndex ∉ triple ∨ colIndex ∉ triple) →
      inv rowIndex colIndex = 0)
    {left right : Fin 6 → ℝ} (hagree : ∀ atomIndex ∈ triple, left atomIndex = right atomIndex) :
    inv *ᵥ left = inv *ᵥ right := by
  funext rowIndex
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun colIndex _ => ?_
  by_cases hmem : colIndex ∈ triple
  · rw [hagree colIndex hmem]
  · rw [hsupport rowIndex colIndex (Or.inr hmem), zero_mul, zero_mul]

private theorem closedFormPseudoInverse_apply_of_not {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} (secondInvariant : ℝ)
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    {rowIndex colIndex : Fin 6} (hout : rowIndex ∉ triple ∨ colIndex ∉ triple) :
    closedFormPseudoInverse gap triple tightVec secondInvariant rowIndex colIndex = 0 := by
  rw [closedFormPseudoInverse, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    tripleProjector_apply_of_not hsupp hout, tripleMask_apply_of_not hout]
  simp

/-- **THE CLOSED-FORM PSEUDO-INVERSE IS A PSEUDO-INVERSE** of the block on the triple, from the
Cayley-Hamilton relation `tr g • g - g * g = e • Π` of the masked block with `e ≠ 0`, the
symmetry of the block, its positivity on the triple, and a unit tight vector in its kernel. -/
theorem isEBRowPseudoInverse_closedForm {gap : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : gapᵀ = gap)
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    (hkernel : ∀ atomIndex ∈ triple, (gap *ᵥ tightVec) atomIndex = 0)
    (hpsd : ∀ probe : Fin 6 → ℝ, (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) →
      0 ≤ probe ⬝ᵥ (gap *ᵥ probe))
    {secondInvariant : ℝ} (hsecond : secondInvariant ≠ 0)
    (hrel : Matrix.trace (tripleMask gap triple) • tripleMask gap triple
        - tripleMask gap triple * tripleMask gap triple
      = secondInvariant • tripleProjector triple tightVec) :
    IsEBRowPseudoInverse gap triple tightVec
      (closedFormPseudoInverse gap triple tightVec secondInvariant) := by
  have hprojMask := tripleProjector_mul_tripleMask hsymm hsupp hkernel
  have hprojSq := tripleProjector_mul_self hunit hsupp
  have hgSymm := tripleMask_transpose hsymm triple
  have hprojSymm := tripleProjector_transpose triple tightVec
  have hcoreSymm : (Matrix.trace (tripleMask gap triple) • tripleProjector triple tightVec
        - tripleMask gap triple)ᵀ
      = Matrix.trace (tripleMask gap triple) • tripleProjector triple tightVec
        - tripleMask gap triple := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hprojSymm, hgSymm]
  have hfactor : (Matrix.trace (tripleMask gap triple) • tripleProjector triple tightVec
        - tripleMask gap triple) * tripleMask gap triple
        * (Matrix.trace (tripleMask gap triple) • tripleProjector triple tightVec
          - tripleMask gap triple)
      = secondInvariant • (Matrix.trace (tripleMask gap triple) • tripleProjector triple tightVec
          - tripleMask gap triple) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, hprojMask, hrel, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_smul, hprojSq, hprojMask]
  have hinv : closedFormPseudoInverse gap triple tightVec secondInvariant
      = secondInvariant⁻¹ • (Matrix.trace (tripleMask gap triple) • tripleProjector triple tightVec
          - tripleMask gap triple) := rfl
  have hinvSymm : (closedFormPseudoInverse gap triple tightVec secondInvariant)ᵀ
      = closedFormPseudoInverse gap triple tightVec secondInvariant := by
    rw [hinv, Matrix.transpose_smul, hcoreSymm]
  have hinvSupport : ∀ rowIndex colIndex : Fin 6, (rowIndex ∉ triple ∨ colIndex ∉ triple) →
      closedFormPseudoInverse gap triple tightVec secondInvariant rowIndex colIndex = 0 :=
    fun _ _ hout => closedFormPseudoInverse_apply_of_not secondInvariant hsupp hout
  refine ⟨hinvSymm, ?_, ?_, hinvSupport, ?_⟩
  · -- positive semidefinite: the pseudo-inverse is `N g N` with `N` symmetric and supported on
    -- the triple, and the block is positive there
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_of_transpose_eq hinvSymm, fun probe => ?_⟩
    rw [star_trivial]
    have hsquare : closedFormPseudoInverse gap triple tightVec secondInvariant
        = closedFormPseudoInverse gap triple tightVec secondInvariant * tripleMask gap triple
          * closedFormPseudoInverse gap triple tightVec secondInvariant := by
      rw [hinv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hfactor, smul_smul, smul_smul,
        mul_assoc, inv_mul_cancel₀ hsecond, mul_one]
    have hprobeSupport : ∀ atomIndex : Fin 6, atomIndex ∉ triple →
        (closedFormPseudoInverse gap triple tightVec secondInvariant *ᵥ probe) atomIndex = 0 := by
      intro atomIndex hnot
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun colIndex _ => by
        rw [hinvSupport atomIndex colIndex (Or.inl hnot), zero_mul]
    rw [hsquare, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hinvSymm, dotProduct_tripleMask_mulVec hprobeSupport]
    exact hpsd _ hprobeSupport
  · -- the kernel
    rw [hinv, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      tripleProjector_mulVec_tight hunit hsupp, tripleMask_mulVec_tight hsupp hkernel]
    simp
  · -- the reconstruction
    intro probe hprobeSupport horth
    have hread : closedFormPseudoInverse gap triple tightVec secondInvariant *ᵥ (gap *ᵥ probe)
        = closedFormPseudoInverse gap triple tightVec secondInvariant
          *ᵥ (tripleMask gap triple *ᵥ probe) :=
      mulVec_congr_of_support hinvSupport fun atomIndex hmem =>
        (tripleMask_mulVec_apply_of_mem hmem hprobeSupport).symm
    have hcombine : Matrix.trace (tripleMask gap triple)
          • (tripleProjector triple tightVec *ᵥ (tripleMask gap triple *ᵥ probe))
        - tripleMask gap triple *ᵥ (tripleMask gap triple *ᵥ probe)
        = (Matrix.trace (tripleMask gap triple) • tripleMask gap triple
            - tripleMask gap triple * tripleMask gap triple) *ᵥ probe := by
      rw [Matrix.mulVec_mulVec, hprojMask, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec]
    rw [hread, hinv, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hcombine, hrel,
      Matrix.smul_mulVec, tripleProjector_mulVec_of_orthogonal hprobeSupport horth, smul_smul,
      inv_mul_cancel₀ hsecond, one_smul]

/-! ## Pseudo-inverse data at every crux from the Cayley-Hamilton relation -/

/-- **THE CAYLEY-HAMILTON RELATION AT EVERY ARGMAX BLOCK.**  At every crux and every tight
selection, some second-invariant function is nonzero at every argmax triple, and the shifted gap
masked to that triple satisfies `tr g • g - g * g = e • Π` there.  This is the simple-kernel
hypothesis of ledger section 7z-z in closed form. -/
def CayleyHamiltonRelationSixThree : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)),
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
    ∃ secondInvariant : Finset (Fin 6) → ℝ,
      ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        secondInvariant triple ≠ 0
          ∧ Matrix.trace (tripleMask (chartShiftedGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight
                (chartObjective (chartPointOfDesign crux.design))) triple)
              • tripleMask (chartShiftedGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight
                (chartObjective (chartPointOfDesign crux.design))) triple
            - tripleMask (chartShiftedGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight
                (chartObjective (chartPointOfDesign crux.design))) triple
              * tripleMask (chartShiftedGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight
                (chartObjective (chartPointOfDesign crux.design))) triple
            = secondInvariant triple • tripleProjector triple (tightDir triple)

/-- **THE RELATION GIVES PSEUDO-INVERSE DATA.**  The closed form is the witness at every argmax
block, because the block is symmetric, positive on the triple, and annihilates the unit tight
direction there. -/
theorem pseudoInverseData_of_cayleyHamilton (hrel : CayleyHamiltonRelationSixThree) :
    PseudoInverseDataSixThree := by
  intro crux tightDir htight
  obtain ⟨secondInvariant, hsecond⟩ := hrel crux tightDir htight
  refine ⟨fun triple => closedFormPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design)))
      triple (tightDir triple) (secondInvariant triple), fun triple hmem => ?_⟩
  exact isEBRowPseudoInverse_closedForm
    (transpose_chartShiftedGap (chartPointOfDesign crux.design).isSymmetric _ _)
    (htight triple hmem).isUnit (htight triple hmem).hasSupport
    (fun atomIndex hatom => shiftedGap_mulVec_tight_apply (htight triple hmem) hatom)
    (fun probe hsupport => crux.nonneg_chartShiftedGap_form_of_mem_chartArgmaxFamily hmem hsupport)
    (hsecond triple hmem).1 (hsecond triple hmem).2

/-- **LAW NINE AND THE AVERAGE LAW ARE THE SAME STATEMENT** under the Cayley-Hamilton relation. -/
theorem trueAverageDescentLaw_iff_averageDescentLaw_of_cayleyHamilton
    (hrel : CayleyHamiltonRelationSixThree) :
    TrueAverageDescentLawSixThree ↔ AverageDescentLawSixThree :=
  trueAverageDescentLaw_iff_averageDescentLaw (pseudoInverseData_of_cayleyHamilton hrel)

/-! ## The Cayley-Hamilton relation from a simple kernel

The second-order module proves the relation for a three-by-three block with a unit kernel vector
and a simple kernel.  This section transports it to the masked six-by-six block through the order
embedding of the triple. -/

/-- A sum over the triple through its order embedding is the sum over the triple. -/
theorem sum_orderEmbOfFin_eq_sum_triple {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (f : Fin 6 → ℝ) :
    ∑ a : Fin 3, f (triple.orderEmbOfFin hcard a) = ∑ atomIndex ∈ triple, f atomIndex := by
  have hmap : (Finset.univ : Finset (Fin 3)).map (triple.orderEmbOfFin hcard).toEmbedding
      = triple := by
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
    exact Finset.range_orderEmbOfFin triple hcard
  conv_rhs => rw [← hmap]
  rw [Finset.sum_map]
  rfl

/-- A sum over the triple of a function supported on the triple is the full sum. -/
theorem sum_triple_eq_sum_of_support {triple : Finset (Fin 6)} {f : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → f atomIndex = 0) :
    ∑ atomIndex ∈ triple, f atomIndex = ∑ atomIndex, f atomIndex :=
  Finset.sum_subset (Finset.subset_univ triple) fun atomIndex _ hnot => hsupp atomIndex hnot

/-- A sum through the order embedding of a function supported on the triple is the full sum. -/
theorem sum_orderEmbOfFin_eq_sum_of_support {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {f : Fin 6 → ℝ} (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → f atomIndex = 0) :
    ∑ a : Fin 3, f (triple.orderEmbOfFin hcard a) = ∑ atomIndex, f atomIndex := by
  rw [sum_orderEmbOfFin_eq_sum_triple hcard, sum_triple_eq_sum_of_support hsupp]

/-- The order embedding sends the inverse order isomorphism of a member back to that member. -/
private theorem orderEmbOfFin_orderIsoOfFin_symm {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {atomIndex : Fin 6} (hmem : atomIndex ∈ triple) :
    triple.orderEmbOfFin hcard ((triple.orderIsoOfFin hcard).symm ⟨atomIndex, hmem⟩) = atomIndex := by
  have hcoe := Finset.coe_orderIsoOfFin_apply triple hcard
    ((triple.orderIsoOfFin hcard).symm ⟨atomIndex, hmem⟩)
  rw [OrderIso.apply_symm_apply] at hcoe
  exact hcoe.symm

/-- The inverse order isomorphism sends the image of an index back to that index. -/
private theorem orderIsoOfFin_symm_orderEmbOfFin {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (a : Fin 3) :
    (triple.orderIsoOfFin hcard).symm
        ⟨triple.orderEmbOfFin hcard a, Finset.orderEmbOfFin_mem triple hcard a⟩ = a := by
  have hcoe : (⟨triple.orderEmbOfFin hcard a, Finset.orderEmbOfFin_mem triple hcard a⟩ : triple)
      = triple.orderIsoOfFin hcard a := by
    apply Subtype.ext
    exact (Finset.coe_orderIsoOfFin_apply triple hcard a).symm
  rw [hcoe, OrderIso.symm_apply_apply]

/-- The trace of the masked block is the trace of the three-by-three block. -/
private theorem trace_tripleMask_eq_trace_submatrix {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    (hcard : triple.card = 3) :
    Matrix.trace (tripleMask gap triple)
      = Matrix.trace (gap.submatrix (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard)) := by
  rw [Matrix.trace, Matrix.trace]
  have hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      Matrix.diag (tripleMask gap triple) atomIndex = 0 := by
    intro atomIndex hnot
    exact tripleMask_apply_of_not (Or.inl hnot)
  rw [← sum_orderEmbOfFin_eq_sum_of_support hcard hsupp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.submatrix_apply,
    tripleMask_apply_of_mem (Finset.orderEmbOfFin_mem triple hcard a)
      (Finset.orderEmbOfFin_mem triple hcard a)]

/-- **THE CAYLEY-HAMILTON RELATION OF THE MASKED BLOCK FROM A SIMPLE KERNEL.**  The three-by-three
relation of the second-order module, transported through the order embedding of the triple.  The
second invariant is that of the three-by-three block. -/
theorem tripleMask_cayleyHamilton_of_simpleKernel {gap : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : gapᵀ = gap) {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {tightVec : Fin 6 → ℝ} (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    (hkernel : ∀ atomIndex ∈ triple, (gap *ᵥ tightVec) atomIndex = 0)
    (hsimple : ∀ probe : Fin 6 → ℝ, (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) →
      (∀ atomIndex ∈ triple, (gap *ᵥ probe) atomIndex = 0) →
      probe = (tightVec ⬝ᵥ probe) • tightVec) :
    Matrix.trace (tripleMask gap triple) • tripleMask gap triple
        - tripleMask gap triple * tripleMask gap triple
      = secondInvariantThree
          (gap.submatrix (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard))
        • tripleProjector triple tightVec := by
  classical
  -- the three-by-three block and its tight vector
  have hembMem : ∀ a : Fin 3, triple.orderEmbOfFin hcard a ∈ triple :=
    Finset.orderEmbOfFin_mem triple hcard
  have hembInj : Function.Injective (triple.orderEmbOfFin hcard) :=
    (triple.orderEmbOfFin hcard).injective
  have hgapEntry : ∀ rowIndex colIndex : Fin 6, gap colIndex rowIndex = gap rowIndex colIndex := by
    intro rowIndex colIndex
    have := congrFun (congrFun hsymm rowIndex) colIndex
    rwa [Matrix.transpose_apply] at this
  have hMsymm : (gap.submatrix (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard))ᵀ
      = gap.submatrix (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard) := by
    ext a b
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, hgapEntry]
  have hy3unit : (fun a => tightVec (triple.orderEmbOfFin hcard a))
      ⬝ᵥ (fun a => tightVec (triple.orderEmbOfFin hcard a)) = 1 := by
    rw [dotProduct]
    have hsq : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex * tightVec atomIndex = 0 :=
      fun atomIndex hnot => by rw [hsupp atomIndex hnot, mul_zero]
    rw [sum_orderEmbOfFin_eq_sum_of_support hcard hsq]
    exact hunit
  have hrow : ∀ (rowIndex : Fin 6) (probe : Fin 6 → ℝ),
      (∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) →
      ∑ b : Fin 3, gap rowIndex (triple.orderEmbOfFin hcard b) * probe (triple.orderEmbOfFin hcard b)
        = (gap *ᵥ probe) rowIndex := by
    intro rowIndex probe hprobe
    rw [Matrix.mulVec, dotProduct]
    have hsuppRow : ∀ atomIndex : Fin 6, atomIndex ∉ triple →
        gap rowIndex atomIndex * probe atomIndex = 0 :=
      fun atomIndex hnot => by rw [hprobe atomIndex hnot, mul_zero]
    exact sum_orderEmbOfFin_eq_sum_of_support hcard hsuppRow
  have hMkernel : gap.submatrix (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard)
      *ᵥ (fun a => tightVec (triple.orderEmbOfFin hcard a)) = 0 := by
    funext a
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [Matrix.submatrix_apply]
    rw [hrow _ tightVec hsupp]
    exact hkernel _ (hembMem a)
  -- the simple kernel of the three-by-three block
  have hMsimple : ∀ probe : Fin 3 → ℝ,
      gap.submatrix (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard) *ᵥ probe = 0 →
      probe = ((fun a => tightVec (triple.orderEmbOfFin hcard a)) ⬝ᵥ probe)
        • (fun a => tightVec (triple.orderEmbOfFin hcard a)) := by
    intro probe hzero
    -- extend the probe by zero off the triple
    let extended : Fin 6 → ℝ := fun atomIndex =>
      if hmem : atomIndex ∈ triple then probe ((triple.orderIsoOfFin hcard).symm ⟨atomIndex, hmem⟩)
      else 0
    have hextSupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → extended atomIndex = 0 := by
      intro atomIndex hnot
      simp only [extended, hnot]
      rfl
    have hextEmb : ∀ a : Fin 3, extended (triple.orderEmbOfFin hcard a) = probe a := by
      intro a
      simp only [extended, hembMem a, orderIsoOfFin_symm_orderEmbOfFin hcard a]
      rfl
    have hextKernel : ∀ atomIndex ∈ triple, (gap *ᵥ extended) atomIndex = 0 := by
      intro atomIndex hmem
      rw [← hrow atomIndex extended hextSupp]
      simp_rw [hextEmb]
      have hindex := orderEmbOfFin_orderIsoOfFin_symm hcard hmem
      have hzeroAt := congrFun hzero ((triple.orderIsoOfFin hcard).symm ⟨atomIndex, hmem⟩)
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hzeroAt
      simp only [Matrix.submatrix_apply, hindex] at hzeroAt
      exact hzeroAt
    have hext := hsimple extended hextSupp hextKernel
    have hdot : tightVec ⬝ᵥ extended
        = (fun a => tightVec (triple.orderEmbOfFin hcard a)) ⬝ᵥ probe := by
      rw [dotProduct, dotProduct]
      have hsuppDot : ∀ atomIndex : Fin 6, atomIndex ∉ triple →
          tightVec atomIndex * extended atomIndex = 0 :=
        fun atomIndex hnot => by rw [hextSupp atomIndex hnot, mul_zero]
      rw [← sum_orderEmbOfFin_eq_sum_of_support hcard hsuppDot]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hextEmb a]
    funext a
    have hvalue := congrFun hext (triple.orderEmbOfFin hcard a)
    rw [hextEmb a, Pi.smul_apply, smul_eq_mul, hdot] at hvalue
    rw [hvalue, Pi.smul_apply, smul_eq_mul]
  -- the three-by-three relation
  have hrel3 := trace_smul_sub_mul_self_eq_secondInvariant_smul hMsymm hy3unit hMkernel hMsimple
  -- transport to the masked six-by-six block
  have htrace := trace_tripleMask_eq_trace_submatrix (gap := gap) hcard
  ext rowIndex colIndex
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, htrace]
  by_cases hrowMem : rowIndex ∈ triple
  · by_cases hcolMem : colIndex ∈ triple
    · -- both inside: read the three-by-three relation at the preimages
      have hrowIndex := orderEmbOfFin_orderIsoOfFin_symm hcard hrowMem
      have hcolIndex := orderEmbOfFin_orderIsoOfFin_symm hcard hcolMem
      have hrel3Entry := congrFun (congrFun hrel3 ((triple.orderIsoOfFin hcard).symm ⟨rowIndex, hrowMem⟩))
        ((triple.orderIsoOfFin hcard).symm ⟨colIndex, hcolMem⟩)
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, atomMatrix,
        Matrix.vecMulVec_apply, hrowIndex, hcolIndex] at hrel3Entry
      simp only [Matrix.submatrix_apply, hrowIndex, hcolIndex] at hrel3Entry
      have hsquare : (tripleMask gap triple * tripleMask gap triple) rowIndex colIndex
          = ∑ c : Fin 3, gap rowIndex (triple.orderEmbOfFin hcard c)
              * gap (triple.orderEmbOfFin hcard c) colIndex := by
        rw [Matrix.mul_apply]
        have hsuppMul : ∀ atomIndex : Fin 6, atomIndex ∉ triple →
            tripleMask gap triple rowIndex atomIndex * tripleMask gap triple atomIndex colIndex = 0 :=
          fun atomIndex hnot => by rw [tripleMask_apply_of_not (Or.inr hnot), zero_mul]
        rw [← sum_orderEmbOfFin_eq_sum_of_support hcard hsuppMul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [tripleMask_apply_of_mem hrowMem (hembMem c), tripleMask_apply_of_mem (hembMem c) hcolMem]
      have hiff : ((triple.orderIsoOfFin hcard).symm ⟨rowIndex, hrowMem⟩
            = (triple.orderIsoOfFin hcard).symm ⟨colIndex, hcolMem⟩) ↔ rowIndex = colIndex := by
        constructor
        · intro heq
          rw [← hrowIndex, ← hcolIndex, heq]
        · intro heq
          subst heq
          rfl
      rw [hsquare, tripleMask_apply_of_mem hrowMem hcolMem, tripleProjector, Matrix.sub_apply,
        Matrix.diagonal_apply, atomMatrix, Matrix.vecMulVec_apply]
      simp only [hrowMem, ite_true] at hrel3Entry ⊢
      by_cases heq : rowIndex = colIndex
      · have heq3 := hiff.mpr heq
        simp only [heq3, ite_true] at hrel3Entry
        simp only [heq, ite_true] at hrel3Entry ⊢
        exact hrel3Entry
      · have hne3 : ¬ ((triple.orderIsoOfFin hcard).symm ⟨rowIndex, hrowMem⟩
            = (triple.orderIsoOfFin hcard).symm ⟨colIndex, hcolMem⟩) := fun h => heq (hiff.mp h)
        simp only [hne3, ite_false] at hrel3Entry
        simp only [heq, ite_false]
        exact hrel3Entry
    · -- the column is outside
      have hleft : (tripleMask gap triple * tripleMask gap triple) rowIndex colIndex = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by
          rw [tripleMask_apply_of_not (Or.inr hcolMem), mul_zero]
      rw [hleft, tripleMask_apply_of_not (Or.inr hcolMem),
        tripleProjector_apply_of_not hsupp (Or.inr hcolMem)]
      ring
  · -- the row is outside
    have hleft : (tripleMask gap triple * tripleMask gap triple) rowIndex colIndex = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by
        rw [tripleMask_apply_of_not (Or.inl hrowMem), zero_mul]
    rw [hleft, tripleMask_apply_of_not (Or.inl hrowMem),
      tripleProjector_apply_of_not hsupp (Or.inl hrowMem)]
    ring


end Gtz
