/-
# The second-order descent reduction at a `(6,3)` crux

The kernel derives the whole first-order system of a crux from its global chart
minimality (`Gtz.Quantitative.ChartDescentFromMinimality`), and the weight-slice
second-order fact (`Gtz.Quantitative.ChartSecondOrder`).  This module carries the
second-order descent along a curve that moves the CHART, and reduces the target to
one law: every crux carries a second-order descent certificate.

## The curve

The curve composes two Cayley curves and one quadratic weight curve:

    P(s) = C(s^2, K2) C(s, K) P0 C(s, K)^T C(s^2, K2)^T,
    t(s) = t + s dt + s^2 dtt.

`C(s, K)` is the Cayley transform of the skew matrix `s K`.  The chart stays a
symmetric idempotent of trace `rank` at every step, and the weights keep their sum.

## The certificate

For an active block `T` with unit tight direction `y_T` and a test vector `x_T`
supported on `T`, the Rayleigh function

    r_T(s) = (y_T + s x_T)^T (P(s) - diag t(s) - v 1) (y_T + s x_T)

has the expansion `r_T(s) = c_0 + s c_1 + s^2 c_2 + O(s^3)` with EXPLICIT coefficients
(`rayleighCoefficientZero`, `rayleighCoefficientOne`, `rayleighCoefficientTwo`).  A
certificate gives, at every argmax block, `c_1 = 0` and `c_2 < 0`.  Then every active
block is strictly below the value at small steps, every inactive block stays strictly
below the value, and the moved point beats the crux.

## What is PROVED here

* `abs_chartCayleyProjection_form_sub_le_general`: the kernel's frozen-probe expansion
  at a probe of any length.
* `abs_chartSecondOrderCurve_form_sub_le`: **THE SECOND-ORDER EXPANSION.**  Along the
  composed curve a fixed probe's chart form is the base form, plus `2 s` times the
  commutator form, plus `s^2` times the curvature-core form, with an error at most
  `chartSecondOrderCap * |s|^3 * |probe|^2` for `|s| <= 1`.  Elementary throughout.
* `rayleighPolynomial_expand`: the exact polynomial in `s` that the curve's model
  quadratic form gives at `y + s x`, with its five coefficients.
* `exists_chartSecondOrderCurve_descent`: **THE DESCENT LEMMA.**  A certificate at a
  chart point with an inactive side condition gives a moved constraint point at which no
  block dominates at the value.
* `SecondOrderDescentCertificate`, `SecondOrderDescentLawSixThree`,
  `gtzWeighted_six_three_of_secondOrderDescentLaw`: **THE REDUCTION.**
* `StraightSecondOrderDescentLawSixThree`,
  `gtzWeighted_six_three_of_straightSecondOrderDescentLaw`: the corollary with no
  second-order correction, which is the form the measured law takes.
* `rayleighCoefficientTwo_correction_split`, `nonempty_secondOrderDescentCertificate_of_neg_average`,
  `gtzWeighted_six_three_of_weakSecondOrderDescentLaw`: **THE AVERAGE REDUCTION**, one
  scalar inequality for the whole active family.
* `chartAssemblyMap_surjective`, `exists_correction_of_card_eq_six`,
  `SixThreeCrux.false_of_neg_average_of_card_eq_six`,
  `isSixThreeActiveCountExcluded_six_of_averageDescentLaw`: **THE COUNT-SIX RUNG**, with
  the covering hypothesis discharged.
* `dotProduct_chartShiftedGap_mulVec_le_smul`: **THE LEVEL CAP.**  With every shifted
  weight at least a floor, `P - diag t - v <= (1 - floor) 1` at a symmetric idempotent
  chart.  The projector half is the kernel lemma
  `Gtz.dotProduct_mulVec_le_self_of_symmetricIdempotent`, and the floor at a crux is the
  kernel window `Gtz.SixThreeCrux.value_add_weight_mem_unit_interval`.
* `rayleighCoefficientTwo_le_of_chartBlockRestriction`, `CrudeDescentCertificate`,
  `gtzWeighted_six_three_of_crudeDescentLaw`: **THE CRUDE REDUCTION**, with no
  pseudo-inverse and no eigenvalue in the certificate.
* `rayleighCoefficientTwo_eq_add_of_normal`, `rayleighCoefficientTwo_normal_eq`: the
  second-order coefficient at the test vector that solves the normal equation of the
  block is the least one, and it equals the curvature form minus the gap form of that
  test vector.  This is the measured quantity `q_T`.

## The crude certificate: no pseudo-inverse and no eigenvalue

The general certificate carries a free test vector at every active block.  The crude
certificate drops that field and fixes the test vector to `x_T = -u_T`, with `u_T` the
restriction to the block of the slope image `S1 y_T` of the tight direction.  At a crux
the chart is an orthogonal projector and the kernel window gives `0 <= v + t_c` at every
atom, so the shifted gap obeys `M = P - diag t - v <= 1`.  The second coefficient then
obeys

    c_2 = u_T . (M u_T) - 2 |u_T|^2 + <y_T, C y_T> <= <y_T, C y_T> - |u_T|^2,

so ONE polynomial inequality at every argmax block, `<y_T, C y_T> < |u_T|^2`, descends.
`CrudeDescentCertificate`, `CrudeDescentLawSixThree` and
`gtzWeighted_six_three_of_crudeDescentLaw` carry this form, and
`SecondOrderDescentCertificate.ofCrude` is the promotion.  In the chart coordinates of the
numeric forks the inequality reads `|X^T b_T|^2 - |X a_T|^2 < |u_T|^2` with
`u_T = (K0 X a_T + V0 X^T b_T - dt * y_T)|_T`, `a_T = V0^T y_T` and `b_T = K0^T y_T`, and
the flatness field is the criticality `2 b_T^T X a_T = <dt, y_T^2>`.

## The average law: one scalar inequality instead of twenty

The correction enters the coefficient of a block through ONE functional, and it is the
functional the first order already uses:

    `chartCurvatureMatrix P K K2 dtt = chartStraightCurvatureMatrix P K + chartSlopeMatrix P K2 dtt`.

So the correction shifts the vector of block coefficients by `Phi(K2, dtt)`, with
`Phi_T(X, d) = 2 <y_T, [X, P] y_T> - <d, y_T^2>`.  Let `mu` be a stationarity multiplier of
the crux.  Its total mass on the active family is one, and the image of `Phi` lies in the
orthogonal complement of `mu`.  If `Phi` covers that complement, the shift levels every
block coefficient at the average `c = sum_T mu_T q_T`, and ONE scalar inequality `c < 0`
gives a certificate.  `WeakSecondOrderDescentLawSixThree` and
`gtzWeighted_six_three_of_weakSecondOrderDescentLaw` carry this form.

At EXACTLY six active blocks the covering hypothesis is free, and the weight half of `Phi`
carries it alone.  The assembly map `d -> (<d, y_T^2>)_T` is injective, because the kernel
assembly diagonal `sum_T mu_T y_{T,c}^2 = 1/6` turns a kernel vector into one of
coordinate sum zero and the kernel flat-weight exclusion then makes it zero.  Source and
target both have dimension six, so the map is onto.
`Gtz.SixThreeCrux.false_of_neg_average_of_card_eq_six` and
`isSixThreeActiveCountExcluded_six_of_averageDescentLaw` close the count-six rung of the
index ladder, which the kernel floor `Gtz.SixThreeCrux.six_le_card_chartArgmaxFamily` makes
the first case.

## The measured quantity

The numeric forks measure `q_T = |X^T b_T|^2 - |X a_T|^2 - u_T^T M_T^+ u_T` on the
exponential curve with velocity `P1 = K0 X V0^T + V0 X^T K0^T`.  The Cayley curve of
the skew `K = (K0 X V0^T - V0 X^T K0^T) / 2` has the same velocity, and then
`rayleighCoefficientTwo` at the normal test vector equals `q_T`.  With the skew equal to
the full generator the velocity doubles and the coefficient equals `4 q_T` at the
doubled weight direction.

## NOT here

No multiplier, no uniqueness of the multiplier, and no Gordan step: the certificate makes
EVERY active block descend, and a numeric fork builds the second-order correction outside
Lean.  No derivative and no `HasDerivAt`: every expansion is an identity or an inequality
with an explicit constant.  No claim that a certificate exists.  The law is a definition.
-/
import Mathlib
import Gtz.Quantitative.ChartSecondOrderStep
import Gtz.Quantitative.ChartWeightBox
import Gtz.Wave.FlatWeightExclusionGeneral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size : ℕ}

/-! ## The second-order curve -/

/-- **THE SECOND-ORDER CURVE OF CHARTS.**  The Cayley curve of the correction at the step
`s^2`, applied to the Cayley curve of the direction at the step `s`.  Symmetric,
idempotent and of the same trace at every step. -/
noncomputable def chartSecondOrderCurve (step : ℝ)
    (skew correction projection : Matrix (Fin size) (Fin size) ℝ) :
    Matrix (Fin size) (Fin size) ℝ :=
  chartCayleyProjection (step ^ 2) correction (chartCayleyProjection step skew projection)

/-- **THE SECOND-ORDER CURVE OF WEIGHTS.**  A quadratic curve inside the simplex. -/
def chartSecondOrderWeight (step : ℝ) (weight weightDir weightCorr : Fin size → ℝ) :
    Fin size → ℝ :=
  fun atomIndex => weight atomIndex + step * weightDir atomIndex + step ^ 2 * weightCorr atomIndex

theorem transpose_chartSecondOrderCurve {projection : Matrix (Fin size) (Fin size) ℝ}
    (hsymmetric : projectionᵀ = projection) (step : ℝ)
    (skew correction : Matrix (Fin size) (Fin size) ℝ) :
    (chartSecondOrderCurve step skew correction projection)ᵀ
      = chartSecondOrderCurve step skew correction projection :=
  transpose_chartCayleyProjection (transpose_chartCayleyProjection hsymmetric step skew)
    (step ^ 2) correction

theorem chartSecondOrderCurve_mul_self {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hidempotent : projection * projection = projection) (step : ℝ) :
    chartSecondOrderCurve step skew correction projection
        * chartSecondOrderCurve step skew correction projection
      = chartSecondOrderCurve step skew correction projection :=
  chartCayleyProjection_mul_self hcorrection (chartCayleyProjection_mul_self hskew hidempotent step)
    (step ^ 2)

theorem trace_chartSecondOrderCurve {skew correction : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction) (step : ℝ)
    (projection : Matrix (Fin size) (Fin size) ℝ) :
    Matrix.trace (chartSecondOrderCurve step skew correction projection)
      = Matrix.trace projection := by
  rw [chartSecondOrderCurve, trace_chartCayleyProjection hcorrection,
    trace_chartCayleyProjection hskew]

/-- The curve starts at the base point. -/
theorem chartSecondOrderCurve_zero (skew correction projection : Matrix (Fin size) (Fin size) ℝ) :
    chartSecondOrderCurve 0 skew correction projection = projection := by
  rw [chartSecondOrderCurve, chartCayleyProjection_zero, zero_pow two_ne_zero,
    chartCayleyProjection_zero]

/-- The Cayley transform of the zero skew is the identity at every step. -/
theorem chartCayley_zero_skew (step : ℝ) :
    chartCayley step (0 : Matrix (Fin size) (Fin size) ℝ) = 1 := by
  rw [chartCayley, chartCayleyDenominator, chartCayleyDenominator, smul_zero, smul_zero, sub_zero,
    inv_one, Matrix.mul_one]

/-- The Cayley curve of the zero skew stays at its base point. -/
theorem chartCayleyProjection_zero_skew (step : ℝ)
    (projection : Matrix (Fin size) (Fin size) ℝ) :
    chartCayleyProjection step (0 : Matrix (Fin size) (Fin size) ℝ) projection = projection := by
  rw [chartCayleyProjection, chartCayley_zero_skew, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one]

/-- **WITHOUT A CORRECTION THE CURVE IS THE KERNEL'S CAYLEY CURVE.** -/
theorem chartSecondOrderCurve_zero_correction (step : ℝ)
    (skew projection : Matrix (Fin size) (Fin size) ℝ) :
    chartSecondOrderCurve step skew (0 : Matrix (Fin size) (Fin size) ℝ) projection
      = chartCayleyProjection step skew projection := by
  rw [chartSecondOrderCurve, chartCayleyProjection_zero_skew]

theorem chartSecondOrderWeight_eq (step : ℝ) (weight weightDir weightCorr : Fin size → ℝ) :
    chartSecondOrderWeight step weight weightDir weightCorr
      = weight + step • weightDir + step ^ 2 • weightCorr := by
  funext atomIndex
  simp only [chartSecondOrderWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem chartSecondOrderWeight_zero (weight weightDir weightCorr : Fin size → ℝ) :
    chartSecondOrderWeight 0 weight weightDir weightCorr = weight := by
  funext atomIndex
  simp only [chartSecondOrderWeight, zero_mul, zero_pow two_ne_zero, add_zero]

theorem sum_chartSecondOrderWeight_eq {weightDir weightCorr : Fin size → ℝ}
    (hdirSum : ∑ atomIndex : Fin size, weightDir atomIndex = 0)
    (hcorrSum : ∑ atomIndex : Fin size, weightCorr atomIndex = 0)
    (step : ℝ) (weight : Fin size → ℝ) :
    ∑ atomIndex : Fin size, chartSecondOrderWeight step weight weightDir weightCorr atomIndex
      = ∑ atomIndex : Fin size, weight atomIndex := by
  simp only [chartSecondOrderWeight]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hdirSum, hcorrSum]
  ring

/-- **THE MOVED WEIGHTS STAY POSITIVE** while the step, times the two direction caps,
stays below the weight. -/
theorem pos_chartSecondOrderWeight {weight weightDir weightCorr : Fin size → ℝ} {step : ℝ}
    (hstep : |step| ≤ 1) (atomIndex : Fin size)
    (hsmall : |step| * (chartWeightCap weightDir + chartWeightCap weightCorr)
      < weight atomIndex) :
    0 < chartSecondOrderWeight step weight weightDir weightCorr atomIndex := by
  have hdirCap := abs_directionWeight_le_chartWeightCap weightDir atomIndex
  have hcorrCap := abs_directionWeight_le_chartWeightCap weightCorr atomIndex
  have hstepNonneg := abs_nonneg step
  have hdirTerm : -(|step| * chartWeightCap weightDir) ≤ step * weightDir atomIndex := by
    have hprod : |step * weightDir atomIndex| ≤ |step| * chartWeightCap weightDir := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hdirCap hstepNonneg
    exact (abs_le.mp hprod).1
  have hcorrTerm : -(|step| * chartWeightCap weightCorr) ≤ step ^ 2 * weightCorr atomIndex := by
    have hprod : |step ^ 2 * weightCorr atomIndex| ≤ |step| * chartWeightCap weightCorr := by
      rw [abs_mul, abs_pow]
      have hsq : |step| ^ 2 ≤ |step| := by nlinarith [hstepNonneg]
      exact mul_le_mul hsq hcorrCap (abs_nonneg _) hstepNonneg
    exact (abs_le.mp hprod).1
  rw [chartSecondOrderWeight]
  linarith

/-! ## The model matrices and the Rayleigh coefficients -/

/-- **THE SHIFTED GAP** `P - diag t - v 1`.  Its quadratic form at a probe supported on a
block is the block's gap form minus `v` times the squared length. -/
def chartShiftedGap (projection : Matrix (Fin size) (Fin size) ℝ) (weight : Fin size → ℝ)
    (value : ℝ) : Matrix (Fin size) (Fin size) ℝ :=
  chartStationaryGap projection weight - value • (1 : Matrix (Fin size) (Fin size) ℝ)

/-- **THE SLOPE MATRIX** `2 [K, P] - diag dt`: the first-order term of the moved gap. -/
def chartSlopeMatrix (projection skew : Matrix (Fin size) (Fin size) ℝ)
    (weightDir : Fin size → ℝ) : Matrix (Fin size) (Fin size) ℝ :=
  (2 : ℝ) • (skew * projection - projection * skew) - Matrix.diagonal weightDir

/-- **THE CURVATURE CORE** `2 [K2, P] + 4 P K K - 4 K P K`: the second-order term of the
moved chart along the composed curve. -/
def chartCurvatureCore (projection skew correction : Matrix (Fin size) (Fin size) ℝ) :
    Matrix (Fin size) (Fin size) ℝ :=
  (2 : ℝ) • (correction * projection - projection * correction)
    + (4 : ℝ) • (projection * skew * skew) - (4 : ℝ) • (skew * projection * skew)

/-- **THE CURVATURE MATRIX**: the curvature core minus the second-order weight diagonal. -/
def chartCurvatureMatrix (projection skew correction : Matrix (Fin size) (Fin size) ℝ)
    (weightCorr : Fin size → ℝ) : Matrix (Fin size) (Fin size) ℝ :=
  chartCurvatureCore projection skew correction - Matrix.diagonal weightCorr

/-- The curvature core of the straight curve, with no correction. -/
def chartStraightCurvatureMatrix (projection skew : Matrix (Fin size) (Fin size) ℝ) :
    Matrix (Fin size) (Fin size) ℝ :=
  (4 : ℝ) • (projection * skew * skew) - (4 : ℝ) • (skew * projection * skew)

theorem chartCurvatureMatrix_zero_correction (projection skew : Matrix (Fin size) (Fin size) ℝ) :
    chartCurvatureMatrix projection skew (0 : Matrix (Fin size) (Fin size) ℝ) (0 : Fin size → ℝ)
      = chartStraightCurvatureMatrix projection skew := by
  have hdiagonalZero : Matrix.diagonal (0 : Fin size → ℝ) = 0 := Matrix.diagonal_zero
  rw [chartCurvatureMatrix, chartCurvatureCore, chartStraightCurvatureMatrix, Matrix.zero_mul,
    Matrix.mul_zero, sub_zero, smul_zero, zero_add, hdiagonalZero, sub_zero]

/-- The zeroth Rayleigh coefficient: the shifted gap form of the tight direction. -/
def rayleighCoefficientZero (gap : Matrix (Fin size) (Fin size) ℝ) (tightVec : Fin size → ℝ) :
    ℝ :=
  tightVec ⬝ᵥ (gap *ᵥ tightVec)

/-- The first Rayleigh coefficient. -/
def rayleighCoefficientOne (gap slope : Matrix (Fin size) (Fin size) ℝ)
    (tightVec testVec : Fin size → ℝ) : ℝ :=
  testVec ⬝ᵥ (gap *ᵥ tightVec) + tightVec ⬝ᵥ (gap *ᵥ testVec) + tightVec ⬝ᵥ (slope *ᵥ tightVec)

/-- **THE SECOND RAYLEIGH COEFFICIENT.**  The gap form of the test vector, the two mixed
slope forms, and the curvature form of the tight direction. -/
def rayleighCoefficientTwo (gap slope curvature : Matrix (Fin size) (Fin size) ℝ)
    (tightVec testVec : Fin size → ℝ) : ℝ :=
  testVec ⬝ᵥ (gap *ᵥ testVec) + testVec ⬝ᵥ (slope *ᵥ tightVec)
    + tightVec ⬝ᵥ (slope *ᵥ testVec) + tightVec ⬝ᵥ (curvature *ᵥ tightVec)

/-- The third Rayleigh coefficient, which the descent only bounds. -/
def rayleighCoefficientThree (slope curvature : Matrix (Fin size) (Fin size) ℝ)
    (tightVec testVec : Fin size → ℝ) : ℝ :=
  testVec ⬝ᵥ (slope *ᵥ testVec) + testVec ⬝ᵥ (curvature *ᵥ tightVec)
    + tightVec ⬝ᵥ (curvature *ᵥ testVec)

/-- The fourth Rayleigh coefficient, which the descent only bounds. -/
def rayleighCoefficientFour (curvature : Matrix (Fin size) (Fin size) ℝ) (testVec : Fin size → ℝ) :
    ℝ :=
  testVec ⬝ᵥ (curvature *ᵥ testVec)

/-- **THE RAYLEIGH POLYNOMIAL, EXPANDED.**  The model quadratic form `gap + s slope +
s^2 curvature` at `y + s x` is a polynomial of degree four in `s`, and its five
coefficients are the ones named above. -/
theorem rayleighPolynomial_expand (gap slope curvature : Matrix (Fin size) (Fin size) ℝ)
    (tightVec testVec : Fin size → ℝ) (step : ℝ) :
    (tightVec + step • testVec)
        ⬝ᵥ ((gap + step • slope + step ^ 2 • curvature) *ᵥ (tightVec + step • testVec))
      = rayleighCoefficientZero gap tightVec
        + step * rayleighCoefficientOne gap slope tightVec testVec
        + step ^ 2 * rayleighCoefficientTwo gap slope curvature tightVec testVec
        + step ^ 3 * rayleighCoefficientThree slope curvature tightVec testVec
        + step ^ 4 * rayleighCoefficientFour curvature testVec := by
  simp only [rayleighCoefficientZero, rayleighCoefficientOne, rayleighCoefficientTwo,
    rayleighCoefficientThree, rayleighCoefficientFour, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- **THE TAIL OF THE RAYLEIGH POLYNOMIAL IS THIRD ORDER** for steps of size at most one. -/
theorem abs_rayleighPolynomial_tail_le {step : ℝ} (hstep : |step| ≤ 1)
    (coeffZero coeffOne coeffTwo coeffThree coeffFour : ℝ) :
    |coeffZero + step * coeffOne + step ^ 2 * coeffTwo + step ^ 3 * coeffThree
        + step ^ 4 * coeffFour - (coeffZero + step * coeffOne + step ^ 2 * coeffTwo)|
      ≤ |step| ^ 3 * (|coeffThree| + |coeffFour|) := by
  have hfactor : coeffZero + step * coeffOne + step ^ 2 * coeffTwo + step ^ 3 * coeffThree
      + step ^ 4 * coeffFour - (coeffZero + step * coeffOne + step ^ 2 * coeffTwo)
      = step ^ 3 * (coeffThree + step * coeffFour) := by ring
  rw [hfactor, abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg step) 3)
  have hscaled := mul_le_mul_of_nonneg_right hstep (abs_nonneg coeffFour)
  calc |coeffThree + step * coeffFour| ≤ |coeffThree| + |step * coeffFour| := abs_add_le _ _
    _ = |coeffThree| + |step| * |coeffFour| := by rw [abs_mul]
    _ ≤ |coeffThree| + |coeffFour| := by linarith

/-- **THE MODEL FORM IS THE MOVED GAP FORM UP TO THE CHART REMAINDER.**  The diagonal and
the value cancel exactly between the two sides. -/
theorem rayleigh_sub_model_eq (projection skew correction : Matrix (Fin size) (Fin size) ℝ)
    (weight weightDir weightCorr : Fin size → ℝ) (value step : ℝ) (probe : Fin size → ℝ) :
    probe ⬝ᵥ (chartStationaryGap (chartSecondOrderCurve step skew correction projection)
          (chartSecondOrderWeight step weight weightDir weightCorr) *ᵥ probe)
        - value * (probe ⬝ᵥ probe)
        - probe ⬝ᵥ ((chartShiftedGap projection weight value
            + step • chartSlopeMatrix projection skew weightDir
            + step ^ 2 • chartCurvatureMatrix projection skew correction weightCorr) *ᵥ probe)
      = probe ⬝ᵥ (chartSecondOrderCurve step skew correction projection *ᵥ probe)
        - (probe ⬝ᵥ (projection *ᵥ probe)
          + 2 * step * (probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe))
          + step ^ 2 * (probe ⬝ᵥ (chartCurvatureCore projection skew correction *ᵥ probe))) := by
  have hdiagonal : Matrix.diagonal (chartSecondOrderWeight step weight weightDir weightCorr)
      = Matrix.diagonal weight + step • Matrix.diagonal weightDir
        + step ^ 2 • Matrix.diagonal weightCorr := by
    ext rowIndex colIndex
    rcases eq_or_ne rowIndex colIndex with rfl | hoffDiagonal
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        chartSecondOrderWeight, smul_eq_mul]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hoffDiagonal,
        smul_eq_mul, mul_zero, add_zero]
  have hvalue : probe ⬝ᵥ ((value • (1 : Matrix (Fin size) (Fin size) ℝ)) *ᵥ probe)
      = value * (probe ⬝ᵥ probe) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [chartStationaryGap, chartShiftedGap, chartSlopeMatrix, chartCurvatureMatrix,
    hdiagonal, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hvalue ⊢
  rw [hvalue]
  ring

/-! ## The frozen-probe expansion at a probe of any length -/

/-- **THE FIRST-ORDER EXPANSION AT ANY PROBE.**  The kernel's
`Gtz.abs_chartCayleyProjection_form_sub_le` with the unit hypothesis replaced by the
squared length as a factor. -/
theorem abs_chartCayleyProjection_form_sub_le_general
    {skew projection : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection)
    (step : ℝ) (probe : Fin size → ℝ) :
    |probe ⬝ᵥ (chartCayleyProjection step skew projection *ᵥ probe)
        - (probe ⬝ᵥ (projection *ᵥ probe)
          + 2 * step * (probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe)))|
      ≤ 8 * step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) := by
  have hcapNonneg := chartFrobeniusSquare_nonneg skew
  have hprobeNonneg := dotProduct_self_nonneg probe
  have hpullNorm : chartCayleyPull step skew probe ⬝ᵥ chartCayleyPull step skew probe
      ≤ probe ⬝ᵥ probe := chartCayleyPull_dotProduct_self_le hskew step probe
  have hskewPullNorm : (skew *ᵥ chartCayleyPull step skew probe)
      ⬝ᵥ (skew *ᵥ chartCayleyPull step skew probe)
      ≤ chartFrobeniusSquare skew * (probe ⬝ᵥ probe) :=
    le_trans (mulVec_dotProduct_self_le_chartFrobeniusSquare skew _)
      (mul_le_mul_of_nonneg_left hpullNorm hcapNonneg)
  have hdriftNorm : (chartCayleyPull step skew probe - probe)
      ⬝ᵥ (chartCayleyPull step skew probe - probe)
      ≤ step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) := by
    rw [chartCayleyPull_sub_eq hskew, neg_smul_dotProduct_self, mul_assoc]
    exact mul_le_mul_of_nonneg_left hskewPullNorm (sq_nonneg step)
  have hoffsetNorm := chartCayleyOffset_dotProduct_self_le hskew step probe
  have hselfTermLower : 0 ≤ chartCayleyOffset step skew probe
      ⬝ᵥ (projection *ᵥ chartCayleyOffset step skew probe) :=
    dotProduct_mulVec_nonneg_of_symmetricIdempotent hsymmetric hidempotent _
  have hselfTermUpper : chartCayleyOffset step skew probe
      ⬝ᵥ (projection *ᵥ chartCayleyOffset step skew probe)
      ≤ 4 * step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) :=
    le_trans (dotProduct_mulVec_le_self_of_symmetricIdempotent hsymmetric hidempotent _)
      hoffsetNorm
  have hstepSq : |step| * |step| = step ^ 2 := by rw [abs_mul_abs_self]; ring
  have hcrossSq : (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))) ^ 2
      ≤ (chartFrobeniusSquare skew * |step| * (probe ⬝ᵥ probe)) ^ 2 := by
    have hcauchy := dotProduct_sq_le_mul probe
      (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))
    have hchain : (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))
        ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))
        ≤ chartFrobeniusSquare skew
          * (step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe)) :=
      le_trans (mulVec_dotProduct_self_le_of_symmetricIdempotent hsymmetric hidempotent _)
        (le_trans (mulVec_dotProduct_self_le_chartFrobeniusSquare skew _)
          (mul_le_mul_of_nonneg_left hdriftNorm hcapNonneg))
    calc (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))) ^ 2
        ≤ (probe ⬝ᵥ probe)
          * ((projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))
            ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))) := hcauchy
      _ ≤ (probe ⬝ᵥ probe) * (chartFrobeniusSquare skew
          * (step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe))) :=
        mul_le_mul_of_nonneg_left hchain hprobeNonneg
      _ = (chartFrobeniusSquare skew * |step| * (probe ⬝ᵥ probe)) ^ 2 := by
        rw [← hstepSq]; ring
  have hcrossAbs :
      |probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))|
        ≤ chartFrobeniusSquare skew * |step| * (probe ⬝ᵥ probe) :=
    abs_le_of_sq_le_sq_of_nonneg hcrossSq
      (mul_nonneg (mul_nonneg hcapNonneg (abs_nonneg step)) hprobeNonneg)
  have hsplit : probe ⬝ᵥ (chartCayleyProjection step skew projection *ᵥ probe)
        - (probe ⬝ᵥ (projection *ᵥ probe)
          + 2 * step * (probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe)))
      = -4 * step
          * (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe))))
        + chartCayleyOffset step skew probe
            ⬝ᵥ (projection *ᵥ chartCayleyOffset step skew probe) := by
    rw [chartCayleyProjection_form_eq hskew hsymmetric]
    ring
  rw [hsplit]
  have hcrossScaled : |(-4 : ℝ) * step
      * (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe))))|
      ≤ 4 * step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) := by
    have hleftAbs : |(-4 : ℝ) * step| = 4 * |step| := by
      rw [abs_mul, abs_neg]; norm_num
    rw [abs_mul, hleftAbs]
    calc 4 * |step|
          * |probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))|
        ≤ 4 * |step| * (chartFrobeniusSquare skew * |step| * (probe ⬝ᵥ probe)) :=
          mul_le_mul_of_nonneg_left hcrossAbs (by positivity)
      _ = 4 * step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) := by
          rw [← hstepSq]; ring
  rw [abs_le] at hcrossScaled ⊢
  constructor <;> linarith [hcrossScaled.1, hcrossScaled.2, hselfTermLower, hselfTermUpper]

/-- **THE CURVE'S DISPLACEMENT ON A PROBE IS FIRST ORDER**, in squared form and at any
probe: the kernel's entrywise estimate, read before the coordinate is picked. -/
theorem chartCayleyProjection_sub_mulVec_dotProduct_self_le
    {skew projection : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection) (step : ℝ) (probe : Fin size → ℝ) :
    ((chartCayleyProjection step skew projection - projection) *ᵥ probe)
        ⬝ᵥ ((chartCayleyProjection step skew projection - projection) *ᵥ probe)
      ≤ 16 * step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) := by
  have hcapNonneg := chartFrobeniusSquare_nonneg skew
  rw [Matrix.sub_mulVec, chartCayleyProjection_sub_mulVec hskew step probe]
  have hfirst : chartCayleyOffset (-step) skew (projection *ᵥ probe)
      ⬝ᵥ chartCayleyOffset (-step) skew (projection *ᵥ probe)
      ≤ 4 * step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) := by
    have hbound := chartCayleyOffset_dotProduct_self_le hskew (-step) (projection *ᵥ probe)
    have hcontract := mulVec_dotProduct_self_le_of_symmetricIdempotent hsymmetric hidempotent
      probe
    have hstepSq : (-step) ^ 2 = step ^ 2 := by ring
    rw [hstepSq] at hbound
    exact le_trans hbound (mul_le_mul_of_nonneg_left hcontract
      (mul_nonneg (by positivity) hcapNonneg))
  have hsecond : (chartCayley step skew *ᵥ (projection *ᵥ chartCayleyOffset step skew probe))
      ⬝ᵥ (chartCayley step skew *ᵥ (projection *ᵥ chartCayleyOffset step skew probe))
      ≤ 4 * step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) := by
    rw [chartCayley_mulVec_dotProduct_self hskew]
    exact le_trans (mulVec_dotProduct_self_le_of_symmetricIdempotent hsymmetric hidempotent _)
      (chartCayleyOffset_dotProduct_self_le hskew step probe)
  have hparallelogram := add_dotProduct_self_le_two_mul
    (chartCayleyOffset (-step) skew (projection *ᵥ probe))
    (chartCayley step skew *ᵥ (projection *ᵥ chartCayleyOffset step skew probe))
  linarith

/-! ## The second-order expansion along the composed curve -/

/-- **THE COMMUTATOR FORM MOVES AT FIRST ORDER.**  The commutator of the correction with
the moved chart differs from its commutator with the base chart by a first-order amount:
the difference of the two charts is symmetric, so the commutator form against it is twice
a mixed form, and the displacement bound caps that. -/
theorem abs_commutator_form_sub_le {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    (step : ℝ) (probe : Fin size → ℝ) :
    |probe ⬝ᵥ ((correction * chartCayleyProjection step skew projection
          - chartCayleyProjection step skew projection * correction) *ᵥ probe)
        - probe ⬝ᵥ ((correction * projection - projection * correction) *ᵥ probe)|
      ≤ 8 * |step| * (chartFrobeniusSquare skew + chartFrobeniusSquare correction)
        * (probe ⬝ᵥ probe) := by
  have hcapSkew := chartFrobeniusSquare_nonneg skew
  have hcapCorr := chartFrobeniusSquare_nonneg correction
  have hprobeNonneg := dotProduct_self_nonneg probe
  have hmovedSym := transpose_chartCayleyProjection hsymmetric step skew
  have hdispSym : (chartCayleyProjection step skew projection - projection)ᵀ
      = chartCayleyProjection step skew projection - projection := by
    rw [Matrix.transpose_sub, hmovedSym, hsymmetric]
  have hlinear : probe ⬝ᵥ ((correction * chartCayleyProjection step skew projection
        - chartCayleyProjection step skew projection * correction) *ᵥ probe)
      - probe ⬝ᵥ ((correction * projection - projection * correction) *ᵥ probe)
      = probe ⬝ᵥ ((correction * (chartCayleyProjection step skew projection - projection)
          - (chartCayleyProjection step skew projection - projection) * correction) *ᵥ probe) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← dotProduct_sub, ← Matrix.sub_mulVec]
    congr 2
    abel
  rw [hlinear, dotProduct_mulVec_commutator_eq hcorrection hdispSym probe]
  have hinner : probe ⬝ᵥ (((chartCayleyProjection step skew projection - projection) * correction)
        *ᵥ probe)
      = ((chartCayleyProjection step skew projection - projection) *ᵥ probe)
        ⬝ᵥ (correction *ᵥ probe) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_comm_of_symmetric hdispSym, dotProduct_comm]
  rw [hinner]
  have hdispNorm := chartCayleyProjection_sub_mulVec_dotProduct_self_le hskew hsymmetric
    hidempotent step probe
  have hcorrNorm := mulVec_dotProduct_self_le_chartFrobeniusSquare correction probe
  have hstepSq : |step| ^ 2 = step ^ 2 := sq_abs step
  have hcrossSq : (((chartCayleyProjection step skew projection - projection) *ᵥ probe)
        ⬝ᵥ (correction *ᵥ probe)) ^ 2
      ≤ (4 * |step| * (chartFrobeniusSquare skew + chartFrobeniusSquare correction)
          * (probe ⬝ᵥ probe)) ^ 2 := by
    have hcauchy := dotProduct_sq_le_mul
      ((chartCayleyProjection step skew projection - projection) *ᵥ probe) (correction *ᵥ probe)
    have hproduct : (((chartCayleyProjection step skew projection - projection) *ᵥ probe)
          ⬝ᵥ ((chartCayleyProjection step skew projection - projection) *ᵥ probe))
          * ((correction *ᵥ probe) ⬝ᵥ (correction *ᵥ probe))
        ≤ (16 * step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe))
          * (chartFrobeniusSquare correction * (probe ⬝ᵥ probe)) :=
      mul_le_mul hdispNorm hcorrNorm (dotProduct_self_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg step)) hcapSkew)
          hprobeNonneg)
    have hcross : chartFrobeniusSquare skew * chartFrobeniusSquare correction
        ≤ (chartFrobeniusSquare skew + chartFrobeniusSquare correction) ^ 2 := by
      nlinarith [mul_nonneg hcapSkew hcapCorr]
    calc _ ≤ _ := hcauchy
      _ ≤ _ := hproduct
      _ = 16 * step ^ 2 * (chartFrobeniusSquare skew * chartFrobeniusSquare correction)
          * (probe ⬝ᵥ probe) ^ 2 := by ring
      _ ≤ 16 * step ^ 2 * (chartFrobeniusSquare skew + chartFrobeniusSquare correction) ^ 2
          * (probe ⬝ᵥ probe) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcross ?_) (sq_nonneg _)
          positivity
      _ = _ := by rw [← hstepSq]; ring
  have hcrossAbs := abs_le_of_sq_le_sq_of_nonneg hcrossSq
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg step))
      (add_nonneg hcapSkew hcapCorr)) hprobeNonneg)
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **THE INNER CURVE TO SECOND ORDER.**  Along one Cayley curve a fixed probe's chart form
is the base form, plus `2 s` times the commutator form, plus `4 s^2` times the two
curvature forms `⟨p, P K K p⟩` and `⟨K p, P K p⟩`, with an error at most
`12 (1 + ‖K‖_F²)² |s|³ |p|²`.  The two second-order terms come from the pull's drift and
from the offset's own form, and the remainder is the drift of the pull inside those. -/
theorem abs_chartCayleyProjection_form_sub_secondOrder_le
    {skew projection : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection) (step : ℝ) (probe : Fin size → ℝ) :
    |probe ⬝ᵥ (chartCayleyProjection step skew projection *ᵥ probe)
        - (probe ⬝ᵥ (projection *ᵥ probe)
          + 2 * step * (probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe))
          + 4 * step ^ 2 * (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ probe))))
          + 4 * step ^ 2 * ((skew *ᵥ probe) ⬝ᵥ (projection *ᵥ (skew *ᵥ probe))))|
      ≤ 12 * (1 + chartFrobeniusSquare skew) ^ 2 * |step| ^ 3 * (probe ⬝ᵥ probe) := by
  have hcapNonneg := chartFrobeniusSquare_nonneg skew
  have hprobeNonneg := dotProduct_self_nonneg probe
  have hstepAbs := abs_nonneg step
  have hpullNorm : chartCayleyPull step skew probe ⬝ᵥ chartCayleyPull step skew probe
      ≤ probe ⬝ᵥ probe := chartCayleyPull_dotProduct_self_le hskew step probe
  have hdriftEq := chartCayleyPull_sub_eq hskew step probe
  have hoffsetEq := chartCayleyOffset_eq hskew step probe
  have hdriftNorm : (chartCayleyPull step skew probe - probe)
      ⬝ᵥ (chartCayleyPull step skew probe - probe)
      ≤ step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe) := by
    rw [hdriftEq, neg_smul_dotProduct_self, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg step)
    exact le_trans (mulVec_dotProduct_self_le_chartFrobeniusSquare skew _)
      (mul_le_mul_of_nonneg_left hpullNorm hcapNonneg)
  have hcrossTerm : probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))
      = -(step * (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ chartCayleyPull step skew probe))))) := by
    rw [hdriftEq, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_smul,
      dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have hselfTerm : chartCayleyOffset step skew probe
        ⬝ᵥ (projection *ᵥ chartCayleyOffset step skew probe)
      = 4 * step ^ 2 * ((skew *ᵥ chartCayleyPull step skew probe)
          ⬝ᵥ (projection *ᵥ (skew *ᵥ chartCayleyPull step skew probe))) := by
    rw [hoffsetEq, Matrix.mulVec_neg, Matrix.mulVec_smul, neg_dotProduct, dotProduct_neg, neg_neg,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have htermOne : probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ chartCayleyPull step skew probe)))
        - probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ probe)))
      = probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub, dotProduct_sub]
  have htermTwo : (skew *ᵥ chartCayleyPull step skew probe)
          ⬝ᵥ (projection *ᵥ (skew *ᵥ chartCayleyPull step skew probe))
        - (skew *ᵥ probe) ⬝ᵥ (projection *ᵥ (skew *ᵥ probe))
      = (skew *ᵥ (chartCayleyPull step skew probe - probe))
          ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe + probe))) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add, sub_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_mulVec_comm_of_symmetric hsymmetric
        (skew *ᵥ chartCayleyPull step skew probe) (skew *ᵥ probe)]
    ring
  have hsplit : probe ⬝ᵥ (chartCayleyProjection step skew projection *ᵥ probe)
        - (probe ⬝ᵥ (projection *ᵥ probe)
          + 2 * step * (probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe))
          + 4 * step ^ 2 * (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ probe))))
          + 4 * step ^ 2 * ((skew *ᵥ probe) ⬝ᵥ (projection *ᵥ (skew *ᵥ probe))))
      = 4 * step ^ 2
          * (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe)))))
        + 4 * step ^ 2 * ((skew *ᵥ (chartCayleyPull step skew probe - probe))
          ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe + probe)))) := by
    rw [chartCayleyProjection_form_eq hskew hsymmetric]
    linear_combination (-4 * step) * hcrossTerm + hselfTerm + (4 * step ^ 2) * htermOne
      + (4 * step ^ 2) * htermTwo
  rw [hsplit]
  have hcube : |step| ^ 3 = step ^ 2 * |step| := by rw [pow_succ, sq_abs]
  have hfourth : chartFrobeniusSquare skew ^ 3 ≤ (1 + chartFrobeniusSquare skew) ^ 4 := by
    nlinarith [pow_nonneg hcapNonneg 2, pow_nonneg hcapNonneg 3, pow_nonneg hcapNonneg 4]
  have hstepSq : |step| ^ 2 = step ^ 2 := sq_abs step
  -- the first remainder term
  have hfirstSq : (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ (chartCayleyPull step skew probe
        - probe))))) ^ 2
      ≤ ((1 + chartFrobeniusSquare skew) ^ 2 * |step| * (probe ⬝ᵥ probe)) ^ 2 := by
    have hcauchy := dotProduct_sq_le_mul probe
      (projection *ᵥ (skew *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe))))
    have hchain : (projection *ᵥ (skew *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe))))
          ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe))))
        ≤ chartFrobeniusSquare skew * (chartFrobeniusSquare skew
          * (step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe))) :=
      le_trans (mulVec_dotProduct_self_le_of_symmetricIdempotent hsymmetric hidempotent _)
        (le_trans (mulVec_dotProduct_self_le_chartFrobeniusSquare skew _)
          (mul_le_mul_of_nonneg_left
            (le_trans (mulVec_dotProduct_self_le_chartFrobeniusSquare skew _)
              (mul_le_mul_of_nonneg_left hdriftNorm hcapNonneg)) hcapNonneg))
    calc _ ≤ _ := hcauchy
      _ ≤ (probe ⬝ᵥ probe) * (chartFrobeniusSquare skew * (chartFrobeniusSquare skew
          * (step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe)))) :=
        mul_le_mul_of_nonneg_left hchain hprobeNonneg
      _ = chartFrobeniusSquare skew ^ 3 * step ^ 2 * (probe ⬝ᵥ probe) ^ 2 := by ring
      _ ≤ (1 + chartFrobeniusSquare skew) ^ 4 * step ^ 2 * (probe ⬝ᵥ probe) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfourth (sq_nonneg _))
            (sq_nonneg _)
      _ = _ := by rw [← hstepSq]; ring
  have hfirstAbs := abs_le_of_sq_le_sq_of_nonneg hfirstSq
    (mul_nonneg (mul_nonneg (sq_nonneg _) hstepAbs) hprobeNonneg)
  -- the second remainder term
  have hsumNorm : (chartCayleyPull step skew probe + probe)
        ⬝ᵥ (chartCayleyPull step skew probe + probe) ≤ 4 * (probe ⬝ᵥ probe) := by
    have hpar := add_dotProduct_self_le_two_mul (chartCayleyPull step skew probe) probe
    linarith
  have hsecondSq : ((skew *ᵥ (chartCayleyPull step skew probe - probe))
        ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe + probe)))) ^ 2
      ≤ (2 * (1 + chartFrobeniusSquare skew) ^ 2 * |step| * (probe ⬝ᵥ probe)) ^ 2 := by
    have hcauchy := dotProduct_sq_le_mul (skew *ᵥ (chartCayleyPull step skew probe - probe))
      (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe + probe)))
    have hleft : (skew *ᵥ (chartCayleyPull step skew probe - probe))
          ⬝ᵥ (skew *ᵥ (chartCayleyPull step skew probe - probe))
        ≤ chartFrobeniusSquare skew * (step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe)) :=
      le_trans (mulVec_dotProduct_self_le_chartFrobeniusSquare skew _)
        (mul_le_mul_of_nonneg_left hdriftNorm hcapNonneg)
    have hright : (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe + probe)))
          ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe + probe)))
        ≤ chartFrobeniusSquare skew * (4 * (probe ⬝ᵥ probe)) :=
      le_trans (mulVec_dotProduct_self_le_of_symmetricIdempotent hsymmetric hidempotent _)
        (le_trans (mulVec_dotProduct_self_le_chartFrobeniusSquare skew _)
          (mul_le_mul_of_nonneg_left hsumNorm hcapNonneg))
    calc _ ≤ _ := hcauchy
      _ ≤ (chartFrobeniusSquare skew * (step ^ 2 * chartFrobeniusSquare skew * (probe ⬝ᵥ probe)))
          * (chartFrobeniusSquare skew * (4 * (probe ⬝ᵥ probe))) :=
        mul_le_mul hleft hright (dotProduct_self_nonneg _)
          (mul_nonneg hcapNonneg (mul_nonneg (mul_nonneg (sq_nonneg step) hcapNonneg)
            hprobeNonneg))
      _ = 4 * chartFrobeniusSquare skew ^ 3 * step ^ 2 * (probe ⬝ᵥ probe) ^ 2 := by ring
      _ ≤ 4 * (1 + chartFrobeniusSquare skew) ^ 4 * step ^ 2 * (probe ⬝ᵥ probe) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            (sq_nonneg _)
          linarith
      _ = _ := by rw [← hstepSq]; ring
  have hsecondAbs := abs_le_of_sq_le_sq_of_nonneg hsecondSq
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hstepAbs) hprobeNonneg)
  have hscaleFirst : |4 * step ^ 2 * (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew
        *ᵥ (chartCayleyPull step skew probe - probe)))))|
      ≤ 4 * step ^ 2 * ((1 + chartFrobeniusSquare skew) ^ 2 * |step| * (probe ⬝ᵥ probe)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * step ^ 2)]
    exact mul_le_mul_of_nonneg_left hfirstAbs (by positivity)
  have hscaleSecond : |4 * step ^ 2 * ((skew *ᵥ (chartCayleyPull step skew probe - probe))
        ⬝ᵥ (projection *ᵥ (skew *ᵥ (chartCayleyPull step skew probe + probe))))|
      ≤ 4 * step ^ 2 * (2 * (1 + chartFrobeniusSquare skew) ^ 2 * |step| * (probe ⬝ᵥ probe)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * step ^ 2)]
    exact mul_le_mul_of_nonneg_left hsecondAbs (by positivity)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 4 * step ^ 2 * ((1 + chartFrobeniusSquare skew) ^ 2 * |step| * (probe ⬝ᵥ probe))
        + 4 * step ^ 2 * (2 * (1 + chartFrobeniusSquare skew) ^ 2 * |step| * (probe ⬝ᵥ probe)) :=
        add_le_add hscaleFirst hscaleSecond
    _ = 12 * (1 + chartFrobeniusSquare skew) ^ 2 * |step| ^ 3 * (probe ⬝ᵥ probe) := by
        rw [hcube]; ring

/-- **THE SECOND-ORDER CAP.** -/
def chartSecondOrderCap (skew correction : Matrix (Fin size) (Fin size) ℝ) : ℝ :=
  12 * (1 + chartFrobeniusSquare skew) ^ 2
    + 16 * (chartFrobeniusSquare skew + chartFrobeniusSquare correction)
    + 8 * chartFrobeniusSquare correction

theorem chartSecondOrderCap_nonneg (skew correction : Matrix (Fin size) (Fin size) ℝ) :
    0 ≤ chartSecondOrderCap skew correction := by
  have hskew := chartFrobeniusSquare_nonneg skew
  have hcorr := chartFrobeniusSquare_nonneg correction
  rw [chartSecondOrderCap]
  positivity

/-- The curvature-core form, read as its three parts. -/
theorem dotProduct_chartCurvatureCore_mulVec {skew : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (correction projection : Matrix (Fin size) (Fin size) ℝ)
    (probe : Fin size → ℝ) :
    probe ⬝ᵥ (chartCurvatureCore projection skew correction *ᵥ probe)
      = 2 * (probe ⬝ᵥ ((correction * projection - projection * correction) *ᵥ probe))
        + 4 * (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ probe))))
        + 4 * ((skew *ᵥ probe) ⬝ᵥ (projection *ᵥ (skew *ᵥ probe))) := by
  have hflip : (skew *ᵥ probe) ⬝ᵥ (projection *ᵥ (skew *ᵥ probe))
      = -(probe ⬝ᵥ (skew *ᵥ (projection *ᵥ (skew *ᵥ probe)))) := by
    have hadjoint := dotProduct_mulVec_transpose skewᵀ probe (projection *ᵥ (skew *ᵥ probe))
    rw [Matrix.transpose_transpose, hskew, Matrix.neg_mulVec, dotProduct_neg] at hadjoint
    exact hadjoint
  rw [chartCurvatureCore, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hflip]
  ring

/-- **THE SECOND-ORDER EXPANSION.**  Along the composed curve, for a step of size at most
one, a fixed probe's chart form is the base form, plus `2 s` times the commutator form of
the direction, plus `s^2` times the curvature-core form, with an error at most
`chartSecondOrderCap * |s|^3 * |probe|^2`. -/
theorem abs_chartSecondOrderCurve_form_sub_le
    {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    {step : ℝ} (hstep : |step| ≤ 1) (probe : Fin size → ℝ) :
    |probe ⬝ᵥ (chartSecondOrderCurve step skew correction projection *ᵥ probe)
        - (probe ⬝ᵥ (projection *ᵥ probe)
          + 2 * step * (probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe))
          + step ^ 2 * (probe ⬝ᵥ (chartCurvatureCore projection skew correction *ᵥ probe)))|
      ≤ chartSecondOrderCap skew correction * |step| ^ 3 * (probe ⬝ᵥ probe) := by
  have hcapSkew := chartFrobeniusSquare_nonneg skew
  have hcapCorr := chartFrobeniusSquare_nonneg correction
  have hprobeNonneg := dotProduct_self_nonneg probe
  have hstepAbs := abs_nonneg step
  have hmovedSym := transpose_chartCayleyProjection hsymmetric step skew
  have hmovedIdem := chartCayleyProjection_mul_self hskew hidempotent step
  have houter := abs_chartCayleyProjection_form_sub_le_general hcorrection hmovedSym hmovedIdem
    (step ^ 2) probe
  have hcomm := abs_commutator_form_sub_le hskew hcorrection hsymmetric hidempotent step probe
  have hinner := abs_chartCayleyProjection_form_sub_secondOrder_le hskew hsymmetric hidempotent
    step probe
  rw [chartSecondOrderCurve, dotProduct_chartCurvatureCore_mulVec hskew]
  have hcube : |step| ^ 3 = step ^ 2 * |step| := by rw [pow_succ, sq_abs]
  have hfourth : (step ^ 2) ^ 2 ≤ |step| ^ 3 := by
    have hfour : (step ^ 2) ^ 2 = |step| ^ 3 * |step| := by
      have hsq : step ^ 2 = |step| ^ 2 := (sq_abs step).symm
      rw [hsq]; ring
    rw [hfour]
    exact mul_le_of_le_one_right (pow_nonneg hstepAbs 3) hstep
  set moved := probe ⬝ᵥ (chartCayleyProjection (step ^ 2) correction
    (chartCayleyProjection step skew projection) *ᵥ probe) with hmoved
  set inner := probe ⬝ᵥ (chartCayleyProjection step skew projection *ᵥ probe) with hinnerDef
  set base := probe ⬝ᵥ (projection *ᵥ probe) with hbase
  set commMoved := probe ⬝ᵥ ((correction * chartCayleyProjection step skew projection
    - chartCayleyProjection step skew projection * correction) *ᵥ probe) with hcommMoved
  set commBase := probe ⬝ᵥ ((correction * projection - projection * correction) *ᵥ probe)
    with hcommBase
  set slope := probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe) with hslope
  set curvOne := probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ probe))) with hcurvOne
  set curvTwo := (skew *ᵥ probe) ⬝ᵥ (projection *ᵥ (skew *ᵥ probe)) with hcurvTwo
  set norm := probe ⬝ᵥ probe with hnorm
  have hkey : moved - (base + 2 * step * slope + step ^ 2 * (2 * commBase + 4 * curvOne
        + 4 * curvTwo))
      = (moved - (inner + 2 * step ^ 2 * commMoved)) + 2 * step ^ 2 * (commMoved - commBase)
        + (inner - (base + 2 * step * slope + 4 * step ^ 2 * curvOne + 4 * step ^ 2 * curvTwo)) := by
    ring
  rw [hkey]
  have houterCap : |moved - (inner + 2 * step ^ 2 * commMoved)|
      ≤ 8 * chartFrobeniusSquare correction * |step| ^ 3 * norm := by
    refine le_trans houter ?_
    have hscale : 8 * chartFrobeniusSquare correction * norm * (step ^ 2) ^ 2
        ≤ 8 * chartFrobeniusSquare correction * norm * |step| ^ 3 :=
      mul_le_mul_of_nonneg_left hfourth (by positivity)
    linarith
  have hcommCap : |2 * step ^ 2 * (commMoved - commBase)|
      ≤ 16 * (chartFrobeniusSquare skew + chartFrobeniusSquare correction) * |step| ^ 3 * norm := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * step ^ 2), hcube]
    have hscaled := mul_le_mul_of_nonneg_left hcomm (by positivity : (0 : ℝ) ≤ 2 * step ^ 2)
    linarith
  calc _ ≤ |moved - (inner + 2 * step ^ 2 * commMoved) + 2 * step ^ 2 * (commMoved - commBase)|
        + |inner - (base + 2 * step * slope + 4 * step ^ 2 * curvOne + 4 * step ^ 2 * curvTwo)| :=
        abs_add_le _ _
    _ ≤ |moved - (inner + 2 * step ^ 2 * commMoved)| + |2 * step ^ 2 * (commMoved - commBase)|
        + |inner - (base + 2 * step * slope + 4 * step ^ 2 * curvOne + 4 * step ^ 2 * curvTwo)| := by
        linarith [abs_add_le (moved - (inner + 2 * step ^ 2 * commMoved))
          (2 * step ^ 2 * (commMoved - commBase))]
    _ ≤ 8 * chartFrobeniusSquare correction * |step| ^ 3 * norm
        + 16 * (chartFrobeniusSquare skew + chartFrobeniusSquare correction) * |step| ^ 3 * norm
        + 12 * (1 + chartFrobeniusSquare skew) ^ 2 * |step| ^ 3 * norm := by
        linarith
    _ = chartSecondOrderCap skew correction * |step| ^ 3 * norm := by
        rw [chartSecondOrderCap]; ring

/-! ## Uniform caps at unit probes, for the inactive blocks -/

/-- The commutator form at a unit probe is capped by twice one plus the squared Frobenius
cap of the skew. -/
theorem abs_commutator_form_le_of_unit {skew projection : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection) {probe : Fin size → ℝ}
    (hunit : probe ⬝ᵥ probe = 1) :
    |probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe)|
      ≤ 2 * (1 + chartFrobeniusSquare skew) := by
  have hcapNonneg := chartFrobeniusSquare_nonneg skew
  rw [dotProduct_mulVec_commutator_eq hskew hsymmetric, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmixed : probe ⬝ᵥ ((projection * skew) *ᵥ probe)
      = (projection *ᵥ probe) ⬝ᵥ (skew *ᵥ probe) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_comm_of_symmetric hsymmetric, dotProduct_comm]
  rw [hmixed]
  have hsq : ((projection *ᵥ probe) ⬝ᵥ (skew *ᵥ probe)) ^ 2
      ≤ (1 + chartFrobeniusSquare skew) ^ 2 := by
    have hcauchy := dotProduct_sq_le_mul (projection *ᵥ probe) (skew *ᵥ probe)
    have hleft := mulVec_dotProduct_self_le_of_symmetricIdempotent hsymmetric hidempotent probe
    have hright := mulVec_dotProduct_self_le_chartFrobeniusSquare skew probe
    rw [hunit] at hleft hright
    rw [mul_one] at hright
    have hproduct := mul_le_mul hleft hright (dotProduct_self_nonneg _) zero_le_one
    nlinarith
  have habs := abs_le_of_sq_le_sq_of_nonneg hsq (by linarith)
  linarith

/-- The curvature-core form at a unit probe is capped by an explicit polynomial in the two
Frobenius caps. -/
theorem abs_chartCurvatureCore_form_le_of_unit
    {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    {probe : Fin size → ℝ} (hunit : probe ⬝ᵥ probe = 1) :
    |probe ⬝ᵥ (chartCurvatureCore projection skew correction *ᵥ probe)|
      ≤ 4 * (1 + chartFrobeniusSquare correction) + 8 * chartFrobeniusSquare skew := by
  have hcapNonneg := chartFrobeniusSquare_nonneg skew
  rw [dotProduct_chartCurvatureCore_mulVec hskew]
  have hcomm := abs_commutator_form_le_of_unit hcorrection hsymmetric hidempotent hunit
  have hskewImage := mulVec_dotProduct_self_le_chartFrobeniusSquare skew probe
  rw [hunit, mul_one] at hskewImage
  have hcurvOneSq : (probe ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ probe)))) ^ 2
      ≤ chartFrobeniusSquare skew ^ 2 := by
    have hcauchy := dotProduct_sq_le_mul probe (projection *ᵥ (skew *ᵥ (skew *ᵥ probe)))
    rw [hunit, one_mul] at hcauchy
    have hchain : (projection *ᵥ (skew *ᵥ (skew *ᵥ probe)))
          ⬝ᵥ (projection *ᵥ (skew *ᵥ (skew *ᵥ probe)))
        ≤ chartFrobeniusSquare skew * chartFrobeniusSquare skew :=
      le_trans (mulVec_dotProduct_self_le_of_symmetricIdempotent hsymmetric hidempotent _)
        (le_trans (mulVec_dotProduct_self_le_chartFrobeniusSquare skew _)
          (mul_le_mul_of_nonneg_left hskewImage hcapNonneg))
    nlinarith
  have hcurvOne := abs_le_of_sq_le_sq_of_nonneg hcurvOneSq hcapNonneg
  have hcurvTwoLower : 0 ≤ (skew *ᵥ probe) ⬝ᵥ (projection *ᵥ (skew *ᵥ probe)) :=
    dotProduct_mulVec_nonneg_of_symmetricIdempotent hsymmetric hidempotent _
  have hcurvTwoUpper : (skew *ᵥ probe) ⬝ᵥ (projection *ᵥ (skew *ᵥ probe))
      ≤ chartFrobeniusSquare skew :=
    le_trans (dotProduct_mulVec_le_self_of_symmetricIdempotent hsymmetric hidempotent _)
      hskewImage
  rw [abs_le] at hcomm hcurvOne ⊢
  constructor <;> linarith [hcomm.1, hcomm.2, hcurvOne.1, hcurvOne.2]

/-- **THE UNIT WEIGHT SUM IS CAPPED BY THE DIRECTION CAP.** -/
theorem abs_sum_direction_mul_sq_le_of_unit (direction : Fin size → ℝ) {probe : Fin size → ℝ}
    (hunit : probe ⬝ᵥ probe = 1) :
    |∑ atomIndex : Fin size, direction atomIndex * probe atomIndex ^ 2|
      ≤ chartWeightCap direction := by
  have hsquares : ∑ atomIndex : Fin size, probe atomIndex ^ 2 = 1 := by
    rw [← dotProduct_self_eq_sum_sq, hunit]
  calc |∑ atomIndex : Fin size, direction atomIndex * probe atomIndex ^ 2|
      ≤ ∑ atomIndex : Fin size, |direction atomIndex * probe atomIndex ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ atomIndex : Fin size, chartWeightCap direction * probe atomIndex ^ 2 := by
        refine Finset.sum_le_sum fun atomIndex _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (probe atomIndex))]
        exact mul_le_mul_of_nonneg_right
          (abs_directionWeight_le_chartWeightCap direction atomIndex) (sq_nonneg _)
    _ = chartWeightCap direction := by rw [← Finset.mul_sum, hsquares, mul_one]

/-- **THE INACTIVE CAP**: one scalar that bounds the first-order drift of every unit
probe's gap form along the composed curve. -/
def chartInactiveCap (skew correction : Matrix (Fin size) (Fin size) ℝ)
    (weightDir weightCorr : Fin size → ℝ) : ℝ :=
  4 * (1 + chartFrobeniusSquare skew)
    + (4 * (1 + chartFrobeniusSquare correction) + 8 * chartFrobeniusSquare skew)
    + chartSecondOrderCap skew correction + chartWeightCap weightDir + chartWeightCap weightCorr

theorem chartInactiveCap_nonneg (skew correction : Matrix (Fin size) (Fin size) ℝ)
    (weightDir weightCorr : Fin size → ℝ) :
    0 ≤ chartInactiveCap skew correction weightDir weightCorr := by
  have hskew := chartFrobeniusSquare_nonneg skew
  have hcorr := chartFrobeniusSquare_nonneg correction
  have hcap := chartSecondOrderCap_nonneg skew correction
  have hdir := chartWeightCap_nonneg weightDir
  have hcorrCap := chartWeightCap_nonneg weightCorr
  rw [chartInactiveCap]
  linarith

/-- **A UNIT PROBE'S GAP FORM DRIFTS AT FIRST ORDER** along the composed curve, uniformly:
the drift is at most the step times the inactive cap. -/
theorem abs_chartSecondOrder_gap_form_sub_le_of_unit
    {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    {weight weightDir weightCorr : Fin size → ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    {step : ℝ} (hstep : |step| ≤ 1) {probe : Fin size → ℝ} (hunit : probe ⬝ᵥ probe = 1) :
    |probe ⬝ᵥ (chartStationaryGap (chartSecondOrderCurve step skew correction projection)
          (chartSecondOrderWeight step weight weightDir weightCorr) *ᵥ probe)
        - probe ⬝ᵥ (chartStationaryGap projection weight *ᵥ probe)|
      ≤ |step| * chartInactiveCap skew correction weightDir weightCorr := by
  have hstepAbs := abs_nonneg step
  have hcapNonneg := chartSecondOrderCap_nonneg skew correction
  have hexpansion := abs_chartSecondOrderCurve_form_sub_le hskew hcorrection hsymmetric
    hidempotent hstep probe
  rw [hunit, mul_one] at hexpansion
  have hcomm := abs_commutator_form_le_of_unit hskew hsymmetric hidempotent hunit
  have hcore := abs_chartCurvatureCore_form_le_of_unit hskew hcorrection hsymmetric hidempotent
    hunit
  have hdir := abs_sum_direction_mul_sq_le_of_unit weightDir hunit
  have hcorr := abs_sum_direction_mul_sq_le_of_unit weightCorr hunit
  have hweightSplit : ∑ atomIndex : Fin size,
      chartSecondOrderWeight step weight weightDir weightCorr atomIndex * probe atomIndex ^ 2
      = (∑ atomIndex : Fin size, weight atomIndex * probe atomIndex ^ 2)
        + step * ∑ atomIndex : Fin size, weightDir atomIndex * probe atomIndex ^ 2
        + step ^ 2 * ∑ atomIndex : Fin size, weightCorr atomIndex * probe atomIndex ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by rw [chartSecondOrderWeight]; ring
  rw [dotProduct_chartStationaryGap_mulVec_eq, dotProduct_chartStationaryGap_mulVec_eq,
    hweightSplit]
  have hsq : step ^ 2 ≤ |step| := by
    have hsqAbs : step ^ 2 = |step| * |step| := by rw [← sq_abs]; ring
    rw [hsqAbs]
    exact mul_le_of_le_one_right hstepAbs hstep
  have hcube : |step| ^ 3 ≤ |step| := by
    have hcubeEq : |step| ^ 3 = |step| * (|step| * |step|) := by ring
    rw [hcubeEq]
    refine mul_le_of_le_one_right hstepAbs ?_
    exact mul_le_one₀ hstep hstepAbs hstep
  have hslopeTerm : |2 * step * (probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe))|
      ≤ |step| * (4 * (1 + chartFrobeniusSquare skew)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hscaled := mul_le_mul_of_nonneg_left hcomm (by positivity : (0 : ℝ) ≤ 2 * |step|)
    linarith
  have hcoreTerm : |step ^ 2 * (probe ⬝ᵥ (chartCurvatureCore projection skew correction *ᵥ probe))|
      ≤ |step| * (4 * (1 + chartFrobeniusSquare correction) + 8 * chartFrobeniusSquare skew) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg step)]
    have hcoreNonneg : 0 ≤ 4 * (1 + chartFrobeniusSquare correction)
        + 8 * chartFrobeniusSquare skew := by
      have := chartFrobeniusSquare_nonneg skew
      have := chartFrobeniusSquare_nonneg correction
      linarith
    calc step ^ 2 * |probe ⬝ᵥ (chartCurvatureCore projection skew correction *ᵥ probe)|
        ≤ step ^ 2 * (4 * (1 + chartFrobeniusSquare correction) + 8 * chartFrobeniusSquare skew) :=
          mul_le_mul_of_nonneg_left hcore (sq_nonneg step)
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hcoreNonneg
  have hremainder : |probe ⬝ᵥ (chartSecondOrderCurve step skew correction projection *ᵥ probe)
        - (probe ⬝ᵥ (projection *ᵥ probe)
          + 2 * step * (probe ⬝ᵥ ((skew * projection - projection * skew) *ᵥ probe))
          + step ^ 2 * (probe ⬝ᵥ (chartCurvatureCore projection skew correction *ᵥ probe)))|
      ≤ |step| * chartSecondOrderCap skew correction := by
    refine le_trans hexpansion ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hcube hcapNonneg
  have hdirTerm : |step * ∑ atomIndex : Fin size, weightDir atomIndex * probe atomIndex ^ 2|
      ≤ |step| * chartWeightCap weightDir := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hdir hstepAbs
  have hcorrTerm : |step ^ 2 * ∑ atomIndex : Fin size, weightCorr atomIndex * probe atomIndex ^ 2|
      ≤ |step| * chartWeightCap weightCorr := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg step)]
    calc step ^ 2 * |∑ atomIndex : Fin size, weightCorr atomIndex * probe atomIndex ^ 2|
        ≤ step ^ 2 * chartWeightCap weightCorr :=
          mul_le_mul_of_nonneg_left hcorr (sq_nonneg step)
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (chartWeightCap_nonneg weightCorr)
  rw [chartInactiveCap]
  rw [abs_le] at hslopeTerm hcoreTerm hremainder hdirTerm hcorrTerm ⊢
  constructor <;> nlinarith [hslopeTerm.1, hslopeTerm.2, hcoreTerm.1, hcoreTerm.2, hremainder.1,
    hremainder.2, hdirTerm.1, hdirTerm.2, hcorrTerm.1, hcorrTerm.2]

/-! ## The active blocks -/

/-- **THE TAIL CAP OF AN ACTIVE BLOCK.**  What bounds the third-order tail of that block's
Rayleigh function. -/
def chartActiveTailCap (projection skew correction : Matrix (Fin size) (Fin size) ℝ)
    (weightDir weightCorr : Fin size → ℝ) (tightVec testVec : Fin size → ℝ) : ℝ :=
  |rayleighCoefficientThree (chartSlopeMatrix projection skew weightDir)
      (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec|
    + |rayleighCoefficientFour (chartCurvatureMatrix projection skew correction weightCorr) testVec|
    + chartSecondOrderCap skew correction * (2 * (tightVec ⬝ᵥ tightVec) + 2 * (testVec ⬝ᵥ testVec))

theorem chartActiveTailCap_nonneg (projection skew correction : Matrix (Fin size) (Fin size) ℝ)
    (weightDir weightCorr : Fin size → ℝ) (tightVec testVec : Fin size → ℝ) :
    0 ≤ chartActiveTailCap projection skew correction weightDir weightCorr tightVec testVec := by
  have hcap := chartSecondOrderCap_nonneg skew correction
  have htight := dotProduct_self_nonneg tightVec
  have htest := dotProduct_self_nonneg testVec
  rw [chartActiveTailCap]
  have := abs_nonneg (rayleighCoefficientThree (chartSlopeMatrix projection skew weightDir)
    (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec)
  have := abs_nonneg (rayleighCoefficientFour
    (chartCurvatureMatrix projection skew correction weightCorr) testVec)
  positivity

/-- The squared length of the moved test vector, for a step of size at most one. -/
theorem add_smul_dotProduct_self_le (tightVec testVec : Fin size → ℝ) {step : ℝ}
    (hstep : |step| ≤ 1) :
    (tightVec + step • testVec) ⬝ᵥ (tightVec + step • testVec)
      ≤ 2 * (tightVec ⬝ᵥ tightVec) + 2 * (testVec ⬝ᵥ testVec) := by
  have hpar := add_dotProduct_self_le_two_mul tightVec (step • testVec)
  have hscaled : (step • testVec) ⬝ᵥ (step • testVec) ≤ testVec ⬝ᵥ testVec := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two,
      ← sq_abs]
    have hsq : |step| ^ 2 ≤ 1 := by
      have := abs_nonneg step
      nlinarith
    exact mul_le_of_le_one_left (dotProduct_self_nonneg _) hsq
  linarith

/-- **THE RAYLEIGH FUNCTION OF AN ACTIVE BLOCK, BOUNDED ABOVE.**  With the zeroth and first
coefficients zero, the Rayleigh function of the moved test vector along the composed curve
is at most `s^2` times the second coefficient plus `|s|^3` times the tail cap. -/
theorem rayleigh_le_of_coefficients
    {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    {weight weightDir weightCorr : Fin size → ℝ} {value : ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    {step : ℝ} (hstep : |step| ≤ 1) {tightVec testVec : Fin size → ℝ}
    (hzero : rayleighCoefficientZero (chartShiftedGap projection weight value) tightVec = 0)
    (hone : rayleighCoefficientOne (chartShiftedGap projection weight value)
      (chartSlopeMatrix projection skew weightDir) tightVec testVec = 0) :
    (tightVec + step • testVec)
        ⬝ᵥ (chartStationaryGap (chartSecondOrderCurve step skew correction projection)
          (chartSecondOrderWeight step weight weightDir weightCorr)
            *ᵥ (tightVec + step • testVec))
        - value * ((tightVec + step • testVec) ⬝ᵥ (tightVec + step • testVec))
      ≤ step ^ 2 * rayleighCoefficientTwo (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir)
          (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec
        + |step| ^ 3
          * chartActiveTailCap projection skew correction weightDir weightCorr tightVec testVec := by
  have hmodel := rayleigh_sub_model_eq projection skew correction weight weightDir weightCorr value
    step (tightVec + step • testVec)
  have hexpand := rayleighPolynomial_expand (chartShiftedGap projection weight value)
    (chartSlopeMatrix projection skew weightDir)
    (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec step
  have hremainder := abs_chartSecondOrderCurve_form_sub_le hskew hcorrection hsymmetric
    hidempotent hstep (tightVec + step • testVec)
  have hlength := add_smul_dotProduct_self_le tightVec testVec hstep
  have hcapNonneg := chartSecondOrderCap_nonneg skew correction
  have hcubeNonneg : 0 ≤ |step| ^ 3 := pow_nonneg (abs_nonneg step) 3
  have hremainderScaled : chartSecondOrderCap skew correction * |step| ^ 3
        * ((tightVec + step • testVec) ⬝ᵥ (tightVec + step • testVec))
      ≤ |step| ^ 3 * (chartSecondOrderCap skew correction
          * (2 * (tightVec ⬝ᵥ tightVec) + 2 * (testVec ⬝ᵥ testVec))) := by
    have hscaled := mul_le_mul_of_nonneg_left hlength (mul_nonneg hcapNonneg hcubeNonneg)
    linarith
  have htail := abs_rayleighPolynomial_tail_le hstep
    (rayleighCoefficientZero (chartShiftedGap projection weight value) tightVec)
    (rayleighCoefficientOne (chartShiftedGap projection weight value)
      (chartSlopeMatrix projection skew weightDir) tightVec testVec)
    (rayleighCoefficientTwo (chartShiftedGap projection weight value)
      (chartSlopeMatrix projection skew weightDir)
      (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec)
    (rayleighCoefficientThree (chartSlopeMatrix projection skew weightDir)
      (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec)
    (rayleighCoefficientFour (chartCurvatureMatrix projection skew correction weightCorr) testVec)
  rw [hzero, hone] at hexpand htail
  rw [chartActiveTailCap]
  rw [abs_le] at hremainder htail
  nlinarith [hremainder.2, htail.2, hmodel, hexpand, hremainderScaled]

/-! ## The coefficients at a tight direction -/

theorem transpose_chartShiftedGap {projection : Matrix (Fin size) (Fin size) ℝ}
    (hsymmetric : projectionᵀ = projection) (weight : Fin size → ℝ) (value : ℝ) :
    (chartShiftedGap projection weight value)ᵀ = chartShiftedGap projection weight value := by
  rw [chartShiftedGap, Matrix.transpose_sub, chartStationaryGap_transpose hsymmetric,
    Matrix.transpose_smul, Matrix.transpose_one]

theorem transpose_chartSlopeMatrix {projection skew : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hsymmetric : projectionᵀ = projection) (weightDir : Fin size → ℝ) :
    (chartSlopeMatrix projection skew weightDir)ᵀ = chartSlopeMatrix projection skew weightDir := by
  rw [chartSlopeMatrix, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, hskew, hsymmetric, Matrix.diagonal_transpose,
    Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]

/-- **THE ZEROTH COEFFICIENT VANISHES AT A UNIT TIGHT DIRECTION.** -/
theorem rayleighCoefficientZero_eq_zero_of_isChartTightDirection
    {projection : Matrix (Fin size) (Fin size) ℝ} {weight : Fin size → ℝ} {value : ℝ}
    {chosenSubset : Finset (Fin size)} {tightVec : Fin size → ℝ}
    (htight : IsChartTightDirection projection weight value chosenSubset tightVec) :
    rayleighCoefficientZero (chartShiftedGap projection weight value) tightVec = 0 := by
  rw [rayleighCoefficientZero, chartShiftedGap, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_chartStationaryGap_mulVec_of_isChartTightVector
      (isChartTightVector_of_isChartTightDirection htight), htight.isUnit]
  ring

/-- **THE SHIFTED GAP KILLS A TIGHT DIRECTION ON ITS SUPPORT**, so the mixed form against
any vector supported on the block vanishes. -/
theorem dotProduct_chartShiftedGap_mulVec_eq_zero_of_support
    {projection : Matrix (Fin size) (Fin size) ℝ} {weight : Fin size → ℝ} {value : ℝ}
    {chosenSubset : Finset (Fin size)} {tightVec testVec : Fin size → ℝ}
    (htight : IsChartTightDirection projection weight value chosenSubset tightVec)
    (hsupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → testVec atomIndex = 0) :
    testVec ⬝ᵥ (chartShiftedGap projection weight value *ᵥ tightVec) = 0 := by
  have hentry : ∀ atomIndex : Fin size,
      testVec atomIndex * (chartShiftedGap projection weight value *ᵥ tightVec) atomIndex = 0 := by
    intro atomIndex
    by_cases hmem : atomIndex ∈ chosenSubset
    · have hcoord : (chartShiftedGap projection weight value *ᵥ tightVec) atomIndex = 0 := by
        rw [chartShiftedGap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, htight.isTight atomIndex hmem, sub_self]
      rw [hcoord, mul_zero]
    · rw [hsupport atomIndex hmem, zero_mul]
  rw [dotProduct]
  exact Finset.sum_eq_zero fun atomIndex _ => hentry atomIndex

/-- **THE FIRST COEFFICIENT IS THE SLOPE FORM** at a unit tight direction and a test
vector supported on the block. -/
theorem rayleighCoefficientOne_eq_of_isChartTightDirection
    {projection slope : Matrix (Fin size) (Fin size) ℝ} {weight : Fin size → ℝ} {value : ℝ}
    (hsymmetric : projectionᵀ = projection)
    {chosenSubset : Finset (Fin size)} {tightVec testVec : Fin size → ℝ}
    (htight : IsChartTightDirection projection weight value chosenSubset tightVec)
    (hsupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → testVec atomIndex = 0) :
    rayleighCoefficientOne (chartShiftedGap projection weight value) slope tightVec testVec
      = tightVec ⬝ᵥ (slope *ᵥ tightVec) := by
  rw [rayleighCoefficientOne, dotProduct_chartShiftedGap_mulVec_eq_zero_of_support htight hsupport,
    dotProduct_mulVec_comm_of_symmetric (transpose_chartShiftedGap hsymmetric weight value)
      tightVec testVec,
    dotProduct_chartShiftedGap_mulVec_eq_zero_of_support htight hsupport]
  ring

/-- A step below a floor over one plus a cap spends less than the floor on the cap. -/
theorem mul_lt_of_le_div_add_one {step floorValue cap : ℝ} (hfloorPos : 0 < floorValue)
    (hcapNonneg : 0 ≤ cap) (_hstepNonneg : 0 ≤ step) (hstep : step ≤ floorValue / (cap + 1)) :
    step * cap < floorValue := by
  have hdenomPos : (0 : ℝ) < cap + 1 := by linarith
  have hscaled : step * cap ≤ floorValue / (cap + 1) * cap :=
    mul_le_mul_of_nonneg_right hstep hcapNonneg
  have hspend : floorValue / (cap + 1) * cap < floorValue := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenomPos]
    nlinarith
  linarith

/-- **ONE ACTIVE BLOCK DESCENDS.**  With the zeroth and first coefficients zero, a
strictly negative second coefficient, and a positive step at most one and at most the
block's own threshold, the Rayleigh function of the moved test vector is strictly
negative. -/
theorem rayleigh_neg_of_step_le
    {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    {weight weightDir weightCorr : Fin size → ℝ} {value : ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    {step : ℝ} (hstepPos : 0 < step) (hstepLeOne : step ≤ 1) {tightVec testVec : Fin size → ℝ}
    (hzero : rayleighCoefficientZero (chartShiftedGap projection weight value) tightVec = 0)
    (hone : rayleighCoefficientOne (chartShiftedGap projection weight value)
      (chartSlopeMatrix projection skew weightDir) tightVec testVec = 0)
    (hneg : rayleighCoefficientTwo (chartShiftedGap projection weight value)
      (chartSlopeMatrix projection skew weightDir)
      (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec < 0)
    (hstep : step ≤ -rayleighCoefficientTwo (chartShiftedGap projection weight value)
        (chartSlopeMatrix projection skew weightDir)
        (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec
      / (chartActiveTailCap projection skew correction weightDir weightCorr tightVec testVec + 1)) :
    (tightVec + step • testVec)
        ⬝ᵥ (chartStationaryGap (chartSecondOrderCurve step skew correction projection)
          (chartSecondOrderWeight step weight weightDir weightCorr)
            *ᵥ (tightVec + step • testVec))
        - value * ((tightVec + step • testVec) ⬝ᵥ (tightVec + step • testVec)) < 0 := by
  have hstepAbs : |step| ≤ 1 := by rw [abs_of_pos hstepPos]; exact hstepLeOne
  have hbound := rayleigh_le_of_coefficients (weightCorr := weightCorr) hskew hcorrection
    hsymmetric hidempotent hstepAbs hzero hone
  rw [abs_of_pos hstepPos] at hbound
  have hspend := mul_lt_of_le_div_add_one (neg_pos.mpr hneg)
    (chartActiveTailCap_nonneg projection skew correction weightDir weightCorr tightVec testVec)
    hstepPos.le hstep
  have hinner : rayleighCoefficientTwo (chartShiftedGap projection weight value)
        (chartSlopeMatrix projection skew weightDir)
        (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec
      + step * chartActiveTailCap projection skew correction weightDir weightCorr tightVec testVec
      < 0 := by linarith
  have hproduct := mul_neg_of_pos_of_neg (pow_pos hstepPos 2) hinner
  nlinarith [hbound, hproduct]

/-! ## THE DESCENT LEMMA -/

/-- **THE SECOND-ORDER DESCENT LEMMA.**  At a chart point with strictly positive weights,
suppose every block is either carried by the active family or has a probe strictly below
the value, every active block carries a unit tight direction and a test vector supported
on it, the first Rayleigh coefficient vanishes at every active block, and the second one
is strictly negative there.  Then some positive step along the composed curve gives a
constraint point at which no block dominates at the value. -/
theorem exists_chartSecondOrderCurve_descent {rank : ℕ} {activeIndex : Type*}
    {projection skew correction : Matrix (Fin size) (Fin size) ℝ}
    {weight weightDir weightCorr : Fin size → ℝ} {value : ℝ}
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin size)}
    {tightDir testVec : activeIndex → (Fin size → ℝ)}
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    (hweightPos : ∀ atomIndex : Fin size, 0 < weight atomIndex)
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hdirSum : ∑ atomIndex : Fin size, weightDir atomIndex = 0)
    (hcorrSum : ∑ atomIndex : Fin size, weightCorr atomIndex = 0)
    (hinactive : IsChartInactiveStrict rank projection weight value activeSet activeSubset)
    (htight : ∀ activeLabel ∈ activeSet,
      IsChartTightDirection projection weight value (activeSubset activeLabel)
        (tightDir activeLabel))
    (hsupport : ∀ activeLabel ∈ activeSet, ∀ atomIndex : Fin size,
      atomIndex ∉ activeSubset activeLabel → testVec activeLabel atomIndex = 0)
    (hflat : ∀ activeLabel ∈ activeSet,
      tightDir activeLabel
        ⬝ᵥ (chartSlopeMatrix projection skew weightDir *ᵥ tightDir activeLabel) = 0)
    (hdescend : ∀ activeLabel ∈ activeSet,
      rayleighCoefficientTwo (chartShiftedGap projection weight value)
        (chartSlopeMatrix projection skew weightDir)
        (chartCurvatureMatrix projection skew correction weightCorr)
        (tightDir activeLabel) (testVec activeLabel) < 0) :
    ∃ step : ℝ, 0 < step
      ∧ (chartSecondOrderCurve step skew correction projection)ᵀ
          = chartSecondOrderCurve step skew correction projection
      ∧ chartSecondOrderCurve step skew correction projection
          * chartSecondOrderCurve step skew correction projection
          = chartSecondOrderCurve step skew correction projection
      ∧ Matrix.trace (chartSecondOrderCurve step skew correction projection)
          = Matrix.trace projection
      ∧ (∀ atomIndex : Fin size,
          0 < chartSecondOrderWeight step weight weightDir weightCorr atomIndex)
      ∧ (∑ atomIndex : Fin size, chartSecondOrderWeight step weight weightDir weightCorr atomIndex)
          = ∑ atomIndex : Fin size, weight atomIndex
      ∧ ¬ HasChartDominatingSubsetAtValue rank (chartSecondOrderCurve step skew correction projection)
            (chartSecondOrderWeight step weight weightDir weightCorr) value := by
  classical
  obtain ⟨activeFloor, hactiveFloorPos, hactiveFloor⟩ :=
    exists_pos_le_forall_mem activeSet
      (fun activeLabel =>
        -rayleighCoefficientTwo (chartShiftedGap projection weight value)
            (chartSlopeMatrix projection skew weightDir)
            (chartCurvatureMatrix projection skew correction weightCorr)
            (tightDir activeLabel) (testVec activeLabel)
          / (chartActiveTailCap projection skew correction weightDir weightCorr
              (tightDir activeLabel) (testVec activeLabel) + 1))
      (fun activeLabel hmem => by
        have hneg := hdescend activeLabel hmem
        have hcapNonneg := chartActiveTailCap_nonneg projection skew correction weightDir
          weightCorr (tightDir activeLabel) (testVec activeLabel)
        exact div_pos (neg_pos.mpr hneg) (by linarith))
  have hmarginExists : ∀ chosenSubset : Finset (Fin size), ∃ margin : ℝ, 0 < margin
      ∧ (chosenSubset.card = rank →
          (∃ activeLabel ∈ activeSet, activeSubset activeLabel = chosenSubset)
          ∨ ∃ probe : Fin size → ℝ, probe ⬝ᵥ probe = 1
              ∧ (∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → probe atomIndex = 0)
              ∧ probe ⬝ᵥ (chartStationaryGap projection weight *ᵥ probe) ≤ value - margin) := by
    intro chosenSubset
    by_cases hcard : chosenSubset.card = rank
    · rcases hinactive chosenSubset hcard with hactive | ⟨probe, hunit, hprobeSupport, hstrict⟩
      · exact ⟨1, one_pos, fun _ => Or.inl hactive⟩
      · exact ⟨value - probe ⬝ᵥ (chartStationaryGap projection weight *ᵥ probe), by linarith,
          fun _ => Or.inr ⟨probe, hunit, hprobeSupport, by linarith⟩⟩
    · exact ⟨1, one_pos, fun hcontradiction => absurd hcontradiction hcard⟩
  choose margin hmarginPos hmargin using hmarginExists
  obtain ⟨gapFloor, hgapFloorPos, hgapFloor⟩ :=
    exists_pos_le_forall_mem (Finset.powersetCard rank (Finset.univ : Finset (Fin size)))
      margin fun chosenSubset _ => hmarginPos chosenSubset
  obtain ⟨weightFloor, hweightFloorPos, hweightFloor⟩ :=
    exists_pos_le_forall_mem (Finset.univ : Finset (Fin size)) weight
      fun atomIndex _ => hweightPos atomIndex
  have hweightCapNonneg : 0 ≤ chartWeightCap weightDir + chartWeightCap weightCorr :=
    add_nonneg (chartWeightCap_nonneg weightDir) (chartWeightCap_nonneg weightCorr)
  have hinactiveCapNonneg := chartInactiveCap_nonneg skew correction weightDir weightCorr
  set step : ℝ := min 1 (min activeFloor
    (min (gapFloor / (chartInactiveCap skew correction weightDir weightCorr + 1))
      (weightFloor / (chartWeightCap weightDir + chartWeightCap weightCorr + 1)))) with hstepDef
  have hstepPos : 0 < step := by
    rw [hstepDef]
    exact lt_min one_pos (lt_min hactiveFloorPos
      (lt_min (div_pos hgapFloorPos (by linarith)) (div_pos hweightFloorPos (by linarith))))
  have hstepLeOne : step ≤ 1 := min_le_left _ _
  have hstepActive : step ≤ activeFloor := le_trans (min_le_right _ _) (min_le_left _ _)
  have hstepGap : step ≤ gapFloor / (chartInactiveCap skew correction weightDir weightCorr + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hstepWeight : step
      ≤ weightFloor / (chartWeightCap weightDir + chartWeightCap weightCorr + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hstepAbs : |step| = step := abs_of_pos hstepPos
  have hstepAbsLe : |step| ≤ 1 := by rw [hstepAbs]; exact hstepLeOne
  refine ⟨step, hstepPos, transpose_chartSecondOrderCurve hsymmetric step skew correction,
    chartSecondOrderCurve_mul_self hskew hcorrection hidempotent step,
    trace_chartSecondOrderCurve hskew hcorrection step projection, ?_,
    sum_chartSecondOrderWeight_eq hdirSum hcorrSum step weight, ?_⟩
  · intro atomIndex
    refine pos_chartSecondOrderWeight hstepAbsLe atomIndex ?_
    rw [hstepAbs]
    have hfloor := hweightFloor atomIndex (Finset.mem_univ _)
    have hspend := mul_lt_of_le_div_add_one hweightFloorPos hweightCapNonneg hstepPos.le
      hstepWeight
    linarith
  · rintro ⟨chosenSubset, hcard, hdominates⟩
    rcases hmargin chosenSubset hcard with
      ⟨activeLabel, hmem, hsubsetEq⟩ | ⟨probe, hunit, hprobeSupport, hlow⟩
    · have htightDir := htight activeLabel hmem
      have hzero := rayleighCoefficientZero_eq_zero_of_isChartTightDirection htightDir
      have hone := rayleighCoefficientOne_eq_of_isChartTightDirection
        (slope := chartSlopeMatrix projection skew weightDir) hsymmetric htightDir
        (hsupport activeLabel hmem)
      rw [hflat activeLabel hmem] at hone
      have hfloor := hactiveFloor activeLabel hmem
      have hneg := rayleigh_neg_of_step_le hskew hcorrection hsymmetric hidempotent hstepPos
        hstepLeOne hzero hone (hdescend activeLabel hmem) (le_trans hstepActive hfloor)
      have hmovedSupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset →
          (tightDir activeLabel + step • testVec activeLabel) atomIndex = 0 := by
        intro atomIndex hnotMem
        rw [← hsubsetEq] at hnotMem
        rw [Pi.add_apply, Pi.smul_apply, htightDir.hasSupport atomIndex hnotMem,
          hsupport activeLabel hmem atomIndex hnotMem, smul_zero, add_zero]
      have hdominated := hdominates _ hmovedSupport
      linarith
    · have hmarginBound := hgapFloor chosenSubset
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)
      have hdrift := abs_chartSecondOrder_gap_form_sub_le_of_unit (weight := weight)
        (weightDir := weightDir) (weightCorr := weightCorr) hskew hcorrection hsymmetric
        hidempotent hstepAbsLe hunit
      rw [hstepAbs] at hdrift
      have hspend := mul_lt_of_le_div_add_one hgapFloorPos hinactiveCapNonneg hstepPos.le hstepGap
      have hstrict : probe ⬝ᵥ (chartStationaryGap (chartSecondOrderCurve step skew correction
          projection) (chartSecondOrderWeight step weight weightDir weightCorr) *ᵥ probe)
          < value := by
        rw [abs_le] at hdrift
        linarith [hdrift.2]
      exact not_chartBlockDominatesAtValue_of_probe hunit hprobeSupport hstrict hdominates

/-! ## The certificate and the reduction at `(6,3)` -/

/-- **A SECOND-ORDER DESCENT CERTIFICATE AT A CRUX.**  A skew direction, a skew
correction, a weight direction and a weight correction inside the simplex, and at every
argmax triple a unit tight direction and a test vector supported on the triple, such that
the first Rayleigh coefficient vanishes and the second one is strictly negative at every
argmax triple.  The curve it names moves EVERY argmax triple strictly below the value. -/
structure SecondOrderDescentCertificate (crux : SixThreeCrux) where
  /-- The skew generator of the direction. -/
  skew : Matrix (Fin 6) (Fin 6) ℝ
  skew_isSkew : skewᵀ = -skew
  /-- The skew generator of the second-order correction. -/
  correction : Matrix (Fin 6) (Fin 6) ℝ
  correction_isSkew : correctionᵀ = -correction
  /-- The weight direction, tangent to the simplex. -/
  weightDir : Fin 6 → ℝ
  weightDir_sum_zero : ∑ atomIndex : Fin 6, weightDir atomIndex = 0
  /-- The second-order weight correction, tangent to the simplex. -/
  weightCorr : Fin 6 → ℝ
  weightCorr_sum_zero : ∑ atomIndex : Fin 6, weightCorr atomIndex = 0
  /-- One unit tight direction at each argmax triple. -/
  tightDir : Finset (Fin 6) → (Fin 6 → ℝ)
  tightDir_isTight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    IsChartTightDirection (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      triple (tightDir triple)
  /-- One test vector at each argmax triple, supported on the triple. -/
  testVec : Finset (Fin 6) → (Fin 6 → ℝ)
  testVec_hasSupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0
  /-- The first Rayleigh coefficient vanishes at every argmax triple. -/
  isFlat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    tightDir triple
      ⬝ᵥ (chartSlopeMatrix (chartPointOfDesign crux.design).chart skew weightDir
        *ᵥ tightDir triple) = 0
  /-- The second Rayleigh coefficient is strictly negative at every argmax triple. -/
  descends : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    rayleighCoefficientTwo
      (chartShiftedGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design)))
      (chartSlopeMatrix (chartPointOfDesign crux.design).chart skew weightDir)
      (chartCurvatureMatrix (chartPointOfDesign crux.design).chart skew correction weightCorr)
      (tightDir triple) (testVec triple) < 0

/-- **A CRUX WITH A CERTIFICATE IS A CONTRADICTION.**  The descent lemma gives a moved
constraint point with no block at the value, and the kernel weld
`Gtz.hasChartDominatingSubsetAtValue_of_isMin` says global minimality gives one. -/
theorem SixThreeCrux.false_of_secondOrderDescentCertificate (crux : SixThreeCrux)
    (cert : SecondOrderDescentCertificate crux) : False := by
  obtain ⟨step, -, hsymmetric, hidempotent, htrace, hweightPos, hweightSum, hnoDominator⟩ :=
    exists_chartSecondOrderCurve_descent (rank := 3)
      (activeSubset := (id : Finset (Fin 6) → Finset (Fin 6)))
      (chartPointOfDesign crux.design).isSymmetric (chartPointOfDesign crux.design).isIdempotent
      crux.weight_pos cert.skew_isSkew cert.correction_isSkew cert.weightDir_sum_zero
      cert.weightCorr_sum_zero
      (isChartInactiveStrict_chartArgmaxFamily (chartPointOfDesign crux.design))
      cert.tightDir_isTight cert.testVec_hasSupport cert.isFlat cert.descends
  exact hnoDominator (hasChartDominatingSubsetAtValue_of_isMin (chartPointOfDesign crux.design)
    crux.isChartMinimiser _ _ hsymmetric hidempotent htrace hweightPos hweightSum)

/-- **THE LAW.**  Every crux carries a second-order descent certificate. -/
def SecondOrderDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux, Nonempty (SecondOrderDescentCertificate crux)

/-- **THE REDUCTION.**  The law empties the crux cell, and an empty crux cell is
`Gtz.GtzWeighted 6 3`. -/
theorem gtzWeighted_six_three_of_secondOrderDescentLaw (hlaw : SecondOrderDescentLawSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_isEmpty_sixThreeCrux
    ⟨fun crux => (hlaw crux).elim crux.false_of_secondOrderDescentCertificate⟩

/-- The target gives the law, because the target leaves no crux. -/
theorem secondOrderDescentLawSixThree_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    SecondOrderDescentLawSixThree :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

/-- **THE LAW IS THE TARGET.** -/
theorem gtzWeighted_six_three_iff_secondOrderDescentLaw :
    GtzWeighted 6 3 ↔ SecondOrderDescentLawSixThree :=
  ⟨secondOrderDescentLawSixThree_of_gtzWeighted, gtzWeighted_six_three_of_secondOrderDescentLaw⟩

/-! ## The corollary with no second-order correction -/

/-- **THE STRAIGHT LAW.**  The certificate with zero correction and zero weight
correction: a skew direction, a weight direction, and at every argmax triple a unit tight
direction and a test vector, with a vanishing first coefficient and a strictly negative
second coefficient against the straight curvature matrix. -/
def StraightSecondOrderDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ)
      (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
      skewᵀ = -skew
      ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          IsChartTightDirection (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          tightDir triple
            ⬝ᵥ (chartSlopeMatrix (chartPointOfDesign crux.design).chart skew weightDir
              *ᵥ tightDir triple) = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          rayleighCoefficientTwo
            (chartShiftedGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight
              (chartObjective (chartPointOfDesign crux.design)))
            (chartSlopeMatrix (chartPointOfDesign crux.design).chart skew weightDir)
            (chartStraightCurvatureMatrix (chartPointOfDesign crux.design).chart skew)
            (tightDir triple) (testVec triple) < 0)

/-- The straight law gives the law: the zero correction is skew and sums to zero. -/
theorem secondOrderDescentLawSixThree_of_straight
    (hstraight : StraightSecondOrderDescentLawSixThree) : SecondOrderDescentLawSixThree := by
  intro crux
  obtain ⟨skew, weightDir, tightDir, testVec, hskew, hsum, htight, hsupport, hflat, hdescend⟩ :=
    hstraight crux
  refine ⟨⟨skew, hskew, 0, by rw [Matrix.transpose_zero, neg_zero], weightDir, hsum, 0, by simp,
    tightDir, htight, testVec, hsupport, hflat, fun triple hmem => ?_⟩⟩
  rw [chartCurvatureMatrix_zero_correction]
  exact hdescend triple hmem

/-- **THE REDUCTION WITHOUT A CORRECTION.** -/
theorem gtzWeighted_six_three_of_straightSecondOrderDescentLaw
    (hstraight : StraightSecondOrderDescentLawSixThree) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_secondOrderDescentLaw
    (secondOrderDescentLawSixThree_of_straight hstraight)

/-! ## The normal test vector and the measured quantity

The second coefficient is a convex quadratic in the test vector when the shifted gap is
positive semidefinite on the block.  Its least value is at the test vector that solves the
normal equation of the block, and there it reads as the curvature form of the tight
direction minus the gap form of the normal vector.  With the exponential velocity `P1` and
the multiplier-free block `M_T` this is the measured `q_T`. -/

/-- **THE SECOND COEFFICIENT SPLITS AT A NORMAL VECTOR.**  Any test vector supported on the
block differs from the normal one by the gap form of the difference. -/
theorem rayleighCoefficientTwo_eq_add_of_normal {gap slope curvature : Matrix (Fin size) (Fin size) ℝ}
    (hgapSym : gapᵀ = gap) (hslopeSym : slopeᵀ = slope) {chosenSubset : Finset (Fin size)}
    {tightVec testVec normalVec : Fin size → ℝ}
    (htestSupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → testVec atomIndex = 0)
    (hnormalSupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → normalVec atomIndex = 0)
    (hnormal : ∀ atomIndex ∈ chosenSubset,
      (gap *ᵥ normalVec) atomIndex + (slope *ᵥ tightVec) atomIndex = 0) :
    rayleighCoefficientTwo gap slope curvature tightVec testVec
      = rayleighCoefficientTwo gap slope curvature tightVec normalVec
        + (testVec - normalVec) ⬝ᵥ (gap *ᵥ (testVec - normalVec)) := by
  have hkill : (testVec - normalVec) ⬝ᵥ (gap *ᵥ normalVec + slope *ᵥ tightVec) = 0 := by
    have hentry : ∀ atomIndex : Fin size,
        (testVec - normalVec) atomIndex * (gap *ᵥ normalVec + slope *ᵥ tightVec) atomIndex = 0 := by
      intro atomIndex
      by_cases hmem : atomIndex ∈ chosenSubset
      · rw [Pi.add_apply, hnormal atomIndex hmem, mul_zero]
      · rw [Pi.sub_apply, htestSupport atomIndex hmem, hnormalSupport atomIndex hmem, sub_zero,
          zero_mul]
    rw [dotProduct]
    exact Finset.sum_eq_zero fun atomIndex _ => hentry atomIndex
  have hcrossGap : testVec ⬝ᵥ (gap *ᵥ normalVec) = normalVec ⬝ᵥ (gap *ᵥ testVec) :=
    dotProduct_mulVec_comm_of_symmetric hgapSym _ _
  have hcrossSlope : tightVec ⬝ᵥ (slope *ᵥ testVec) = testVec ⬝ᵥ (slope *ᵥ tightVec) :=
    dotProduct_mulVec_comm_of_symmetric hslopeSym _ _
  have hcrossSlopeNormal : tightVec ⬝ᵥ (slope *ᵥ normalVec) = normalVec ⬝ᵥ (slope *ᵥ tightVec) :=
    dotProduct_mulVec_comm_of_symmetric hslopeSym _ _
  rw [dotProduct_add, sub_dotProduct, sub_dotProduct] at hkill
  simp only [rayleighCoefficientTwo, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [hcrossSlope, hcrossSlopeNormal]
  linear_combination 2 * hkill - hcrossGap

/-- **THE NORMAL VECTOR IS THE LEAST TEST VECTOR** when the gap is positive semidefinite on
the block. -/
theorem rayleighCoefficientTwo_normal_le {gap slope curvature : Matrix (Fin size) (Fin size) ℝ}
    (hgapSym : gapᵀ = gap) (hslopeSym : slopeᵀ = slope) {chosenSubset : Finset (Fin size)}
    (hposOnBlock : ∀ probe : Fin size → ℝ,
      (∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → probe atomIndex = 0) →
        0 ≤ probe ⬝ᵥ (gap *ᵥ probe))
    {tightVec testVec normalVec : Fin size → ℝ}
    (htestSupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → testVec atomIndex = 0)
    (hnormalSupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → normalVec atomIndex = 0)
    (hnormal : ∀ atomIndex ∈ chosenSubset,
      (gap *ᵥ normalVec) atomIndex + (slope *ᵥ tightVec) atomIndex = 0) :
    rayleighCoefficientTwo gap slope curvature tightVec normalVec
      ≤ rayleighCoefficientTwo gap slope curvature tightVec testVec := by
  rw [rayleighCoefficientTwo_eq_add_of_normal hgapSym hslopeSym htestSupport hnormalSupport
    hnormal]
  have hnonneg := hposOnBlock (testVec - normalVec) fun atomIndex hnotMem => by
    rw [Pi.sub_apply, htestSupport atomIndex hnotMem, hnormalSupport atomIndex hnotMem, sub_zero]
  linarith

/-- **THE SECOND COEFFICIENT AT THE NORMAL VECTOR IS THE MEASURED QUANTITY**: the curvature
form of the tight direction minus the gap form of the normal vector. -/
theorem rayleighCoefficientTwo_normal_eq {gap slope curvature : Matrix (Fin size) (Fin size) ℝ}
    (hslopeSym : slopeᵀ = slope) {chosenSubset : Finset (Fin size)}
    {tightVec normalVec : Fin size → ℝ}
    (hnormalSupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → normalVec atomIndex = 0)
    (hnormal : ∀ atomIndex ∈ chosenSubset,
      (gap *ᵥ normalVec) atomIndex + (slope *ᵥ tightVec) atomIndex = 0) :
    rayleighCoefficientTwo gap slope curvature tightVec normalVec
      = tightVec ⬝ᵥ (curvature *ᵥ tightVec) - normalVec ⬝ᵥ (gap *ᵥ normalVec) := by
  have hkill : normalVec ⬝ᵥ (gap *ᵥ normalVec + slope *ᵥ tightVec) = 0 := by
    have hentry : ∀ atomIndex : Fin size,
        normalVec atomIndex * (gap *ᵥ normalVec + slope *ᵥ tightVec) atomIndex = 0 := by
      intro atomIndex
      by_cases hmem : atomIndex ∈ chosenSubset
      · rw [Pi.add_apply, hnormal atomIndex hmem, mul_zero]
      · rw [hnormalSupport atomIndex hmem, zero_mul]
    rw [dotProduct]
    exact Finset.sum_eq_zero fun atomIndex _ => hentry atomIndex
  rw [dotProduct_add] at hkill
  rw [rayleighCoefficientTwo, dotProduct_mulVec_comm_of_symmetric hslopeSym tightVec normalVec]
  linarith

/-- **THE SHIFTED GAP OF A CRUX IS POSITIVE SEMIDEFINITE ON EVERY ARGMAX TRIPLE**, because
an argmax triple attains the value.  So the normal test vector is the least one there. -/
theorem SixThreeCrux.nonneg_chartShiftedGap_form_of_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {probe : Fin 6 → ℝ} (hsupport : ∀ atomIndex : Fin 6, atomIndex ∉ triple → probe atomIndex = 0) :
    0 ≤ probe ⬝ᵥ (chartShiftedGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
          *ᵥ probe) := by
  obtain ⟨hcard, hle⟩ := (mem_chartArgmaxFamily_iff _ triple).mp hmem
  have hdominates := chartBlockDominatesAtValue_of_le_chartBlockValue (chartPointOfDesign crux.design)
    hcard hle probe hsupport
  rw [chartShiftedGap, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  linarith

/-! ## The bridge to the kernel's tangent vocabulary -/

/-- **THE COMMUTATOR DIRECTION IS A CHART TANGENT.**  The velocity `2 [K, P]` of the Cayley
curve of a skew `K` has vanishing range block and vanishing kernel block, so it is a
`Gtz.IsChartTangent` direction together with any weight direction of sum zero. -/
theorem isChartTangent_commutator {projection skew : Matrix (Fin size) (Fin size) ℝ}
    (hskew : skewᵀ = -skew) (hsymmetric : projectionᵀ = projection)
    (hidempotent : projection * projection = projection) {weightDir : Fin size → ℝ}
    (hdirSum : ∑ atomIndex : Fin size, weightDir atomIndex = 0) :
    IsChartTangent projection ((2 : ℝ) • (skew * projection - projection * skew)) weightDir where
  isSymmetric := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      hskew, hsymmetric, Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]
  rangeBlock_eq_zero := by
    have hcore : projection * (skew * projection - projection * skew) * projection = 0 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (projection * skew) projection projection, hidempotent, sub_self]
    rw [Matrix.mul_smul, Matrix.smul_mul, hcore, smul_zero]
  kernelBlock_eq_zero := by
    have hkill : projection * (1 - projection) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hidempotent, sub_self]
    have hkillOther : (1 - projection) * projection = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hidempotent, sub_self]
    have hsplit : (1 - projection) * (skew * projection - projection * skew)
        = (1 - projection) * skew * projection - (1 - projection) * projection * skew := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hcore : (1 - projection) * (skew * projection - projection * skew) * (1 - projection)
        = 0 := by
      rw [hsplit, hkillOther, Matrix.zero_mul, sub_zero,
        Matrix.mul_assoc ((1 - projection) * skew) projection (1 - projection), hkill,
        Matrix.mul_zero]
    rw [Matrix.mul_smul, Matrix.smul_mul, hcore, smul_zero]
  weight_sum_zero := hdirSum

/-- **THE FLATNESS SLOT IS THE KERNEL'S TANGENT SLOPE.**  The slope form of the certificate
is `Gtz.chartTangentSlope` of the tight direction along the commutator direction. -/
theorem dotProduct_chartSlopeMatrix_mulVec_eq_chartTangentSlope
    (projection skew : Matrix (Fin size) (Fin size) ℝ) (weightDir : Fin size → ℝ)
    (tightVec : Fin size → ℝ) :
    tightVec ⬝ᵥ (chartSlopeMatrix projection skew weightDir *ᵥ tightVec)
      = chartTangentSlope tightVec ((2 : ℝ) • (skew * projection - projection * skew)) weightDir := by
  rw [chartTangentSlope, chartStationaryGap, chartSlopeMatrix]

/-- **THE STRAIGHT CURVATURE MATRIX IS FOUR TIMES THE EXPONENTIAL SECOND-ORDER TERM.**  With
`P2 = (K K P + P K K) / 2 - K P K` the second-order coefficient of `exp(s K) P exp(-s K)`,
the quadratic form of the straight curvature matrix is `4 ⟨y, P2 y⟩`, because the Cayley
curve of `K` runs at twice the exponential speed. -/
theorem dotProduct_chartStraightCurvatureMatrix_mulVec
    {projection skew : Matrix (Fin size) (Fin size) ℝ} (hskew : skewᵀ = -skew)
    (hsymmetric : projectionᵀ = projection) (tightVec : Fin size → ℝ) :
    tightVec ⬝ᵥ (chartStraightCurvatureMatrix projection skew *ᵥ tightVec)
      = 4 * (tightVec ⬝ᵥ (((2 : ℝ)⁻¹ • (skew * skew * projection + projection * skew * skew)
          - skew * projection * skew) *ᵥ tightVec)) := by
  have htranspose : (projection * skew * skew)ᵀ = skew * skew * projection := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hskew, hsymmetric, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
  have hadjoint := dotProduct_mulVec_transpose (projection * skew * skew) tightVec tightVec
  rw [htranspose] at hadjoint
  have hswap : tightVec ⬝ᵥ ((skew * skew * projection) *ᵥ tightVec)
      = tightVec ⬝ᵥ ((projection * skew * skew) *ᵥ tightVec) :=
    (dotProduct_comm tightVec ((skew * skew * projection) *ᵥ tightVec)).trans hadjoint
  simp only [chartStraightCurvatureMatrix, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [hswap]

/-! ## THE CRUDE CERTIFICATE: NO PSEUDO-INVERSE AND NO EIGENVALUE

The general certificate carries a free test vector at every active block.  The crude
certificate drops that field.  At a crux the chart matrix is an orthogonal projector, so
the kernel cap `Gtz.dotProduct_mulVec_le_self_of_symmetricIdempotent` reads `P <= 1`, and
the kernel window `Gtz.SixThreeCrux.value_add_weight_mem_unit_interval` gives
`0 <= v + t_c` at every atom.  The two together cap the shifted gap by the identity:

    `M = P - diag t - v <= 1 - diag (t + v) <= (1 - floor) 1`,   `floor = min_c (t_c + v)`.

Take the test vector `x_T = -u_T`, with `u_T` the restriction to the block of the slope
image of the tight direction.  The slope matrix is symmetric, so the second coefficient
reads

    `c2 = u_T . (M u_T) - 2 |u_T|^2 + <y_T, C y_T> <= <y_T, C y_T> - (1 + floor) |u_T|^2`.

One polynomial inequality at every active block, `<y_T, C y_T> < |u_T|^2`, then descends.
No pseudo-inverse, no eigenvalue, no adjustment matrix. -/

/-- **THE RESTRICTION OF A VECTOR TO A BLOCK**: the vector on the block, zero off it. -/
def chartBlockRestriction (subset : Finset (Fin size)) (vector : Fin size → ℝ) : Fin size → ℝ :=
  fun atomIndex => if atomIndex ∈ subset then vector atomIndex else 0

/-- The restriction vanishes off the block. -/
theorem chartBlockRestriction_eq_zero_of_not_mem (subset : Finset (Fin size))
    (vector : Fin size → ℝ) {atomIndex : Fin size} (hnotMem : atomIndex ∉ subset) :
    chartBlockRestriction subset vector atomIndex = 0 := by
  simp [chartBlockRestriction, hnotMem]

/-- **THE RESTRICTION READS THE BLOCK ENERGY.**  The pairing of the restriction with the
full vector is the sum of the squares over the block. -/
theorem dotProduct_chartBlockRestriction_eq_sum (subset : Finset (Fin size))
    (vector : Fin size → ℝ) :
    chartBlockRestriction subset vector ⬝ᵥ vector
      = ∑ atomIndex ∈ subset, vector atomIndex ^ 2 := by
  simp only [dotProduct, chartBlockRestriction, ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter, sq]

/-- The restriction is idempotent under the pairing: its own energy is the block energy. -/
theorem dotProduct_chartBlockRestriction_self (subset : Finset (Fin size))
    (vector : Fin size → ℝ) :
    chartBlockRestriction subset vector ⬝ᵥ chartBlockRestriction subset vector
      = chartBlockRestriction subset vector ⬝ᵥ vector := by
  simp only [dotProduct, chartBlockRestriction]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  by_cases hmem : atomIndex ∈ subset <;> simp [hmem]

/-- **THE LEVEL CAP.**  At a symmetric idempotent chart, with every shifted weight at
least a floor, the shifted gap is capped by `1 - floor` times the squared length.  This is
the matrix inequality `P - diag t - v <= (1 - floor) 1`, and it needs no eigenvalue: the
projector cap is the kernel lemma `Gtz.dotProduct_mulVec_le_self_of_symmetricIdempotent`. -/
theorem dotProduct_chartShiftedGap_mulVec_le_smul
    {projection : Matrix (Fin size) (Fin size) ℝ} {weight : Fin size → ℝ} {value levelFloor : ℝ}
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    (hlevel : ∀ atomIndex : Fin size, levelFloor ≤ value + weight atomIndex)
    (probe : Fin size → ℝ) :
    probe ⬝ᵥ (chartShiftedGap projection weight value *ᵥ probe)
      ≤ (1 - levelFloor) * (probe ⬝ᵥ probe) := by
  have hgap := dotProduct_chartStationaryGap_mulVec_eq projection weight probe
  have hshift : probe ⬝ᵥ (chartShiftedGap projection weight value *ᵥ probe)
      = probe ⬝ᵥ (chartStationaryGap projection weight *ᵥ probe)
        - value * (probe ⬝ᵥ probe) := by
    rw [chartShiftedGap, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hsplit : ∑ atomIndex : Fin size,
        (value + weight atomIndex - levelFloor) * probe atomIndex ^ 2
      = (value - levelFloor) * (probe ⬝ᵥ probe)
        + ∑ atomIndex : Fin size, weight atomIndex * probe atomIndex ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    ring
  have hsum : 0 ≤ ∑ atomIndex : Fin size,
      (value + weight atomIndex - levelFloor) * probe atomIndex ^ 2 :=
    Finset.sum_nonneg fun atomIndex _ =>
      mul_nonneg (by linarith [hlevel atomIndex]) (sq_nonneg _)
  have hcap := dotProduct_mulVec_le_self_of_symmetricIdempotent hsymmetric hidempotent probe
  linarith [hgap, hshift, hsplit, hsum, hcap]

/-- **THE CRUDE SECOND COEFFICIENT BOUND.**  With the test vector the negated restriction
of the slope image, the second Rayleigh coefficient is at most the curvature form of the
tight direction minus `1 + floor` times the block energy of that slope image. -/
theorem rayleighCoefficientTwo_le_of_chartBlockRestriction
    {projection : Matrix (Fin size) (Fin size) ℝ} {weight : Fin size → ℝ} {value levelFloor : ℝ}
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    (hlevel : ∀ atomIndex : Fin size, levelFloor ≤ value + weight atomIndex)
    {slope : Matrix (Fin size) (Fin size) ℝ} (hslope : slopeᵀ = slope)
    (curvature : Matrix (Fin size) (Fin size) ℝ) (subset : Finset (Fin size))
    (tightVec : Fin size → ℝ) :
    rayleighCoefficientTwo (chartShiftedGap projection weight value) slope curvature tightVec
        (-chartBlockRestriction subset (slope *ᵥ tightVec))
      ≤ tightVec ⬝ᵥ (curvature *ᵥ tightVec)
        - (1 + levelFloor)
          * ∑ atomIndex ∈ subset, ((slope *ᵥ tightVec) atomIndex) ^ 2 := by
  have henergy := dotProduct_chartBlockRestriction_eq_sum subset (slope *ᵥ tightVec)
  have hself := dotProduct_chartBlockRestriction_self subset (slope *ᵥ tightVec)
  have hgapTerm : (-chartBlockRestriction subset (slope *ᵥ tightVec))
        ⬝ᵥ (chartShiftedGap projection weight value
          *ᵥ (-chartBlockRestriction subset (slope *ᵥ tightVec)))
      ≤ (1 - levelFloor) * ∑ atomIndex ∈ subset, ((slope *ᵥ tightVec) atomIndex) ^ 2 := by
    have hbound := dotProduct_chartShiftedGap_mulVec_le_smul hsymmetric hidempotent hlevel
      (chartBlockRestriction subset (slope *ᵥ tightVec))
    rw [hself, henergy] at hbound
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    exact hbound
  have hcrossOne : (-chartBlockRestriction subset (slope *ᵥ tightVec)) ⬝ᵥ (slope *ᵥ tightVec)
      = -∑ atomIndex ∈ subset, ((slope *ᵥ tightVec) atomIndex) ^ 2 := by
    rw [neg_dotProduct, henergy]
  have hcrossTwo : tightVec ⬝ᵥ (slope *ᵥ (-chartBlockRestriction subset (slope *ᵥ tightVec)))
      = -∑ atomIndex ∈ subset, ((slope *ᵥ tightVec) atomIndex) ^ 2 := by
    have hadjoint := dotProduct_mulVec_transpose slope tightVec
      (-chartBlockRestriction subset (slope *ᵥ tightVec))
    rw [hslope] at hadjoint
    rw [← hadjoint, dotProduct_comm, hcrossOne]
  rw [rayleighCoefficientTwo, hcrossOne, hcrossTwo]
  linarith [hgapTerm]

/-- **THE CRUDE CERTIFICATE AT A CRUX.**  A skew generator, a weight direction tangent to
the simplex, a unit tight direction at every argmax triple, the criticality of the first
coefficient, and one polynomial inequality: the straight curvature form of the tight
direction is strictly below the block energy of its slope image. -/
structure CrudeDescentCertificate (crux : SixThreeCrux) where
  /-- The skew generator of the direction. -/
  skew : Matrix (Fin 6) (Fin 6) ℝ
  skew_isSkew : skewᵀ = -skew
  /-- The weight direction, tangent to the simplex. -/
  weightDir : Fin 6 → ℝ
  weightDir_sum_zero : ∑ atomIndex : Fin 6, weightDir atomIndex = 0
  /-- One unit tight direction at each argmax triple. -/
  tightDir : Finset (Fin 6) → (Fin 6 → ℝ)
  tightDir_isTight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    IsChartTightDirection (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      triple (tightDir triple)
  /-- The criticality of the block: the first Rayleigh coefficient vanishes. -/
  isFlat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    tightDir triple
      ⬝ᵥ (chartSlopeMatrix (chartPointOfDesign crux.design).chart skew weightDir
        *ᵥ tightDir triple) = 0
  /-- The polynomial descent inequality at every argmax triple. -/
  descends : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    tightDir triple
        ⬝ᵥ (chartStraightCurvatureMatrix (chartPointOfDesign crux.design).chart skew
          *ᵥ tightDir triple)
      < ∑ atomIndex ∈ triple,
          ((chartSlopeMatrix (chartPointOfDesign crux.design).chart skew weightDir
            *ᵥ tightDir triple) atomIndex) ^ 2

/-- **THE LEVEL CAP AT A CRUX.**  The shifted gap of a crux is capped by the identity,
because the chart is an orthogonal projector and the kernel window gives `0 <= v + t_c`
at every atom. -/
theorem SixThreeCrux.dotProduct_chartShiftedGap_mulVec_le_self (crux : SixThreeCrux)
    (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (chartShiftedGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) *ᵥ probe)
      ≤ probe ⬝ᵥ probe := by
  have hbound := dotProduct_chartShiftedGap_mulVec_le_smul
    (chartPointOfDesign crux.design).isSymmetric (chartPointOfDesign crux.design).isIdempotent
    (levelFloor := 0)
    (fun atomIndex => (crux.value_add_weight_mem_unit_interval atomIndex).1) probe
  rw [sub_zero, one_mul] at hbound
  exact hbound

/-- **THE CRUDE CERTIFICATE IS A CERTIFICATE.**  The test vector is the negated
restriction of the slope image to the block, the correction and the weight correction are
zero, and the level cap turns the polynomial inequality into a strictly negative second
coefficient. -/
noncomputable def SecondOrderDescentCertificate.ofCrude {crux : SixThreeCrux}
    (cert : CrudeDescentCertificate crux) : SecondOrderDescentCertificate crux where
  skew := cert.skew
  skew_isSkew := cert.skew_isSkew
  correction := 0
  correction_isSkew := by rw [Matrix.transpose_zero, neg_zero]
  weightDir := cert.weightDir
  weightDir_sum_zero := cert.weightDir_sum_zero
  weightCorr := 0
  weightCorr_sum_zero := by simp
  tightDir := cert.tightDir
  tightDir_isTight := cert.tightDir_isTight
  testVec := fun triple =>
    -chartBlockRestriction triple
      (chartSlopeMatrix (chartPointOfDesign crux.design).chart cert.skew cert.weightDir
        *ᵥ cert.tightDir triple)
  testVec_hasSupport := by
    intro triple _ atomIndex hnotMem
    rw [Pi.neg_apply, chartBlockRestriction_eq_zero_of_not_mem _ _ hnotMem, neg_zero]
  isFlat := cert.isFlat
  descends := by
    intro triple hmem
    rw [chartCurvatureMatrix_zero_correction]
    have hbound := rayleighCoefficientTwo_le_of_chartBlockRestriction
      (chartPointOfDesign crux.design).isSymmetric (chartPointOfDesign crux.design).isIdempotent
      (levelFloor := 0)
      (fun atomIndex => (crux.value_add_weight_mem_unit_interval atomIndex).1)
      (transpose_chartSlopeMatrix cert.skew_isSkew (chartPointOfDesign crux.design).isSymmetric
        cert.weightDir)
      (chartStraightCurvatureMatrix (chartPointOfDesign crux.design).chart cert.skew) triple
      (cert.tightDir triple)
    rw [add_zero, one_mul] at hbound
    linarith [cert.descends triple hmem]

/-- **A CRUX WITH A CRUDE CERTIFICATE IS A CONTRADICTION.** -/
theorem SixThreeCrux.false_of_crudeDescentCertificate (crux : SixThreeCrux)
    (cert : CrudeDescentCertificate crux) : False :=
  crux.false_of_secondOrderDescentCertificate (SecondOrderDescentCertificate.ofCrude cert)

/-- **THE CRUDE LAW.**  Every crux carries a crude descent certificate. -/
def CrudeDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux, Nonempty (CrudeDescentCertificate crux)

/-- **THE HEADLINE REDUCTION.**  The crude law empties the crux cell, and an empty crux
cell is `Gtz.GtzWeighted 6 3`.  The law has no pseudo-inverse and no eigenvalue in it: at
every argmax triple it is one polynomial inequality in the chart, the weight, the skew
generator, the weight direction, and the tight direction. -/
theorem gtzWeighted_six_three_of_crudeDescentLaw (hlaw : CrudeDescentLawSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_isEmpty_sixThreeCrux
    ⟨fun crux => (hlaw crux).elim crux.false_of_crudeDescentCertificate⟩

/-- The crude law follows from the target, because the target leaves no crux. -/
theorem crudeDescentLawSixThree_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    CrudeDescentLawSixThree :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

/-- **THE CRUDE LAW IS THE TARGET.** -/
theorem gtzWeighted_six_three_iff_crudeDescentLaw :
    GtzWeighted 6 3 ↔ CrudeDescentLawSixThree :=
  ⟨crudeDescentLawSixThree_of_gtzWeighted, gtzWeighted_six_three_of_crudeDescentLaw⟩

/-! ## THE AVERAGE LAW: ONE SCALAR INEQUALITY INSTEAD OF TWENTY

The second-order correction enters the coefficient of a block through ONE functional, and
it is the same functional that the first order uses:

    `chartCurvatureMatrix P K K2 dtt = chartStraightCurvatureMatrix P K + chartSlopeMatrix P K2 dtt`.

So the correction shifts the vector of block coefficients by `Phi(K2, dtt)`, with
`Phi_T(X, d) = 2 <y_T, [X, P] y_T> - <d, y_T^2>`.  Let `mu` be a stationarity multiplier
of the crux, which sums to one on the active family.  If the image of `Phi` covers the
orthogonal complement of `mu`, the shift makes every coefficient equal to the average
`c = sum_T mu_T q_T`.  Then ONE scalar inequality `c < 0` gives a certificate, and the
twenty block inequalities of the crude law collapse to it. -/

/-- **THE FLAT FUNCTIONAL** `Phi_T(X, d) = 2 <y, [X, P] y> - <d, y^2>`: the slope form of a
skew generator and a weight direction at a tight direction.  The first order uses it as
the criticality, and the second order uses it as the correction shift. -/
def chartFlatFunctional (projection skew : Matrix (Fin size) (Fin size) ℝ)
    (weightDir tightVec : Fin size → ℝ) : ℝ :=
  tightVec ⬝ᵥ (chartSlopeMatrix projection skew weightDir *ᵥ tightVec)

/-- **THE CURVATURE MATRIX SPLITS OFF ITS CORRECTION AS A SLOPE MATRIX.** -/
theorem chartCurvatureMatrix_eq_add (projection skew correction : Matrix (Fin size) (Fin size) ℝ)
    (weightCorr : Fin size → ℝ) :
    chartCurvatureMatrix projection skew correction weightCorr
      = chartStraightCurvatureMatrix projection skew
        + chartSlopeMatrix projection correction weightCorr := by
  rw [chartCurvatureMatrix, chartCurvatureCore, chartStraightCurvatureMatrix, chartSlopeMatrix]
  abel

/-- **THE CORRECTION SHIFTS THE SECOND COEFFICIENT BY THE FLAT FUNCTIONAL.** -/
theorem rayleighCoefficientTwo_correction_split
    (gap slope projection skew correction : Matrix (Fin size) (Fin size) ℝ)
    (weightCorr tightVec testVec : Fin size → ℝ) :
    rayleighCoefficientTwo gap slope (chartCurvatureMatrix projection skew correction weightCorr)
        tightVec testVec
      = rayleighCoefficientTwo gap slope (chartStraightCurvatureMatrix projection skew)
          tightVec testVec
        + chartFlatFunctional projection correction weightCorr tightVec := by
  rw [rayleighCoefficientTwo, rayleighCoefficientTwo, chartFlatFunctional,
    chartCurvatureMatrix_eq_add, Matrix.add_mulVec, dotProduct_add]
  ring

/-- **THE STRAIGHT SECOND COEFFICIENT** of one block at a chart point: the second Rayleigh
coefficient with no correction. -/
noncomputable def straightSecondCoefficient (point : ChartPoint 6 3)
    (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir tightVec testVec : Fin 6 → ℝ) : ℝ :=
  rayleighCoefficientTwo (chartShiftedGap point.chart point.weight (chartObjective point))
    (chartSlopeMatrix point.chart skew weightDir)
    (chartStraightCurvatureMatrix point.chart skew) tightVec testVec

/-- The corrected coefficient of a block is its straight coefficient plus the flat
functional of the correction pair. -/
theorem rayleighCoefficientTwo_eq_straight_add_flat (point : ChartPoint 6 3)
    (skew correction : Matrix (Fin 6) (Fin 6) ℝ)
    (weightDir weightCorr tightVec testVec : Fin 6 → ℝ) :
    rayleighCoefficientTwo (chartShiftedGap point.chart point.weight (chartObjective point))
        (chartSlopeMatrix point.chart skew weightDir)
        (chartCurvatureMatrix point.chart skew correction weightCorr) tightVec testVec
      = straightSecondCoefficient point skew weightDir tightVec testVec
        + chartFlatFunctional point.chart correction weightCorr tightVec := by
  rw [straightSecondCoefficient, rayleighCoefficientTwo_correction_split]

/-- **THE AVERAGE BUILDS THE CERTIFICATE.**  Take a critical direction, a multiplier that
sums to one on the active family, and a correction functional that reaches every target
orthogonal to the multiplier.  A strictly negative weighted average of the straight
coefficients then gives a second-order descent certificate, because the correction levels
every block coefficient at that average. -/
theorem nonempty_secondOrderDescentCertificate_of_neg_average (crux : SixThreeCrux)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew)
    {weightDir : Fin 6 → ℝ} (hdirSum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
        (tightDir triple) = 0)
    {multiplier : Finset (Fin 6) → ℝ}
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (honto : ∀ target : Finset (Fin 6) → ℝ,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * target triple = 0 →
      ∃ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
        correctionᵀ = -correction
          ∧ (∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
          ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart correction weightCorr
                (tightDir triple) = target triple)
    (hneg : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
          weightDir (tightDir triple) (testVec triple) < 0) :
    Nonempty (SecondOrderDescentCertificate crux) := by
  classical
  have hbalanced : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple
        * ((∑ other ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier other * straightSecondCoefficient (chartPointOfDesign crux.design) skew
                weightDir (tightDir other) (testVec other))
          - straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
              (tightDir triple) (testVec triple)) = 0 := by
    have hrewrite : ∀ triple : Finset (Fin 6),
        multiplier triple
          * ((∑ other ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                multiplier other * straightSecondCoefficient (chartPointOfDesign crux.design) skew
                  weightDir (tightDir other) (testVec other))
            - straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
                (tightDir triple) (testVec triple))
        = (∑ other ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier other * straightSecondCoefficient (chartPointOfDesign crux.design) skew
                weightDir (tightDir other) (testVec other)) * multiplier triple
          - multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
              weightDir (tightDir triple) (testVec triple) := by
      intro triple
      ring
    rw [Finset.sum_congr rfl fun triple _ => hrewrite triple, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hmulSum, mul_one, sub_self]
  obtain ⟨correction, weightCorr, hcorrSkew, hcorrSum, hphi⟩ := honto _ hbalanced
  refine ⟨⟨skew, hskew, correction, hcorrSkew, weightDir, hdirSum, weightCorr, hcorrSum,
    tightDir, htight, testVec, hsupport, hflat, fun triple hmem => ?_⟩⟩
  rw [rayleighCoefficientTwo_eq_straight_add_flat, hphi triple hmem]
  have hcancel : straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
        (tightDir triple) (testVec triple)
      + ((∑ other ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier other * straightSecondCoefficient (chartPointOfDesign crux.design) skew
              weightDir (tightDir other) (testVec other))
        - straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
            (tightDir triple) (testVec triple))
      = ∑ other ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier other * straightSecondCoefficient (chartPointOfDesign crux.design) skew
            weightDir (tightDir other) (testVec other) := by
    ring
  rw [hcancel]
  exact hneg

/-- **THE AVERAGE LAW.**  Every crux carries a critical direction, a multiplier of total
mass one, a correction functional onto the orthogonal complement of that multiplier, and a
strictly negative weighted average of the straight second coefficients. -/
def WeakSecondOrderDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ)
      (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      skewᵀ = -skew
      ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          IsChartTightDirection (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
            (tightDir triple) = 0)
      ∧ (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1)
      ∧ (∀ target : Finset (Fin 6) → ℝ,
          ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * target triple = 0 →
          ∃ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
            correctionᵀ = -correction
              ∧ (∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
              ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                  chartFlatFunctional (chartPointOfDesign crux.design).chart correction weightCorr
                    (tightDir triple) = target triple)
      ∧ (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
            weightDir (tightDir triple) (testVec triple) < 0)

/-- **THE REDUCTION TO ONE SCALAR INEQUALITY.** -/
theorem gtzWeighted_six_three_of_weakSecondOrderDescentLaw
    (hlaw : WeakSecondOrderDescentLawSixThree) : GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_isEmpty_sixThreeCrux ⟨fun crux => ?_⟩
  obtain ⟨skew, weightDir, tightDir, testVec, multiplier, hskew, hdirSum, htight, hsupport,
    hflat, hmulSum, honto, hneg⟩ := hlaw crux
  exact (nonempty_secondOrderDescentCertificate_of_neg_average crux hskew hdirSum htight
    hsupport hflat hmulSum honto hneg).elim crux.false_of_secondOrderDescentCertificate

/-- The target gives the average law, because the target leaves no crux. -/
theorem weakSecondOrderDescentLawSixThree_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    WeakSecondOrderDescentLawSixThree :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

/-- **THE AVERAGE LAW IS THE TARGET.** -/
theorem gtzWeighted_six_three_iff_weakSecondOrderDescentLaw :
    GtzWeighted 6 3 ↔ WeakSecondOrderDescentLawSixThree :=
  ⟨weakSecondOrderDescentLawSixThree_of_gtzWeighted, gtzWeighted_six_three_of_weakSecondOrderDescentLaw⟩

/-! ## THE CORRECTION IS FREE AT SIX ACTIVE BLOCKS

The weight half of the flat functional alone carries the shift.  Read it as a linear map
from the weight directions to the block energies:

    `chartAssemblyMap(d)_T = <d, y_T^2>`.

The kernel gives the two facts that make this map injective at a crux.  The assembly
diagonal `sum_T mu_T y_{T,c}^2 = 1/6` (`Gtz.SixThreeCrux.exists_multiplier_assembly_totalEigenSquareRow`)
turns a kernel vector into one of coordinate sum zero, and the flat-weight exclusion
(`Gtz.SixThreeCrux.eigenSquareRow_annihilator_eq_zero`) then makes it zero.  At exactly six
active blocks the source and the target both have dimension six, so the injective map is
onto, and the correction of the average law costs nothing.  The count floor
`Gtz.SixThreeCrux.six_le_card_chartArgmaxFamily` makes six the first case. -/

/-- The diagonal form reads the weighted squares. -/
theorem dotProduct_diagonal_mulVec_self (direction probe : Fin size → ℝ) :
    probe ⬝ᵥ (Matrix.diagonal direction *ᵥ probe)
      = ∑ atomIndex : Fin size, direction atomIndex * probe atomIndex ^ 2 := by
  have hkey := dotProduct_chartStationaryGap_mulVec_eq
    (0 : Matrix (Fin size) (Fin size) ℝ) direction probe
  rw [chartStationaryGap, zero_sub, Matrix.neg_mulVec, dotProduct_neg, Matrix.zero_mulVec,
    dotProduct_zero, zero_sub, neg_inj] at hkey
  exact hkey

/-- **THE FLAT FUNCTIONAL WITH NO SKEW PART** is the negated block energy of the weight
direction. -/
theorem chartFlatFunctional_zero_skew (projection : Matrix (Fin size) (Fin size) ℝ)
    (weightDir tightVec : Fin size → ℝ) :
    chartFlatFunctional projection 0 weightDir tightVec
      = -∑ atomIndex : Fin size, weightDir atomIndex * tightVec atomIndex ^ 2 := by
  rw [chartFlatFunctional, chartSlopeMatrix, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
    smul_zero, zero_sub, Matrix.neg_mulVec, dotProduct_neg, dotProduct_diagonal_mulVec_self]

/-- **THE ASSEMBLY MAP** of a family of tight directions: a weight direction maps to the
vector of its block energies. -/
noncomputable def chartAssemblyMap (family : Finset (Finset (Fin 6)))
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    (Fin 6 → ℝ) →ₗ[ℝ] ({triple : Finset (Fin 6) // triple ∈ family} → ℝ) where
  toFun := fun direction triple =>
    ∑ atomIndex : Fin 6, direction atomIndex * tightDir (triple : Finset (Fin 6)) atomIndex ^ 2
  map_add' := by
    intro first second
    funext triple
    simp only [Pi.add_apply, add_mul]
    exact Finset.sum_add_distrib
  map_smul' := by
    intro scalar direction
    funext triple
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-- The multiplier pairing of the block energies reads the coordinate sum. -/
theorem sum_multiplier_mul_blockEnergy_eq {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (direction : Fin 6 → ℝ) :
    ∑ triple ∈ family, multiplier triple
        * ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2
      = (6 : ℝ)⁻¹ * ∑ atomIndex : Fin 6, direction atomIndex := by
  have hswap : ∑ triple ∈ family, multiplier triple
        * ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2
      = ∑ atomIndex : Fin 6, direction atomIndex
          * ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun atomIndex _ =>
      Finset.sum_congr rfl fun triple _ => by ring
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun atomIndex _ => by rw [hassembly atomIndex]; ring

/-- **THE ASSEMBLY MAP IS INJECTIVE AT A CRUX.**  A kernel vector has block energies zero,
so the multiplier pairing gives coordinate sum zero, and the flat-weight exclusion then
makes the vector zero. -/
theorem chartAssemblyMap_injective {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ family, ∑ atomIndex : Fin 6,
        direction atomIndex * tightDir triple atomIndex ^ 2 = 0) → direction = 0) :
    Function.Injective (chartAssemblyMap family tightDir) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun direction hzero => ?_)
  have hrows : ∀ triple ∈ family, ∑ atomIndex : Fin 6,
      direction atomIndex * tightDir triple atomIndex ^ 2 = 0 := by
    intro triple hmem
    have hentry := congrFun hzero ⟨triple, hmem⟩
    simpa [chartAssemblyMap] using hentry
  refine hannihilator direction ?_ hrows
  have hpaired := sum_multiplier_mul_blockEnergy_eq hassembly direction
  rw [Finset.sum_eq_zero fun triple hmem => by rw [hrows triple hmem, mul_zero]] at hpaired
  have hinv : (6 : ℝ)⁻¹ ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hpaired.symm).resolve_left hinv

/-- **THE ASSEMBLY MAP IS ONTO AT SIX ACTIVE BLOCKS.**  Source and target both have
dimension six, and the map is injective. -/
theorem chartAssemblyMap_surjective {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (hcard : family.card = 6)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ family, ∑ atomIndex : Fin 6,
        direction atomIndex * tightDir triple atomIndex ^ 2 = 0) → direction = 0) :
    Function.Surjective (chartAssemblyMap family tightDir) := by
  have hsource : Module.finrank ℝ (Fin 6 → ℝ) = 6 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have htarget :
      Module.finrank ℝ ({triple : Finset (Fin 6) // triple ∈ family} → ℝ) = 6 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hsource, htarget])).mp (chartAssemblyMap_injective hassembly hannihilator)

/-- **THE CORRECTION IS FREE AT SIX ACTIVE BLOCKS.**  Every target orthogonal to the
multiplier is the flat functional of a weight correction of coordinate sum zero, with no
skew part at all. -/
theorem exists_correction_of_card_eq_six {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (hcard : family.card = 6)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ family, ∑ atomIndex : Fin 6,
        direction atomIndex * tightDir triple atomIndex ^ 2 = 0) → direction = 0)
    (projection : Matrix (Fin 6) (Fin 6) ℝ) (target : Finset (Fin 6) → ℝ)
    (hperp : ∑ triple ∈ family, multiplier triple * target triple = 0) :
    ∃ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
      correctionᵀ = -correction
        ∧ (∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
        ∧ ∀ triple ∈ family,
            chartFlatFunctional projection correction weightCorr (tightDir triple)
              = target triple := by
  obtain ⟨weightCorr, hmap⟩ := chartAssemblyMap_surjective hcard hassembly hannihilator
    (fun triple => -target (triple : Finset (Fin 6)))
  have hrows : ∀ triple ∈ family, ∑ atomIndex : Fin 6,
      weightCorr atomIndex * tightDir triple atomIndex ^ 2 = -target triple := by
    intro triple hmem
    have hentry := congrFun hmap ⟨triple, hmem⟩
    simpa [chartAssemblyMap] using hentry
  refine ⟨0, weightCorr, by rw [Matrix.transpose_zero, neg_zero], ?_, ?_⟩
  · have hpaired := sum_multiplier_mul_blockEnergy_eq hassembly weightCorr
    have hstep : ∑ triple ∈ family, multiplier triple
          * ∑ atomIndex : Fin 6, weightCorr atomIndex * tightDir triple atomIndex ^ 2
        = ∑ triple ∈ family, multiplier triple * -target triple :=
      Finset.sum_congr rfl fun triple hmem => by rw [hrows triple hmem]
    rw [hstep] at hpaired
    have hzeroSide : ∑ triple ∈ family, multiplier triple * -target triple = 0 := by
      have hcancel : (∑ triple ∈ family, multiplier triple * -target triple)
          + ∑ triple ∈ family, multiplier triple * target triple = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun triple _ => by ring
      linarith [hperp]
    rw [hzeroSide] at hpaired
    have hinv : (6 : ℝ)⁻¹ ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hpaired.symm).resolve_left hinv
  · intro triple hmem
    rw [chartFlatFunctional_zero_skew, hrows triple hmem, neg_neg]

/-- **THE AMBIENT SPREAD SQUARES TO THE EIGEN-SQUARE ROW.**  The kernel states the assembly
diagonal and the flat-weight exclusion through `Gtz.totalEigenSquareRow`, and the
certificate states them through the ambient tight directions.  The two agree. -/
theorem totalEigenSquareRow_eq_sq_ambientTightSelection
    (tightVec : Finset (Fin 6) → (Fin 3 → ℝ)) {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) (atomIndex : Fin 6) :
    totalEigenSquareRow tightVec selected atomIndex
      = ambientTightSelection tightVec selected atomIndex ^ 2 := by
  classical
  have hambient : ambientTightSelection tightVec selected
      = selectionInjection (selected.orderEmbOfFin hcard) *ᵥ tightVec selected := by
    rw [ambientTightSelection, dif_pos hcard]
  rw [totalEigenSquareRow_of_card tightVec hcard, hambient]
  simp only [eigenSquareRow]
  by_cases hmem : atomIndex ∈ selected
  · obtain ⟨blockIndex, hblock⟩ :
        ∃ blockIndex, selected.orderEmbOfFin hcard blockIndex = atomIndex := by
      have hrange : atomIndex ∈ Set.range (selected.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin selected hcard]
        exact hmem
      exact hrange
    subst hblock
    rw [selectionInjection_mulVec_apply (selected.orderEmbOfFin hcard).injective]
    rw [Finset.sum_eq_single blockIndex
      (fun other _ hother => if_neg fun heq =>
        hother ((selected.orderEmbOfFin hcard).injective heq))
      (fun hnot => absurd (Finset.mem_univ blockIndex) hnot)]
    rw [if_pos rfl]
  · have hmiss : ∀ blockIndex : Fin 3,
        selected.orderEmbOfFin hcard blockIndex ≠ atomIndex := by
      intro blockIndex hcollide
      refine hmem ?_
      have hrange : selected.orderEmbOfFin hcard blockIndex
          ∈ Set.range (selected.orderEmbOfFin hcard) := ⟨blockIndex, rfl⟩
      rw [Finset.range_orderEmbOfFin selected hcard] at hrange
      exact hcollide ▸ hrange
    rw [selectionInjection_mulVec_eq_zero_of_notMem _ _ hmiss,
      Finset.sum_eq_zero fun blockIndex _ => if_neg (hmiss blockIndex)]
    ring

/-- The multiplier of a constant assembly diagonal has total mass one, because every tight
direction is a unit vector. -/
theorem sum_multiplier_eq_one_of_assembly {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hunit : ∀ triple ∈ family, ∑ atomIndex : Fin 6, tightDir triple atomIndex ^ 2 = 1) :
    ∑ triple ∈ family, multiplier triple = 1 := by
  have htotal : ∑ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2
      = ∑ _atomIndex : Fin 6, (6 : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun atomIndex _ => hassembly atomIndex
  rw [Finset.sum_comm] at htotal
  have hleft : ∑ triple ∈ family, ∑ atomIndex : Fin 6,
      multiplier triple * tightDir triple atomIndex ^ 2
      = ∑ triple ∈ family, multiplier triple := by
    refine Finset.sum_congr rfl fun triple hmem => ?_
    rw [← Finset.mul_sum, hunit triple hmem, mul_one]
  rw [hleft] at htotal
  rw [htotal]
  simp

/-- **THE CRUX CARRIES A TIGHT SELECTION WITH A CONSTANT ASSEMBLY DIAGONAL AND NO
ANNIHILATOR.**  The block eigenvector family and the strong-stationarity multiplier are
kernel content, and so is the flat-weight exclusion. -/
theorem SixThreeCrux.exists_tightSelection_assembly_annihilator (crux : SixThreeCrux) :
    ∃ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
      ∧ (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) := by
  classical
  obtain ⟨tightVec, hunit, hEigen⟩ :=
    exists_unit_chartBlockEigenvectorFamily (chartPointOfDesign crux.design)
  obtain ⟨multiplier, hassembly⟩ :=
    crux.exists_multiplier_assembly_totalEigenSquareRow tightVec hunit hEigen
  refine ⟨ambientTightSelection tightVec, multiplier, fun triple hmem =>
    isChartTightDirection_ambientTightSelection crux tightVec hunit hEigen hmem, ?_, ?_⟩
  · intro atomIndex
    have hcast : (((6 : ℕ) : ℝ))⁻¹ = (6 : ℝ)⁻¹ := by norm_num
    rw [← hcast, ← hassembly atomIndex]
    refine Finset.sum_congr rfl fun triple hmem => ?_
    have hcard : triple.card = 3 :=
      ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
    rw [totalEigenSquareRow_eq_sq_ambientTightSelection tightVec hcard atomIndex]
  · intro direction hsum hrows
    refine crux.eigenSquareRow_annihilator_eq_zero tightVec hunit hEigen direction hsum ?_
    intro triple hmem
    have hcard : triple.card = 3 :=
      ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
    have hconvert : totalEigenSquareRow tightVec triple ⬝ᵥ direction
        = ∑ atomIndex : Fin 6,
            direction atomIndex * ambientTightSelection tightVec triple atomIndex ^ 2 := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun atomIndex _ => ?_
      rw [totalEigenSquareRow_eq_sq_ambientTightSelection tightVec hcard atomIndex]
      ring
    rw [hconvert]
    exact hrows triple hmem

/-- **THE COUNT-SIX STRATUM FALLS TO ONE SCALAR INEQUALITY.**  At exactly six active blocks
the correction is free, so a critical direction with a strictly negative weighted average
of the straight second coefficients contradicts the crux.  The average is taken against
the strong-stationarity multiplier of the kernel's own tight selection. -/
theorem SixThreeCrux.false_of_neg_average_of_card_eq_six (crux : SixThreeCrux)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (hdescent : ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ)
        (testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
        skewᵀ = -skew
          ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
                (tightDir triple) = 0)
          ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
                skew weightDir (tightDir triple) (testVec triple) < 0) :
    False := by
  classical
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  obtain ⟨skew, weightDir, testVec, hskew, hdirSum, hsupport, hflat, hneg⟩ :=
    hdescent tightDir multiplier htight hassembly
  have hunitSum : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex : Fin 6, tightDir triple atomIndex ^ 2 = 1 := by
    intro triple hmem
    have hunit := (htight triple hmem).isUnit
    rw [dotProduct] at hunit
    rw [← hunit]
    exact Finset.sum_congr rfl fun atomIndex _ => pow_two (tightDir triple atomIndex)
  have hmulSum := sum_multiplier_eq_one_of_assembly hassembly hunitSum
  exact (nonempty_secondOrderDescentCertificate_of_neg_average crux hskew hdirSum htight
    hsupport hflat hmulSum
    (fun target hperp => exists_correction_of_card_eq_six hcard hassembly hannihilator
      (chartPointOfDesign crux.design).chart target hperp) hneg).elim
    crux.false_of_secondOrderDescentCertificate

/-- **THE AVERAGE LAW AT SIX ACTIVE BLOCKS.**  At every crux and every tight selection with
a constant assembly diagonal there is a critical direction whose weighted average of the
straight second coefficients is strictly negative. -/
def AverageDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ)
        (testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
        skewᵀ = -skew
          ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
                (tightDir triple) = 0)
          ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
                skew weightDir (tightDir triple) (testVec triple) < 0

/-- **THE COUNT-SIX RUNG FROM THE AVERAGE LAW.**  The kernel floor
`Gtz.SixThreeCrux.six_le_card_chartArgmaxFamily` makes six the first case of the index
ladder, and the average law closes it. -/
theorem isSixThreeActiveCountExcluded_six_of_averageDescentLaw
    (hlaw : AverageDescentLawSixThree) : IsSixThreeActiveCountExcluded 6 :=
  fun crux hcount => crux.false_of_neg_average_of_card_eq_six hcount (hlaw crux)

/-- The target gives the average law at six, because the target leaves no crux. -/
theorem averageDescentLawSixThree_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    AverageDescentLawSixThree :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

end Gtz
