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
* `trace_transpose_mul_mul_le`, `le_trace_mul_mul_transpose`, `averageCurvature`,
  `averageConcavity`, `GapValueDescentLawSixThree`: **THE SPECTRAL GAP RUNG**, the
  sufficient condition that the measurement supports at every crux level.
* `trace_frameBlock_assembly_eq`, `trace_complementFrameBlock_assembly_eq`: **THE PINNED
  TRACES** of the two blocks of the assembly, `1/6 + v` and `5/6 - v`.
* `assembly_le_diagonal_mass`: **THE LOEWNER BOUND** `Xi <= diag(m)` by Cauchy-Schwarz on
  each triple.
* `assembly_le_three_smul_diagonal`, `assembly_le_half_smul_one`,
  `frameBlock_assembly_le_half`: **THE ASSEMBLY HALF, PROVED**.  The complement block of
  the assembly has top eigenvalue at most one half.
* `nonneg_frameBlock_assembly`: **THE FLOOR** `lambda_min(R) >= 0`, which the joint form
  leans on directly.
* `ConcavityTopEigenvalueHalf`, `spectralGapDescentLaw_of_concavityHalf`: **A SUFFICIENT
  CONDITION** for the joint form, and no more.  It is wasteful, and the header says why.
* `levelPseudoInverse`, `mulVec_levelPseudoInverse_mulVec`,
  `dotProduct_levelPseudoInverse_mulVec`: **THE CONCAVITY IN CLOSED FORM**, with no
  pseudo-inverse and no eigenvalue in the reading.
* `dotProduct_chartBlock_add_complementBlock_eq`: **THE PER-ATOM SPLIT** of the assembly
  diagonal between the two blocks.
* `sum_chartVelocityMatrix_atomMatrix_eq`, `sum_weightDirection_atomMatrix_eq`,
  `dotProduct_frameChartBlock_sq_eq`, `sum_traceCurvature_eq`: **THE AMBIENT TRACE IN CLOSED
  FORM**, with no projector and with no pseudo-inverse of the Gram matrix.
* `diagonal_commute_chartAssemblyMatrix`, `weightDir_eq_zero_of_assemblyConnected`,
  `weightDir_eq_zero_of_squares_span`: **THE WEIGHT BLOCK IS TRANSVERSE**.  A connected
  assembly graph kills a weight direction of zero concavity.
* `chartGramMatrix`, `sum_single_pairing_eq`, `sum_weightDirection_pairing_eq`,
  `sum_multiplier_chartGramMatrix_eq_zero`: **THE GRAM MATRIX IN CLOSED FORM**, and its
  annihilation of the multiplier vector.
* `chartGramMatrix_quadratic_eq_sum_squares`, `chartGramMatrix_mulVec_eq_zero_iff`,
  `assemblyUniqueUpToScale_iff_noChartBalancedRelation`: **THE KERNEL OF THE GRAM** is the
  commuting constant-diagonal assemblies, and uniqueness is the absence of a chart-balanced
  relation.  `rangeDescentLawSixThree_of_noChartBalancedRelation_of_averageDescentLaw`
  consumes the three.
* `TraceDescentLawSixThree`, `averageDescentLawSixThree_of_traceDescentLaw`,
  `isSixThreeActiveCountExcluded_six_of_traceDescentLaw`: **THE TRACE CERTIFICATE**, in the
  family form, which is the weaker hypothesis and the stronger theorem.
* `FlatCriticalDescentLawSixThree`, `averageDescentLawSixThree_of_flatCritical_of_highCount`,
  `exists_ne_zero_flatCritical`: **THE FLAT-CRITICAL LAW**, chart-only, the smallest open
  statement of the chain at counts six to nine, with the subspace nonzero by rank-nullity.
* `FlatCriticalTraceLawSixThree`, `flatCriticalDescentLawSixThree_of_traceLaw`: **THE
  FLAT-CRITICAL TRACE LAW**, in the family form, a sufficient condition for the flat-critical
  law.  Its unproved content is the `E_B` rows of the blocks.
* `DiagonalTestDescentLawSixThree`, `flatCriticalDescentLawSixThree_of_diagonalTest`,
  `averageStraightCoefficient_diagonalTest_eq`: **THE DIAGONAL TEST-VECTOR FORM**, a
  sufficient condition for the flat-critical law, with one six-by-six matrix as its content.
* `diagonalInducedSkew`, `averageStraightCoefficient_diagonalInduced_eq`,
  `diagonalInducedForm_nonneg`, `DiagonalPairLawSix`,
  `isSixThreeActiveCountExcluded_six_of_diagonalPairLaw`, `flatCriticalDescent_of_leakKernel`:
  **THE DIAGONAL-INDUCED IDENTITY** `- 4 h^T Q h` at the skew `K_h`, the nonnegative form `Q`,
  and the count-six pair law with its rung.
* `DiagonalTestAverageLawSixThree`, `averageDescentLawSixThree_of_diagonalTestAverage`,
  `averageStraightCoefficient_diagonalTestWeight_eq`: **THE UNIFIED DIAGONAL-TEST FORM** of
  the average law at every active count, with the collapse identity at a weight direction.
* `exists_chartFrames`, `chartStraightCurvatureMatrix_of_frames`,
  `averageCurvature_eq_trace_form`, `SpectralGapDescentLawSixThree`,
  `averageDescentLawSixThree_of_spectralGapDescentLaw`: **THE FACTORIZED FORM**, where the
  curvature cap is a theorem and the law is purely spectral.  `SpectralGapDescentLawSixThree`
  is **THE OPEN STATEMENT** of the chain at active count six.
* `sum_coeff_mul_chartFlatFunctional_eq`, `commute_of_annihilates`,
  `constant_diagonal_of_annihilates`, `exists_correction_of_assemblyUniqueUpToScale`,
  `isSixThreeActiveCountExcluded_seven_of_rangeDescentLaw`: **THE UNIQUENESS FORM** of the
  covering hypothesis, the weaker RANGE condition that the measurement supports, and the
  rungs at seven and eight active blocks.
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

## The covering hypothesis is the uniqueness of the assembly

A coefficient vector `c` annihilates the image of the flat functional exactly when its
assembly matrix `Xi_c = sum_T c_T y_T y_T^T` commutes with the chart and has a constant
diagonal.  The weight half of the functional reads the diagonal, and the skew half reads
the commutator, through `sum_coeff_mul_chartFlatFunctional_eq`.  The multiplier satisfies
the two conditions, so the covering holds exactly when no other coefficient vector does:

    the covering holds  iff  the assembly is unique up to scale.

`AssemblyUniqueUpToScale` is that Prop, and `exists_correction_of_assemblyUniqueUpToScale`
gives the covering from it.  A numeric fork then measured the cokernel over sixty data: it
has dimension two at ten of them and dimension four at one, at ten and at twelve active
blocks.  THE UNIQUENESS IS FALSE, and the covering is a sufficient condition only.

## The range condition is the operative form

The collapse never needed the covering.  It needs ONE target in the range of the first
order map: the gap between a strictly negative level and the straight coefficients.  The
same fork measured that weaker statement at every datum with a larger cokernel, and the
target is orthogonal to the whole cokernel to `1e-71` while the correction solves to
`8e-61`.  `RangeDescentLawSixThree` and `gtzWeighted_six_three_of_rangeDescentLaw` carry
this form, `rangeDescentLawSixThree_of_assemblyUnique_of_averageDescentLaw` gives it from
the covering, and `isSixThreeActiveCountExcluded_seven_of_rangeDescentLaw` with its
count-eight sibling names the two counts the honest calibration data occupy.  The count-six
rung needs neither, because at six blocks the weight half of the functional covers a
six-dimensional target on its own.

## The spectral gap rung

The averaged coefficient splits as `Q(d) = C(d) - N(d)`, a curvature part with no test
vector and a concavity part with no chart direction.  A numeric fork measured a ladder of
sufficient conditions for a negative average, and one rung survives at every datum with a
crux level: `lambda_N > lambda_max(Kb) - lambda_min(R)`.  The measurement gives 19 of 19 at
the honest window data and 55 of 58 at the large families, with the three failures at
levels outside the crux window.  `SpectralGapDescentLawSixThree` carries the rung in the frames of the chart
factorization, where the curvature cap is a theorem and the hypothesis is spectral.  It is
THE open statement of the chain at active count six.  It feeds the average law, hence the
count-six rung with no covering and the range law under the covering.  The traces are pinned: `tr R = 1/6 + v` and `tr Kb = 5/6 - v`, and the nine
eigenvalues of the curvature form are the differences `kb_i - r_j`.

## The split at one half is sufficient, and wasteful

The right side of the spectral law is at most the top eigenvalue of the complement block of
the assembly, because the chart block is positive semidefinite.  The law then splits into
two halves, and each half mentions ONE object.  The first half `lambda_max(K0^T Xi K0) <=
1/2` is a THEOREM, `frameBlock_assembly_le_half`.  The second half `lambda_max(N on S) >
1/2` holds at 23 of 23 data inside the crux window with margin at least `0.1088`, and at 74
of 77 data overall.

The split is WASTEFUL, and that is why it is not the statement of the chain.  The true
requirement `lambda_max(Kb) - lambda_min(R)` lies in `[0.235702, 0.408535]` on the honest
window, far below one half.  The constant one half discards the whole of `lambda_min(R)` and
about `0.1` of `lambda_max(Kb)`.  The consequence is concrete.  The single projected
direction clears the true requirement at 19 of 19 window data.  It clears one half at only
18 of 19, and no explicit direction at all clears one half everywhere.

The best explicit direction is the span of the critical parts of the top TWO ambient
eigenvectors of the concavity.  It gives `[0.616563, 1.050528]`, and it clears one half at
19 of 19 and the true requirement at 19 of 19.  At the large families it clears them at 47
and at 48 of 58, and every miss is a known refuter outside the crux window.  ONE eigenvector
is not enough and TWO are, which is why the open statement is not a single named direction.
The pinned traces hold to `9.2e-74`, and the assembly bound `Xi <= (1/2) 1` is proved.

The combinatorial rung above the mass bound is REFUTED.  `Xi <= diag(m)` is a theorem, but
`lambda_max(N on S) > max_c m_c` fails at 5 of 19 honest window data and at 30 of 58 large
families, because the Cauchy-Schwarz step is too lossy.  The Loewner bound stays as a tool.

## The open statement is the joint form

Two hypotheses of the earlier form are theorems at this landing.  `cayleyHamiltonThree`
gives the three by three relation, and `trace_smul_sub_mul_self_eq_secondInvariant_smul`
turns it into the pseudo-inverse identity at a level block with a simple kernel line.  The
commutation of the assembly with the chart is a field of the kernel datum, so
`SixThreeCrux.exists_tightSelection_assembly_annihilator` supplies it, and
`SixThreeCrux.exists_frames_chartBlock_add_complementBlock_eq_inv_six` makes the per-atom
split `k_c^T Kb k_c + v_c^T R v_c = 1/6` unconditional at a crux.

Three routes to the averaged law are measured.  The index count is REFUTED, at 0 of 58 large
data, because the curvature is positive definite on the nine chart dimensions and the index
pins near six while the rank grows.  The spectral gap holds at 19 of 19 with margin `+0.222`
to `+0.687`, and it needs an eigenvector.  The TRACE certificate holds at 19 of 19 with margin
`+0.281` to `+1.151`, it is a scalar with no direction and no eigenvector, and it needs the
pseudo-inverse for two normal-space terms only.  The trace is the next target, and this module
carries the two ambient identities that make its curvature half exact.

At active count six the ONLY open statement in the whole chain is
`SpectralGapDescentLawSixThree`, the JOINT form.  It asks for a critical direction with a
concavity above `lambda_max(Kb) - lambda_min(R)`, in the frames of the chart factorization.
`ConcavityTopEigenvalueHalf` is a sufficient condition for it and no more, through
`spectralGapDescentLaw_of_concavityHalf` and the proved assembly bound.  The open statements
of the chain are the weakened Props, and a proof of any of them can assume the full
annihilator package: the tight directions, the assembly diagonal, the weight annihilator,
the nonnegativity, the two unit sums, and the commutation of the assembly with the chart.
The joint form leans on the floor `lambda_min(R) >= 0`, and `nonneg_frameBlock_assembly`
supplies it.  Every other step from a crux to `GtzWeighted 6 3` is a theorem of this module
or a citation of the kernel.

## Two measured facts about the crude law

The crude law of this module is stated at a CRUX, and the quantifier is not decoration.
Over stationary data the crude law is FALSE.  At ten active blocks, uniform weights one
sixth, in the field `Q(sqrt3, u)` with `8u^4 + 180u^2 = 81`, the datum with diagonal chart
entries `(3 +- u)/6` and level `(2 - (2 + sqrt3)u)/6` carries the rational combination
`w = [2,0,1,0,2,0,1,2,1,0]/9` of the block forms.  That combination is positive definite on
the five-dimensional critical subspace, by exact rational principal minors.  So no test
vector makes every block descend there, and only the crux quantifier saves the crude law.

The collapse of this module WORKS at that same point.  The multiplier average of the
straight coefficients is negative there, and the correction levels all ten coefficients at
it exactly.  The correction is not optional, and the average is the quantity that carries
the descent.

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
        direction = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple)
      ∧ (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1)
      ∧ (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
      ∧ (chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart := by
  classical
  obtain ⟨tightVec, hunit, hEigen⟩ :=
    exists_unit_chartBlockEigenvectorFamily (chartPointOfDesign crux.design)
  obtain ⟨multiplier, hdata⟩ :=
    exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData
      crux.isChartStrongStationaryData (ambientTightSelection tightVec)
      (fun triple hmem =>
        isChartTightDirection_ambientTightSelection crux tightVec hunit hEigen hmem)
  refine ⟨ambientTightSelection tightVec, multiplier, fun triple hmem =>
    isChartTightDirection_ambientTightSelection crux tightVec hunit hEigen hmem, ?_, ?_,
    hdata.activeWeight_nonneg, hdata.activeWeight_sum_one, hdata.weight_sum_one,
    hdata.assembly_commutes⟩
  · intro atomIndex
    have hkernel := assemblyDiagonal_of_isChartStationaryData_of_rowEq hdata
      (fun triple atomIndex =>
        ambientTightSelection tightVec triple atomIndex
          * ambientTightSelection tightVec triple atomIndex)
      (fun _ _ _ => rfl) atomIndex
    have hcast : (((6 : ℕ) : ℝ))⁻¹ = (6 : ℝ)⁻¹ := by norm_num
    rw [← hcast, ← hkernel]
    exact Finset.sum_congr rfl fun triple _ => by rw [pow_two]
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
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  obtain ⟨skew, weightDir, testVec, hskew, hdirSum, hsupport, hflat, hneg⟩ :=
    hdescent tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  exact (nonempty_secondOrderDescentCertificate_of_neg_average crux hskew hdirSum htight
    hsupport hflat hmulSum
    (fun target hperp => exists_correction_of_card_eq_six hcard hassembly hannihilator
      (chartPointOfDesign crux.design).chart target hperp) hneg).elim
    crux.false_of_secondOrderDescentCertificate

/-- **THE AVERAGE LAW AT SIX ACTIVE BLOCKS.**  At every crux and every tight selection with
a constant assembly diagonal there is a critical direction whose weighted average of the
straight second coefficients is strictly negative.

This commit made the Prop strictly WEAKER.  The hypotheses after the assembly diagonal are
exactly what a crux supplies through `SixThreeCrux.exists_tightSelection_assembly_annihilator`,
in the same order: the weight annihilator, the nonnegativity, the multiplier sum one, the
weight sum one, and the commutation of the assembly with the chart.  The commutation IS the
chart stationarity.  Without it the Gram annihilation, the assembly bound, and the chart-block
trace are unavailable to a prover.  The numeric certification used the stationary multiplier
only, so the measured margins describe this weakened Prop and not the old one. -/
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

/-! ## THE COVERING HYPOTHESIS IS THE UNIQUENESS OF THE ASSEMBLY

A coefficient vector `c` annihilates the image of the flat functional exactly when its
assembly matrix `Xi_c = sum_T c_T y_T y_T^T` commutes with the chart and has a constant
diagonal.  The weight half of the functional reads the diagonal, and the skew half reads
the commutator.  The stationarity multiplier satisfies the two conditions, so the covering
of the multiplier complement holds exactly when no other coefficient vector does:

    the covering holds  iff  the assembly is unique up to scale. -/

/-- **THE ASSEMBLY MATRIX** `Xi_c = sum_T c_T y_T y_T^T` of a coefficient vector. -/
noncomputable def chartAssemblyMatrix (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  ∑ triple ∈ family, coeff triple • atomMatrix (tightDir triple)

theorem chartAssemblyMatrix_apply (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (rowIndex colIndex : Fin 6) :
    chartAssemblyMatrix family coeff tightDir rowIndex colIndex
      = ∑ triple ∈ family,
        coeff triple * (tightDir triple rowIndex * tightDir triple colIndex) := by
  simp only [chartAssemblyMatrix, Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
    Matrix.vecMulVec_apply, smul_eq_mul]

/-- The diagonal of the assembly matrix is the block energy row. -/
theorem chartAssemblyMatrix_diagonal_eq (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (atomIndex : Fin 6) :
    chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
      = ∑ triple ∈ family, coeff triple * tightDir triple atomIndex ^ 2 := by
  rw [chartAssemblyMatrix_apply]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- The assembly matrix is symmetric. -/
theorem transpose_chartAssemblyMatrix (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    (chartAssemblyMatrix family coeff tightDir)ᵀ = chartAssemblyMatrix family coeff tightDir := by
  ext rowIndex colIndex
  rw [Matrix.transpose_apply, chartAssemblyMatrix_apply, chartAssemblyMatrix_apply]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- The quadratic form of a matrix at a vector is its trace against the atom matrix. -/
theorem dotProduct_mulVec_eq_trace_atomMatrix (form : Matrix (Fin 6) (Fin 6) ℝ)
    (vector : Fin 6 → ℝ) :
    vector ⬝ᵥ (form *ᵥ vector) = Matrix.trace (form * atomMatrix vector) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, atomMatrix,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun rowIndex _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun colIndex _ => by ring

/-- The weighted sum of the block quadratic forms is the trace against the assembly. -/
theorem sum_coeff_mul_dotProduct_mulVec_eq_trace (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (form : Matrix (Fin 6) (Fin 6) ℝ) :
    ∑ triple ∈ family, coeff triple * (tightDir triple ⬝ᵥ (form *ᵥ tightDir triple))
      = Matrix.trace (form * chartAssemblyMatrix family coeff tightDir) := by
  rw [chartAssemblyMatrix, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [dotProduct_mulVec_eq_trace_atomMatrix, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The flat functional splits into a commutator form and a weight form. -/
theorem chartFlatFunctional_eq (projection skew : Matrix (Fin size) (Fin size) ℝ)
    (weightDir tightVec : Fin size → ℝ) :
    chartFlatFunctional projection skew weightDir tightVec
      = 2 * (tightVec ⬝ᵥ ((skew * projection - projection * skew) *ᵥ tightVec))
        - ∑ atomIndex : Fin size, weightDir atomIndex * tightVec atomIndex ^ 2 := by
  rw [chartFlatFunctional, chartSlopeMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_diagonal_mulVec_self]

/-- **THE PAIRING OF A COEFFICIENT VECTOR WITH THE FLAT FUNCTIONAL** reads the commutator
of the assembly and the diagonal of the assembly, and nothing else. -/
theorem sum_coeff_mul_chartFlatFunctional_eq (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (projection skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ) :
    ∑ triple ∈ family,
        coeff triple * chartFlatFunctional projection skew weightDir (tightDir triple)
      = 2 * Matrix.trace ((skew * projection - projection * skew)
            * chartAssemblyMatrix family coeff tightDir)
        - ∑ atomIndex : Fin 6,
            weightDir atomIndex * chartAssemblyMatrix family coeff tightDir atomIndex atomIndex := by
  have hsplit : ∀ triple : Finset (Fin 6),
      coeff triple * chartFlatFunctional projection skew weightDir (tightDir triple)
        = 2 * (coeff triple
            * (tightDir triple ⬝ᵥ ((skew * projection - projection * skew) *ᵥ tightDir triple)))
          - ∑ atomIndex : Fin 6,
              weightDir atomIndex * (coeff triple * tightDir triple atomIndex ^ 2) := by
    intro triple
    rw [chartFlatFunctional_eq, mul_sub, Finset.mul_sum]
    refine congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun atomIndex _ => by ring)
  rw [Finset.sum_congr rfl fun triple _ => hsplit triple, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_coeff_mul_dotProduct_mulVec_eq_trace]
  refine congrArg₂ (· - ·) rfl ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [chartAssemblyMatrix_diagonal_eq, Finset.mul_sum]

/-- **THE DIAGONAL HALF.**  A coefficient vector that annihilates every weight direction of
coordinate sum zero has a constant assembly diagonal. -/
theorem constant_diagonal_of_annihilates (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (projection : Matrix (Fin 6) (Fin 6) ℝ)
    (hannihilates : ∀ weightDir : Fin 6 → ℝ, (∑ atomIndex : Fin 6, weightDir atomIndex = 0) →
      ∑ triple ∈ family,
        coeff triple * chartFlatFunctional projection 0 weightDir (tightDir triple) = 0)
    (firstAtom secondAtom : Fin 6) :
    chartAssemblyMatrix family coeff tightDir firstAtom firstAtom
      = chartAssemblyMatrix family coeff tightDir secondAtom secondAtom := by
  classical
  by_cases hsame : firstAtom = secondAtom
  · rw [hsame]
  · have hprobe := hannihilates
      (fun atomIndex => if atomIndex = firstAtom then 1 else
        if atomIndex = secondAtom then -1 else 0) ?_
    · rw [sum_coeff_mul_chartFlatFunctional_eq] at hprobe
      rw [Matrix.zero_mul, Matrix.mul_zero, sub_self, Matrix.zero_mul, Matrix.trace_zero,
        mul_zero, zero_sub, neg_eq_zero] at hprobe
      rw [Finset.sum_eq_add_of_mem firstAtom secondAtom (Finset.mem_univ _) (Finset.mem_univ _)
        hsame (fun atomIndex _ hother => by
          rw [if_neg hother.1, if_neg hother.2, zero_mul])] at hprobe
      rw [if_pos rfl, if_neg (fun heq : secondAtom = firstAtom => hsame heq.symm),
        if_pos rfl] at hprobe
      linarith
    · rw [Finset.sum_eq_add_of_mem firstAtom secondAtom (Finset.mem_univ _) (Finset.mem_univ _)
        hsame (fun atomIndex _ hother => by rw [if_neg hother.1, if_neg hother.2])]
      rw [if_pos rfl, if_neg (fun heq : secondAtom = firstAtom => hsame heq.symm), if_pos rfl]
      ring

/-- **THE SKEW HALF.**  A coefficient vector that annihilates every skew generator has an
assembly matrix that commutes with the chart. -/
theorem commute_of_annihilates (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    {projection : Matrix (Fin 6) (Fin 6) ℝ} (hsymmetric : projectionᵀ = projection)
    (hannihilates : ∀ skew : Matrix (Fin 6) (Fin 6) ℝ, skewᵀ = -skew →
      ∑ triple ∈ family, coeff triple * chartFlatFunctional projection skew 0 (tightDir triple)
        = 0) :
    projection * chartAssemblyMatrix family coeff tightDir
      = chartAssemblyMatrix family coeff tightDir * projection := by
  set assembly := chartAssemblyMatrix family coeff tightDir with hassembly
  set commutator := projection * assembly - assembly * projection with hcommutator
  have hskew : commutatorᵀ = -commutator := by
    rw [hcommutator, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      hsymmetric, hassembly, transpose_chartAssemblyMatrix, neg_sub]
  have hpairing := hannihilates commutator hskew
  rw [sum_coeff_mul_chartFlatFunctional_eq] at hpairing
  have hweightZero : ∑ atomIndex : Fin 6,
      (0 : Fin 6 → ℝ) atomIndex * assembly atomIndex atomIndex = 0 :=
    Finset.sum_eq_zero fun atomIndex _ => by rw [Pi.zero_apply, zero_mul]
  rw [hweightZero, sub_zero, ← hassembly] at hpairing
  have hcyclic : Matrix.trace ((commutator * projection - projection * commutator) * assembly)
      = Matrix.trace (commutator * commutator) := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm projection (commutator * assembly), Matrix.mul_assoc,
      ← Matrix.trace_sub, ← Matrix.mul_sub, ← hcommutator]
  rw [hcyclic] at hpairing
  have hsquare : Matrix.trace (commutator * commutator)
      = -∑ rowIndex : Fin 6, ∑ colIndex : Fin 6, commutator rowIndex colIndex ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => ?_
    have hentry : commutator colIndex rowIndex = -commutator rowIndex colIndex := by
      have := congrFun (congrFun hskew rowIndex) colIndex
      simpa [Matrix.transpose_apply] using this
    rw [hentry]
    ring
  rw [hsquare, mul_neg, neg_eq_zero] at hpairing
  have hentries : ∀ rowIndex : Fin 6, ∀ colIndex : Fin 6,
      commutator rowIndex colIndex = 0 := by
    have hnonneg : ∀ rowIndex ∈ (Finset.univ : Finset (Fin 6)),
        0 ≤ ∑ colIndex : Fin 6, commutator rowIndex colIndex ^ 2 :=
      fun rowIndex _ => Finset.sum_nonneg fun colIndex _ => sq_nonneg _
    have htotal : ∑ rowIndex : Fin 6, ∑ colIndex : Fin 6, commutator rowIndex colIndex ^ 2 = 0 := by
      linarith
    intro rowIndex colIndex
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htotal rowIndex (Finset.mem_univ _)
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg
      (fun colIndex _ => sq_nonneg (commutator rowIndex colIndex))).mp hrow colIndex
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hcol
  have hzero : commutator = 0 := by
    ext rowIndex colIndex
    rw [hentries rowIndex colIndex, Matrix.zero_apply]
  rw [hcommutator, sub_eq_zero] at hzero
  exact hzero

/-- **THE ASSEMBLY IS UNIQUE UP TO SCALE.**  Every coefficient vector whose assembly matrix
commutes with the chart and has a constant diagonal is a multiple of the multiplier.  This
is the checkable form of the covering hypothesis of the average law. -/
def AssemblyUniqueUpToScale (projection : Matrix (Fin 6) (Fin 6) ℝ)
    (family : Finset (Finset (Fin 6))) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (multiplier : Finset (Fin 6) → ℝ) : Prop :=
  ∀ coeff : Finset (Fin 6) → ℝ,
    projection * chartAssemblyMatrix family coeff tightDir
        = chartAssemblyMatrix family coeff tightDir * projection →
    (∀ firstAtom secondAtom : Fin 6,
      chartAssemblyMatrix family coeff tightDir firstAtom firstAtom
        = chartAssemblyMatrix family coeff tightDir secondAtom secondAtom) →
    ∃ scale : ℝ, ∀ triple ∈ family, coeff triple = scale * multiplier triple

/-- The skew generators paired with the weight directions of coordinate sum zero. -/
def chartCorrectionPairs : Submodule ℝ (Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)) where
  carrier := {pair | pair.1ᵀ = -pair.1 ∧ ∑ atomIndex : Fin 6, pair.2 atomIndex = 0}
  add_mem' := by
    rintro ⟨firstSkew, firstWeight⟩ ⟨secondSkew, secondWeight⟩ ⟨hfirstSkew, hfirstSum⟩
      ⟨hsecondSkew, hsecondSum⟩
    refine ⟨?_, ?_⟩
    · show (firstSkew + secondSkew)ᵀ = -(firstSkew + secondSkew)
      rw [Matrix.transpose_add, hfirstSkew, hsecondSkew, neg_add]
    · show ∑ atomIndex : Fin 6, (firstWeight + secondWeight) atomIndex = 0
      rw [Finset.sum_congr rfl fun atomIndex _ => Pi.add_apply firstWeight secondWeight atomIndex,
        Finset.sum_add_distrib, hfirstSum, hsecondSum, add_zero]
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · show (0 : Matrix (Fin 6) (Fin 6) ℝ)ᵀ = -0
      rw [Matrix.transpose_zero, neg_zero]
    · show ∑ _atomIndex : Fin 6, (0 : ℝ) = 0
      exact Finset.sum_const_zero
  smul_mem' := by
    rintro scale ⟨skew, weight⟩ ⟨hskew, hsum⟩
    refine ⟨?_, ?_⟩
    · show (scale • skew)ᵀ = -(scale • skew)
      rw [Matrix.transpose_smul, hskew, smul_neg]
    · show ∑ atomIndex : Fin 6, (scale • weight) atomIndex = 0
      rw [Finset.sum_congr rfl fun atomIndex _ => Pi.smul_apply scale weight atomIndex,
        ← Finset.smul_sum, hsum, smul_zero]

/-- **THE FLAT FUNCTIONAL AS A LINEAR MAP** on the correction pairs. -/
noncomputable def chartFlatMap (projection : Matrix (Fin 6) (Fin 6) ℝ)
    (family : Finset (Finset (Fin 6))) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    chartCorrectionPairs →ₗ[ℝ] ({triple : Finset (Fin 6) // triple ∈ family} → ℝ) where
  toFun := fun pair triple =>
    chartFlatFunctional projection (pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1
      (pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2 (tightDir (triple : Finset (Fin 6)))
  map_add' := by
    intro firstPair secondPair
    funext triple
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, chartFlatFunctional_eq,
      Matrix.add_mul, Matrix.mul_add, Pi.add_apply]
    rw [show (firstPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1 * projection
          + (secondPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1 * projection
          - (projection * (firstPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1
            + projection * (secondPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1)
        = ((firstPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1 * projection
            - projection * (firstPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1)
          + ((secondPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1 * projection
            - projection * (secondPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1) from by abel,
      Matrix.add_mulVec, dotProduct_add]
    rw [Finset.sum_congr rfl fun atomIndex _ => (by ring :
      ((firstPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2 atomIndex
          + (secondPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2 atomIndex)
        * tightDir (triple : Finset (Fin 6)) atomIndex ^ 2
      = (firstPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2 atomIndex
          * tightDir (triple : Finset (Fin 6)) atomIndex ^ 2
        + (secondPair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2 atomIndex
          * tightDir (triple : Finset (Fin 6)) atomIndex ^ 2), Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro scale pair
    funext triple
    simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, chartFlatFunctional_eq,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.mul_smul]
    rw [show scale • ((pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1 * projection)
          - scale • (projection * (pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1)
        = scale • ((pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1 * projection
          - projection * (pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1) from by
        rw [smul_sub], Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [show (∑ atomIndex : Fin 6,
          scale * (pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2 atomIndex
            * tightDir (triple : Finset (Fin 6)) atomIndex ^ 2)
        = scale * ∑ atomIndex : Fin 6,
            (pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2 atomIndex
              * tightDir (triple : Finset (Fin 6)) atomIndex ^ 2 from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring]
    ring

/-- The coefficient vector of a linear functional on the block space. -/
noncomputable def dualCoefficient {family : Finset (Finset (Fin 6))}
    (functional : ({triple : Finset (Fin 6) // triple ∈ family} → ℝ) →ₗ[ℝ] ℝ)
    (triple : Finset (Fin 6)) : ℝ :=
  if hmem : triple ∈ family then
    functional (fun other => if (⟨triple, hmem⟩ : {x : Finset (Fin 6) // x ∈ family}) = other
      then 1 else 0)
  else 0

/-- A linear functional on the block space is the pairing with its coefficient vector. -/
theorem dual_apply_eq_sum_family {family : Finset (Finset (Fin 6))}
    (functional : ({triple : Finset (Fin 6) // triple ∈ family} → ℝ) →ₗ[ℝ] ℝ)
    (value : Finset (Fin 6) → ℝ) :
    functional (fun triple => value (triple : Finset (Fin 6)))
      = ∑ triple ∈ family, dualCoefficient functional triple * value triple := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ functional (fun triple => value (triple : Finset (Fin 6))),
    ← Finset.sum_coe_sort family
      (fun triple => dualCoefficient functional triple * value triple)]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [smul_eq_mul, dualCoefficient, dif_pos index.2, mul_comm]

/-- **THE UNIQUENESS OF THE ASSEMBLY GIVES THE COVERING.**  A functional that kills the
image of the flat map has a coefficient vector whose assembly commutes with the chart and
has a constant diagonal.  Uniqueness makes that vector a multiple of the multiplier, and
the multiple kills every target orthogonal to the multiplier. -/
theorem exists_correction_of_assemblyUniqueUpToScale
    {family : Finset (Finset (Fin 6))} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {multiplier : Finset (Fin 6) → ℝ} {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymmetric : projectionᵀ = projection)
    (hunique : AssemblyUniqueUpToScale projection family tightDir multiplier)
    (target : Finset (Fin 6) → ℝ)
    (hperp : ∑ triple ∈ family, multiplier triple * target triple = 0) :
    ∃ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
      correctionᵀ = -correction
        ∧ (∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
        ∧ ∀ triple ∈ family,
            chartFlatFunctional projection correction weightCorr (tightDir triple)
              = target triple := by
  classical
  by_contra hcontra
  have hnotMem :
      (fun triple : {x : Finset (Fin 6) // x ∈ family} => target (triple : Finset (Fin 6)))
        ∉ LinearMap.range (chartFlatMap projection family tightDir) := by
    rintro ⟨pair, hpair⟩
    refine hcontra ⟨(pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1,
      (pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2, pair.2.1, pair.2.2,
      fun triple hmem => ?_⟩
    have hentry := congrFun hpair ⟨triple, hmem⟩
    simpa [chartFlatMap] using hentry
  obtain ⟨functional, hvalue, hkill⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hnotMem inferInstance
  have hzeroOnRange : ∀ pair : chartCorrectionPairs,
      functional (chartFlatMap projection family tightDir pair) = 0 := by
    intro pair
    have hmemMap : functional (chartFlatMap projection family tightDir pair)
        ∈ Submodule.map functional
          (LinearMap.range (chartFlatMap projection family tightDir)) :=
      Submodule.mem_map_of_mem ⟨pair, rfl⟩
    rw [hkill] at hmemMap
    exact (Submodule.mem_bot ℝ).mp hmemMap
  have hann : ∀ skew : Matrix (Fin 6) (Fin 6) ℝ, skewᵀ = -skew →
      ∀ weightDir : Fin 6 → ℝ, (∑ atomIndex : Fin 6, weightDir atomIndex = 0) →
      ∑ triple ∈ family, dualCoefficient functional triple
        * chartFlatFunctional projection skew weightDir (tightDir triple) = 0 := by
    intro skew hskew weightDir hsum
    have hpair := hzeroOnRange ⟨(skew, weightDir), ⟨hskew, hsum⟩⟩
    rw [← dual_apply_eq_sum_family functional
      (fun triple => chartFlatFunctional projection skew weightDir (tightDir triple))]
    simpa [chartFlatMap] using hpair
  obtain ⟨scale, hscale⟩ := hunique (dualCoefficient functional)
    (commute_of_annihilates family (dualCoefficient functional) tightDir hsymmetric
      (fun skew hskew => hann skew hskew 0 (by simp)))
    (constant_diagonal_of_annihilates family (dualCoefficient functional) tightDir projection
      (fun weightDir hsum =>
        hann 0 (by rw [Matrix.transpose_zero, neg_zero]) weightDir hsum))
  refine hvalue ?_
  rw [dual_apply_eq_sum_family functional target]
  have hstep : ∑ triple ∈ family, dualCoefficient functional triple * target triple
      = scale * ∑ triple ∈ family, multiplier triple * target triple := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun triple hmem => ?_
    rw [hscale triple hmem]
    ring
  rw [hstep, hperp, mul_zero]

/-! ## THE RUNGS AT SEVEN AND EIGHT ACTIVE BLOCKS

The honest calibration data of the numeric forks occupy the counts SEVEN and EIGHT, and
the kernel floor `Gtz.SixThreeCrux.six_le_card_chartArgmaxFamily` makes six the first case.
The count-six rung needs no uniqueness, because the weight half of the flat functional
alone covers a six-dimensional target.  At seven and eight the target is larger than the
six weight directions, so the skew half has to carry the rest, and the covering becomes
the uniqueness of the assembly.

The kernel gives a multiplier whose positive support carries linearly independent atom
matrices (`Gtz.SixThreeCrux.exists_multiplier_isChartStationaryData_independent_positive_support`).
That independence does NOT discharge the uniqueness.  It says the map from coefficient
vectors to assembly matrices is injective on the positive support.  Uniqueness says
something else: that the assemblies in the span which commute with the chart and carry a
constant diagonal form a LINE.  Independence turns the second statement into a statement
about that span, and it leaves it open.

THE UNIQUENESS IS FALSE AT LARGER ACTIVE FAMILIES.  A numeric fork measured the cokernel
over sixty data.  It has dimension one at forty-nine of them, dimension two at ten, and
dimension four at one, with the larger cokernels at ten and at twelve active blocks.  So
the covering is a sufficient condition and not a route, and the operative hypothesis is
the range condition of the next section. -/

/-- **THE UNIQUENESS LAW.**  At every crux, and for every tight selection with a constant
assembly diagonal, the assembly is unique up to scale. -/
def AssemblyUniqueLawSixThree : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (multiplier : Finset (Fin 6) → ℝ),
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
    (∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
    AssemblyUniqueUpToScale (chartPointOfDesign crux.design).chart
      (chartArgmaxFamily (chartPointOfDesign crux.design)) tightDir multiplier

/-- **THE AVERAGE LAW UNDER UNIQUENESS EMPTIES THE CRUX CELL AT EVERY COUNT.** -/
theorem SixThreeCrux.false_of_averageDescentLaw_of_assemblyUnique (crux : SixThreeCrux)
    (huniq : AssemblyUniqueLawSixThree) (hlaw : AverageDescentLawSixThree) : False := by
  classical
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  obtain ⟨skew, weightDir, testVec, hskew, hdirSum, hsupport, hflat, hneg⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  exact (nonempty_secondOrderDescentCertificate_of_neg_average crux hskew hdirSum htight
    hsupport hflat hmulSum
    (fun target hperp => exists_correction_of_assemblyUniqueUpToScale
      (chartPointOfDesign crux.design).isSymmetric
      (huniq crux tightDir multiplier htight hassembly) target hperp) hneg).elim
    crux.false_of_secondOrderDescentCertificate

/-- **EVERY RUNG OF THE INDEX LADDER FALLS UNDER THE TWO LAWS.** -/
theorem isSixThreeActiveCountExcluded_of_averageDescentLaw_of_assemblyUnique
    (huniq : AssemblyUniqueLawSixThree) (hlaw : AverageDescentLawSixThree) (count : ℕ) :
    IsSixThreeActiveCountExcluded count :=
  fun crux _ => crux.false_of_averageDescentLaw_of_assemblyUnique huniq hlaw

/-- The target gives the uniqueness law, because the target leaves no crux. -/
theorem assemblyUniqueLawSixThree_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    AssemblyUniqueLawSixThree :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

/-! ## THE RANGE CONDITION: THE OPERATIVE FORM

The covering asks that EVERY target orthogonal to the multiplier is reached.  The collapse
asks much less: that ONE target is reached, the gap between a strictly negative level and
the straight coefficients.  The numeric forks measure the weaker statement and it holds at
every datum, while the covering fails.  So the range condition is the primary form, the
covering is a sufficient condition, and the count-six case is the corollary where the
covering is free. -/

/-- **THE RANGE CONDITION BUILDS THE CERTIFICATE.**  A correction whose flat functional is
the gap between a strictly negative level and the straight coefficients levels every block
coefficient at that level.  No multiplier, no covering, and no uniqueness. -/
theorem nonempty_secondOrderDescentCertificate_of_range (crux : SixThreeCrux)
    {skew correction : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew)
    (hcorrSkew : correctionᵀ = -correction)
    {weightDir weightCorr : Fin 6 → ℝ}
    (hdirSum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    (hcorrSum : ∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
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
    {level : ℝ} (hlevel : level < 0)
    (hrange : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart correction weightCorr
          (tightDir triple)
        = level - straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
            (tightDir triple) (testVec triple)) :
    Nonempty (SecondOrderDescentCertificate crux) := by
  refine ⟨⟨skew, hskew, correction, hcorrSkew, weightDir, hdirSum, weightCorr, hcorrSum,
    tightDir, htight, testVec, hsupport, hflat, fun triple hmem => ?_⟩⟩
  rw [rayleighCoefficientTwo_eq_straight_add_flat, hrange triple hmem]
  have hcancel : straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
        (tightDir triple) (testVec triple)
      + (level - straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
          (tightDir triple) (testVec triple))
      = level := by
    ring
  rw [hcancel]
  exact hlevel

/-- **THE RANGE LAW.**  Every crux carries a critical direction, a strictly negative level,
and a correction that reaches the gap between the level and the straight coefficients. -/
def RangeDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    ∃ (skew correction : Matrix (Fin 6) (Fin 6) ℝ) (weightDir weightCorr : Fin 6 → ℝ)
      (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)) (level : ℝ),
      skewᵀ = -skew
      ∧ correctionᵀ = -correction
      ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
      ∧ (∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          IsChartTightDirection (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
            (tightDir triple) = 0)
      ∧ level < 0
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          chartFlatFunctional (chartPointOfDesign crux.design).chart correction weightCorr
              (tightDir triple)
            = level - straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
                (tightDir triple) (testVec triple))

/-- **THE REDUCTION UNDER THE RANGE LAW.** -/
theorem gtzWeighted_six_three_of_rangeDescentLaw (hlaw : RangeDescentLawSixThree) :
    GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_isEmpty_sixThreeCrux ⟨fun crux => ?_⟩
  obtain ⟨skew, correction, weightDir, weightCorr, tightDir, testVec, level, hskew, hcorrSkew,
    hdirSum, hcorrSum, htight, hsupport, hflat, hlevel, hrange⟩ := hlaw crux
  exact (nonempty_secondOrderDescentCertificate_of_range crux hskew hcorrSkew hdirSum hcorrSum
    htight hsupport hflat hlevel hrange).elim crux.false_of_secondOrderDescentCertificate

/-- The target gives the range law, because the target leaves no crux. -/
theorem rangeDescentLawSixThree_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    RangeDescentLawSixThree :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

/-- **THE RANGE LAW IS THE TARGET.** -/
theorem gtzWeighted_six_three_iff_rangeDescentLaw :
    GtzWeighted 6 3 ↔ RangeDescentLawSixThree :=
  ⟨rangeDescentLawSixThree_of_gtzWeighted, gtzWeighted_six_three_of_rangeDescentLaw⟩

/-- **THE RANGE WITNESS AT ONE CRUX** from the average law and the uniqueness of the assembly
for one tight selection.  The two range theorems below share this body. -/
theorem SixThreeCrux.exists_rangeWitness_of_assemblyUniqueUpToScale (crux : SixThreeCrux)
    (hlaw : AverageDescentLawSixThree)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hunique : AssemblyUniqueUpToScale (chartPointOfDesign crux.design).chart
      (chartArgmaxFamily (chartPointOfDesign crux.design)) tightDir multiplier) :
    ∃ (skew correction : Matrix (Fin 6) (Fin 6) ℝ) (weightDir weightCorr : Fin 6 → ℝ)
      (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)) (level : ℝ),
      skewᵀ = -skew
      ∧ correctionᵀ = -correction
      ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
      ∧ (∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          IsChartTightDirection (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
            (tightDir triple) = 0)
      ∧ level < 0
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          chartFlatFunctional (chartPointOfDesign crux.design).chart correction weightCorr
              (tightDir triple)
            = level - straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
                (tightDir triple) (testVec triple)) := by
  classical
  obtain ⟨skew, weightDir, testVec, hskew, hdirSum, hsupport, hflat, hneg⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  have hperp : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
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
  obtain ⟨correction, weightCorr, hcorrSkew, hcorrSum, hphi⟩ :=
    exists_correction_of_assemblyUniqueUpToScale (chartPointOfDesign crux.design).isSymmetric
      hunique _ hperp
  exact ⟨skew, correction, weightDir, weightCorr, tightDir, testVec, _, hskew, hcorrSkew,
    hdirSum, hcorrSum, htight, hsupport, hflat, hneg, hphi⟩

/-- **THE COVERING IS A SUFFICIENT CONDITION FOR THE RANGE LAW.**  Under uniqueness the
correction of the average law reaches the gap, with the level the weighted average.  The
measurement refutes uniqueness at larger active families, so this implication is a
sufficient condition and not a route. -/
theorem rangeDescentLawSixThree_of_assemblyUnique_of_averageDescentLaw
    (huniq : AssemblyUniqueLawSixThree) (hlaw : AverageDescentLawSixThree) :
    RangeDescentLawSixThree := by
  intro crux
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  exact crux.exists_rangeWitness_of_assemblyUniqueUpToScale hlaw htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute
    (huniq crux tightDir multiplier htight hassembly)

/-- **EVERY RUNG OF THE INDEX LADDER FALLS UNDER THE RANGE LAW.** -/
theorem isSixThreeActiveCountExcluded_of_rangeDescentLaw (hlaw : RangeDescentLawSixThree)
    (count : ℕ) : IsSixThreeActiveCountExcluded count :=
  fun crux _ => not_gtzWeighted_six_three_of_sixThreeCrux crux
    (gtzWeighted_six_three_of_rangeDescentLaw hlaw)

/-- **THE COUNT-SEVEN RUNG**, one of the two counts the honest calibration data occupy. -/
theorem isSixThreeActiveCountExcluded_seven_of_rangeDescentLaw
    (hlaw : RangeDescentLawSixThree) : IsSixThreeActiveCountExcluded 7 :=
  isSixThreeActiveCountExcluded_of_rangeDescentLaw hlaw 7

/-- **THE COUNT-EIGHT RUNG**, the other count the honest calibration data occupy. -/
theorem isSixThreeActiveCountExcluded_eight_of_rangeDescentLaw
    (hlaw : RangeDescentLawSixThree) : IsSixThreeActiveCountExcluded 8 :=
  isSixThreeActiveCountExcluded_of_rangeDescentLaw hlaw 8

/-! ## THE SPECTRAL GAP RUNG

The averaged coefficient splits into a curvature part and a concavity part,
`Q(d) = C(d) - N(d)`.  The curvature part carries no test vector, and the concavity part
carries no chart direction.  A numeric fork measured a ladder of sufficient conditions for
a negative average, and one rung survives at every datum with a crux level:

    `lambda_N > lambda_max(Kb) - lambda_min(R)`,

with `Xi` the multiplier assembly, `R = V0^T Xi V0`, `Kb = K0^T Xi K0`, and `lambda_N` the
largest eigenvalue of the concavity form on the critical subspace.  The measurement gives
19 of 19 at the honest window data and 55 of 58 at the large families.  The three failures
sit at levels OUTSIDE the crux window `v > -37/1000`, so at a crux level the rung holds
everywhere measured.

The reason is elementary and needs no eigenvalue decomposition of the curvature.  In the
chart factorization the curvature part reads `C(X) = tr(X^T Kb X) - tr(X R X^T)`, and the
two Rayleigh bounds `trace_transpose_mul_mul_le` and `le_trace_mul_mul_transpose` cap it by
`(lambda_max(Kb) - lambda_min(R))` times the squared length of the direction.  The weight
part carries no curvature and only adds to that length.  At the unit top eigenvector of the
concavity the average is then at most `(lambda_max(Kb) - lambda_min(R)) - lambda_N < 0`.

The identification is a THEOREM here, not a hypothesis.  The kernel factorization gives the
two frames, the block algebra gives the curvature matrix in them, and
`averageCurvature_eq_trace_form` reads the average as the trace form.  So
`SpectralGapDescentLawSixThree` asks only for the two spectral bounds on the blocks of the
assembly, and `GapValueDescentLawSixThree` is the older form with the cap as a hypothesis.

One structural note from the same fork.  The top eigenvector of the concavity is a LENGTH
AND WEIGHT change.  Where the diagonal family is a proper subspace of the critical subspace
it contains that eigenvector with cosine one, at every such datum.  This is the mechanism
that fork R2 proved exactly in rank two, where length changes along a stress give the
descent. -/

/-- **THE COLUMN RAYLEIGH BOUND.**  A Rayleigh cap on a symmetric form caps the trace of
its conjugate by a rectangular matrix, with the squared Frobenius length as the factor. -/
theorem trace_transpose_mul_mul_le {rows cols : ℕ}
    (form : Matrix (Fin rows) (Fin rows) ℝ) (block : Matrix (Fin rows) (Fin cols) ℝ)
    {cap : ℝ} (hcap : ∀ probe : Fin rows → ℝ, probe ⬝ᵥ (form *ᵥ probe) ≤ cap * (probe ⬝ᵥ probe)) :
    Matrix.trace (blockᵀ * form * block)
      ≤ cap * ∑ rowIndex : Fin rows, ∑ colIndex : Fin cols, block rowIndex colIndex ^ 2 := by
  have hcolumn : ∀ colIndex : Fin cols,
      (blockᵀ * form * block) colIndex colIndex
        = (fun rowIndex => block rowIndex colIndex)
          ⬝ᵥ (form *ᵥ fun rowIndex => block rowIndex colIndex) := by
    intro colIndex
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun firstIndex _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun secondIndex _ => by ring
  have hlength : ∀ colIndex : Fin cols,
      (fun rowIndex => block rowIndex colIndex) ⬝ᵥ (fun rowIndex => block rowIndex colIndex)
        = ∑ rowIndex : Fin rows, block rowIndex colIndex ^ 2 := by
    intro colIndex
    rw [dotProduct]
    exact Finset.sum_congr rfl fun rowIndex _ => (pow_two (block rowIndex colIndex)).symm
  have hstep : Matrix.trace (blockᵀ * form * block)
      ≤ ∑ colIndex : Fin cols, cap * ∑ rowIndex : Fin rows, block rowIndex colIndex ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_le_sum fun colIndex _ => ?_
    rw [Matrix.diag_apply, hcolumn colIndex, ← hlength colIndex]
    exact hcap _
  refine le_trans hstep ?_
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- **THE ROW RAYLEIGH BOUND.**  A Rayleigh floor on a symmetric form floors the trace of
its conjugate by a rectangular matrix, with the squared Frobenius length as the factor. -/
theorem le_trace_mul_mul_transpose {rows cols : ℕ}
    (form : Matrix (Fin cols) (Fin cols) ℝ) (block : Matrix (Fin rows) (Fin cols) ℝ)
    {floorValue : ℝ}
    (hfloor : ∀ probe : Fin cols → ℝ,
      floorValue * (probe ⬝ᵥ probe) ≤ probe ⬝ᵥ (form *ᵥ probe)) :
    floorValue * ∑ rowIndex : Fin rows, ∑ colIndex : Fin cols, block rowIndex colIndex ^ 2
      ≤ Matrix.trace (block * form * blockᵀ) := by
  have hrow : ∀ rowIndex : Fin rows,
      (block * form * blockᵀ) rowIndex rowIndex
        = (fun colIndex => block rowIndex colIndex)
          ⬝ᵥ (form *ᵥ fun colIndex => block rowIndex colIndex) := by
    intro rowIndex
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun firstIndex _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun secondIndex _ => by ring
  have hlength : ∀ rowIndex : Fin rows,
      (fun colIndex => block rowIndex colIndex) ⬝ᵥ (fun colIndex => block rowIndex colIndex)
        = ∑ colIndex : Fin cols, block rowIndex colIndex ^ 2 := by
    intro rowIndex
    rw [dotProduct]
    exact Finset.sum_congr rfl fun colIndex _ => (pow_two (block rowIndex colIndex)).symm
  have hstep : ∑ rowIndex : Fin rows,
      floorValue * ∑ colIndex : Fin cols, block rowIndex colIndex ^ 2
        ≤ Matrix.trace (block * form * blockᵀ) := by
    rw [Matrix.trace]
    refine Finset.sum_le_sum fun rowIndex _ => ?_
    rw [Matrix.diag_apply, hrow rowIndex, ← hlength rowIndex]
    exact hfloor _
  refine le_trans ?_ hstep
  rw [← Finset.mul_sum]

/-- **THE CURVATURE PART** of the averaged coefficient: the multiplier average of the
straight curvature forms.  It carries no test vector. -/
noncomputable def averageCurvature (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (skew : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  ∑ triple ∈ family, multiplier triple
    * (tightDir triple ⬝ᵥ (chartStraightCurvatureMatrix point.chart skew *ᵥ tightDir triple))

/-- **THE CONCAVITY PART** of the averaged coefficient: the negated multiplier average of
the test-vector terms.  At the test vector that solves the normal equation of each block it
is the measured concavity `sum_T mu_T |u_T|^2` in the pseudo-inverse metric. -/
noncomputable def averageConcavity (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ))
    (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ) : ℝ :=
  -∑ triple ∈ family, multiplier triple
    * (testVec triple
        ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point) *ᵥ testVec triple)
      + testVec triple ⬝ᵥ (chartSlopeMatrix point.chart skew weightDir *ᵥ tightDir triple)
      + tightDir triple ⬝ᵥ (chartSlopeMatrix point.chart skew weightDir *ᵥ testVec triple))

/-- **THE AVERAGE IS THE CURVATURE MINUS THE CONCAVITY.** -/
theorem sum_multiplier_mul_straightSecondCoefficient_eq (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ))
    (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ) :
    ∑ triple ∈ family, multiplier triple
        * straightSecondCoefficient point skew weightDir (tightDir triple) (testVec triple)
      = averageCurvature point family multiplier tightDir skew
        - averageConcavity point family multiplier tightDir testVec skew weightDir := by
  rw [averageCurvature, averageConcavity, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [straightSecondCoefficient, rayleighCoefficientTwo]
  ring

/-- **THE GAP VALUE LAW.**  At every crux and every tight selection with a constant
assembly diagonal there is a critical direction, and a gap value that caps the averaged
curvature and stays below the averaged concavity.

This commit made the Prop strictly WEAKER.  The hypotheses after the assembly diagonal are
exactly what a crux supplies through `SixThreeCrux.exists_tightSelection_assembly_annihilator`,
in the same order: the weight annihilator, the nonnegativity, the multiplier sum one, the
weight sum one, and the commutation of the assembly with the chart.  The commutation IS the
chart stationarity.  Without it the Gram annihilation, the assembly bound, and the chart-block
trace are unavailable to a prover.  The numeric certification used the stationary multiplier
only, so the measured margins describe this weakened Prop and not the old one. -/
def GapValueDescentLawSixThree : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (multiplier : Finset (Fin 6) → ℝ),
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
      (testVec : Finset (Fin 6) → (Fin 6 → ℝ)) (gapValue : ℝ),
      skewᵀ = -skew
        ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
        ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
        ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
              (tightDir triple) = 0)
        ∧ averageCurvature (chartPointOfDesign crux.design)
            (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir skew
          ≤ gapValue
        ∧ gapValue < averageConcavity (chartPointOfDesign crux.design)
            (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir testVec
            skew weightDir

/-- **THE GAP VALUE LAW GIVES THE AVERAGE LAW.**  The gap value sits between the two
parts, so the average is strictly negative. -/
theorem averageDescentLawSixThree_of_gapValueDescentLaw
    (hlaw : GapValueDescentLawSixThree) : AverageDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨skew, weightDir, testVec, gapValue, hskew, hdirSum, hsupport, hflat, hcap, hgap⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  refine ⟨skew, weightDir, testVec, hskew, hdirSum, hsupport, hflat, ?_⟩
  rw [sum_multiplier_mul_straightSecondCoefficient_eq]
  linarith


/-! ## THE CHART FACTORIZATION AND THE CURVATURE TRACE FORM

The kernel factors a chart as `P = V0 V0^T` with an orthonormal frame
(`Gtz.exists_orthonormalFrame_of_symmetric_idempotent`).  The complement `1 - P` is a
symmetric idempotent of trace three at `(6,3)`, so the same theorem gives a second frame
`K0`, and `V0^T K0 = 0` follows from `P (1 - P) = 0`.

With the two frames a skew generator with no diagonal block reads
`K = K0 X V0^T - V0 X^T K0^T`, and the block algebra gives

    `P K K = -V0 X^T X V0^T`,   `K P K = -K0 X X^T K0^T`,

so the straight curvature matrix is `4 (K0 X X^T K0^T - V0 X^T X V0^T)`.  Against the
assembly the average then reads

    `averageCurvature = 4 tr(X^T Kb X) - 4 tr(X R X^T)`,   `Kb = K0^T Xi K0`,
    `R = V0^T Xi V0`,

and the two Rayleigh bounds cap it by `4 (lambda_max(Kb) - lambda_min(R))` times the
squared Frobenius length of `X`.  The factor four is the speed of the Cayley curve, which
runs at twice the exponential one.

Two remarks.  The traces are pinned: `tr R = 1/6 + v` and `tr Kb = 5/6 - v`, because
`tr(Xi P) = sum_T mu_T y_T^T P y_T = sum_T mu_T (tau_T + v)` and the assembly diagonal
gives `sum_T mu_T tau_T = 1/6`.  And the nine eigenvalues of the curvature form are the
differences `kb_i - r_j`, so the trace of that form over the nine chart directions is
`2 - 6v` in the exponential normalization, and four times that here. -/

/-- A real matrix with vanishing outer square is zero. -/
theorem eq_zero_of_mul_transpose_eq_zero {rows cols : ℕ}
    {block : Matrix (Fin rows) (Fin cols) ℝ} (hzero : block * blockᵀ = 0) : block = 0 := by
  ext rowIndex colIndex
  have hdiagonal : ∑ index : Fin cols, block rowIndex index ^ 2 = 0 := by
    have hentry := congrFun (congrFun hzero rowIndex) rowIndex
    rw [Matrix.mul_apply, Matrix.zero_apply] at hentry
    rw [← hentry]
    exact Finset.sum_congr rfl fun index _ => by
      rw [Matrix.transpose_apply, pow_two]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun index _ => sq_nonneg (block rowIndex index))).mp hdiagonal
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (hall colIndex (Finset.mem_univ _))

/-- **THE TWO CHART FRAMES.**  A `(6,3)` chart point carries an orthonormal frame of its
chart and an orthonormal frame of the complement, and the two frames are orthogonal. -/
theorem exists_chartFrames (point : ChartPoint 6 3) :
    ∃ frameV frameK : Matrix (Fin 6) (Fin 3) ℝ,
      frameVᵀ * frameV = 1 ∧ frameV * frameVᵀ = point.chart
        ∧ frameKᵀ * frameK = 1 ∧ frameK * frameKᵀ = 1 - point.chart
        ∧ frameVᵀ * frameK = 0 := by
  obtain ⟨frameV, hunitV, hchartV⟩ := exists_orthonormalFrame_of_symmetric_idempotent
    point.chart point.isSymmetric point.isIdempotent point.hasTraceRank
  have hcomplementSymmetric : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)ᵀ = 1 - point.chart := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, point.isSymmetric]
  have hcomplementIdempotent :
      ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) * (1 - point.chart) = 1 - point.chart := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, point.isIdempotent]
    abel
  have hcomplementTrace :
      Matrix.trace ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) = (3 : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, point.hasTraceRank]
    norm_num
  obtain ⟨frameK, hunitK, hchartK⟩ := exists_orthonormalFrame_of_symmetric_idempotent
    ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) hcomplementSymmetric hcomplementIdempotent
    hcomplementTrace
  refine ⟨frameV, frameK, hunitV, hchartV, hunitK, hchartK, ?_⟩
  refine eq_zero_of_mul_transpose_eq_zero ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose,
    show frameVᵀ * frameK * (frameKᵀ * frameV) = frameVᵀ * (frameK * frameKᵀ) * frameV from by
      simp [Matrix.mul_assoc],
    hchartK, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    show frameVᵀ * point.chart * frameV = (frameVᵀ * frameV) * (frameVᵀ * frameV) from by
      rw [← hchartV]
      simp [Matrix.mul_assoc],
    hunitV, Matrix.one_mul, sub_self]

/-- **THE STRAIGHT CURVATURE MATRIX IN THE TWO FRAMES.** -/
theorem chartStraightCurvatureMatrix_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0) :
    chartStraightCurvatureMatrix chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
      = (4 : ℝ) • (frameK * X * Xᵀ * frameKᵀ) - (4 : ℝ) • (frameV * Xᵀ * X * frameVᵀ) := by
  have hcrossOther : frameKᵀ * frameV = 0 := by
    have hstep : (frameVᵀ * frameK)ᵀ = (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [hcross]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at hstep
    exact hstep
  have hchartSkew : chart * (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
      = -(frameV * Xᵀ * frameKᵀ) := by
    rw [← hchartV, Matrix.mul_sub,
      show frameV * frameVᵀ * (frameK * X * frameVᵀ)
        = frameV * ((frameVᵀ * frameK) * (X * frameVᵀ)) from by simp [Matrix.mul_assoc],
      hcross, Matrix.zero_mul, Matrix.mul_zero, zero_sub,
      show frameV * frameVᵀ * (frameV * Xᵀ * frameKᵀ)
        = frameV * ((frameVᵀ * frameV) * (Xᵀ * frameKᵀ)) from by simp [Matrix.mul_assoc],
      hunitV, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  have hskewChart : (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) * chart
      = frameK * X * frameVᵀ := by
    rw [← hchartV, Matrix.sub_mul,
      show frameK * X * frameVᵀ * (frameV * frameVᵀ)
        = frameK * (X * ((frameVᵀ * frameV) * frameVᵀ)) from by simp [Matrix.mul_assoc],
      hunitV, Matrix.one_mul,
      show frameV * Xᵀ * frameKᵀ * (frameV * frameVᵀ)
        = frameV * (Xᵀ * ((frameKᵀ * frameV) * frameVᵀ)) from by simp [Matrix.mul_assoc],
      hcrossOther, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
    simp [Matrix.mul_assoc]
  have hfirst : chart * (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
        * (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
      = -(frameV * Xᵀ * X * frameVᵀ) := by
    rw [hchartSkew, Matrix.neg_mul, Matrix.mul_sub,
      show frameV * Xᵀ * frameKᵀ * (frameK * X * frameVᵀ)
        = frameV * (Xᵀ * ((frameKᵀ * frameK) * (X * frameVᵀ))) from by simp [Matrix.mul_assoc],
      hunitK, Matrix.one_mul,
      show frameV * Xᵀ * frameKᵀ * (frameV * Xᵀ * frameKᵀ)
        = frameV * (Xᵀ * ((frameKᵀ * frameV) * (Xᵀ * frameKᵀ))) from by simp [Matrix.mul_assoc],
      hcrossOther, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
    simp [Matrix.mul_assoc]
  have hsecond : (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) * chart
        * (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
      = -(frameK * X * Xᵀ * frameKᵀ) := by
    rw [hskewChart, Matrix.mul_sub,
      show frameK * X * frameVᵀ * (frameK * X * frameVᵀ)
        = frameK * (X * ((frameVᵀ * frameK) * (X * frameVᵀ))) from by simp [Matrix.mul_assoc],
      hcross, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, zero_sub,
      show frameK * X * frameVᵀ * (frameV * Xᵀ * frameKᵀ)
        = frameK * (X * ((frameVᵀ * frameV) * (Xᵀ * frameKᵀ))) from by simp [Matrix.mul_assoc],
      hunitV, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  rw [chartStraightCurvatureMatrix, hfirst, hsecond, smul_neg, smul_neg, sub_neg_eq_add,
    neg_add_eq_sub]

/-- **THE AVERAGED CURVATURE IS A TRACE FORM IN THE TWO FRAMES.**  Against the assembly the
averaged curvature reads `4 tr(X^T Kb X) - 4 tr(X R X^T)`, with `Kb` and `R` the two blocks
of the assembly.  The factor four is the speed of the Cayley curve. -/
theorem averageCurvature_eq_trace_form (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = point.chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0) :
    averageCurvature point family multiplier tightDir
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
      = 4 * Matrix.trace (Xᵀ
            * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK) * X)
        - 4 * Matrix.trace (X
            * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV) * Xᵀ) := by
  have hkeyOne : Matrix.trace (frameK * X * Xᵀ * frameKᵀ
        * chartAssemblyMatrix family multiplier tightDir)
      = Matrix.trace (Xᵀ
          * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK) * X) := by
    rw [show frameK * X * Xᵀ * frameKᵀ * chartAssemblyMatrix family multiplier tightDir
        = (frameK * X) * (Xᵀ * frameKᵀ * chartAssemblyMatrix family multiplier tightDir) from by
      simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
    congr 1
    simp [Matrix.mul_assoc]
  have hkeyTwo : Matrix.trace (frameV * Xᵀ * X * frameVᵀ
        * chartAssemblyMatrix family multiplier tightDir)
      = Matrix.trace (X
          * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV) * Xᵀ) := by
    rw [show frameV * Xᵀ * X * frameVᵀ * chartAssemblyMatrix family multiplier tightDir
        = (frameV * Xᵀ) * (X * frameVᵀ * chartAssemblyMatrix family multiplier tightDir) from by
      simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
    congr 1
    simp [Matrix.mul_assoc]
  rw [averageCurvature, sum_coeff_mul_dotProduct_mulVec_eq_trace,
    chartStraightCurvatureMatrix_of_frames X hunitV hchartV hunitK hcross, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, hkeyOne, hkeyTwo]

/-- **THE SPECTRAL GAP LAW.**  At every crux, every tight selection with a constant assembly
diagonal, and every pair of chart frames, there is a chart direction `X`, a weight
direction, test vectors, and two spectral bounds on the blocks of the assembly, with the
gap times the squared length of `X` strictly below the averaged concavity.  No cap on the
curvature is assumed: the two Rayleigh bounds give it.

This commit made the Prop strictly WEAKER.  The hypotheses after the assembly diagonal are
exactly what a crux supplies through `SixThreeCrux.exists_tightSelection_assembly_annihilator`,
in the same order: the weight annihilator, the nonnegativity, the multiplier sum one, the
weight sum one, and the commutation of the assembly with the chart.  The commutation IS the
chart stationarity.  Without it the Gram annihilation, the assembly bound, and the chart-block
trace are unavailable to a prover.  The numeric certification used the stationary multiplier
only, so the measured margins describe this weakened Prop and not the old one. -/
def SpectralGapDescentLawSixThree : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (multiplier : Finset (Fin 6) → ℝ),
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
    ∀ frameV frameK : Matrix (Fin 6) (Fin 3) ℝ,
      frameVᵀ * frameV = 1 → frameV * frameVᵀ = (chartPointOfDesign crux.design).chart →
      frameKᵀ * frameK = 1 → frameVᵀ * frameK = 0 →
      ∃ (X : Matrix (Fin 3) (Fin 3) ℝ) (weightDir : Fin 6 → ℝ)
        (testVec : Finset (Fin 6) → (Fin 6 → ℝ)) (blockCap blockFloor : ℝ),
        (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart
                (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) weightDir (tightDir triple) = 0)
          ∧ (∀ probe : Fin 3 → ℝ,
              probe ⬝ᵥ ((frameKᵀ
                  * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
                    multiplier tightDir * frameK) *ᵥ probe)
                ≤ blockCap * (probe ⬝ᵥ probe))
          ∧ (∀ probe : Fin 3 → ℝ,
              blockFloor * (probe ⬝ᵥ probe)
                ≤ probe ⬝ᵥ ((frameVᵀ
                  * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
                    multiplier tightDir * frameV) *ᵥ probe))
          ∧ 4 * ((blockCap - blockFloor)
              * ∑ rowIndex : Fin 3, ∑ colIndex : Fin 3, X rowIndex colIndex ^ 2)
            < averageConcavity (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir testVec
                (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) weightDir

/-- **THE SPECTRAL LAW GIVES THE GAP VALUE LAW.**  The two Rayleigh bounds turn the two
spectral bounds on the blocks of the assembly into the cap on the averaged curvature. -/
theorem gapValueDescentLawSixThree_of_spectralGapDescentLaw
    (hlaw : SpectralGapDescentLawSixThree) : GapValueDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨frameV, frameK, hunitV, hchartV, hunitK, -, hcross⟩ :=
    exists_chartFrames (chartPointOfDesign crux.design)
  obtain ⟨X, weightDir, testVec, blockCap, blockFloor, hdirSum, hsupport, hflat, hcap, hfloor,
    hgap⟩ := hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
      hweightSum hcommute frameV frameK hunitV hchartV hunitK hcross
  refine ⟨frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ, weightDir, testVec,
    4 * ((blockCap - blockFloor)
      * ∑ rowIndex : Fin 3, ∑ colIndex : Fin 3, X rowIndex colIndex ^ 2),
    ?_, hdirSum, hsupport, hflat, ?_, hgap⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, neg_sub]
    simp [Matrix.mul_assoc]
  · rw [averageCurvature_eq_trace_form (chartPointOfDesign crux.design)
      (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir X hunitV hchartV
      hunitK hcross]
    have hcapTrace := trace_transpose_mul_mul_le
      (frameKᵀ * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
        multiplier tightDir * frameK) X hcap
    have hfloorTrace := le_trace_mul_mul_transpose
      (frameVᵀ * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
        multiplier tightDir * frameV) X hfloor
    nlinarith [hcapTrace, hfloorTrace]

/-- **THE SPECTRAL LAW GIVES THE AVERAGE LAW.** -/
theorem averageDescentLawSixThree_of_spectralGapDescentLaw
    (hlaw : SpectralGapDescentLawSixThree) : AverageDescentLawSixThree :=
  averageDescentLawSixThree_of_gapValueDescentLaw
    (gapValueDescentLawSixThree_of_spectralGapDescentLaw hlaw)

/-- **THE COUNT-SIX RUNG FROM THE SPECTRAL LAW**, with no covering hypothesis. -/
theorem isSixThreeActiveCountExcluded_six_of_spectralGapDescentLaw
    (hlaw : SpectralGapDescentLawSixThree) : IsSixThreeActiveCountExcluded 6 :=
  isSixThreeActiveCountExcluded_six_of_averageDescentLaw
    (averageDescentLawSixThree_of_spectralGapDescentLaw hlaw)

/-- **THE RANGE LAW FROM THE SPECTRAL LAW UNDER UNIQUENESS.** -/
theorem rangeDescentLawSixThree_of_assemblyUnique_of_spectralGapDescentLaw
    (huniq : AssemblyUniqueLawSixThree) (hlaw : SpectralGapDescentLawSixThree) :
    RangeDescentLawSixThree :=
  rangeDescentLawSixThree_of_assemblyUnique_of_averageDescentLaw huniq
    (averageDescentLawSixThree_of_spectralGapDescentLaw hlaw)

/-- The target gives the spectral gap law, because the target leaves no crux. -/
theorem spectralGapDescentLawSixThree_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    SpectralGapDescentLawSixThree :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

/-! ## THE PINNED TRACES AND THE MASS BOUND

Three tools that any proof of the open inequality needs.

The traces of the two blocks of the assembly are PINNED by the level.  The chart block has
trace `1/6 + v` and the complement block has trace `5/6 - v`, because
`tr(Xi P) = sum_T mu_T y_T^T P y_T = sum_T mu_T (tau_T + v)`, the assembly diagonal gives
`sum_T mu_T tau_T = 1/6`, and the multipliers sum to one.

The assembly is dominated by the diagonal of its atom masses.  With
`m_c = sum_{T contains c} mu_T`, Cauchy-Schwarz on each triple gives
`z^T Xi z <= sum_c m_c z_c^2`, so `Xi <= diag(m)` in the Loewner order.  A compression to
an orthonormal frame cannot raise a Rayleigh quotient, so the top eigenvalue of either
block is at most the largest mass.  The masses sum to three, so the largest is at least one
half, and each is at least one sixth, because the assembly diagonal is one sixth and every
squared coordinate is at most one. -/

/-- The chart form of a tight direction is the level plus the weight energy of the block. -/
theorem dotProduct_chart_mulVec_of_isChartTightDirection {point : ChartPoint 6 3} {value : ℝ}
    {subset : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight value subset tightVec) :
    tightVec ⬝ᵥ (point.chart *ᵥ tightVec)
      = value + ∑ atomIndex : Fin 6, point.weight atomIndex * tightVec atomIndex ^ 2 := by
  have hgap := dotProduct_chartStationaryGap_mulVec_of_isChartTightVector
    (isChartTightVector_of_isChartTightDirection htight)
  rw [htight.isUnit, mul_one] at hgap
  have hsplit := dotProduct_chartStationaryGap_mulVec_eq point.chart point.weight tightVec
  rw [hgap] at hsplit
  linarith

/-- **THE CHART TRACE OF THE ASSEMBLY IS PINNED**: `tr(P Xi) = 1/6 + v`. -/
theorem trace_chart_mul_chartAssemblyMatrix_eq {point : ChartPoint 6 3} {value : ℝ}
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight value triple (tightDir triple))
    (hmulSum : ∑ triple ∈ family, multiplier triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweightSum : ∑ atomIndex : Fin 6, point.weight atomIndex = 1) :
    Matrix.trace (point.chart * chartAssemblyMatrix family multiplier tightDir)
      = (6 : ℝ)⁻¹ + value := by
  rw [← sum_coeff_mul_dotProduct_mulVec_eq_trace]
  have hterm : ∀ triple ∈ family,
      multiplier triple * (tightDir triple ⬝ᵥ (point.chart *ᵥ tightDir triple))
        = multiplier triple * value
          + ∑ atomIndex : Fin 6,
            point.weight atomIndex * (multiplier triple * tightDir triple atomIndex ^ 2) := by
    intro triple hmem
    rw [dotProduct_chart_mulVec_of_isChartTightDirection (htight triple hmem), mul_add,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun atomIndex _ => by ring)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hmulSum, one_mul,
    Finset.sum_comm]
  have hinner : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family,
          point.weight atomIndex * (multiplier triple * tightDir triple atomIndex ^ 2)
        = point.weight atomIndex * (6 : ℝ)⁻¹ := by
    intro atomIndex
    rw [← Finset.mul_sum, hassembly atomIndex]
  rw [Finset.sum_congr rfl fun atomIndex _ => hinner atomIndex, ← Finset.sum_mul, hweightSum,
    one_mul, add_comm]

/-- The trace of the assembly is one, because every tight direction is a unit vector. -/
theorem trace_chartAssemblyMatrix_eq {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hmulSum : ∑ triple ∈ family, multiplier triple = 1) :
    Matrix.trace (chartAssemblyMatrix family multiplier tightDir) = 1 := by
  have hform := sum_coeff_mul_dotProduct_mulVec_eq_trace family multiplier tightDir 1
  rw [Matrix.one_mul] at hform
  rw [← hform, ← hmulSum]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  rw [Matrix.one_mulVec, hunit triple hmem, mul_one]

/-- **THE TRACE OF THE CHART BLOCK**: `tr(V0^T Xi V0) = 1/6 + v`. -/
theorem trace_frameBlock_assembly_eq {point : ChartPoint 6 3} {value : ℝ}
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {frameV : Matrix (Fin 6) (Fin 3) ℝ}
    (hchartV : frameV * frameVᵀ = point.chart)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight value triple (tightDir triple))
    (hmulSum : ∑ triple ∈ family, multiplier triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweightSum : ∑ atomIndex : Fin 6, point.weight atomIndex = 1) :
    Matrix.trace (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
      = (6 : ℝ)⁻¹ + value := by
  rw [show frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV
      = frameVᵀ * (chartAssemblyMatrix family multiplier tightDir * frameV) from by
    simp [Matrix.mul_assoc], Matrix.trace_mul_comm,
    show chartAssemblyMatrix family multiplier tightDir * frameV * frameVᵀ
      = chartAssemblyMatrix family multiplier tightDir * (frameV * frameVᵀ) from by
    simp [Matrix.mul_assoc], hchartV, Matrix.trace_mul_comm]
  exact trace_chart_mul_chartAssemblyMatrix_eq htight hmulSum hassembly hweightSum

/-- **THE TRACE OF THE COMPLEMENT BLOCK**: `tr(K0^T Xi K0) = 5/6 - v`. -/
theorem trace_complementFrameBlock_assembly_eq {point : ChartPoint 6 3} {value : ℝ}
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (hchartK : frameK * frameKᵀ = 1 - point.chart)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight value triple (tightDir triple))
    (hmulSum : ∑ triple ∈ family, multiplier triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweightSum : ∑ atomIndex : Fin 6, point.weight atomIndex = 1) :
    Matrix.trace (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
      = 1 - ((6 : ℝ)⁻¹ + value) := by
  have hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1 :=
    fun triple hmem => (htight triple hmem).isUnit
  rw [show frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK
      = frameKᵀ * (chartAssemblyMatrix family multiplier tightDir * frameK) from by
    simp [Matrix.mul_assoc], Matrix.trace_mul_comm,
    show chartAssemblyMatrix family multiplier tightDir * frameK * frameKᵀ
      = chartAssemblyMatrix family multiplier tightDir * (frameK * frameKᵀ) from by
    simp [Matrix.mul_assoc], hchartK, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
    trace_chartAssemblyMatrix_eq hunit hmulSum, Matrix.trace_mul_comm,
    trace_chart_mul_chartAssemblyMatrix_eq htight hmulSum hassembly hweightSum]

/-- **THE ATOM MASS** `m_c = sum_{T contains c} mu_T`. -/
noncomputable def assemblyAtomMass (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (atomIndex : Fin 6) : ℝ :=
  ∑ triple ∈ family, if atomIndex ∈ triple then multiplier triple else 0

/-- **THE ASSEMBLY FORM IS A WEIGHTED SUM OF SQUARES.** -/
theorem dotProduct_chartAssemblyMatrix_mulVec_eq (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir *ᵥ probe)
      = ∑ triple ∈ family, multiplier triple * (tightDir triple ⬝ᵥ probe) ^ 2 := by
  rw [chartAssemblyMatrix, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_atomMatrix_mulVec_eq_sq (tightDir triple) probe]

/-- **THE ASSEMBLY IS POSITIVE SEMIDEFINITE** when the multipliers are nonnegative. -/
theorem nonneg_dotProduct_chartAssemblyMatrix_mulVec {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple) (probe : Fin 6 → ℝ) :
    0 ≤ probe ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir *ᵥ probe) := by
  rw [dotProduct_chartAssemblyMatrix_mulVec_eq]
  exact Finset.sum_nonneg fun triple hmem => mul_nonneg (hnonneg triple hmem) (sq_nonneg _)

/-- A frame compression of a quadratic form is the form at the spread probe. -/
theorem dotProduct_frameBlock_mulVec (frame : Matrix (Fin 6) (Fin 3) ℝ)
    (form : Matrix (Fin 6) (Fin 6) ℝ) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((frameᵀ * form * frame) *ᵥ probe)
      = (frame *ᵥ probe) ⬝ᵥ (form *ᵥ (frame *ᵥ probe)) := by
  rw [show frameᵀ * form * frame = frameᵀ * (form * frame) from by simp [Matrix.mul_assoc],
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
    dotProduct_mulVec_transpose frame (form *ᵥ (frame *ᵥ probe)) probe, dotProduct_comm]

/-- **THE CHART BLOCK OF THE ASSEMBLY IS POSITIVE SEMIDEFINITE.**  The assembly is a
nonnegative combination of outer squares, and a frame compression keeps that.  This is the
floor `lambda_min(R) >= 0` that the joint spectral law leans on. -/
theorem nonneg_frameBlock_assembly {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (frame : Matrix (Fin 6) (Fin 3) ℝ) (probe : Fin 3 → ℝ) :
    0 ≤ probe ⬝ᵥ ((frameᵀ * chartAssemblyMatrix family multiplier tightDir * frame) *ᵥ probe) := by
  rw [dotProduct_frameBlock_mulVec]
  exact nonneg_dotProduct_chartAssemblyMatrix_mulVec hnonneg _

/-- **THE ASSEMBLY IS BELOW THE DIAGONAL OF ITS MASSES.**  Cauchy-Schwarz on each triple,
then one exchange of the two sums. -/
theorem assembly_le_diagonal_mass {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6,
      atomIndex ∉ triple → tightDir triple atomIndex = 0)
    (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir *ᵥ probe)
      ≤ ∑ atomIndex : Fin 6, assemblyAtomMass family multiplier atomIndex * probe atomIndex ^ 2 := by
  classical
  have hform := dotProduct_chartAssemblyMatrix_mulVec_eq family multiplier tightDir probe
  have hblock : ∀ triple ∈ family,
      multiplier triple * (tightDir triple ⬝ᵥ probe) ^ 2
        ≤ ∑ atomIndex : Fin 6,
          (if atomIndex ∈ triple then multiplier triple else 0) * probe atomIndex ^ 2 := by
    intro triple hmem
    have hrestrict : tightDir triple ⬝ᵥ probe
        = ∑ atomIndex ∈ triple, tightDir triple atomIndex * probe atomIndex := by
      rw [dotProduct]
      exact (Finset.sum_subset (Finset.subset_univ triple) fun atomIndex _ hnot => by
        rw [hsupport triple hmem atomIndex hnot, zero_mul]).symm
    have hlengthTriple : ∑ atomIndex ∈ triple, tightDir triple atomIndex ^ 2 = 1 := by
      rw [← hunit triple hmem, dotProduct]
      refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ triple)
        fun atomIndex _ hnot => by rw [hsupport triple hmem atomIndex hnot]; ring)
      exact Finset.sum_congr rfl fun atomIndex _ => pow_two (tightDir triple atomIndex)
    have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq triple (fun atomIndex => tightDir triple atomIndex)
      (fun atomIndex => probe atomIndex)
    rw [hlengthTriple, one_mul] at hcauchy
    have hmass : ∑ atomIndex : Fin 6,
        (if atomIndex ∈ triple then multiplier triple else 0) * probe atomIndex ^ 2
        = multiplier triple * ∑ atomIndex ∈ triple, probe atomIndex ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ triple)
        (fun atomIndex _ hnot => by rw [if_neg hnot, zero_mul])]
      exact Finset.sum_congr rfl fun atomIndex hmemAtom => by rw [if_pos hmemAtom]
    rw [hmass, hrestrict]
    exact mul_le_mul_of_nonneg_left hcauchy (hnonneg triple hmem)
  rw [hform]
  refine le_trans (Finset.sum_le_sum hblock) ?_
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun atomIndex _ => ?_)
  simp only [assemblyAtomMass, Finset.sum_mul]

/-! ## THE SPLIT AT ONE HALF, AND HALF ONE IS PROVED

The right side of the spectral law is at most the top eigenvalue of the complement block,
because the chart block of the assembly is positive semidefinite.  The law splits into two
halves, and each half mentions ONE object:

* the assembly alone: `lambda_max(K0^T Xi K0) <= 1/2`, and this half is a THEOREM;
* the concavity alone: `lambda_max(N on S) > 1/2`, measured at 23 of 23 data inside the
  crux window with margin at least `0.1088`, and at 74 of 77 overall.

The proof of the first half is three lines.  Each tight vector is supported on its triple.
Cauchy-Schwarz against the all-ones vector on three terms then gives

    `(y_T . n)^2 <= 3 * sum_{c in T} y_{T,c}^2 n_c^2`.

An average against the multipliers and one exchange of the two sums give

    `n^T Xi n <= 3 * sum_c n_c^2 Xi[c,c] = |n|^2/2`,

because the diagonal of the assembly is one sixth at a crux.  The Loewner order then reads
`Xi <= (1/2) 1`, and a compression to an orthonormal frame cannot raise the top eigenvalue.
Nothing else enters: no level, no active count, no design, and not the unit norm of the
tight vectors.  `assembly_le_three_smul_diagonal` carries the general form with the constant
`3 max_c Xi[c,c]`, which is the strongest, and the one half form follows from the pinned
diagonal alone.  A numeric fork verified the two steps at 256 bits over 600 random
assemblies, in `scratchpad/fakecrux/logs/qmain_half1.log`.

The constant one half is SHARP.  Two disjoint triples, each with multiplier one half and a
tight vector with three equal entries, give an assembly with diagonal one sixth, trace one,
and both eigenvalues exactly one half.  The crux level window does NOT improve it.  A hill
climb over triple-supported assemblies with a level inside the window reaches `0.4999978`.
An earlier claim that the window pushes the maximum strictly below one half is REFUTED, and
the sharp constant is exactly what the chain needs.

The combinatorial rung above the mass bound is REFUTED.  The bound
`lambda_max(K0^T Xi K0) <= max_c m_c` is a theorem, but the rung
`lambda_max(N on S) > max_c m_c` fails at 5 of 19 honest window data, worst deficit
`-0.1818`, and at 30 of 58 large families, because the Cauchy-Schwarz step is too lossy:
the slack `max_c m_c - lambda_max(Xi)` lies in `[0.1509, 0.8256]`.  The Loewner inequality
itself stays as a tool. -/

/-- **THE ASSEMBLY IS BELOW THREE TIMES ITS OWN DIAGONAL.**  Cauchy-Schwarz against the
all-ones vector on each triple, then one exchange of the two sums.  The tight vectors need
no unit norm here, and no level and no design enter. -/
theorem assembly_le_three_smul_diagonal {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hcard : ∀ triple ∈ family, triple.card ≤ 3)
    (hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6,
      atomIndex ∉ triple → tightDir triple atomIndex = 0)
    (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir *ᵥ probe)
      ≤ 3 * ∑ atomIndex : Fin 6,
          chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex
            * probe atomIndex ^ 2 := by
  classical
  have hform := dotProduct_chartAssemblyMatrix_mulVec_eq family multiplier tightDir probe
  have hblock : ∀ triple ∈ family,
      multiplier triple * (tightDir triple ⬝ᵥ probe) ^ 2
        ≤ 3 * ∑ atomIndex : Fin 6,
            multiplier triple * (tightDir triple atomIndex ^ 2 * probe atomIndex ^ 2) := by
    intro triple hmem
    have hrestrict : tightDir triple ⬝ᵥ probe
        = ∑ atomIndex ∈ triple, 1 * (tightDir triple atomIndex * probe atomIndex) := by
      rw [dotProduct]
      refine Eq.trans (Finset.sum_subset (Finset.subset_univ triple)
        fun atomIndex _ hnot => by rw [hsupport triple hmem atomIndex hnot, zero_mul]).symm ?_
      exact Finset.sum_congr rfl fun atomIndex _ => (one_mul _).symm
    have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq triple (fun _ : Fin 6 => (1 : ℝ))
      (fun atomIndex => tightDir triple atomIndex * probe atomIndex)
    have hones : ∑ _atomIndex ∈ triple, (1 : ℝ) ^ 2 = (triple.card : ℝ) := by simp
    rw [hones] at hcauchy
    have hextend : ∑ atomIndex ∈ triple, (tightDir triple atomIndex * probe atomIndex) ^ 2
        = ∑ atomIndex : Fin 6, tightDir triple atomIndex ^ 2 * probe atomIndex ^ 2 := by
      have hsquare : ∑ atomIndex ∈ triple, (tightDir triple atomIndex * probe atomIndex) ^ 2
          = ∑ atomIndex ∈ triple, tightDir triple atomIndex ^ 2 * probe atomIndex ^ 2 :=
        Finset.sum_congr rfl fun atomIndex _ => by ring
      rw [hsquare]
      exact Finset.sum_subset (Finset.subset_univ triple) fun atomIndex _ hnot => by
        rw [hsupport triple hmem atomIndex hnot]; ring
    have hmass : 0 ≤ ∑ atomIndex : Fin 6,
        tightDir triple atomIndex ^ 2 * probe atomIndex ^ 2 :=
      Finset.sum_nonneg fun atomIndex _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcardReal : (triple.card : ℝ) ≤ 3 := by exact_mod_cast hcard triple hmem
    have hsq : (tightDir triple ⬝ᵥ probe) ^ 2
        ≤ 3 * ∑ atomIndex : Fin 6, tightDir triple atomIndex ^ 2 * probe atomIndex ^ 2 := by
      rw [hrestrict]
      refine le_trans hcauchy ?_
      rw [hextend]
      exact mul_le_mul_of_nonneg_right hcardReal hmass
    have hscaled := mul_le_mul_of_nonneg_left hsq (hnonneg triple hmem)
    refine le_trans hscaled (le_of_eq ?_)
    rw [← Finset.mul_sum]
    ring
  rw [hform]
  refine le_trans (Finset.sum_le_sum hblock) (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [chartAssemblyMatrix_diagonal_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- **THE ASSEMBLY IS BELOW ONE HALF.**  The pinned diagonal one sixth turns the general
constant `3 max_c Xi[c,c]` into one half. -/
theorem assembly_le_half_smul_one {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hcard : ∀ triple ∈ family, triple.card ≤ 3)
    (hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6,
      atomIndex ∉ triple → tightDir triple atomIndex = 0)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir *ᵥ probe)
      ≤ 2⁻¹ * (probe ⬝ᵥ probe) := by
  refine le_trans (assembly_le_three_smul_diagonal hnonneg hcard hsupport probe) (le_of_eq ?_)
  have hdiagonal : ∀ atomIndex : Fin 6,
      chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex = (6 : ℝ)⁻¹ :=
    fun atomIndex => by
      rw [chartAssemblyMatrix_diagonal_eq]; exact hassembly atomIndex
  rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [hdiagonal atomIndex]
  ring

/-- **THE ASSEMBLY HALF IS A THEOREM.**  A compression to an orthonormal frame cannot raise
the top eigenvalue, so the complement block is below one half as well. -/
theorem frameBlock_assembly_le_half {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hcard : ∀ triple ∈ family, triple.card ≤ 3)
    (hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6,
      atomIndex ∉ triple → tightDir triple atomIndex = 0)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    {frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitK : frameKᵀ * frameK = 1)
    (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK) *ᵥ probe)
      ≤ 2⁻¹ * (probe ⬝ᵥ probe) := by
  rw [dotProduct_frameBlock_mulVec]
  refine le_trans (assembly_le_half_smul_one hnonneg hcard hsupport hassembly _) (le_of_eq ?_)
  have hisometry := dotProduct_frameBlock_mulVec frameK 1 probe
  rw [Matrix.mul_one, hunitK, Matrix.one_mulVec, Matrix.one_mulVec] at hisometry
  rw [← hisometry]

/-- **THE CONCAVITY HALF.**  At every crux some critical direction of length at most one in
the exponential normalization has concavity above one half.  This is a SUFFICIENT condition
for the joint form, and it is stronger than the joint form needs.

This commit made the Prop strictly WEAKER.  The hypotheses after the assembly diagonal are
exactly what a crux supplies through `SixThreeCrux.exists_tightSelection_assembly_annihilator`,
in the same order: the weight annihilator, the nonnegativity, the multiplier sum one, the
weight sum one, and the commutation of the assembly with the chart.  The commutation IS the
chart stationarity.  Without it the Gram annihilation, the assembly bound, and the chart-block
trace are unavailable to a prover.  The numeric certification used the stationary multiplier
only, so the measured margins describe this weakened Prop and not the old one. -/
def ConcavityTopEigenvalueHalf : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (multiplier : Finset (Fin 6) → ℝ),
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
    ∀ frameV frameK : Matrix (Fin 6) (Fin 3) ℝ,
      frameVᵀ * frameV = 1 → frameV * frameVᵀ = (chartPointOfDesign crux.design).chart →
      frameKᵀ * frameK = 1 → frameVᵀ * frameK = 0 →
      ∃ (X : Matrix (Fin 3) (Fin 3) ℝ) (weightDir : Fin 6 → ℝ)
        (testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
        (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart
                (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) weightDir (tightDir triple) = 0)
          ∧ 4 * (∑ rowIndex : Fin 3, ∑ colIndex : Fin 3, X rowIndex colIndex ^ 2) ≤ 1
          ∧ 2⁻¹ < averageConcavity (chartPointOfDesign crux.design)
              (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir testVec
              (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) weightDir

/-- **THE CONCAVITY HALF IS A SUFFICIENT CONDITION FOR THE SPECTRAL LAW.**  The assembly half
is a theorem, and the chart block of the assembly is positive semidefinite, so its smallest
eigenvalue is a floor at zero.  The gap is at most one half.  The route is wasteful, because
the true requirement `lambda_max(Kb) - lambda_min(R)` lies in `[0.235702, 0.408535]` on the
honest window.  The open statement of the chain is the joint form
`SpectralGapDescentLawSixThree`, not this one. -/
theorem spectralGapDescentLaw_of_concavityHalf (hconcavityHalf : ConcavityTopEigenvalueHalf) :
    SpectralGapDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    frameV frameK hunitV hchartV hunitK hcross
  obtain ⟨X, weightDir, testVec, hdirSum, hsupport, hflat, hlength, hconcavity⟩ :=
    hconcavityHalf crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
      hweightSum hcommute frameV frameK hunitV hchartV hunitK hcross
  have hcard : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      triple.card ≤ 3 := fun triple hmem =>
    le_of_eq ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
  have hsupportTight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightDir triple atomIndex = 0 :=
    fun triple hmem => (htight triple hmem).hasSupport
  refine ⟨X, weightDir, testVec, 2⁻¹, 0, hdirSum, hsupport, hflat,
    fun probe => frameBlock_assembly_le_half hnonneg hcard hsupportTight hassembly hunitK probe,
    fun probe => ?_, ?_⟩
  · rw [zero_mul]
    exact nonneg_frameBlock_assembly hnonneg frameV probe
  · have hnonnegLength : 0 ≤ ∑ rowIndex : Fin 3, ∑ colIndex : Fin 3, X rowIndex colIndex ^ 2 :=
      Finset.sum_nonneg fun rowIndex _ => Finset.sum_nonneg fun colIndex _ => sq_nonneg _
    nlinarith [hlength, hconcavity]

/-! ## THE CONCAVITY IN CLOSED FORM

A level block is positive semidefinite with the tight vector in its kernel, so its
determinant vanishes.  Cayley-Hamilton at determinant zero then reads

    `tr M * M - M * M = e2 * (1 - y y^T)`,

with `e2` the sum of the three two by two principal minors, which is the product of the two
positive eigenvalues.  That relation is the whole input, and it gives the pseudo-inverse in
closed form, with no eigenvalue and no limit:

    `M^+ = (tr M (1 - y y^T) - M)/e2`.

A numeric fork verified the two identities at 256 bits: the product `M M^+` equals the
projector off the tight vector to `5.8e-77`, and `M^+` annihilates the tight vector to
`3.5e-77`. -/

/-- **THE LEVEL BLOCK PSEUDO-INVERSE** in closed form. -/
noncomputable def levelPseudoInverse (level : Matrix (Fin 3) (Fin 3) ℝ)
    (tightVec : Fin 3 → ℝ) (secondInvariant : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  secondInvariant⁻¹ • (Matrix.trace level • (1 - atomMatrix tightVec) - level)

/-- The projector off the tight vector fixes every orthogonal probe. -/
theorem one_sub_atomMatrix_mulVec_of_orthogonal {tightVec probe : Fin 3 → ℝ}
    (horthogonal : tightVec ⬝ᵥ probe = 0) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix tightVec) *ᵥ probe = probe := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, atomMatrix_mulVec_eq_dotProduct_smul, horthogonal,
    zero_smul, sub_zero]

/-- **THE PSEUDO-INVERSE INVERTS THE LEVEL BLOCK OFF THE TIGHT VECTOR.** -/
theorem mulVec_levelPseudoInverse_mulVec {level : Matrix (Fin 3) (Fin 3) ℝ}
    {tightVec : Fin 3 → ℝ} {secondInvariant : ℝ} (hsecond : secondInvariant ≠ 0)
    (hrelation : Matrix.trace level • level - level * level
      = secondInvariant • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix tightVec))
    {probe : Fin 3 → ℝ} (horthogonal : tightVec ⬝ᵥ probe = 0) :
    level *ᵥ (levelPseudoInverse level tightVec secondInvariant *ᵥ probe) = probe := by
  have hinner : levelPseudoInverse level tightVec secondInvariant *ᵥ probe
      = secondInvariant⁻¹ • (Matrix.trace level • probe - level *ᵥ probe) := by
    rw [levelPseudoInverse, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      one_sub_atomMatrix_mulVec_of_orthogonal horthogonal]
  have houter : level *ᵥ (Matrix.trace level • probe - level *ᵥ probe)
      = (Matrix.trace level • level - level * level) *ᵥ probe := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec]
  rw [hinner, Matrix.mulVec_smul, houter, hrelation, Matrix.smul_mulVec,
    one_sub_atomMatrix_mulVec_of_orthogonal horthogonal, smul_smul,
    inv_mul_cancel₀ hsecond, one_smul]

/-- **THE CONCAVITY OF A MOTION IN CLOSED FORM**, with no pseudo-inverse in the reading:
`|u|^2` in the `M^+` norm is `(tr M |u|^2 - u^T M u)/e2`. -/
theorem dotProduct_levelPseudoInverse_mulVec (level : Matrix (Fin 3) (Fin 3) ℝ)
    (tightVec : Fin 3 → ℝ) (secondInvariant : ℝ) {probe : Fin 3 → ℝ}
    (horthogonal : tightVec ⬝ᵥ probe = 0) :
    probe ⬝ᵥ (levelPseudoInverse level tightVec secondInvariant *ᵥ probe)
      = (Matrix.trace level * (probe ⬝ᵥ probe) - probe ⬝ᵥ (level *ᵥ probe))
        / secondInvariant := by
  rw [levelPseudoInverse, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    one_sub_atomMatrix_mulVec_of_orthogonal horthogonal, dotProduct_smul, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

/-- **THE CONCAVITY FLOOR.**  With a Rayleigh cap on the level block, the concavity of a
motion is at least the trace minus the cap, over the second invariant. -/
theorem le_dotProduct_levelPseudoInverse_mulVec {level : Matrix (Fin 3) (Fin 3) ℝ}
    {tightVec : Fin 3 → ℝ} {secondInvariant cap : ℝ} (hsecond : 0 < secondInvariant)
    {probe : Fin 3 → ℝ} (horthogonal : tightVec ⬝ᵥ probe = 0)
    (hcap : probe ⬝ᵥ (level *ᵥ probe) ≤ cap * (probe ⬝ᵥ probe)) :
    (Matrix.trace level - cap) * (probe ⬝ᵥ probe) / secondInvariant
      ≤ probe ⬝ᵥ (levelPseudoInverse level tightVec secondInvariant *ᵥ probe) := by
  rw [dotProduct_levelPseudoInverse_mulVec level tightVec secondInvariant horthogonal]
  have hkey : (Matrix.trace level - cap) * (probe ⬝ᵥ probe)
      ≤ Matrix.trace level * (probe ⬝ᵥ probe) - probe ⬝ᵥ (level *ᵥ probe) := by
    nlinarith [hcap]
  gcongr

/-! ## THE PER-ATOM SPLIT OF THE ASSEMBLY DIAGONAL

The assembly diagonal is one sixth at every atom, and the two frames split it:

    `k_c^T (K0^T Xi K0) k_c = 1/6 - v_c^T (V0^T Xi V0) v_c`,   `k_c = K0^T e_c`,
    `v_c = V0^T e_c`.

The cross term vanishes exactly when `V0^T Xi K0 = 0`, which is the commutation of the
assembly with the chart.  So the complement block reaches one at an atom only when the
chart block vanishes there, which forces the level to be minus one sixth, and the kernel
bound `v > -37/1000` excludes it.  This is the first step of any proof of the assembly
half. -/

/-- A frame compression pairs the spread probes, with two frames and two probes. -/
theorem dotProduct_frameBlock_mulVec_pair (frameLeft frameRight : Matrix (Fin 6) (Fin 3) ℝ)
    (form : Matrix (Fin 6) (Fin 6) ℝ) (probeLeft probeRight : Fin 3 → ℝ) :
    probeLeft ⬝ᵥ ((frameLeftᵀ * form * frameRight) *ᵥ probeRight)
      = (frameLeft *ᵥ probeLeft) ⬝ᵥ (form *ᵥ (frameRight *ᵥ probeRight)) := by
  rw [show frameLeftᵀ * form * frameRight = frameLeftᵀ * (form * frameRight) from by
      simp [Matrix.mul_assoc],
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
    dotProduct_mulVec_transpose frameLeft (form *ᵥ (frameRight *ᵥ probeRight)) probeLeft,
    dotProduct_comm]

/-- The coordinate probe reads the diagonal entry of a form. -/
theorem dotProduct_single_mulVec_single_diagonal (form : Matrix (Fin 6) (Fin 6) ℝ) (atomIndex : Fin 6) :
    (Pi.single atomIndex (1 : ℝ)) ⬝ᵥ (form *ᵥ Pi.single atomIndex (1 : ℝ))
      = form atomIndex atomIndex := by
  rw [Matrix.mulVec_single, single_dotProduct]
  simp

/-- **THE PER-ATOM SPLIT.**  With the two frames complete and the cross block of the
assembly zero, the two block forms at an atom add to the assembly diagonal. -/
theorem dotProduct_chartBlock_add_complementBlock_eq {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (hcomplete : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (hcrossBlock : frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameK = 0)
    (atomIndex : Fin 6) :
    (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ))
        ⬝ᵥ ((frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
          *ᵥ (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
      + (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ))
        ⬝ᵥ ((frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
          *ᵥ (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
      = chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex := by
  have hsplit : frameV *ᵥ (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ))
      + frameK *ᵥ (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ)) = Pi.single atomIndex (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hcomplete,
      Matrix.one_mulVec]
  have hcrossOther : frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameV = 0 := by
    have hstep : (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)ᵀ
        = (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [hcrossBlock]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_chartAssemblyMatrix, Matrix.transpose_zero, ← Matrix.mul_assoc] at hstep
    exact hstep
  have hcrossVK : (frameV *ᵥ (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
      ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir
        *ᵥ (frameK *ᵥ (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))) = 0 := by
    rw [← dotProduct_frameBlock_mulVec_pair frameV frameK, hcrossBlock, Matrix.zero_mulVec,
      dotProduct_zero]
  have hcrossKV : (frameK *ᵥ (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
      ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir
        *ᵥ (frameV *ᵥ (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))) = 0 := by
    rw [← dotProduct_frameBlock_mulVec_pair frameK frameV, hcrossOther, Matrix.zero_mulVec,
      dotProduct_zero]
  have hexpand : Pi.single atomIndex (1 : ℝ)
        ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir *ᵥ Pi.single atomIndex (1 : ℝ))
      = (frameV *ᵥ (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
          ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir
            *ᵥ (frameV *ᵥ (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ))))
        + (frameK *ᵥ (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
          ⬝ᵥ (chartAssemblyMatrix family multiplier tightDir
            *ᵥ (frameK *ᵥ (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))) := by
    conv_lhs => rw [← hsplit]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcrossVK, hcrossKV]
    ring
  rw [dotProduct_frameBlock_mulVec_pair, dotProduct_frameBlock_mulVec_pair, ← hexpand,
    dotProduct_single_mulVec_single_diagonal]

/-! ## THE TWO HYPOTHESES DISCHARGED

The Cayley-Hamilton relation of a three by three block is a theorem, by the entrywise
expansion of the determinant.  At a kernel vector of the block the determinant vanishes, so

    `M (M^2 - (tr M) M + e_2(M)) = 0`.

If the kernel is the line through the tight vector, the second factor is `e_2` times the
projector onto that line, which is the relation the closed form of the pseudo-inverse
needs.  For a positive semidefinite block the kernel condition is exactly `e_2 <> 0`,
because `e_2` is the product of the two other eigenvalues.

The commutation of the assembly with the chart is a FIELD of the kernel stationarity datum
(`Gtz.IsChartStationaryData.assembly_commutes`), and the kernel assembly is this module's
assembly matrix.  So the cross block of the assembly between the two frames vanishes at
every crux, and the per-atom split is unconditional there. -/

/-- The assembly matrix of this module is the kernel's multiplier assembly. -/
theorem chartAssemblyMatrix_eq_chartMultiplierAssembly (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    chartAssemblyMatrix family multiplier tightDir
      = chartMultiplierAssembly family multiplier tightDir := rfl

/-- **THE CROSS BLOCK VANISHES UNDER COMMUTATION.**  A form that commutes with the chart
has no block between the chart frame and the complement frame. -/
theorem crossBlock_eq_zero_of_commute {chart form : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hcross : frameVᵀ * frameK = 0)
    (hcommute : chart * form = form * chart) :
    frameVᵀ * form * frameK = 0 := by
  have hstep : frameVᵀ * (chart * form) * frameK = frameVᵀ * (form * chart) * frameK := by
    rw [hcommute]
  rw [← hchartV,
    show frameVᵀ * (frameV * frameVᵀ * form) * frameK
      = (frameVᵀ * frameV) * (frameVᵀ * form * frameK) from by simp [Matrix.mul_assoc],
    hunitV, Matrix.one_mul,
    show frameVᵀ * (form * (frameV * frameVᵀ)) * frameK
      = (frameVᵀ * form * frameV) * (frameVᵀ * frameK) from by simp [Matrix.mul_assoc],
    hcross, Matrix.mul_zero] at hstep
  exact hstep

/-- A matrix reads its entry against a coordinate probe. -/
theorem mulVec_single_one_eq_entry {size : ℕ} (form : Matrix (Fin size) (Fin size) ℝ)
    (colIndex rowIndex : Fin size) :
    (form *ᵥ Pi.single colIndex (1 : ℝ)) rowIndex = form rowIndex colIndex := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']

/-- **CAYLEY-HAMILTON AT SIZE THREE**, by the entrywise expansion of the determinant. -/
theorem cayleyHamiltonThree (form : Matrix (Fin 3) (Fin 3) ℝ) :
    form * form * form - Matrix.trace form • (form * form) + secondInvariantThree form • form
      = form.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace_fin_three,
      Matrix.det_fin_three, secondInvariantThree] <;> ring

/-- **THE KERNEL RELATION OF A LEVEL BLOCK.**  A symmetric block whose kernel is the line
through a unit vector obeys `tr M * M - M * M = e_2 (1 - y y^T)`. -/
theorem trace_smul_sub_mul_self_eq_secondInvariant_smul {level : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymmetric : levelᵀ = level) {tightVec : Fin 3 → ℝ}
    (hunit : tightVec ⬝ᵥ tightVec = 1) (hkernel : level *ᵥ tightVec = 0)
    (hsimple : ∀ probe : Fin 3 → ℝ,
      level *ᵥ probe = 0 → probe = (tightVec ⬝ᵥ probe) • tightVec) :
    Matrix.trace level • level - level * level
      = secondInvariantThree level • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix tightVec) := by
  classical
  have hnonzero : tightVec ≠ 0 := by
    intro hzero
    rw [hzero] at hunit
    simp at hunit
  have hdet : level.det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff).mp ⟨tightVec, hnonzero, hkernel⟩
  have hcayley := cayleyHamiltonThree level
  rw [hdet, zero_smul] at hcayley
  have hproduct : level * (level * level - Matrix.trace level • level
      + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc]
    exact hcayley
  have hsecondSym : (level * level - Matrix.trace level • level
        + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ
      = level * level - Matrix.trace level • level
        + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_one, hsymmetric]
  have hsecondTight : (level * level - Matrix.trace level • level
        + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ tightVec
      = secondInvariantThree level • tightVec := by
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hkernel, Matrix.mulVec_zero, smul_zero,
      sub_zero, zero_add]
  have hcolumns : ∀ probe : Fin 3 → ℝ,
      (level * level - Matrix.trace level • level
          + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ probe
        = secondInvariantThree level • (atomMatrix tightVec *ᵥ probe) := by
    intro probe
    have hin : level *ᵥ ((level * level - Matrix.trace level • level
        + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ probe) = 0 := by
      rw [Matrix.mulVec_mulVec, hproduct, Matrix.zero_mulVec]
    have hline := hsimple _ hin
    have hpair : tightVec ⬝ᵥ ((level * level - Matrix.trace level • level
          + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ probe)
        = secondInvariantThree level * (tightVec ⬝ᵥ probe) := by
      have hadjoint := dotProduct_mulVec_transpose (level * level
        - Matrix.trace level • level
        + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)) tightVec probe
      rw [hsecondSym, hsecondTight, smul_dotProduct, smul_eq_mul] at hadjoint
      exact hadjoint.symm
    rw [hline, hpair, atomMatrix_mulVec_eq_dotProduct_smul, smul_smul]
  have hmatrix : level * level - Matrix.trace level • level
        + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = secondInvariantThree level • atomMatrix tightVec := by
    ext rowIndex colIndex
    have hentry := congrFun (hcolumns (Pi.single colIndex 1)) rowIndex
    rw [mulVec_single_one_eq_entry, Pi.smul_apply, mulVec_single_one_eq_entry, smul_eq_mul] at hentry
    rw [Matrix.smul_apply, smul_eq_mul]
    exact hentry
  have hrearrange : Matrix.trace level • level - level * level
      = secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (level * level - Matrix.trace level • level
          + secondInvariantThree level • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    abel
  rw [hrearrange, hmatrix, smul_sub]

/-- **THE PSEUDO-INVERSE INVERTS THE BLOCK, WITH NO RELATION ASSUMED.** -/
theorem mulVec_levelPseudoInverse_mulVec_of_kernel {level : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymmetric : levelᵀ = level) {tightVec : Fin 3 → ℝ}
    (hunit : tightVec ⬝ᵥ tightVec = 1) (hkernel : level *ᵥ tightVec = 0)
    (hsimple : ∀ probe : Fin 3 → ℝ,
      level *ᵥ probe = 0 → probe = (tightVec ⬝ᵥ probe) • tightVec)
    (hsecond : secondInvariantThree level ≠ 0)
    {probe : Fin 3 → ℝ} (horthogonal : tightVec ⬝ᵥ probe = 0) :
    level *ᵥ (levelPseudoInverse level tightVec (secondInvariantThree level) *ᵥ probe)
      = probe :=
  mulVec_levelPseudoInverse_mulVec hsecond
    (trace_smul_sub_mul_self_eq_secondInvariant_smul hsymmetric hunit hkernel hsimple) horthogonal

/-- **THE PER-ATOM SPLIT AT A COMMUTING ASSEMBLY.**  With the two frames complete and the
assembly commuting with the chart, the two block forms at an atom add to one sixth. -/
theorem dotProduct_chartBlock_add_complementBlock_eq_inv_six
    {chart : Matrix (Fin 6) (Fin 6) ℝ} {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hchartK : frameK * frameKᵀ = 1 - chart)
    (hcross : frameVᵀ * frameK = 0)
    (hcommute : chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * chart)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (atomIndex : Fin 6) :
    (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ))
        ⬝ᵥ ((frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
          *ᵥ (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
      + (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ))
        ⬝ᵥ ((frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
          *ᵥ (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
      = (6 : ℝ)⁻¹ := by
  have hcomplete : frameV * frameVᵀ + frameK * frameKᵀ = 1 := by
    rw [hchartV, hchartK]
    abel
  rw [dotProduct_chartBlock_add_complementBlock_eq hcomplete
      (crossBlock_eq_zero_of_commute hunitV hchartV hcross hcommute) atomIndex,
    chartAssemblyMatrix_diagonal_eq, hassembly atomIndex]

/-- **THE PER-ATOM SPLIT AT A CRUX**, with no hypothesis at all: the kernel datum supplies
the commutation and the assembly diagonal, and the kernel factorization supplies the two
frames. -/
theorem SixThreeCrux.exists_frames_chartBlock_add_complementBlock_eq_inv_six
    (crux : SixThreeCrux) :
    ∃ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ)
      (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ frameVᵀ * frameV = 1 ∧ frameV * frameVᵀ = (chartPointOfDesign crux.design).chart
      ∧ frameKᵀ * frameK = 1 ∧ frameK * frameKᵀ = 1 - (chartPointOfDesign crux.design).chart
      ∧ frameVᵀ * frameK = 0
      ∧ ∀ atomIndex : Fin 6,
        (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ))
            ⬝ᵥ ((frameVᵀ * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
              multiplier tightDir * frameV) *ᵥ (frameVᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
          + (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ))
            ⬝ᵥ ((frameKᵀ * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
              multiplier tightDir * frameK) *ᵥ (frameKᵀ *ᵥ Pi.single atomIndex (1 : ℝ)))
          = (6 : ℝ)⁻¹ := by
  obtain ⟨tightDir, multiplier, htight, hassembly, -, -, -, -, hcommute⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  obtain ⟨frameV, frameK, hunitV, hchartV, hunitK, hchartK, hcross⟩ :=
    exists_chartFrames (chartPointOfDesign crux.design)
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  exact ⟨tightDir, multiplier, frameV, frameK, htight, hunitV, hchartV, hunitK, hchartK, hcross,
    fun atomIndex => dotProduct_chartBlock_add_complementBlock_eq_inv_six hunitV hchartV hchartK
      hcross hcommuteBlock hassembly atomIndex⟩

/-! ## THE AMBIENT TRACE IN CLOSED FORM

The trace certificate needs the ambient sum of the second-order form over a basis of the
fourteen ambient directions: the nine chart directions and the five sum-zero weight
directions.  Two identities make that sum closed form in datum quantities, with no projector
and with no pseudo-inverse of the Gram matrix.  A numeric fork confirmed the two at 256 bits,
with residual `5.5e-73` and `5.2e-77`.

The first identity sums the outer square of the velocity over the nine chart directions.
With `P1(X) = K0 X V0^T + V0 X^T K0^T`, and `a_T` and `b_T` the two frame parts of the tight
vector,

    sum_X P1(X) y_T (P1(X) y_T)^T
      = |a_T|^2 (1 - P) + |b_T|^2 P + (1 - P) y_T y_T^T P + P y_T y_T^T (1 - P).

The proof is four term-by-term sums over the matrix units.  The two scalars are the LEVEL
READING `s_T = sum_{c in T} (t_c + v) (y_T c)^2`, which is `y_T^T P y_T`, and its complement
`1 - s_T`.  The plain weight sum `tau_T + v` is NOT the correct scalar.  The two agree only
when the tight vector is flat on its triple.

The second identity sums over the five sum-zero weight directions, with the product of two
vectors taken atom by atom:

    sum_dt (dt y_T)(dt y_T)^T = diagonal(y_T^2) - y_T y_T^T / 6.

The hypothesis is the completeness relation of the five directions together with the
normalized all-ones direction, and that relation is the only content the proof uses.

The curvature half of the ambient trace is exact and short.  The curvature vanishes on the
weight directions, because it depends on the chart part alone.  Over the nine chart
directions the two trace terms give `3 tr(Kb)` and `3 tr(R)`.  The pinned traces
`tr(R) = 1/6 + v` and `tr(Kb) + tr(R) = 1` leave `2 - 6 v`.  `averageCurvature` carries a
factor four beside this reading, from the Cayley normalization.

This section does NOT state the trace certificate.  That is a separate open statement. -/

/-- A matrix applied to a one-point update of the zero vector reads one column entry. -/
theorem mulVec_update_zero_apply {rows cols : ℕ} (form : Matrix (Fin rows) (Fin cols) ℝ)
    (colIndex : Fin cols) (value : ℝ) (rowIndex : Fin rows) :
    (form *ᵥ Function.update (0 : Fin cols → ℝ) colIndex value) rowIndex
      = form rowIndex colIndex * value := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single colIndex]
  · simp
  · intro other _ hne
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ colIndex) hnot

/-- **THE CHART VELOCITY** `P1(X) = K0 X V0^T + V0 X^T K0^T` of a chart direction.  The
definition carries NO factor, so the summed identity below is the plain one. -/
noncomputable def chartVelocityMatrix (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (dir : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  frameK * dir * frameVᵀ + frameV * dirᵀ * frameKᵀ

/-- The velocity of a matrix unit reads one column of each frame. -/
theorem chartVelocityMatrix_single_mulVec_apply (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (rowDir colDir : Fin 3) (tightVec : Fin 6 → ℝ) (atomIndex : Fin 6) :
    (chartVelocityMatrix frameV frameK (Matrix.single rowDir colDir (1 : ℝ)) *ᵥ tightVec)
        atomIndex
      = frameK atomIndex rowDir * (frameVᵀ *ᵥ tightVec) colDir
        + frameV atomIndex colDir * (frameKᵀ *ᵥ tightVec) rowDir := by
  rw [chartVelocityMatrix, Matrix.add_mulVec, Pi.add_apply, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.transpose_single, Matrix.single_mulVec, Matrix.single_mulVec,
    mulVec_update_zero_apply, mulVec_update_zero_apply]
  ring

/-- **THE FIRST AMBIENT IDENTITY.**  The outer square of the velocity, summed over the nine
matrix units, is closed form in the two frame parts of the tight vector.  No projector and
no pseudo-inverse enter.  The velocity is the plain `P1(X)`, with no factor, so the right side
carries no factor either. -/
theorem sum_chartVelocityMatrix_atomMatrix_eq {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hchartV : frameV * frameVᵀ = chart)
    (hchartK : frameK * frameKᵀ = 1 - chart) (tightVec : Fin 6 → ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        atomMatrix (chartVelocityMatrix frameV frameK
          (Matrix.single rowDir colDir (1 : ℝ)) *ᵥ tightVec)
      = ((frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec)) • (1 - chart)
        + ((frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec)) • chart
        + Matrix.vecMulVec ((1 - chart) *ᵥ tightVec) (chart *ᵥ tightVec)
        + Matrix.vecMulVec (chart *ᵥ tightVec) ((1 - chart) *ᵥ tightVec) := by
  have hcomplement : ∀ rowIndex colIndex : Fin 6,
      ∑ dirIndex : Fin 3, frameK rowIndex dirIndex * frameK colIndex dirIndex
        = (1 - chart) rowIndex colIndex := by
    intro rowIndex colIndex
    rw [← hchartK]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hchart : ∀ rowIndex colIndex : Fin 6,
      ∑ dirIndex : Fin 3, frameV rowIndex dirIndex * frameV colIndex dirIndex
        = chart rowIndex colIndex := by
    intro rowIndex colIndex
    rw [← hchartV]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hcomplementVec : ∀ rowIndex : Fin 6,
      ∑ dirIndex : Fin 3, frameK rowIndex dirIndex * (frameKᵀ *ᵥ tightVec) dirIndex
        = ((1 - chart) *ᵥ tightVec) rowIndex := by
    intro rowIndex
    rw [← hchartK, ← Matrix.mulVec_mulVec]
    rfl
  have hchartVec : ∀ rowIndex : Fin 6,
      ∑ dirIndex : Fin 3, frameV rowIndex dirIndex * (frameVᵀ *ᵥ tightVec) dirIndex
        = (chart *ᵥ tightVec) rowIndex := by
    intro rowIndex
    rw [← hchartV, ← Matrix.mulVec_mulVec]
    rfl
  have hchartLength : (frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec)
      = ∑ dirIndex : Fin 3, (frameVᵀ *ᵥ tightVec) dirIndex * (frameVᵀ *ᵥ tightVec) dirIndex :=
    rfl
  have hcomplementLength : (frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec)
      = ∑ dirIndex : Fin 3, (frameKᵀ *ᵥ tightVec) dirIndex * (frameKᵀ *ᵥ tightVec) dirIndex :=
    rfl
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, atomMatrix,
    Matrix.vecMulVec_apply, chartVelocityMatrix_single_mulVec_apply,
    ← hcomplement, ← hchart, ← hcomplementVec, ← hchartVec, hchartLength, hcomplementLength,
    Fin.sum_univ_three]
  ring

/-- **THE FIRST SCALAR IS THE LEVEL READING** `s_T = sum_c (t_c + v) (y_T c)^2`, and not the
plain weight sum of the triple. -/
theorem dotProduct_frameChartBlock_sq_eq {point : ChartPoint 6 3} {value : ℝ}
    {subset : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {frameV : Matrix (Fin 6) (Fin 3) ℝ}
    (hchartV : frameV * frameVᵀ = point.chart)
    (htight : IsChartTightDirection point.chart point.weight value subset tightVec) :
    (frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec)
      = value + ∑ atomIndex : Fin 6, point.weight atomIndex * tightVec atomIndex ^ 2 := by
  rw [dotProduct_mulVec_transpose frameV tightVec (frameVᵀ *ᵥ tightVec), Matrix.mulVec_mulVec,
    hchartV, dotProduct_chart_mulVec_of_isChartTightDirection htight]

/-- **THE SECOND SCALAR IS THE COMPLEMENT** `1 - s_T`, because the tight vector is a unit
vector. -/
theorem dotProduct_frameComplementBlock_sq_eq {point : ChartPoint 6 3} {value : ℝ}
    {subset : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (hchartK : frameK * frameKᵀ = 1 - point.chart)
    (htight : IsChartTightDirection point.chart point.weight value subset tightVec) :
    (frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec)
      = 1 - (value + ∑ atomIndex : Fin 6, point.weight atomIndex * tightVec atomIndex ^ 2) := by
  rw [dotProduct_mulVec_transpose frameK tightVec (frameKᵀ *ᵥ tightVec), Matrix.mulVec_mulVec,
    hchartK, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, htight.isUnit,
    dotProduct_chart_mulVec_of_isChartTightDirection htight]

/-- **THE SECOND AMBIENT IDENTITY.**  The outer square of the weight motion, summed over the
five sum-zero directions, is the diagonal of the squared tight vector minus one sixth of its
outer square.  The hypothesis is the completeness relation of the five directions together
with the normalized all-ones direction. -/
theorem sum_weightDirection_atomMatrix_eq (weightBasis : Fin 5 → (Fin 6 → ℝ))
    (tightVec : Fin 6 → ℝ)
    (hcomplete : ∀ rowIndex colIndex : Fin 6,
      (∑ dirIndex : Fin 5, weightBasis dirIndex rowIndex * weightBasis dirIndex colIndex)
          + (6 : ℝ)⁻¹
        = if rowIndex = colIndex then 1 else 0) :
    ∑ dirIndex : Fin 5,
        atomMatrix (fun atomIndex => weightBasis dirIndex atomIndex * tightVec atomIndex)
      = Matrix.diagonal (fun atomIndex => tightVec atomIndex ^ 2)
        - (6 : ℝ)⁻¹ • atomMatrix tightVec := by
  ext rowIndex colIndex
  have hbasis : ∑ dirIndex : Fin 5, weightBasis dirIndex rowIndex * weightBasis dirIndex colIndex
      = (if rowIndex = colIndex then (1 : ℝ) else 0) - (6 : ℝ)⁻¹ := by
    rw [← hcomplete rowIndex colIndex]; ring
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, atomMatrix,
    Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  have hfactor : ∀ dirIndex : Fin 5,
      weightBasis dirIndex rowIndex * tightVec rowIndex
          * (weightBasis dirIndex colIndex * tightVec colIndex)
        = (tightVec rowIndex * tightVec colIndex)
          * (weightBasis dirIndex rowIndex * weightBasis dirIndex colIndex) :=
    fun dirIndex => by ring
  rw [Finset.sum_congr rfl fun dirIndex _ => hfactor dirIndex, ← Finset.mul_sum, hbasis]
  by_cases hsame : rowIndex = colIndex
  · subst hsame; simp; ring
  · simp [hsame]; ring

/-- The outer product of two images is the conjugate of the outer product. -/
theorem vecMulVec_mulVec_mulVec {rows cols : ℕ} (left right : Matrix (Fin rows) (Fin cols) ℝ)
    (vecLeft vecRight : Fin cols → ℝ) :
    Matrix.vecMulVec (left *ᵥ vecLeft) (right *ᵥ vecRight)
      = left * Matrix.vecMulVec vecLeft vecRight * rightᵀ := by
  ext rowIndex colIndex
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The conjugate of a form by the matrix units, summed, is three times its trace. -/
theorem sum_trace_single_transpose_conj (form : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        Matrix.trace ((Matrix.single rowDir colDir (1 : ℝ))ᵀ * form
          * Matrix.single rowDir colDir (1 : ℝ))
      = 3 * Matrix.trace form := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
  ring

/-- The other conjugate of a form by the matrix units, summed, is three times its trace. -/
theorem sum_trace_single_conj (form : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        Matrix.trace (Matrix.single rowDir colDir (1 : ℝ) * form
          * (Matrix.single rowDir colDir (1 : ℝ))ᵀ)
      = 3 * Matrix.trace form := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
  ring

/-- **THE CURVATURE VANISHES ON THE WEIGHT DIRECTIONS.**  It depends on the chart part alone,
so the ambient form on the five sum-zero weight directions IS the concavity. -/
theorem chartStraightCurvatureMatrix_zero (projection : Matrix (Fin 6) (Fin 6) ℝ) :
    chartStraightCurvatureMatrix projection (0 : Matrix (Fin 6) (Fin 6) ℝ) = 0 := by
  simp [chartStraightCurvatureMatrix]

/-- **THE CURVATURE HALF OF THE AMBIENT TRACE IS `2 - 6 v`.**  The two trace terms give three
times each block trace, and the pinned traces `tr(R) = 1/6 + v` and `tr(Kb) + tr(R) = 1`
leave `2 - 6 v`.  `averageCurvature` carries a factor four beside this reading. -/
theorem sum_traceCurvature_eq {point : ChartPoint 6 3} {value : ℝ}
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (hchartV : frameV * frameVᵀ = point.chart)
    (hchartK : frameK * frameKᵀ = 1 - point.chart)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight value triple (tightDir triple))
    (hmulSum : ∑ triple ∈ family, multiplier triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweightSum : ∑ atomIndex : Fin 6, point.weight atomIndex = 1) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        (Matrix.trace ((Matrix.single rowDir colDir (1 : ℝ))ᵀ
            * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
            * Matrix.single rowDir colDir (1 : ℝ))
          - Matrix.trace (Matrix.single rowDir colDir (1 : ℝ)
            * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
            * (Matrix.single rowDir colDir (1 : ℝ))ᵀ))
      = 2 - 6 * value := by
  have hsplit : ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
      (Matrix.trace ((Matrix.single rowDir colDir (1 : ℝ))ᵀ
          * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
          * Matrix.single rowDir colDir (1 : ℝ))
        - Matrix.trace (Matrix.single rowDir colDir (1 : ℝ)
          * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
          * (Matrix.single rowDir colDir (1 : ℝ))ᵀ))
      = (∑ rowDir : Fin 3, ∑ colDir : Fin 3,
          Matrix.trace ((Matrix.single rowDir colDir (1 : ℝ))ᵀ
            * (frameKᵀ * chartAssemblyMatrix family multiplier tightDir * frameK)
            * Matrix.single rowDir colDir (1 : ℝ)))
        - ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
          Matrix.trace (Matrix.single rowDir colDir (1 : ℝ)
            * (frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameV)
            * (Matrix.single rowDir colDir (1 : ℝ))ᵀ) := by
    simp only [Finset.sum_sub_distrib]
  rw [hsplit, sum_trace_single_transpose_conj, sum_trace_single_conj,
    trace_complementFrameBlock_assembly_eq hchartK htight hmulSum hassembly hweightSum,
    trace_frameBlock_assembly_eq hchartV htight hmulSum hassembly hweightSum]
  ring

/-! ## THE WEIGHT BLOCK IS TRANSVERSE

The five sum-zero weight directions carry no curvature.  The ambient form there IS the
concavity.  Two short facts pin that block.

The first fact is the connectivity law.  At a crux, take a sum-zero weight direction with
zero concavity.  The concavity term of a block vanishes only when the motion lies in the
kernel of the level block.  Each active block then reads `diagonal(dt) y_T = alpha_T y_T`.
That relation makes `diagonal(dt)` commute with the assembly.  One entry of the commutator
reads `dt_r Xi[r,c] = Xi[r,c] dt_c`.

The direction is then constant along every nonzero entry of the assembly.  A connected
assembly graph forces `dt = 0`, and the concavity is positive definite on the five weight
directions.  The connectivity holds at 18 of 18 window data and at 57 of 58 large data.  Do
NOT state a positive floor on the off-diagonal entries of the assembly.  The smallest
absolute off-diagonal entry reaches exactly zero at some window data.

The second fact is the transversality law.  A sum-zero weight direction in the kernel of the
first-order map is orthogonal to every squared tight vector.  The squared tight vectors span
the sum-zero space at the measured data.  A direction orthogonal to its own span is zero.
The weight block meets the critical subspace in ZERO.  That is the reason the certificate
does not reduce to a count of positive directions. -/

/-- A matrix applied on the left of an outer product moves onto the left vector. -/
theorem mul_vecMulVec_eq (form : Matrix (Fin 6) (Fin 6) ℝ) (vecLeft vecRight : Fin 6 → ℝ) :
    form * Matrix.vecMulVec vecLeft vecRight = Matrix.vecMulVec (form *ᵥ vecLeft) vecRight := by
  ext rowIndex colIndex
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A matrix applied on the right of an outer product moves onto the right vector. -/
theorem vecMulVec_mul_eq (form : Matrix (Fin 6) (Fin 6) ℝ) (vecLeft vecRight : Fin 6 → ℝ) :
    Matrix.vecMulVec vecLeft vecRight * form
      = Matrix.vecMulVec vecLeft (formᵀ *ᵥ vecRight) := by
  ext rowIndex colIndex
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A WEIGHT DIRECTION WITH ZERO CONCAVITY COMMUTES WITH THE ASSEMBLY.**  The concavity
term of a block vanishes only when the motion lies in the kernel of the level block.  Each
active block then reads `diagonal(dt) y_T = alpha_T y_T`, which is the hypothesis here. -/
theorem diagonal_commute_chartAssemblyMatrix {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {weightDir : Fin 6 → ℝ}
    (heigen : ∀ triple ∈ family, ∃ scale : ℝ,
      Matrix.diagonal weightDir *ᵥ tightDir triple = scale • tightDir triple) :
    Matrix.diagonal weightDir * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * Matrix.diagonal weightDir := by
  simp only [chartAssemblyMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  obtain ⟨scale, hscale⟩ := heigen triple hmem
  rw [atomMatrix, mul_vecMulVec_eq, vecMulVec_mul_eq, Matrix.diagonal_transpose, hscale]
  congr 1
  ext rowIndex colIndex
  simp [Matrix.vecMulVec_apply]
  ring

/-- **THE COMMUTATOR ENTRY.**  The weight direction takes the same value at the two ends of
every nonzero entry of the assembly. -/
theorem weightDir_eq_of_chartAssemblyMatrix_ne_zero {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {weightDir : Fin 6 → ℝ}
    (hcommute : Matrix.diagonal weightDir * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * Matrix.diagonal weightDir)
    {rowIndex colIndex : Fin 6}
    (hne : chartAssemblyMatrix family multiplier tightDir rowIndex colIndex ≠ 0) :
    weightDir rowIndex = weightDir colIndex := by
  have hentry := congrFun (congrFun hcommute rowIndex) colIndex
  rw [Matrix.mul_apply, Matrix.mul_apply] at hentry
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hentry
  exact mul_right_cancel₀ hne (by linarith [hentry])

/-- The weight direction is constant along every chain of nonzero assembly entries. -/
theorem weightDir_eq_of_assemblyLinked {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {weightDir : Fin 6 → ℝ}
    (hcommute : Matrix.diagonal weightDir * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * Matrix.diagonal weightDir)
    {rowIndex colIndex : Fin 6}
    (hlink : Relation.ReflTransGen
      (fun first second => chartAssemblyMatrix family multiplier tightDir first second ≠ 0)
      rowIndex colIndex) :
    weightDir rowIndex = weightDir colIndex := by
  induction hlink with
  | refl => rfl
  | tail _ hlast ih => exact ih.trans (weightDir_eq_of_chartAssemblyMatrix_ne_zero hcommute hlast)

/-- **A CONNECTED ASSEMBLY GRAPH KILLS THE DIRECTION.**  The weight direction is constant,
and it sums to zero, so it vanishes.  The concavity is then positive definite on the five
sum-zero weight directions.  The connectivity holds at 18 of 18 window data and at 57 of 58
large data.  A positive floor on the off-diagonal entries is FALSE, because the smallest
absolute off-diagonal entry reaches exactly zero at some window data. -/
theorem weightDir_eq_zero_of_assemblyConnected {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {weightDir : Fin 6 → ℝ}
    (hcommute : Matrix.diagonal weightDir * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * Matrix.diagonal weightDir)
    (hconnected : ∀ first second : Fin 6, Relation.ReflTransGen
      (fun left right => chartAssemblyMatrix family multiplier tightDir left right ≠ 0)
      first second)
    (hsum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0) :
    weightDir = 0 := by
  have hconstant : ∀ atomIndex : Fin 6, weightDir atomIndex = weightDir 0 :=
    fun atomIndex => weightDir_eq_of_assemblyLinked hcommute (hconnected atomIndex 0)
  have hsix : (6 : ℝ) * weightDir 0 = 0 := by
    rw [← hsum, Finset.sum_congr rfl fun atomIndex _ => hconstant atomIndex]
    simp
  funext atomIndex
  rw [hconstant atomIndex, Pi.zero_apply]
  linarith

/-- **THE WEIGHT BLOCK IS TRANSVERSE TO THE CRITICAL SUBSPACE.**  A sum-zero weight direction
in the kernel of the first-order map is orthogonal to every squared tight vector.  The
squared tight vectors span the sum-zero space at the measured data, and a direction
orthogonal to its own span is zero.  The five positive directions of the ambient form are
entirely transverse to the critical subspace, which is the reason the certificate does not
reduce to a count of positive directions. -/
theorem weightDir_eq_zero_of_squares_span {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {weightDir : Fin 6 → ℝ}
    (hsum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    (hflat : ∀ triple ∈ family,
      ∑ atomIndex : Fin 6, weightDir atomIndex * tightDir triple atomIndex ^ 2 = 0)
    (hspan : ∃ coeff : Finset (Fin 6) → ℝ, weightDir
      = fun atomIndex => ∑ triple ∈ family,
          coeff triple * (tightDir triple atomIndex ^ 2 - (6 : ℝ)⁻¹)) :
    weightDir = 0 := by
  obtain ⟨coeff, hcoeff⟩ := hspan
  have hzero : ∑ atomIndex : Fin 6, weightDir atomIndex * weightDir atomIndex = 0 := by
    have hstep : ∀ atomIndex : Fin 6, weightDir atomIndex * weightDir atomIndex
        = ∑ triple ∈ family,
          (coeff triple * (weightDir atomIndex * tightDir triple atomIndex ^ 2)
            - coeff triple * ((6 : ℝ)⁻¹ * weightDir atomIndex)) := by
      intro atomIndex
      rw [show weightDir atomIndex = ∑ triple ∈ family,
          coeff triple * (tightDir triple atomIndex ^ 2 - (6 : ℝ)⁻¹) from
        congrFun hcoeff atomIndex, Finset.sum_mul]
      exact Finset.sum_congr rfl fun triple _ => by ring
    rw [Finset.sum_congr rfl fun atomIndex _ => hstep atomIndex, Finset.sum_comm]
    refine Finset.sum_eq_zero fun triple hmem => ?_
    rw [Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [hflat triple hmem, hsum]
    ring
  funext atomIndex
  have hnonneg : ∀ other : Fin 6, other ∈ Finset.univ →
      0 ≤ weightDir other * weightDir other := fun other _ => mul_self_nonneg _
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero atomIndex (Finset.mem_univ _)
  simpa using mul_self_eq_zero.mp hterm

/-! ## THE GRAM MATRIX OF THE FIRST-ORDER MAP

The first-order map sends an ambient direction `(X, dt)` to the active index, with
`Phi_T(X, dt) = 2 b_T^T X a_T - <dt, y_T^2>`.  Its Gram matrix has a closed form in datum
quantities:

    Gram(T, T') = 4 (a_T . a_T')(b_T . b_T') + <y_T^2, y_T'^2> - 1/6.

`chartGramMatrix` carries that form with no frame in the definition.
`sum_single_pairing_eq` gives the chart half over the nine matrix units, and
`sum_weightDirection_pairing_eq` gives the weight half over the five sum-zero directions.

THE GRAM ANNIHILATES THE MULTIPLIER VECTOR.  Stationarity is exactly `Phi^*(mu) = 0`.  The
chart half of the adjoint is the cross block of the assembly, and the chart stationarity
kills it.  The weight half is the sum-zero projection of the assembly diagonal, which is one
sixth times the all-ones vector.  `sum_multiplier_chartGramMatrix_eq_zero` carries the
consequence `Gram mu = 0`.

Three consequences follow.  The Gram has rank at most one less than the active count BY
CONSTRUCTION.  A numeric fork reports a deficiency of exactly one at 17 of 18 window data,
along the multiplier direction, which is neither a degeneracy nor a special case.  NEVER
state the certificate with a plain matrix inverse, because that inverse does not exist.  The
right ambient index set is the orthogonal complement of the multiplier, of dimension one less
than the active count, where the Gram is invertible at 17 of 18 window data.

THE KERNEL OF THE GRAM.  The quadratic form of the Gram is a sum of two squares, four times
the Frobenius norm of the cross block `P Xi_w (1 - P)` plus the centered square sum of the
diagonal of `Xi_w`.  So the kernel is exactly the commuting constant-diagonal assemblies, the
corank is one plus the dimension of the chart-balanced relations, and the uniqueness of the
assembly is the absence of such a relation.  The measured record of the corank is in the
docstring of `assemblyUniqueUpToScale_iff_noChartBalancedRelation`.

THE CONVENTION, because two objects live here and only one carries the numbers.
`chartGramMatrix` is the Gram of `Phi`, whose chart reading has the coefficient TWO.
`sum_single_pairing_eq` states that coefficient in the pairing, so the two agree.  The flat
functional of this module is a DIFFERENT map.  `chartFlatFunctional_of_frames` reads it as
`4 b_T^T X a_T - <dt, y_T^2>`, which is `Phi(2X, dt)`, the chart direction doubled by the
Cayley normalization.  Its Gram over the matrix units has the chart half `16 (a . a')(b . b')`,
four times the chart half here.

The Gram is a bounded object, and these numbers are the coefficient-two numbers, so they
describe `chartGramMatrix` and not the flat functional of the module.  Its smallest nonzero
eigenvalue runs `0.082731` to `0.666667`, and its condition number runs `1.750` to `17.091`.
The floor is at `orb8_59612_184`, eight active blocks at level minus `0.025276`.  The largest
value is exactly two thirds to `2.6e-77` at `orb8_93048_260`, which has a signed symmetry
group of order twelve. -/

/-- The quadratic reading of an outer product is the product of the two dot products. -/
theorem dotProduct_vecMulVec_mulVec_self_pair (vecLeft vecRight probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (Matrix.vecMulVec vecLeft vecRight *ᵥ probe)
      = (probe ⬝ᵥ vecLeft) * (probe ⬝ᵥ vecRight) := by
  rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm vecRight probe]
  ring

/-- **THE GRAM MATRIX** of the first-order map `Phi`, in closed form:
`Gram(T,T') = 4 (a_T . a_T')(b_T . b_T') + <y_T^2, y_T'^2> - 1/6`.  The two chart readings are
`a_T . a_T' = y_T^T P y_T'` and `b_T . b_T' = y_T^T (1 - P) y_T'`, so the definition mentions
no frame.  The chart reading of `Phi` carries the coefficient TWO, and the flat functional of
this module is not `Phi`.  Never build this object through the first-order map. -/
noncomputable def chartGramMatrix (chart : Matrix (Fin 6) (Fin 6) ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (first second : Finset (Fin 6)) : ℝ :=
  4 * ((tightDir first ⬝ᵥ (chart *ᵥ tightDir second))
      * (tightDir first ⬝ᵥ ((1 - chart) *ᵥ tightDir second)))
    + (∑ atomIndex : Fin 6,
        tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2)
    - (6 : ℝ)⁻¹

/-- A form that commutes with an idempotent has a vanishing cross block. -/
theorem chart_mul_assembly_mul_one_sub_chart_eq_zero {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {form : Matrix (Fin 6) (Fin 6) ℝ} (hidem : chart * chart = chart)
    (hcommute : chart * form = form * chart) :
    chart * form * (1 - chart) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hcommute, Matrix.mul_assoc, hidem, sub_self]

/-- The trace of an assembly is the sum of its coefficients, because the tight vectors are unit
vectors. -/
theorem trace_chartAssemblyMatrix_eq_sum {family : Finset (Finset (Fin 6))}
    {coeff : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1) :
    Matrix.trace (chartAssemblyMatrix family coeff tightDir) = ∑ triple ∈ family, coeff triple := by
  have hform := sum_coeff_mul_dotProduct_mulVec_eq_trace family coeff tightDir 1
  rw [Matrix.one_mul] at hform
  rw [← hform]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  rw [Matrix.one_mulVec, hunit triple hmem, mul_one]

/-- The diagonal of an assembly sums to the sum of its coefficients. -/
theorem sum_diagonal_chartAssemblyMatrix_eq_sum {family : Finset (Finset (Fin 6))}
    {coeff : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1) :
    ∑ atomIndex : Fin 6, chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
      = ∑ triple ∈ family, coeff triple := by
  rw [← trace_chartAssemblyMatrix_eq_sum hunit, Matrix.trace]
  rfl

/-- The centered square sum of six numbers is the square sum minus one sixth of the squared
total. -/
theorem sum_sq_sub_sixth_eq {diag : Fin 6 → ℝ} {total : ℝ}
    (hsum : ∑ atomIndex : Fin 6, diag atomIndex = total) :
    ∑ atomIndex : Fin 6, (diag atomIndex - total / 6) ^ 2
      = ∑ atomIndex : Fin 6, diag atomIndex ^ 2 - total ^ 2 / 6 := by
  have hexpand : ∀ atomIndex : Fin 6, (diag atomIndex - total / 6) ^ 2
      = diag atomIndex ^ 2 - (total / 3) * diag atomIndex + total ^ 2 / 36 :=
    fun atomIndex => by ring
  rw [Finset.sum_congr rfl fun atomIndex _ => hexpand atomIndex, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  simp
  ring

/-- The assembly is linear in its coefficient vector. -/
theorem chartAssemblyMatrix_sub_smul (family : Finset (Finset (Fin 6)))
    (coeff multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (scale : ℝ) :
    chartAssemblyMatrix family (fun triple => coeff triple - scale * multiplier triple) tightDir
      = chartAssemblyMatrix family coeff tightDir
        - scale • chartAssemblyMatrix family multiplier tightDir := by
  simp only [chartAssemblyMatrix, Finset.smul_sum, ← Finset.sum_sub_distrib, sub_smul, smul_smul]

/-- **THE CHART HALF OF A GRAM ROW IS THE CROSS BLOCK**, read at the tight vector of the row.
This is the reading that every Gram statement of the section rests on. -/
theorem sum_coeff_chartPairing_eq_dotProduct_crossBlock {chart : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymmetric : chartᵀ = chart) (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (probe : Fin 6 → ℝ) :
    ∑ second ∈ family, coeff second
        * ((probe ⬝ᵥ (chart *ᵥ tightDir second))
          * (probe ⬝ᵥ ((1 - chart) *ᵥ tightDir second)))
      = probe ⬝ᵥ ((chart * chartAssemblyMatrix family coeff tightDir * (1 - chart)) *ᵥ probe) := by
  have hblock : chart * chartAssemblyMatrix family coeff tightDir * (1 - chart)
      = ∑ second ∈ family, coeff second •
        Matrix.vecMulVec (chart *ᵥ tightDir second) ((1 - chart) *ᵥ tightDir second) := by
    rw [chartAssemblyMatrix, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun second _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, atomMatrix, mul_vecMulVec_eq, vecMulVec_mul_eq,
      Matrix.transpose_sub, Matrix.transpose_one, hsymmetric]
  rw [hblock, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun second _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec_self_pair]

/-- The complement of an idempotent is idempotent. -/
theorem one_sub_mul_one_sub_of_idempotent {chart : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : chart * chart = chart) :
    (1 - chart) * (1 - chart) = 1 - chart := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem]
  abel

/-- **THE CROSS BLOCK TRACE IS A FROBENIUS NORM**: `tr(Z Xi) = ||Z||_F^2`, because
`tr(P Xi (1-P) Xi) = tr(P Xi (1-P) Xi P) = tr(Z Z^T)`. -/
theorem trace_crossBlock_mul_assembly_eq_sum_sq {chart : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymmetric : chartᵀ = chart) (hidem : chart * chart = chart)
    (family : Finset (Finset (Fin 6))) (coeff : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    Matrix.trace ((chart * chartAssemblyMatrix family coeff tightDir * (1 - chart))
        * chartAssemblyMatrix family coeff tightDir)
      = ∑ rowIndex : Fin 6, ∑ colIndex : Fin 6,
          (chart * chartAssemblyMatrix family coeff tightDir * (1 - chart)) rowIndex colIndex ^ 2 := by
  set assembly := chartAssemblyMatrix family coeff tightDir with hassemblyDef
  have hassemblySym : assemblyᵀ = assembly := transpose_chartAssemblyMatrix family coeff tightDir
  have htranspose : (chart * assembly * (1 - chart))ᵀ = (1 - chart) * assembly * chart := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      hsymmetric, hassemblySym, Matrix.mul_assoc]
  rw [← trace_mul_transpose_self_eq_sum_sq, htranspose]
  have hproduct : chart * assembly * (1 - chart) * ((1 - chart) * assembly * chart)
      = (chart * assembly * (1 - chart) * assembly) * chart := by
    calc chart * assembly * (1 - chart) * ((1 - chart) * assembly * chart)
        = chart * assembly * ((1 - chart) * (1 - chart)) * assembly * chart := by
          simp only [Matrix.mul_assoc]
      _ = (chart * assembly * (1 - chart) * assembly) * chart := by
          rw [one_sub_mul_one_sub_of_idempotent hidem]
  rw [hproduct, Matrix.trace_mul_comm (chart * assembly * (1 - chart) * assembly) chart]
  refine congrArg Matrix.trace ?_
  calc chart * assembly * (1 - chart) * assembly
      = (chart * chart) * assembly * (1 - chart) * assembly := by rw [hidem]
    _ = chart * (chart * assembly * (1 - chart) * assembly) := by simp only [Matrix.mul_assoc]

/-- **A COMMUTING ASSEMBLY WITH A CONSTANT DIAGONAL IS IN THE KERNEL OF THE GRAM.**  The
constant is forced to `(sum_T w_T) / 6` by the trace, so the weight half of each row vanishes,
and the chart half is the cross block, which the commutation kills. -/
theorem sum_chartGramMatrix_mul_eq_zero_of_commute_of_constDiagonal
    {chart : Matrix (Fin 6) (Fin 6) ℝ} {family : Finset (Finset (Fin 6))}
    {coeff : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hsymmetric : chartᵀ = chart) (hidem : chart * chart = chart)
    (hcommute : chart * chartAssemblyMatrix family coeff tightDir
      = chartAssemblyMatrix family coeff tightDir * chart)
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hconst : ∀ firstAtom secondAtom : Fin 6,
      chartAssemblyMatrix family coeff tightDir firstAtom firstAtom
        = chartAssemblyMatrix family coeff tightDir secondAtom secondAtom)
    {first : Finset (Fin 6)} (hfirst : first ∈ family) :
    ∑ second ∈ family, chartGramMatrix chart tightDir first second * coeff second = 0 := by
  classical
  have hcross : chart * chartAssemblyMatrix family coeff tightDir * (1 - chart) = 0 :=
    chart_mul_assembly_mul_one_sub_chart_eq_zero hidem hcommute
  have hchartPart : ∑ second ∈ family,
      (4 * ((tightDir first ⬝ᵥ (chart *ᵥ tightDir second))
          * (tightDir first ⬝ᵥ ((1 - chart) *ᵥ tightDir second)))) * coeff second = 0 := by
    have hread := sum_coeff_chartPairing_eq_dotProduct_crossBlock hsymmetric family coeff tightDir
      (tightDir first)
    rw [hcross, Matrix.zero_mulVec, dotProduct_zero] at hread
    have hscaled : ∑ second ∈ family,
        (4 * ((tightDir first ⬝ᵥ (chart *ᵥ tightDir second))
            * (tightDir first ⬝ᵥ ((1 - chart) *ᵥ tightDir second)))) * coeff second
        = 4 * ∑ second ∈ family, coeff second
          * ((tightDir first ⬝ᵥ (chart *ᵥ tightDir second))
            * (tightDir first ⬝ᵥ ((1 - chart) *ᵥ tightDir second))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun second _ => by ring
    rw [hscaled, hread, mul_zero]
  have hsquareSum : ∑ atomIndex : Fin 6, tightDir first atomIndex ^ 2 = 1 := by
    rw [← hunit first hfirst, dotProduct]
    exact Finset.sum_congr rfl fun atomIndex _ => pow_two _
  have hdiagonal : ∀ atomIndex : Fin 6,
      chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
        = (∑ triple ∈ family, coeff triple) / 6 := by
    intro atomIndex
    have hsix := sum_diagonal_chartAssemblyMatrix_eq_sum (coeff := coeff) hunit
    rw [Finset.sum_congr rfl fun other _ => hconst other atomIndex] at hsix
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsix
    rw [← hsix]
    push_cast
    ring
  have hweightPart : ∑ second ∈ family,
      ((∑ atomIndex : Fin 6, tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2)
        - (6 : ℝ)⁻¹) * coeff second = 0 := by
    have hsplit : ∑ second ∈ family,
        ((∑ atomIndex : Fin 6, tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2)
          - (6 : ℝ)⁻¹) * coeff second
        = (∑ second ∈ family, ∑ atomIndex : Fin 6,
            tightDir first atomIndex ^ 2 * (coeff second * tightDir second atomIndex ^ 2))
          - (6 : ℝ)⁻¹ * ∑ second ∈ family, coeff second := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun second _ => ?_
      rw [sub_mul, Finset.sum_mul]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun atomIndex _ => by ring) (by ring)
    rw [hsplit, Finset.sum_comm]
    have hinner : ∀ atomIndex : Fin 6,
        ∑ second ∈ family,
            tightDir first atomIndex ^ 2 * (coeff second * tightDir second atomIndex ^ 2)
          = tightDir first atomIndex ^ 2 * ((∑ triple ∈ family, coeff triple) / 6) := by
      intro atomIndex
      rw [← Finset.mul_sum, ← hdiagonal atomIndex, chartAssemblyMatrix_diagonal_eq]
    rw [Finset.sum_congr rfl fun atomIndex _ => hinner atomIndex, ← Finset.sum_mul, hsquareSum]
    ring
  have hexpand : ∀ second ∈ family,
      chartGramMatrix chart tightDir first second * coeff second
        = (4 * ((tightDir first ⬝ᵥ (chart *ᵥ tightDir second))
            * (tightDir first ⬝ᵥ ((1 - chart) *ᵥ tightDir second)))) * coeff second
          + ((∑ atomIndex : Fin 6,
              tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2)
            - (6 : ℝ)⁻¹) * coeff second := by
    intro second _
    rw [chartGramMatrix]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, hchartPart, hweightPart]
  ring

/-- **THE GRAM ANNIHILATES THE MULTIPLIER VECTOR.**  The chart half of the adjoint is the
cross block of the assembly, which the chart stationarity kills.  The weight half is the
sum-zero projection of the assembly diagonal, which is one sixth times the all-ones vector.
So the Gram has rank at most one less than the active count BY CONSTRUCTION, and a plain
matrix inverse never exists. -/
theorem sum_multiplier_chartGramMatrix_eq_zero {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hsymmetric : chartᵀ = chart) (hidem : chart * chart = chart)
    (hcommute : chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * chart)
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    {first : Finset (Fin 6)} (hfirst : first ∈ family) :
    ∑ second ∈ family, chartGramMatrix chart tightDir first second * multiplier second = 0 := by
  have hconst : ∀ firstAtom secondAtom : Fin 6,
      chartAssemblyMatrix family multiplier tightDir firstAtom firstAtom
        = chartAssemblyMatrix family multiplier tightDir secondAtom secondAtom := by
    intro firstAtom secondAtom
    rw [chartAssemblyMatrix_diagonal_eq, chartAssemblyMatrix_diagonal_eq, hassembly, hassembly]
  exact sum_chartGramMatrix_mul_eq_zero_of_commute_of_constDiagonal hsymmetric hidem hcommute
    hunit hconst hfirst

/-- **THE QUADRATIC FORM OF THE GRAM IS A SUM OF TWO SQUARES**: four times the Frobenius norm
of the cross block `Z_w = P Xi_w (1 - P)`, plus the centered square sum of the diagonal of
`Xi_w`.  The centered form equals `sum_i (Xi_w)_ii^2 - (sum_T w_T)^2 / 6`, by
`sum_sq_sub_sixth_eq`, because the diagonal sums to `sum_T w_T`.  A numeric fork verified
the identity at 256 bits at 12 window data and 60 large data,
`scratchpad/fakecrux/logs/qmain_corank.log`. -/
theorem chartGramMatrix_quadratic_eq_sum_squares {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {family : Finset (Finset (Fin 6))} {coeff : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hsymmetric : chartᵀ = chart) (hidem : chart * chart = chart)
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1) :
    ∑ first ∈ family, ∑ second ∈ family,
        coeff first * coeff second * chartGramMatrix chart tightDir first second
      = 4 * (∑ rowIndex : Fin 6, ∑ colIndex : Fin 6,
            (chart * chartAssemblyMatrix family coeff tightDir * (1 - chart))
              rowIndex colIndex ^ 2)
        + ∑ atomIndex : Fin 6,
            (chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
              - (∑ triple ∈ family, coeff triple) / 6) ^ 2 := by
  classical
  have hchart : ∑ first ∈ family, coeff first
      * ∑ second ∈ family, coeff second
        * ((tightDir first ⬝ᵥ (chart *ᵥ tightDir second))
          * (tightDir first ⬝ᵥ ((1 - chart) *ᵥ tightDir second)))
      = ∑ rowIndex : Fin 6, ∑ colIndex : Fin 6,
          (chart * chartAssemblyMatrix family coeff tightDir * (1 - chart))
            rowIndex colIndex ^ 2 := by
    rw [← trace_crossBlock_mul_assembly_eq_sum_sq hsymmetric hidem family coeff tightDir,
      ← sum_coeff_mul_dotProduct_mulVec_eq_trace]
    refine Finset.sum_congr rfl fun first _ => ?_
    rw [sum_coeff_chartPairing_eq_dotProduct_crossBlock hsymmetric family coeff tightDir
      (tightDir first)]
  have hweightDouble : ∑ first ∈ family, ∑ second ∈ family,
      coeff first * coeff second
        * ∑ atomIndex : Fin 6, tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2
      = ∑ atomIndex : Fin 6, chartAssemblyMatrix family coeff tightDir atomIndex atomIndex ^ 2 := by
    have hinner : ∀ first second : Finset (Fin 6),
        coeff first * coeff second
          * ∑ atomIndex : Fin 6, tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2
        = ∑ atomIndex : Fin 6,
            (coeff first * tightDir first atomIndex ^ 2)
              * (coeff second * tightDir second atomIndex ^ 2) := by
      intro first second
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
    simp only [hinner]
    rw [Finset.sum_congr rfl fun first _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [← Finset.sum_mul_sum, chartAssemblyMatrix_diagonal_eq, sq]
  have hweight : ∑ first ∈ family, coeff first
      * ∑ second ∈ family, coeff second
        * ((∑ atomIndex : Fin 6, tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2)
          - (6 : ℝ)⁻¹)
      = ∑ atomIndex : Fin 6,
          (chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
            - (∑ triple ∈ family, coeff triple) / 6) ^ 2 := by
    rw [sum_sq_sub_sixth_eq (sum_diagonal_chartAssemblyMatrix_eq_sum hunit), ← hweightDouble]
    have hrow : ∀ first ∈ family, coeff first
        * ∑ second ∈ family, coeff second
          * ((∑ atomIndex : Fin 6, tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2)
            - (6 : ℝ)⁻¹)
        = (∑ second ∈ family, coeff first * coeff second
            * ∑ atomIndex : Fin 6, tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2)
          - (6 : ℝ)⁻¹ * (coeff first * ∑ second ∈ family, coeff second) := by
      intro first _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun second _ => by ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hsplitGram : ∑ first ∈ family, ∑ second ∈ family,
      coeff first * coeff second * chartGramMatrix chart tightDir first second
      = 4 * (∑ first ∈ family, coeff first
          * ∑ second ∈ family, coeff second
            * ((tightDir first ⬝ᵥ (chart *ᵥ tightDir second))
              * (tightDir first ⬝ᵥ ((1 - chart) *ᵥ tightDir second))))
        + ∑ first ∈ family, coeff first
          * ∑ second ∈ family, coeff second
            * ((∑ atomIndex : Fin 6,
                tightDir first atomIndex ^ 2 * tightDir second atomIndex ^ 2)
              - (6 : ℝ)⁻¹) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun first _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun second _ => ?_
    rw [chartGramMatrix]
    ring
  rw [hsplitGram, hchart, hweight]

/-- A symmetric form with a vanishing cross block commutes with the chart, because
`P Xi = P Xi P = (P Xi P)^T = Xi P`. -/
theorem commute_of_crossBlock_eq_zero {chart form : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymmetric : chartᵀ = chart) (hformSym : formᵀ = form)
    (hcross : chart * form * (1 - chart) = 0) :
    chart * form = form * chart := by
  have hleft : chart * form = chart * form * chart := by
    have := hcross
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this
  have htranspose : (chart * form * chart)ᵀ = chart * form * chart := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymmetric, hformSym, Matrix.mul_assoc]
  calc chart * form = chart * form * chart := hleft
    _ = (chart * form * chart)ᵀ := htranspose.symm
    _ = form * chart := by
      rw [← hleft, Matrix.transpose_mul, hsymmetric, hformSym]

/-- **THE KERNEL OF THE GRAM IS THE COMMUTING CONSTANT-DIAGONAL ASSEMBLIES.**  Forward, the
quadratic form vanishes, so both squares vanish: the cross block is zero, which gives the
commutation, and the centered diagonal is zero, which gives the constant.  Backward is the
kernel lemma above.  So the corank of the Gram is the dimension of that space of
coefficient vectors. -/
theorem chartGramMatrix_mulVec_eq_zero_iff {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {family : Finset (Finset (Fin 6))} {coeff : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hsymmetric : chartᵀ = chart) (hidem : chart * chart = chart)
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1) :
    (∀ first ∈ family,
        ∑ second ∈ family, chartGramMatrix chart tightDir first second * coeff second = 0)
      ↔ (chart * chartAssemblyMatrix family coeff tightDir
          = chartAssemblyMatrix family coeff tightDir * chart)
        ∧ (∀ firstAtom secondAtom : Fin 6,
          chartAssemblyMatrix family coeff tightDir firstAtom firstAtom
            = chartAssemblyMatrix family coeff tightDir secondAtom secondAtom) := by
  classical
  constructor
  · intro hrow
    have htotal : ∑ first ∈ family, ∑ second ∈ family,
        coeff first * coeff second * chartGramMatrix chart tightDir first second = 0 := by
      refine Finset.sum_eq_zero fun first hfirst => ?_
      have hzero := hrow first hfirst
      rw [← mul_zero (coeff first), ← hzero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun second _ => by ring
    rw [chartGramMatrix_quadratic_eq_sum_squares hsymmetric hidem hunit] at htotal
    have hcrossNonneg : 0 ≤ ∑ rowIndex : Fin 6, ∑ colIndex : Fin 6,
        (chart * chartAssemblyMatrix family coeff tightDir * (1 - chart)) rowIndex colIndex ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiagNonneg : 0 ≤ ∑ atomIndex : Fin 6,
        (chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
          - (∑ triple ∈ family, coeff triple) / 6) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcrossZero : ∑ rowIndex : Fin 6, ∑ colIndex : Fin 6,
        (chart * chartAssemblyMatrix family coeff tightDir * (1 - chart)) rowIndex colIndex ^ 2
          = 0 := by
      linarith
    have hdiagZero : ∑ atomIndex : Fin 6,
        (chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
          - (∑ triple ∈ family, coeff triple) / 6) ^ 2 = 0 := by
      linarith
    refine ⟨?_, ?_⟩
    · have hcross : chart * chartAssemblyMatrix family coeff tightDir * (1 - chart) = 0 := by
        ext rowIndex colIndex
        have hrowZero := (Finset.sum_eq_zero_iff_of_nonneg
          fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hcrossZero rowIndex
          (Finset.mem_univ _)
        have hentry := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrowZero
          colIndex (Finset.mem_univ _)
        rw [Matrix.zero_apply]
        exact pow_eq_zero_iff (two_ne_zero) |>.mp hentry
      exact commute_of_crossBlock_eq_zero hsymmetric
        (transpose_chartAssemblyMatrix family coeff tightDir) hcross
    · intro firstAtom secondAtom
      have hentry : ∀ atomIndex : Fin 6,
          chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
            = (∑ triple ∈ family, coeff triple) / 6 := by
        intro atomIndex
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hdiagZero
          atomIndex (Finset.mem_univ _)
        exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp hterm)
      rw [hentry firstAtom, hentry secondAtom]
  · rintro ⟨hcommute, hconst⟩ first hfirst
    exact sum_chartGramMatrix_mul_eq_zero_of_commute_of_constDiagonal hsymmetric hidem hcommute
      hunit hconst hfirst

/-- **UNIQUENESS IS THE ABSENCE OF A CHART-BALANCED RELATION.**  A chart-balanced relation
among the squared tight vectors is a coefficient vector `c` with `sum c_T y_T^2 = 0` and
`sum c_T (1-P) y_T y_T^T P = 0`, that is a commuting assembly with a zero diagonal.  Given
a commuting constant-diagonal `coeff`, the vector `coeff - (sum coeff) * multiplier` commutes
and has zero diagonal, because the multiplier has diagonal one sixth and sums to one.

The measured record.  The corank of the Gram equals one plus the dimension of the
chart-balanced relations at 12 of 12 window data and 59 of 60 large data.  The one miss is
`nc_r5_622+20+2+8`, where five tight vectors coincide to `1e-30` and the two tolerances
split.  At the window the only corank-two datum is `orb8_93048_260`, where the relation is
`(e_1 - e_3)/sqrt2`: two blocks with the SAME squared tight vector, a tight pair with the
tight vector zero on the third atom of each triple.  On the large data corank two or more
occurs at 14 of 60.  At eight active blocks the relations are coincidences of tight vectors.
At six there is NO coincident pair and the relation is genuine, for example `nc_r2_170+11+9`
at level minus `0.069`.  So "corank two forces a tight pair" is REFUTED outside the crux
window, and the two sources stand side by side. -/
theorem assemblyUniqueUpToScale_iff_noChartBalancedRelation {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * chart) :
    AssemblyUniqueUpToScale chart family tightDir multiplier
      ↔ ∀ coeff : Finset (Fin 6) → ℝ,
          chart * chartAssemblyMatrix family coeff tightDir
              = chartAssemblyMatrix family coeff tightDir * chart →
          (∀ atomIndex : Fin 6, chartAssemblyMatrix family coeff tightDir atomIndex atomIndex = 0) →
          ∀ triple ∈ family, coeff triple = 0 := by
  classical
  have hmulDiag : ∀ atomIndex : Fin 6,
      chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex = (6 : ℝ)⁻¹ :=
    fun atomIndex => by rw [chartAssemblyMatrix_diagonal_eq]; exact hassembly atomIndex
  constructor
  · intro hunique coeff hcoeffCommute hcoeffDiag
    obtain ⟨scale, hscale⟩ := hunique coeff hcoeffCommute
      (fun firstAtom secondAtom => by rw [hcoeffDiag firstAtom, hcoeffDiag secondAtom])
    have hdiagScale : chartAssemblyMatrix family coeff tightDir 0 0 = scale * (6 : ℝ)⁻¹ := by
      rw [chartAssemblyMatrix_diagonal_eq, ← hassembly 0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun triple hmem => by rw [hscale triple hmem]; ring
    have hscaleZero : scale = 0 := by
      rw [hcoeffDiag 0] at hdiagScale
      have : scale * (6 : ℝ)⁻¹ = 0 := hdiagScale.symm
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (by norm_num)
    intro triple hmem
    rw [hscale triple hmem, hscaleZero, zero_mul]
  · intro hnorelation coeff hcoeffCommute hconst
    refine ⟨∑ triple ∈ family, coeff triple, ?_⟩
    have hshifted := hnorelation (fun triple => coeff triple
        - (∑ other ∈ family, coeff other) * multiplier triple)
    rw [chartAssemblyMatrix_sub_smul] at hshifted
    have hdiag : ∀ atomIndex : Fin 6,
        chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
          = (∑ triple ∈ family, coeff triple) / 6 := by
      intro atomIndex
      have hsix := sum_diagonal_chartAssemblyMatrix_eq_sum (coeff := coeff) hunit
      rw [Finset.sum_congr rfl fun other _ => hconst other atomIndex] at hsix
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsix
      rw [← hsix]
      push_cast
      ring
    have hzero := hshifted
      (by rw [Matrix.mul_sub, Matrix.sub_mul, hcoeffCommute, Matrix.mul_smul, Matrix.smul_mul,
        hcommute])
      (fun atomIndex => by
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hdiag atomIndex, hmulDiag atomIndex]
        ring)
    intro triple hmem
    have := hzero triple hmem
    linarith

/-- **NO CHART-BALANCED RELATION AT ANY CRUX**: for every tight selection, the only
coefficient vector whose assembly commutes with the chart and has a zero diagonal is zero on
the active family.  By `assemblyUniqueUpToScale_iff_noChartBalancedRelation` this is exactly
the uniqueness of the assembly, and the measurement refutes it at the corank-two data. -/
def NoChartBalancedRelationLawSixThree : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)),
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
    ∀ coeff : Finset (Fin 6) → ℝ,
      (chartPointOfDesign crux.design).chart
          * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) coeff tightDir
        = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) coeff tightDir
          * (chartPointOfDesign crux.design).chart →
      (∀ atomIndex : Fin 6,
        chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) coeff tightDir
          atomIndex atomIndex = 0) →
      ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), coeff triple = 0

/-- **THE RANGE LAW FROM THE AVERAGE LAW AND NO CHART-BALANCED RELATION.**  The consumer of
the three Gram lemmas: the relation law gives the uniqueness through the iff, with the
commutation of the crux multiplier read off the annihilator theorem. -/
theorem rangeDescentLawSixThree_of_noChartBalancedRelation_of_averageDescentLaw
    (hrel : NoChartBalancedRelationLawSixThree) (hlaw : AverageDescentLawSixThree) :
    RangeDescentLawSixThree := by
  intro crux
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  have hunit : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      tightDir triple ⬝ᵥ tightDir triple = 1 := fun triple hmem => (htight triple hmem).isUnit
  exact crux.exists_rangeWitness_of_assemblyUniqueUpToScale hlaw htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute
    ((assemblyUniqueUpToScale_iff_noChartBalancedRelation hunit hassembly hcommuteBlock).mpr
      (hrel crux tightDir htight))

/-- **THE FLAT FUNCTIONAL IN THE FRAMES.**  At the skew of a chart direction the functional
reads `4 b_T^T X a_T - <dt, y_T^2>`, which is `Phi(2X, dt)`.  The chart direction is doubled
by the Cayley normalization the module carries throughout.  So this functional is NOT the map
whose Gram `chartGramMatrix` carries.  Its own Gram over the matrix units has the chart half
`16 (a . a')(b . b')`. -/
theorem chartFlatFunctional_of_frames {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hcross : frameVᵀ * frameK = 0)
    (dir : Matrix (Fin 3) (Fin 3) ℝ) (weightDir tightVec : Fin 6 → ℝ) :
    chartFlatFunctional chart (frameK * dir * frameVᵀ - frameV * dirᵀ * frameKᵀ) weightDir
        tightVec
      = 4 * ((frameKᵀ *ᵥ tightVec) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)))
        - ∑ atomIndex : Fin 6, weightDir atomIndex * tightVec atomIndex ^ 2 := by
  have hcrossK : frameKᵀ * frameV = 0 := by
    have := congrArg Matrix.transpose hcross
    simpa [Matrix.transpose_mul] using this
  have hskewChart : (frameK * dir * frameVᵀ - frameV * dirᵀ * frameKᵀ) * chart
      = frameK * dir * frameVᵀ := by
    rw [← hchartV, Matrix.sub_mul]
    rw [show frameK * dir * frameVᵀ * (frameV * frameVᵀ)
        = frameK * dir * (frameVᵀ * frameV) * frameVᵀ from by simp [Matrix.mul_assoc],
      hunitV, Matrix.mul_one,
      show frameV * dirᵀ * frameKᵀ * (frameV * frameVᵀ)
        = frameV * dirᵀ * (frameKᵀ * frameV) * frameVᵀ from by simp [Matrix.mul_assoc],
      hcrossK]
    simp
  have hchartSkew : chart * (frameK * dir * frameVᵀ - frameV * dirᵀ * frameKᵀ)
      = -(frameV * dirᵀ * frameKᵀ) := by
    rw [← hchartV, Matrix.mul_sub]
    rw [show frameV * frameVᵀ * (frameK * dir * frameVᵀ)
        = frameV * (frameVᵀ * frameK) * dir * frameVᵀ from by simp [Matrix.mul_assoc],
      hcross,
      show frameV * frameVᵀ * (frameV * dirᵀ * frameKᵀ)
        = frameV * (frameVᵀ * frameV) * dirᵀ * frameKᵀ from by simp [Matrix.mul_assoc],
      hunitV]
    simp
  have hleft : tightVec ⬝ᵥ ((frameK * dir * frameVᵀ) *ᵥ tightVec)
      = (frameKᵀ *ᵥ tightVec) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)) := by
    rw [show frameK * dir * frameVᵀ = frameK * (dir * frameVᵀ) from by simp [Matrix.mul_assoc],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← dotProduct_mulVec_transpose frameK tightVec (dir *ᵥ (frameVᵀ *ᵥ tightVec))]
  have hright : tightVec ⬝ᵥ ((frameV * dirᵀ * frameKᵀ) *ᵥ tightVec)
      = (frameKᵀ *ᵥ tightVec) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightVec)) := by
    rw [show frameV * dirᵀ * frameKᵀ = frameV * (dirᵀ * frameKᵀ) from by simp [Matrix.mul_assoc],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← dotProduct_mulVec_transpose frameV tightVec (dirᵀ *ᵥ (frameKᵀ *ᵥ tightVec)),
      dotProduct_comm (frameVᵀ *ᵥ tightVec) (dirᵀ *ᵥ (frameKᵀ *ᵥ tightVec)),
      dotProduct_mulVec_transpose dir (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec)]
  have hdiagonal : tightVec ⬝ᵥ (Matrix.diagonal weightDir *ᵥ tightVec)
      = ∑ atomIndex : Fin 6, weightDir atomIndex * tightVec atomIndex ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [chartFlatFunctional, chartSlopeMatrix, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub,
    hskewChart, hchartSkew, hdiagonal, hleft]
  simp only [Matrix.neg_mulVec, dotProduct_neg, hright]
  ring

/-- A matrix unit reads one entry of the left vector and one entry of the right vector. -/
theorem dotProduct_single_mulVec (vecLeft : Fin 3 → ℝ) (rowDir colDir : Fin 3)
    (vecRight : Fin 3 → ℝ) :
    vecLeft ⬝ᵥ (Matrix.single rowDir colDir (1 : ℝ) *ᵥ vecRight)
      = vecLeft rowDir * vecRight colDir := by
  rw [Matrix.single_mulVec, dotProduct, Finset.sum_eq_single rowDir]
  · simp
  · intro other _ hne
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ rowDir) hnot

/-- **THE CHART HALF OF THE GRAM.**  The pairing of two first-order readings over the nine
matrix units is `4 (a_T . a_T')(b_T . b_T')`.  The coefficient TWO of the reading is explicit
in the statement, and it is what makes the constant four correct. -/
theorem sum_single_pairing_eq (chartFirst chartSecond complementFirst complementSecond :
    Fin 3 → ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        (2 * (complementFirst ⬝ᵥ (Matrix.single rowDir colDir (1 : ℝ) *ᵥ chartFirst)))
          * (2 * (complementSecond ⬝ᵥ (Matrix.single rowDir colDir (1 : ℝ) *ᵥ chartSecond)))
      = 4 * ((chartFirst ⬝ᵥ chartSecond) * (complementFirst ⬝ᵥ complementSecond)) := by
  simp only [dotProduct_single_mulVec]
  have hstep : ∀ rowDir : Fin 3, ∑ colDir : Fin 3,
      (2 * (complementFirst rowDir * chartFirst colDir))
        * (2 * (complementSecond rowDir * chartSecond colDir))
      = (4 * (complementFirst rowDir * complementSecond rowDir))
        * ∑ colDir : Fin 3, chartFirst colDir * chartSecond colDir := by
    intro rowDir
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun colDir _ => by ring
  rw [Finset.sum_congr rfl fun rowDir _ => hstep rowDir, ← Finset.sum_mul, ← Finset.mul_sum,
    dotProduct, dotProduct]
  ring

/-- **THE WEIGHT HALF OF THE GRAM.**  The pairing of two first-order readings over the five
sum-zero directions is `<y_T^2, y_T'^2> - 1/6`.  The subtraction is there because each squared
tight vector has total mass one. -/
theorem sum_weightDirection_pairing_eq (weightBasis : Fin 5 → (Fin 6 → ℝ))
    (squareFirst squareSecond : Fin 6 → ℝ)
    (hcomplete : ∀ rowIndex colIndex : Fin 6,
      (∑ dirIndex : Fin 5, weightBasis dirIndex rowIndex * weightBasis dirIndex colIndex)
          + (6 : ℝ)⁻¹
        = if rowIndex = colIndex then 1 else 0)
    (hfirstMass : ∑ atomIndex : Fin 6, squareFirst atomIndex = 1)
    (hsecondMass : ∑ atomIndex : Fin 6, squareSecond atomIndex = 1) :
    ∑ dirIndex : Fin 5,
        (∑ atomIndex : Fin 6, weightBasis dirIndex atomIndex * squareFirst atomIndex)
          * ∑ atomIndex : Fin 6, weightBasis dirIndex atomIndex * squareSecond atomIndex
      = (∑ atomIndex : Fin 6, squareFirst atomIndex * squareSecond atomIndex) - (6 : ℝ)⁻¹ := by
  have hexpand : ∀ dirIndex : Fin 5,
      (∑ atomIndex : Fin 6, weightBasis dirIndex atomIndex * squareFirst atomIndex)
        * (∑ atomIndex : Fin 6, weightBasis dirIndex atomIndex * squareSecond atomIndex)
      = ∑ rowIndex : Fin 6, ∑ colIndex : Fin 6,
          (squareFirst rowIndex * squareSecond colIndex)
            * (weightBasis dirIndex rowIndex * weightBasis dirIndex colIndex) := by
    intro dirIndex
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring
  rw [Finset.sum_congr rfl fun dirIndex _ => hexpand dirIndex, Finset.sum_comm]
  have hinner : ∀ rowIndex : Fin 6,
      ∑ dirIndex : Fin 5, ∑ colIndex : Fin 6,
          (squareFirst rowIndex * squareSecond colIndex)
            * (weightBasis dirIndex rowIndex * weightBasis dirIndex colIndex)
        = ∑ colIndex : Fin 6, (squareFirst rowIndex * squareSecond colIndex)
            * ((if rowIndex = colIndex then (1 : ℝ) else 0) - (6 : ℝ)⁻¹) := by
    intro rowIndex
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun colIndex _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← hcomplete rowIndex colIndex]
    ring
  rw [Finset.sum_congr rfl fun rowIndex _ => hinner rowIndex]
  have hdiagonal : ∀ rowIndex : Fin 6,
      ∑ colIndex : Fin 6, (squareFirst rowIndex * squareSecond colIndex)
          * ((if rowIndex = colIndex then (1 : ℝ) else 0) - (6 : ℝ)⁻¹)
        = squareFirst rowIndex * squareSecond rowIndex
          - (6 : ℝ)⁻¹ * (squareFirst rowIndex * ∑ colIndex : Fin 6, squareSecond colIndex) := by
    intro rowIndex
    have hsplit : ∀ colIndex : Fin 6,
        (squareFirst rowIndex * squareSecond colIndex)
            * ((if rowIndex = colIndex then (1 : ℝ) else 0) - (6 : ℝ)⁻¹)
          = (if rowIndex = colIndex then squareFirst rowIndex * squareSecond colIndex else 0)
            - (6 : ℝ)⁻¹ * (squareFirst rowIndex * squareSecond colIndex) := by
      intro colIndex
      by_cases hsame : rowIndex = colIndex
      · simp only [hsame, if_true]; ring
      · simp only [hsame, if_false]; ring
    rw [Finset.sum_congr rfl fun colIndex _ => hsplit colIndex, Finset.sum_sub_distrib,
      Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun rowIndex _ => hdiagonal rowIndex, Finset.sum_sub_distrib,
    hsecondMass]
  simp only [mul_one, ← Finset.mul_sum, hfirstMass]

/-! ## THE TRACE CERTIFICATE, IN THE FAMILY FORM

A numeric fork measured the trace of the second-order form on the critical subspace at every
datum.  The trace is negative at 19 of 19 honest window data, at 36 of 36 solved store data,
and at 55 of 58 large data, with all three failures outside the crux window.  The trace margin
runs `+0.281295` to `+1.150509`, against the spectral margin `+0.222482` to `+0.687038`, and
the trace is larger at 18 of 19.  The trace is a SCALAR, and it needs no direction and no
eigenvector.

`TraceDescentLawSixThree` states the FAMILY form and not the trace.  It asks for a finite
family of critical directions whose total second-order average is negative.  A negative trace
on the kernel gives that family at once, because an orthonormal basis of the kernel is such a
family and its total IS the restricted trace.  The measurement above sizes this Prop through
that particular family, and the Prop is satisfied by it.  The family form is the WEAKER
hypothesis, which makes `averageDescentLawSixThree_of_traceDescentLaw` the STRONGER theorem.

The proof of the implication is one line of arithmetic.  A finite family with a negative total
has a member with a negative value.  That member is the critical direction the average law
asks for.  No basis, no projector, and no endomorphism trace enter. -/

/-- **THE SECOND-ORDER AVERAGE** of one ambient direction: the multiplier average of the
straight coefficients of the active blocks. -/
noncomputable def averageStraightCoefficient (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)) (skew : Matrix (Fin 6) (Fin 6) ℝ)
    (weightDir : Fin 6 → ℝ) : ℝ :=
  ∑ triple ∈ family, multiplier triple
    * straightSecondCoefficient point skew weightDir (tightDir triple) (testVec triple)

/-- **THE TRACE CERTIFICATE, IN THE FAMILY FORM.**  At every crux some finite family of
critical directions has a negative total second-order average.  An orthonormal basis of the
critical subspace is such a family, and its total IS the restricted trace, so a negative trace
gives this Prop at once.  The family form is the weaker hypothesis.

This commit made the Prop strictly WEAKER.  The hypotheses after the assembly diagonal are
exactly what a crux supplies through `SixThreeCrux.exists_tightSelection_assembly_annihilator`,
in the same order: the weight annihilator, the nonnegativity, the multiplier sum one, the
weight sum one, and the commutation of the assembly with the chart.  The commutation IS the
chart stationarity.  Without it the Gram annihilation, the assembly bound, and the chart-block
trace are unavailable to a prover.  The numeric certification used the stationary multiplier
only, so the measured margins describe this weakened Prop and not the old one. -/
def TraceDescentLawSixThree : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (multiplier : Finset (Fin 6) → ℝ),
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
      (weightDir : Fin count → (Fin 6 → ℝ))
      (testVec : Fin count → Finset (Fin 6) → (Fin 6 → ℝ)),
      (∀ dirIndex : Fin count, (skew dirIndex)ᵀ = -skew dirIndex)
        ∧ (∀ dirIndex : Fin count, ∑ atomIndex : Fin 6, weightDir dirIndex atomIndex = 0)
        ∧ (∀ dirIndex : Fin count,
            ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec dirIndex triple atomIndex = 0)
        ∧ (∀ dirIndex : Fin count,
            ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart (skew dirIndex)
                (weightDir dirIndex) (tightDir triple) = 0)
        ∧ ∑ dirIndex : Fin count,
            averageStraightCoefficient (chartPointOfDesign crux.design)
              (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
              (testVec dirIndex) (skew dirIndex) (weightDir dirIndex) < 0

/-- **THE FAMILY FORM GIVES THE AVERAGE LAW.**  A finite family with a negative total has a
member with a negative value, and that member is the critical direction the average law asks
for.  No basis, no projector, and no endomorphism trace enter. -/
theorem averageDescentLawSixThree_of_traceDescentLaw (hlaw : TraceDescentLawSixThree) :
    AverageDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨count, skew, weightDir, testVec, hskew, hdirSum, hsupport, hflat, htotal⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  have hsumZero : ∑ _dirIndex : Fin count, (0 : ℝ) = 0 := by simp
  rw [← hsumZero] at htotal
  obtain ⟨dirIndex, -, hneg⟩ := Finset.exists_lt_of_sum_lt htotal
  exact ⟨skew dirIndex, weightDir dirIndex, testVec dirIndex, hskew dirIndex, hdirSum dirIndex,
    hsupport dirIndex, hflat dirIndex, hneg⟩

/-- **THE COUNT-SIX RUNG FROM THE TRACE CERTIFICATE.**  The family form closes the first case
of the index ladder through the average law. -/
theorem isSixThreeActiveCountExcluded_six_of_traceDescentLaw
    (hlaw : TraceDescentLawSixThree) : IsSixThreeActiveCountExcluded 6 :=
  isSixThreeActiveCountExcluded_six_of_averageDescentLaw
    (averageDescentLawSixThree_of_traceDescentLaw hlaw)

/-! ## THE FLAT-CRITICAL LAW

A numeric fork measured the average form at all sixteen stationary data, twelve window data of
counts seven and eight and four six-block data, at 256 bits.  The average form already has a
negative direction among the chart directions whose weight direction is ZERO and which are
first-order flat on every active block.  Write `S0 = {X : b_T^T X a_T = 0 for every active T}`
for that flat-critical subspace.  Its dimension is `10 - |A|` generically: nine chart
directions, and `|A| - 1` independent conditions, because `sum_T mu_T b_T a_T^T = 0`.  On
`S0` the average form is chart-only, `sum_T mu_T (Curv_T(X) - Conc_T(X, 0))`.

The record.  The chart-only form has negative trace at 16 of 16, from `-0.21` to `-0.94`, and
least eigenvalue at most `-0.107` at 16 of 16 (`scratchpad/fakecrux/logs/qmain_flatcrit.log`).
It is negative semidefinite with an exact kernel direction at the symmetric datum
`orb8_59612_113`, so the definiteness form and the Finsler penalized form are REFUTED there,
and the existence form and the trace form survive.  No pseudo-inverse-free replacement
survives.  The crude form with one over the top eigenvalue of each block has negative trace at
15 of 16 and a negative direction at 16 of 16 (`logs/qmain_crude.log`).  The plain-norm form
fails.  The gap-direction form has negative trace at 10 of 16 and a negative direction at 15
of 16 (`logs/qmain_gapform.log`).

`FlatCriticalDescentLawSixThree` states the existence form at counts six to nine, with the
same annihilator package as the other descent Props.  It is a sufficient condition for the
average law, strictly stronger, chart-only, and the smallest open statement of the chain at
those counts.  `averageDescentLawSixThree_of_flatCritical_of_highCount` is the honest case
split, with the average law at counts ten and more kept as `HighCountAverageDescentLawSixThree`.
`exists_ne_zero_flatCritical` is rank-nullity on the chart gradient map, whose image is
orthogonal to the multiplier by the commutation of the assembly.  The law also holds at 175 of
175 non-crux stationary data (`logs/qmain_flatpop.log`), so it rests on the stationarity
equations alone and its proof does not consume the argmax.

The curvature closed form is already in the module.  `averageCurvature_eq_trace_form` reads
the multiplier sum of the curvatures as `4 tr(X^T Kb X) - 4 tr(X R X^T)` with `R = V0^T Xi V0`
and `Kb = K0^T Xi K0`, which is `<X X^T, Kb> - <X^T X, R>` up to the Cayley factor four, and
`sum_traceCurvature_eq` gives its trace over the nine matrix units as `2 - 6 v`. -/

/-- **THE CHART GRADIENT MAP** `X ↦ (T ↦ b_T^T X a_T)` of a tight selection, as a linear map
into the active index. -/
noncomputable def chartGradientMap (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (family : Finset (Finset (Fin 6))) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ({triple // triple ∈ family} → ℝ) where
  toFun dir := fun triple =>
    (frameKᵀ *ᵥ tightDir triple) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightDir triple))
  map_add' := by
    intro first second
    funext triple
    simp only [Matrix.add_mulVec, dotProduct_add, Pi.add_apply]
  map_smul' := by
    intro scale dir
    funext triple
    simp only [Matrix.smul_mulVec, dotProduct_smul, Pi.smul_apply, RingHom.id_apply]

/-- **THE MULTIPLIER FUNCTIONAL** `f ↦ sum_T mu_T f_T` on the active index. -/
noncomputable def multiplierFunctional (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) : ({triple // triple ∈ family} → ℝ) →ₗ[ℝ] ℝ where
  toFun reading := ∑ triple : {triple // triple ∈ family}, multiplier triple * reading triple
  map_add' := by
    intro first second
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro scale reading
    simp [Finset.mul_sum, mul_left_comm]

/-- The chart gradient at one block is the trace pairing of the direction with `a_T b_T^T`. -/
theorem dotProduct_mulVec_eq_trace_mul_vecMulVec (dir : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) :
    complementPart ⬝ᵥ (dir *ᵥ chartPart)
      = Matrix.trace (dir * Matrix.vecMulVec chartPart complementPart) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- The multiplier sum of the outer products of the two frame parts is the cross block. -/
theorem sum_multiplier_vecMulVec_frameParts_eq {family : Finset (Finset (Fin 6))}
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ) :
    ∑ triple ∈ family, multiplier triple
        • Matrix.vecMulVec (frameVᵀ *ᵥ tightDir triple) (frameKᵀ *ᵥ tightDir triple)
      = frameVᵀ * chartAssemblyMatrix family multiplier tightDir * frameK := by
  rw [chartAssemblyMatrix, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [vecMulVec_mulVec_mulVec, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
    atomMatrix]

/-- **THE IMAGE OF THE CHART GRADIENT MAP IS ORTHOGONAL TO THE MULTIPLIER.**  The multiplier
relation `sum_T mu_T b_T a_T^T = 0` is the cross block of the assembly, which the commutation
kills.  This is the one fact behind the dimension count. -/
theorem sum_multiplier_chartGradient_eq_zero {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {chart : Matrix (Fin 6) (Fin 6) ℝ} {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0)
    (hcommute : chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * chart)
    (dir : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ triple ∈ family, multiplier triple
        * ((frameKᵀ *ᵥ tightDir triple) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightDir triple))) = 0 := by
  have hcrossBlock := crossBlock_eq_zero_of_commute hunitV hchartV hcross hcommute
  have htrace : ∑ triple ∈ family, multiplier triple
      * ((frameKᵀ *ᵥ tightDir triple) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightDir triple)))
      = Matrix.trace (dir * ∑ triple ∈ family, multiplier triple
          • Matrix.vecMulVec (frameVᵀ *ᵥ tightDir triple) (frameKᵀ *ᵥ tightDir triple)) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [dotProduct_mulVec_eq_trace_mul_vecMulVec, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [htrace, sum_multiplier_vecMulVec_frameParts_eq, hcrossBlock, Matrix.mul_zero,
    Matrix.trace_zero]

/-- The multiplier functional is onto, because the multipliers sum to one. -/
theorem multiplierFunctional_surjective {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} (hmulSum : ∑ triple ∈ family, multiplier triple = 1) :
    Function.Surjective (multiplierFunctional family multiplier) := by
  intro target
  refine ⟨fun _ => target, ?_⟩
  show ∑ triple : {triple // triple ∈ family}, multiplier triple * target = target
  rw [← Finset.sum_mul, Finset.sum_coe_sort family multiplier, hmulSum, one_mul]

/-- **THE FLAT-CRITICAL SUBSPACE IS NONZERO AT ACTIVE COUNT AT MOST NINE.**  Rank-nullity on
the chart gradient map: its domain has dimension nine, its image lies in the hyperplane
orthogonal to the multiplier, of dimension one less than the active count, so its kernel has
dimension at least ten minus the active count.  This is a real lemma and not a dimension
estimate in prose. -/
theorem exists_ne_zero_flatCritical {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {chart : Matrix (Fin 6) (Fin 6) ℝ} {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0)
    (hcommute : chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * chart)
    (hmulSum : ∑ triple ∈ family, multiplier triple = 1)
    (hcount : family.card ≤ 9) :
    ∃ dir : Matrix (Fin 3) (Fin 3) ℝ, dir ≠ 0
      ∧ ∀ triple ∈ family,
          (frameKᵀ *ᵥ tightDir triple) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightDir triple)) = 0 := by
  classical
  set gradient := chartGradientMap frameV frameK family tightDir with hgradient
  set functional := multiplierFunctional family multiplier with hfunctional
  have hrange : LinearMap.range gradient ≤ LinearMap.ker functional := by
    rintro reading ⟨dir, rfl⟩
    rw [LinearMap.mem_ker]
    show ∑ triple : {triple // triple ∈ family},
      multiplier triple * ((frameKᵀ *ᵥ tightDir triple) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightDir triple)))
      = 0
    rw [Finset.sum_coe_sort family (fun triple => multiplier triple
      * ((frameKᵀ *ᵥ tightDir triple) ⬝ᵥ (dir *ᵥ (frameVᵀ *ᵥ tightDir triple))))]
    exact sum_multiplier_chartGradient_eq_zero hunitV hchartV hcross hcommute dir
  have hdomain : Module.finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ) = 9 := by
    rw [Module.finrank_matrix]; simp
  have hcodomain : Module.finrank ℝ ({triple // triple ∈ family} → ℝ) = family.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hrangeFunctional : Module.finrank ℝ (LinearMap.range functional) = 1 := by
    rw [LinearMap.range_eq_top.mpr (multiplierFunctional_surjective hmulSum), finrank_top,
      Module.finrank_self]
  have hkerFunctional := LinearMap.finrank_range_add_finrank_ker functional
  rw [hrangeFunctional, hcodomain] at hkerFunctional
  have hrankGradient := LinearMap.finrank_range_add_finrank_ker gradient
  rw [hdomain] at hrankGradient
  have hrangeLe := Submodule.finrank_mono hrange
  have hkerPos : Module.finrank ℝ (LinearMap.ker gradient) ≠ 0 := by omega
  have hkerNe : LinearMap.ker gradient ≠ ⊥ := by
    intro hbot
    exact hkerPos (by rw [hbot, finrank_bot])
  obtain ⟨dir, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerNe
  refine ⟨dir, hne, fun triple hmemFamily => ?_⟩
  have hzero := congrFun (LinearMap.mem_ker.mp hmem) ⟨triple, hmemFamily⟩
  exact hzero

/-- **THE FLAT-CRITICAL LAW.**  At every crux, every tight selection with the full annihilator
package, and active count at most nine, some chart direction with weight direction ZERO is
first-order flat on every active block and has a negative second-order average.  The
conclusion is the average law's conclusion restricted to weight direction zero, so the Prop
is a SUFFICIENT condition for the average law, strictly stronger, and chart-only.  It is the
smallest open statement of the chain at counts six to nine.  The measured record is in the
section header.

The law holds at every stationary datum ever generated, crux or not.  On the whole
deduplicated population of non-crux stationary data, 175 data after 5 drops for gap
tolerance, with active counts four to nine and each with two to fourteen inactive blocks above
the level, the chart-only average form on the flat-critical subspace has negative trace and a
negative direction at 175 of 175, with least eigenvalues from `-0.05` to `-1.41`
(`scratchpad/fakecrux/logs/qmain_flatpop.log`).  So the law is a consequence of the
stationarity equations alone, tightness, assembly, commutation, and the strict floor, and its
proof does not consume the argmax. -/
def FlatCriticalDescentLawSixThree : Prop :=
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 9 →
      ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
        skewᵀ = -skew
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart skew 0
                (tightDir triple) = 0)
          ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
                skew 0 (tightDir triple) (testVec triple) < 0

/-- **THE AVERAGE LAW AT ACTIVE COUNT TEN AND MORE.**  At those counts the flat-critical
subspace is zero generically, so the flat-critical law is vacuous and the average law stays
as the obligation. -/
def HighCountAverageDescentLawSixThree : Prop :=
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
      10 ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card →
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

/-- **THE AVERAGE LAW FROM THE FLAT-CRITICAL LAW AND THE HIGH-COUNT LAW.**  A case split on
the active count: at most nine the flat-critical direction with weight direction zero is a
direction for the average law, and at ten and more the high-count law applies. -/
theorem averageDescentLawSixThree_of_flatCritical_of_highCount
    (hflat : FlatCriticalDescentLawSixThree) (hhigh : HighCountAverageDescentLawSixThree) :
    AverageDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  by_cases hcount : (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 9
  · obtain ⟨skew, testVec, hskew, hsupport, hflatBlocks, hneg⟩ :=
      hflat crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
        hcommute hcount
    exact ⟨skew, 0, testVec, hskew, by simp, hsupport, hflatBlocks, hneg⟩
  · exact hhigh crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute (by omega)

/-- **THE FLAT-CRITICAL SUBSPACE IS NONZERO AT A CRUX**, in the form the flat-critical law
uses: a nonzero chart direction whose skew is first-order flat at weight direction zero on
every active block.  The flat functional in the frames is `4 b_T^T X a_T`, by
`chartFlatFunctional_of_frames`. -/
theorem SixThreeCrux.flatCriticalSubspace_nontrivial (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = (chartPointOfDesign crux.design).chart)
    (hcross : frameVᵀ * frameK = 0)
    (hcount : (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 9) :
    ∃ dir : Matrix (Fin 3) (Fin 3) ℝ, dir ≠ 0
      ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          chartFlatFunctional (chartPointOfDesign crux.design).chart
            (frameK * dir * frameVᵀ - frameV * dirᵀ * frameKᵀ) 0 (tightDir triple) = 0 := by
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  obtain ⟨dir, hne, hflat⟩ :=
    exists_ne_zero_flatCritical hunitV hchartV hcross hcommuteBlock hmulSum hcount
  refine ⟨dir, hne, fun triple hmem => ?_⟩
  rw [chartFlatFunctional_of_frames hunitV hchartV hcross, hflat triple hmem]
  simp


/-! ## THE FLAT-CRITICAL TRACE LAW, IN THE FAMILY FORM

`FlatCriticalTraceLawSixThree` is the trace form of the flat-critical law, stated as a finite
family, in the shape of `TraceDescentLawSixThree`.  At every crux with the annihilator
package and active count at most nine, some finite family of chart directions has a negative
total second-order average.  Each member has weight direction ZERO and is first-order flat on
every active block, which puts it in the flat-critical subspace
`S0 = {X : b_T^T X a_T = 0 for every active T}` of `chartGradientMap`.  An orthonormal basis of
`S0` for the Frobenius inner product is such a family, and its total IS the trace of the
chart-only average form restricted to `S0`.  A negative trace gives this Prop at once.  The
family form is the weaker hypothesis, and `flatCriticalDescentLawSixThree_of_traceLaw` is the
stronger theorem.  The Prop is a SUFFICIENT condition for the flat-critical descent law.

The record.  The trace is negative at 16 of 16 window and six-block data, from `-0.21` to
`-0.94`, and at 175 of 175 non-crux stationary data of counts four to nine
(`scratchpad/fakecrux/logs/qmain_flatpop.log`).

The split.  Write `C_T` for the compression of the flat projector onto the four relevant flat
directions `E_A(T) + E_B(T)` of the block `T`.  The trace equals
`sum_T mu_T [tr(C_AA q_AA) + 2 tr(C_AB q_BA) + tr(C_BB q_BB)]`.  The `E_A` part is nonpositive.
The pointwise fact behind `singleBlock_flatTrace_EA_neg` in `Gtz.Wave.SingleBlockFlatTrace`
gives `q_AA <= 0`, and its trace against a positive semidefinite compression is nonpositive.
The multiplier-weighted sum of the `E_B` rows is negative at 102 of 102 data of counts four to
nine, with largest value `-0.085` (`logs/qmain_ebrow_sum.log`).  The unproved content of the
trace law is the `E_B` rows. -/

/-- **THE FLAT-CRITICAL TRACE LAW, IN THE FAMILY FORM.**  At every crux with the annihilator
package and active count at most nine, some finite family of chart directions with weight
direction zero, each first-order flat on every active block, has a negative total second-order
average.  An orthonormal basis of the flat-critical subspace is such a family, and its total
is the restricted trace.  The Prop is a SUFFICIENT condition for
`FlatCriticalDescentLawSixThree`.  The measured record and the split into the `E_A` and `E_B`
parts are in the section header. -/
def FlatCriticalTraceLawSixThree : Prop :=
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 9 →
      ∃ (count : ℕ) (skew : Fin count → Matrix (Fin 6) (Fin 6) ℝ)
        (testVec : Fin count → Finset (Fin 6) → (Fin 6 → ℝ)),
        (∀ dirIndex : Fin count, (skew dirIndex)ᵀ = -skew dirIndex)
          ∧ (∀ dirIndex : Fin count,
              ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec dirIndex triple atomIndex = 0)
          ∧ (∀ dirIndex : Fin count,
              ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                chartFlatFunctional (chartPointOfDesign crux.design).chart (skew dirIndex) 0
                  (tightDir triple) = 0)
          ∧ ∑ dirIndex : Fin count,
              averageStraightCoefficient (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
                (testVec dirIndex) (skew dirIndex) 0 < 0

/-- **THE FAMILY FORM GIVES THE FLAT-CRITICAL LAW.**  A finite family with a negative total
has a member with a negative value, and that member is the flat-critical direction the descent
law asks for. -/
theorem flatCriticalDescentLawSixThree_of_traceLaw (hlaw : FlatCriticalTraceLawSixThree) :
    FlatCriticalDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  obtain ⟨count, skew, testVec, hskew, hsupport, hflat, htotal⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
      hcount
  have hsumZero : ∑ _dirIndex : Fin count, (0 : ℝ) = 0 := by simp
  rw [← hsumZero] at htotal
  obtain ⟨dirIndex, -, hneg⟩ := Finset.exists_lt_of_sum_lt htotal
  exact ⟨skew dirIndex, testVec dirIndex, hskew dirIndex, hsupport dirIndex, hflat dirIndex, hneg⟩

/-- **THE AVERAGE LAW FROM THE FLAT-CRITICAL TRACE LAW AND THE HIGH-COUNT LAW.** -/
theorem averageDescentLawSixThree_of_flatCriticalTrace_of_highCount
    (hlaw : FlatCriticalTraceLawSixThree) (hhigh : HighCountAverageDescentLawSixThree) :
    AverageDescentLawSixThree :=
  averageDescentLawSixThree_of_flatCritical_of_highCount
    (flatCriticalDescentLawSixThree_of_traceLaw hlaw) hhigh


/-! ## THE DIAGONAL TEST-VECTOR FORM OF THE FLAT-CRITICAL LAW

The flat-critical descent law asks for a skew direction with weight direction zero, flat on
every active block, and a test vector for each active triple with support on the triple, with
a negative average of the straight coefficients.  The diagonal form fixes the SHAPE of the
test vector.  One common vector `zeta` in `R^6` gives every active block the test vector
`z_T = zeta ⊙ y_T`, entry by entry.  The support on the triple is automatic from the tight
direction.  `DiagonalTestDescentLawSixThree` is the descent law with this shape, and
`flatCriticalDescentLawSixThree_of_diagonalTest` is one substitution plus the support fact.

The collapse identity.  Write `H = chartSlopeMatrix P K 0 = 2 [K, P]` for the tangent of the
skew direction, `Xi = sum_T mu_T y_T y_T^T` for the assembly, `w = weight + level` for the
level-shifted weights, and `M_T = P[T] - diag(w_T)` for the block, with `M_T y_T = 0`.  At
the diagonal test vector the three test-vector pieces collapse
(`averageStraightCoefficient_diagonalTest_eq`):

* the two mixed slope terms are `2 sum_T mu_T z_T^T H y_T = 2 sum_c zeta_c (Xi H)_cc`
  (`sum_multiplier_diagonalTest_slope_eq`),
* the gap term is `sum_T mu_T z_T^T M_T z_T = zeta^T (Xi ∘ P) zeta - (1/6) sum_c w_c zeta_c^2`
  (`sum_multiplier_diagonalTest_gap_eq`), by the assembly diagonal `1/6` of the package.

So the average of the straight coefficients is `Curv(H) + 2 zeta^T r + zeta^T A zeta` with
`r = diag(Xi H)` and `A = Xi ∘ P - diag(w) / 6`, in the module's sign convention for the slope
matrix.  The curvature half is the landed `averageCurvature_eq_trace_form`.

The record, at 256 bits (`scratchpad/fakecrux/logs/qmain_diagtest.log`).  `A` is positive
semidefinite with kernel the all-ones vector, and `A = sum_T mu_T diag(y_T) M_T diag(y_T)`
with residual `1e-78`.  The vector `r` is in the range of `A`, because `tr(Xi H) = 0` by the
annihilator.  The optimum over `zeta` is `r^T A^+ r`.  The form `Curv - r^T A^+ r` dominates
the true average on the flat subspace, with gap zero to 75 digits, and it has a NEGATIVE
DIRECTION on the flat subspace at 74 of 74 data, the deduplicated window data of counts six to
eight and the eight count-nine data, with least eigenvalue at most `-0.0406`.  At count nine
the flat subspace is one direction, and the value is negative at 8 of 8, within `0.02` of the
true value.  The trace of this form on the flat subspace is negative at only 55 of 74.  The
trace is the incorrect functional for it.  At the symmetric datum `nc_r4_291`, two orthonormal
triples at a rational rotation with `P = (1/2) [[I, C], [C^T, I]]` and `C` orthogonal, uniform
weights, level `(2 - sqrt 5) / 6`, flat direction `Pi_A - Pi_B`, and per-block value
`-4 sqrt 5 / 45`, the bound is exact.

The Prop is a SUFFICIENT condition for the flat-critical descent law.  Its content is one
six-by-six matrix `A`, built from `Xi`, `P`, and the weights, with no block pseudo-inverse. -/

/-- The assembly is symmetric, entry by entry. -/
theorem chartAssemblyMatrix_symm (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (rowIndex colIndex : Fin 6) :
    chartAssemblyMatrix family coeff tightDir rowIndex colIndex
      = chartAssemblyMatrix family coeff tightDir colIndex rowIndex := by
  rw [chartAssemblyMatrix_apply, chartAssemblyMatrix_apply]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- **THE MIXED SLOPE TERM COLLAPSES** to the diagonal of `Xi H`. -/
theorem sum_multiplier_diagonalTest_slope_eq (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    {slope : Matrix (Fin 6) (Fin 6) ℝ} (hslope : slopeᵀ = slope) (zeta : Fin 6 → ℝ) :
    ∑ triple ∈ family, multiplier triple
        * ((fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
          ⬝ᵥ (slope *ᵥ tightDir triple))
      = ∑ atomIndex, zeta atomIndex
          * (chartAssemblyMatrix family multiplier tightDir * slope) atomIndex atomIndex := by
  have hsymm : ∀ rowIndex colIndex, slope colIndex rowIndex = slope rowIndex colIndex :=
    fun rowIndex colIndex => by rw [← hslope, Matrix.transpose_apply, hslope]
  have hleft : ∑ triple ∈ family, multiplier triple
        * ((fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
          ⬝ᵥ (slope *ᵥ tightDir triple))
      = ∑ triple ∈ family, ∑ rowIndex, ∑ colIndex, multiplier triple * zeta rowIndex
          * tightDir triple rowIndex * tightDir triple colIndex * slope rowIndex colIndex := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun rowIndex _ =>
      Finset.sum_congr rfl fun colIndex _ => by ring
  have hright : ∑ atomIndex, zeta atomIndex
        * (chartAssemblyMatrix family multiplier tightDir * slope) atomIndex atomIndex
      = ∑ triple ∈ family, ∑ rowIndex, ∑ colIndex, multiplier triple * zeta rowIndex
          * tightDir triple rowIndex * tightDir triple colIndex * slope rowIndex colIndex := by
    simp only [Matrix.mul_apply, chartAssemblyMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun rowIndex _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun rowIndex _ =>
      Finset.sum_congr rfl fun colIndex _ => ?_
    rw [hsymm]
    ring
  rw [hleft, hright]

/-- **THE GAP TERM COLLAPSES** to the Hadamard form `zeta^T (Xi ∘ P) zeta` minus the weight
term `(1/6) sum_c w_c zeta_c^2`. -/
theorem sum_multiplier_diagonalTest_gap_eq (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (zeta : Fin 6 → ℝ)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) :
    ∑ triple ∈ family, multiplier triple
        * ((fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
          ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point)
            *ᵥ fun atomIndex => zeta atomIndex * tightDir triple atomIndex))
      = (∑ rowIndex, ∑ colIndex, zeta rowIndex * zeta colIndex
          * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
            * point.chart rowIndex colIndex))
        - (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * zeta atomIndex ^ 2 := by
  have hterm : ∀ triple, (fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
        ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point)
          *ᵥ fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
      = (∑ rowIndex, ∑ colIndex, zeta rowIndex * tightDir triple rowIndex
          * point.chart rowIndex colIndex * (zeta colIndex * tightDir triple colIndex))
        - ∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * (zeta atomIndex ^ 2 * tightDir triple atomIndex ^ 2) := by
    intro triple
    rw [chartShiftedGap, chartStationaryGap, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have hchart : (fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
          ⬝ᵥ (point.chart *ᵥ fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
        = ∑ rowIndex, ∑ colIndex, zeta rowIndex * tightDir triple rowIndex
          * point.chart rowIndex colIndex * (zeta colIndex * tightDir triple colIndex) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring
    have hdiag : (fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
          ⬝ᵥ (Matrix.diagonal point.weight
            *ᵥ fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
        = ∑ atomIndex, point.weight atomIndex
          * (zeta atomIndex ^ 2 * tightDir triple atomIndex ^ 2) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
    have hself : (fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
          ⬝ᵥ (fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
        = ∑ atomIndex, zeta atomIndex ^ 2 * tightDir triple atomIndex ^ 2 := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
    rw [hchart, hdiag, hself, Finset.mul_sum, sub_sub, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  simp only [hterm, mul_sub, Finset.sum_sub_distrib]
  have hchartSum : ∑ triple ∈ family, multiplier triple
        * ∑ rowIndex, ∑ colIndex, zeta rowIndex * tightDir triple rowIndex
          * point.chart rowIndex colIndex * (zeta colIndex * tightDir triple colIndex)
      = ∑ rowIndex, ∑ colIndex, zeta rowIndex * zeta colIndex
          * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
            * point.chart rowIndex colIndex) := by
    have hleft : ∑ triple ∈ family, multiplier triple
          * ∑ rowIndex, ∑ colIndex, zeta rowIndex * tightDir triple rowIndex
            * point.chart rowIndex colIndex * (zeta colIndex * tightDir triple colIndex)
        = ∑ triple ∈ family, ∑ rowIndex, ∑ colIndex, multiplier triple * zeta rowIndex
            * zeta colIndex * tightDir triple rowIndex * tightDir triple colIndex
            * point.chart rowIndex colIndex := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun rowIndex _ =>
        Finset.sum_congr rfl fun colIndex _ => by ring
    have hright : ∑ rowIndex, ∑ colIndex, zeta rowIndex * zeta colIndex
          * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
            * point.chart rowIndex colIndex)
        = ∑ triple ∈ family, ∑ rowIndex, ∑ colIndex, multiplier triple * zeta rowIndex
            * zeta colIndex * tightDir triple rowIndex * tightDir triple colIndex
            * point.chart rowIndex colIndex := by
      simp only [chartAssemblyMatrix_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun rowIndex _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun rowIndex _ =>
        Finset.sum_congr rfl fun colIndex _ => by ring
    rw [hleft, hright]
  have hweightSum : ∑ triple ∈ family, multiplier triple
        * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * (zeta atomIndex ^ 2 * tightDir triple atomIndex ^ 2)
      = (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * zeta atomIndex ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    have hfold : ∑ triple ∈ family, multiplier triple
          * ((point.weight atomIndex + chartObjective point)
            * (zeta atomIndex ^ 2 * tightDir triple atomIndex ^ 2))
        = (point.weight atomIndex + chartObjective point) * zeta atomIndex ^ 2
          * ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun triple _ => by ring
    rw [hfold, hassembly]
    ring
  rw [hchartSum, hweightSum]

/-- **THE COLLAPSE IDENTITY AT A DIAGONAL TEST VECTOR.**  At the test vector `zeta ⊙ y_T` on
every active block, the average of the straight coefficients at weight direction zero is the
average curvature, plus `2 sum_c zeta_c (Xi H)_cc`, plus `zeta^T (Xi ∘ P) zeta`, minus
`(1/6) sum_c w_c zeta_c^2`.  Here `H = chartSlopeMatrix P K 0 = 2 [K, P]`, `Xi` is the
assembly, and `w = weight + level`.  The convention is the module's: the slope matrix is
`2 [K, P]`, and the linear term carries the PLUS sign.  With `H = 2 [P, K]` the same term
reads `- 2 zeta^T r`.  The identity needs only the assembly diagonal `1/6` and the skew
symmetry of the direction. -/
theorem averageStraightCoefficient_diagonalTest_eq (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) {skew : Matrix (Fin 6) (Fin 6) ℝ}
    (hskew : skewᵀ = -skew) (zeta : Fin 6 → ℝ)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) :
    averageStraightCoefficient point family multiplier tightDir
        (fun triple atomIndex => zeta atomIndex * tightDir triple atomIndex) skew 0
      = averageCurvature point family multiplier tightDir skew
        + 2 * ∑ atomIndex, zeta atomIndex
          * (chartAssemblyMatrix family multiplier tightDir
            * chartSlopeMatrix point.chart skew 0) atomIndex atomIndex
        + ((∑ rowIndex, ∑ colIndex, zeta rowIndex * zeta colIndex
            * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
              * point.chart rowIndex colIndex))
          - (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
            * zeta atomIndex ^ 2) := by
  have hslope := transpose_chartSlopeMatrix hskew point.isSymmetric (0 : Fin 6 → ℝ)
  rw [averageStraightCoefficient, sum_multiplier_mul_straightSecondCoefficient_eq,
    averageConcavity, sub_neg_eq_add]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_multiplier_diagonalTest_gap_eq point family multiplier tightDir zeta hassembly,
    sum_multiplier_diagonalTest_slope_eq family multiplier tightDir hslope zeta]
  have hmixed : ∑ triple ∈ family, multiplier triple * (tightDir triple
        ⬝ᵥ (chartSlopeMatrix point.chart skew 0
          *ᵥ fun atomIndex => zeta atomIndex * tightDir triple atomIndex))
      = ∑ triple ∈ family, multiplier triple
        * ((fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
          ⬝ᵥ (chartSlopeMatrix point.chart skew 0 *ᵥ tightDir triple)) :=
    Finset.sum_congr rfl fun triple _ => by
      rw [dotProduct_mulVec_comm_of_transpose_eq hslope]
  rw [hmixed, sum_multiplier_diagonalTest_slope_eq family multiplier tightDir hslope zeta]
  ring


/-- **THE DIAGONAL TEST-VECTOR FORM OF THE FLAT-CRITICAL LAW.**  At every crux with the
annihilator package and active count at most nine, some skew direction with weight direction
zero is first-order flat on every active block, and one common vector `zeta` gives every
active block the test vector `zeta ⊙ y_T` with a negative second-order average.  The support
of the test vector on the triple is automatic from the tight direction.  The Prop is a
SUFFICIENT condition for `FlatCriticalDescentLawSixThree`, and its content is one six-by-six
matrix `A = Xi ∘ P - diag(w) / 6` built from the assembly, the chart, and the level-shifted
weights, with no block pseudo-inverse.  The measured record is in the section header. -/
def DiagonalTestDescentLawSixThree : Prop :=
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 9 →
      ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (zeta : Fin 6 → ℝ),
        skewᵀ = -skew
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart skew 0
                (tightDir triple) = 0)
          ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
                skew 0 (tightDir triple)
                (fun atomIndex => zeta atomIndex * tightDir triple atomIndex) < 0

/-- **THE DIAGONAL FORM GIVES THE FLAT-CRITICAL LAW.**  One substitution of the test vector
`zeta ⊙ y_T`, and the support fact of the tight direction. -/
theorem flatCriticalDescentLawSixThree_of_diagonalTest (hlaw : DiagonalTestDescentLawSixThree) :
    FlatCriticalDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  obtain ⟨skew, zeta, hskew, hflat, hneg⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
      hcount
  refine ⟨skew, fun triple atomIndex => zeta atomIndex * tightDir triple atomIndex, hskew,
    fun triple hmem atomIndex hout => ?_, hflat, hneg⟩
  show zeta atomIndex * tightDir triple atomIndex = 0
  rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]


/-! ## THE DIAGONAL-INDUCED IDENTITY AND THE COUNT-SIX PAIR LAW

Fix `h` in `R^6` and write `D_h = diag h`, `P` for the chart, `Xi` for the multiplier assembly,
`w = weight + level` for the level-shifted weights, `A = Xi ∘ P - diag(w) / 6` as in the
diagonal test-vector section, and `Q = (P Xi P) ∘ (1 - P)`.  The DIAGONAL-INDUCED SKEW is
`K_h = (1/2) (D_h P - P D_h)`.  Its slope matrix at weight direction zero is
`S_h = 2 (K_h P - P K_h) = D_h P + P D_h - 2 P D_h P`, in the sign convention of the module
(`chartSlopeMatrix_diagonalInducedSkew`).

Two facts come from the commutation `Xi P = P Xi` and the DIAGONAL LAW `(Xi P)_cc = w_c / 6`
(`assembly_mul_chart_diag_eq`), with no flatness.  The diagonal law reads
`(Xi P)_cc = sum_T mu_T y_{T,c} (P y_T)_c = w_c sum_T mu_T y_{T,c}^2 = w_c / 6`, through the
tightness `(P y_T)_c = w_c y_{T,c}` on `T` and the support of `y_T`.

1. The average curvature at `K_h` is `h^T A h = h^T (Xi ∘ P) h - (1/6) sum_c w_c h_c^2`
   (`averageCurvature_diagonalInduced_eq`).  The trace of the straight curvature matrix
   against `Xi` reduces to `tr(D P D Xi) - tr(D D P Xi)` by the commutation and the
   idempotence.
2. The diagonal of `Xi S_h` is `A h + 2 Q h` entry by entry
   (`assembly_mul_slope_diag_eq`), because `Q = diag(w) / 6 - (P Xi P) ∘ P`.

The collapse identity of the diagonal test-vector section, at the test vector `zeta = - h`,
then gives `h^T A h - 2 h^T (A h + 2 Q h) + h^T A h = - 4 h^T Q h`.  This is
`averageStraightCoefficient_diagonalInduced_eq`, with `h^T Q h` written out as the
DIAGONAL-INDUCED FORM `diagonalInducedForm`, that is
`(1/6) sum_c w_c h_c^2 - sum_{c,d} h_c h_d (P Xi P)_cd P_cd`.  The form is nonnegative
(`diagonalInducedForm_nonneg`), because it is the sum `sum_T mu_T u_T^T (1 - P) u_T` with
`u_T = h ⊙ (P y_T)` (`diagonalInducedForm_eq_sum`), and `1 - P` is a projector.  No Schur
product theorem enters.

With a weight direction `dt` of sum zero, the same test vector gives an extra term
`+ (1/3) sum_c h_c dt_c` (`averageStraightCoefficient_diagonalInduced_weight_eq`).  The sign is
PLUS in the conventions of the module.  The general shift is
`averageStraightCoefficient_diagonalTest_weightDir_eq`: a weight direction shifts the average
at a diagonal test vector `zeta ⊙ y_T` by `- (1/3) sum_c zeta_c dt_c`, through the two mixed
slope terms `- 2 sum_T mu_T (zeta ⊙ y_T)^T (dt ⊙ y_T)` and the assembly diagonal.

`DiagonalPairLawSix` asks, at active count six, for a pair `(h, dt)` with `sum dt = 0`, the
pair `(K_h, dt)` flat on every active block, and `(1/3) h^T dt < 4 h^T Q h`.
`isSixThreeActiveCountExcluded_six_of_diagonalPairLaw` closes the count-six rung from it.
`flatCriticalDescent_of_leakKernel` is the case `dt = 0`: a nonzero value of the form at a
flat `K_h` gives the flat-critical descent direction at that crux, at every active count.

The record, verified at 256 bits at 74 data with residuals `1e-74` to `1e-78`
(`scratchpad/fakecrux/logs/qmain_diagpair.log`).  At count six the compensating weight
direction of a chart direction `H` is `dt = (Y^T)^{-1} g` with `g_T = y_T^T H y_T` and
`Y_{Tc} = y_{T,c}^2`, invertible at a crux by the weight-kernel hypothesis.  The dual dyads are
`Z_c = sum_T (Y^{-1})_{Tc} y_T y_T^T`, with `diag Z_c = e_c`, `sum_c Z_c = 6 Xi`, and
`h^T dt = <Z_h, H>` for `Z_h = sum_T (Y^{-1} h)_T y_T y_T^T`.  So every `h` admits a critical
pair `(K_h, dt(h))`, and the certificate is the five-by-five form
`(1/3) h^T dt(h) - 4 h^T Q h = (2/3) h^T (Y^T)^{-1} L h - 4 h^T Q h` on the mean-zero `h`, with
the leak matrix `L_{Tc} = (y_T - P y_T)_c (P y_T)_c`.  The form is negative somewhere at 16 of
16 count-six data, with least value `-0.04` to `-0.39`.  It does NOT hold at counts seven to
nine, and the Prop is count six only.  With `dt = 0` it is the exact-diagonal case, which holds
at the 21 data where the leak matrix has a kernel, all of them symmetric
(`logs/qmain_diagid.log`). -/

/-- **THE DIAGONAL-INDUCED SKEW** `K_h = (1/2) (D_h P - P D_h)`. -/
noncomputable def diagonalInducedSkew (projection : Matrix (Fin 6) (Fin 6) ℝ)
    (diagDir : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • (Matrix.diagonal diagDir * projection - projection * Matrix.diagonal diagDir)

/-- The diagonal-induced skew is skew. -/
theorem diagonalInducedSkew_transpose {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) (diagDir : Fin 6 → ℝ) :
    (diagonalInducedSkew projection diagDir)ᵀ = -diagonalInducedSkew projection diagDir := by
  rw [diagonalInducedSkew, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, hsymm, ← smul_neg, neg_sub]

/-- The slope matrix of the diagonal-induced skew at weight direction zero is
`D P + P D - 2 P D P`. -/
theorem chartSlopeMatrix_diagonalInducedSkew {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection) (diagDir : Fin 6 → ℝ) :
    chartSlopeMatrix projection (diagonalInducedSkew projection diagDir) 0
      = Matrix.diagonal diagDir * projection + projection * Matrix.diagonal diagDir
        - (2 : ℝ) • (projection * Matrix.diagonal diagDir * projection) := by
  have hPP : ∀ form : Matrix (Fin 6) (Fin 6) ℝ, projection * (projection * form)
      = projection * form := fun form => by rw [← Matrix.mul_assoc, hidem]
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  rw [chartSlopeMatrix, hdiagonalZero, sub_zero, diagonalInducedSkew]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    hidem, hPP]
  module


/-- **THE DIAGONAL LAW** `(Xi P)_cc = w_c / 6`, from the tightness on each block, the support
of the tight directions, and the assembly diagonal. -/
theorem assembly_mul_chart_diag_eq (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (atomIndex : Fin 6) :
    (chartAssemblyMatrix family multiplier tightDir * point.chart) atomIndex atomIndex
      = (point.weight atomIndex + chartObjective point) * (6 : ℝ)⁻¹ := by
  have hrow : ∀ triple ∈ family,
      tightDir triple atomIndex * (point.chart *ᵥ tightDir triple) atomIndex
        = (point.weight atomIndex + chartObjective point) * tightDir triple atomIndex ^ 2 := by
    intro triple hmem
    by_cases hin : atomIndex ∈ triple
    · have htightRow := (htight triple hmem).isTight atomIndex hin
      rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal] at htightRow
      have hchartRow : (point.chart *ᵥ tightDir triple) atomIndex
          = (point.weight atomIndex + chartObjective point) * tightDir triple atomIndex := by
        linarith
      rw [hchartRow]
      ring
    · rw [(htight triple hmem).hasSupport atomIndex hin]
      ring
  have hentry : (chartAssemblyMatrix family multiplier tightDir * point.chart) atomIndex atomIndex
      = ∑ triple ∈ family, multiplier triple
        * (tightDir triple atomIndex * (point.chart *ᵥ tightDir triple) atomIndex) := by
    simp only [Matrix.mul_apply, chartAssemblyMatrix_apply, Finset.sum_mul, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun colIndex _ => ?_
    rw [show point.chart colIndex atomIndex = point.chart atomIndex colIndex from by
      rw [← point.isSymmetric, Matrix.transpose_apply, point.isSymmetric]]
    ring
  rw [hentry, Finset.sum_congr rfl fun triple hmem => by rw [hrow triple hmem]]
  rw [show ∑ triple ∈ family, multiplier triple
        * ((point.weight atomIndex + chartObjective point) * tightDir triple atomIndex ^ 2)
      = (point.weight atomIndex + chartObjective point)
        * ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun triple _ => by ring, hassembly]

/-- The chart absorbs into the assembly on the two sides: `P Xi P = Xi P`. -/
theorem chart_mul_assembly_mul_chart_eq {projection assembly : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection)
    (hcommute : projection * assembly = assembly * projection) :
    projection * assembly * projection = assembly * projection := by
  rw [hcommute, Matrix.mul_assoc, hidem]

/-- **THE AVERAGE CURVATURE OF THE DIAGONAL-INDUCED SKEW** is
`h^T (Xi ∘ P) h - (1/6) sum_c w_c h_c^2`. -/
theorem averageCurvature_diagonalInduced_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (diagDir : Fin 6 → ℝ) :
    averageCurvature point family multiplier tightDir (diagonalInducedSkew point.chart diagDir)
      = (∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex
          * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
            * point.chart rowIndex colIndex))
        - (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * diagDir atomIndex ^ 2 := by
  set assembly := chartAssemblyMatrix family multiplier tightDir with hassemblyDef
  set projection := point.chart with hprojection
  set diag := Matrix.diagonal diagDir with hdiag
  have hidem : projection * projection = projection := point.isIdempotent
  have hPP : ∀ form : Matrix (Fin 6) (Fin 6) ℝ, projection * (projection * form)
      = projection * form := fun form => by rw [← Matrix.mul_assoc, hidem]
  have hcurv : chartStraightCurvatureMatrix projection (diagonalInducedSkew projection diagDir)
      = (2 : ℝ) • (projection * (diag * (projection * (diag * projection))))
        - projection * (diag * (diag * projection))
        - diag * (projection * (diag * projection))
        + diag * (projection * diag)
        - projection * (diag * (projection * diag)) := by
    rw [chartStraightCurvatureMatrix, diagonalInducedSkew]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      hidem, hPP]
    module
  rw [averageCurvature, sum_coeff_mul_dotProduct_mulVec_eq_trace, ← hassemblyDef, hcurv]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have hword1 : Matrix.trace (projection * (diag * (projection * (diag * (projection * assembly)))))
      = Matrix.trace (diag * (projection * (diag * (projection * assembly)))) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, ← hcommute, hPP]
  have hword2 : Matrix.trace (projection * (diag * (projection * (diag * assembly))))
      = Matrix.trace (diag * (projection * (diag * (projection * assembly)))) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, ← hcommute]
  have hword3 : Matrix.trace (projection * (diag * (diag * (projection * assembly))))
      = Matrix.trace (diag * (diag * (projection * assembly))) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, ← hcommute, hPP]
  rw [hword1, hword2, hword3]
  have hsymmA : ∀ rowIndex colIndex, assembly rowIndex colIndex = assembly colIndex rowIndex :=
    fun rowIndex colIndex => by rw [hassemblyDef]; exact chartAssemblyMatrix_symm _ _ _ _ _
  have hsymmMat : projectionᵀ = projection := by rw [hprojection]; exact point.isSymmetric
  have hsymmP : ∀ rowIndex colIndex,
      projection rowIndex colIndex = projection colIndex rowIndex := by
    intro rowIndex colIndex
    have hentry := congrFun (congrFun hsymmMat colIndex) rowIndex
    rwa [Matrix.transpose_apply] at hentry
  have htraceA : Matrix.trace (diag * (projection * (diag * assembly)))
      = ∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex
          * (assembly rowIndex colIndex * projection rowIndex colIndex) := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun rowIndex _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun colIndex _ => ?_
    rw [Matrix.diagonal_mul, hsymmA colIndex rowIndex]
    ring
  have htraceB : Matrix.trace (diag * (diag * (projection * assembly)))
      = (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
        * diagDir atomIndex ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag]
    simp only [Matrix.diagonal_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [hcommute, hassemblyDef, hprojection, assembly_mul_chart_diag_eq point htight hassembly]
    ring
  rw [htraceA, htraceB]
  ring


/-- **THE DIAGONAL OF `Xi S_h`**, entry by entry. -/
theorem assembly_mul_slope_diag_eq (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (diagDir : Fin 6 → ℝ) (atomIndex : Fin 6) :
    (chartAssemblyMatrix family multiplier tightDir
        * chartSlopeMatrix point.chart (diagonalInducedSkew point.chart diagDir) 0)
        atomIndex atomIndex
      = (∑ colIndex, chartAssemblyMatrix family multiplier tightDir atomIndex colIndex
          * point.chart atomIndex colIndex * diagDir colIndex)
        + (point.weight atomIndex + chartObjective point) * (6 : ℝ)⁻¹ * diagDir atomIndex
        - 2 * ∑ colIndex, (chartAssemblyMatrix family multiplier tightDir * point.chart)
          atomIndex colIndex * point.chart atomIndex colIndex * diagDir colIndex := by
  have hsymmP : ∀ rowIndex colIndex,
      point.chart rowIndex colIndex = point.chart colIndex rowIndex := by
    intro rowIndex colIndex
    have hentry := congrFun (congrFun point.isSymmetric colIndex) rowIndex
    rwa [Matrix.transpose_apply] at hentry
  have hfirst : (chartAssemblyMatrix family multiplier tightDir
        * (Matrix.diagonal diagDir * point.chart)) atomIndex atomIndex
      = ∑ colIndex, chartAssemblyMatrix family multiplier tightDir atomIndex colIndex
          * point.chart atomIndex colIndex * diagDir colIndex := by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun colIndex _ => by
      rw [Matrix.mul_diagonal, hsymmP colIndex atomIndex]; ring
  have hsecond : (chartAssemblyMatrix family multiplier tightDir
        * (point.chart * Matrix.diagonal diagDir)) atomIndex atomIndex
      = (point.weight atomIndex + chartObjective point) * (6 : ℝ)⁻¹ * diagDir atomIndex := by
    rw [← Matrix.mul_assoc, Matrix.mul_diagonal, assembly_mul_chart_diag_eq point htight hassembly]
  have hthird : (chartAssemblyMatrix family multiplier tightDir
        * (point.chart * Matrix.diagonal diagDir * point.chart)) atomIndex atomIndex
      = ∑ colIndex, (chartAssemblyMatrix family multiplier tightDir * point.chart)
          atomIndex colIndex * point.chart atomIndex colIndex * diagDir colIndex := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun colIndex _ => by
      rw [Matrix.mul_diagonal, hsymmP colIndex atomIndex]; ring
  rw [chartSlopeMatrix_diagonalInducedSkew point.isIdempotent, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hfirst,
    hsecond, hthird]

/-- **THE DIAGONAL-INDUCED FORM** `h^T Q h`, with `Q = (P Xi P) ∘ (1 - P)`, written as
`(1/6) sum_c w_c h_c^2 - sum_{c,d} h_c h_d (P Xi P)_cd P_cd`. -/
noncomputable def diagonalInducedForm (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (diagDir : Fin 6 → ℝ) : ℝ :=
  (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point) * diagDir atomIndex ^ 2
    - ∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex
      * ((point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
          rowIndex colIndex * point.chart rowIndex colIndex)

/-- A product of two entry sums against the same vector, in the double-sum form. -/
theorem sum_mul_sum_entry_eq (diagDir : Fin 6 → ℝ) (entry : Fin 6 → Fin 6 → ℝ) :
    ∑ rowIndex, diagDir rowIndex * ∑ colIndex, entry rowIndex colIndex * diagDir colIndex
      = ∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex * entry rowIndex colIndex := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring

/-- **THE DIAGONAL-INDUCED IDENTITY.**  At the skew `K_h`, weight direction zero, and the test
vector `- h ⊙ y_T`, the average of the straight coefficients is `- 4 h^T Q h`. -/
theorem averageStraightCoefficient_diagonalInduced_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (diagDir : Fin 6 → ℝ) :
    averageStraightCoefficient point family multiplier tightDir
        (fun triple atomIndex => -diagDir atomIndex * tightDir triple atomIndex)
        (diagonalInducedSkew point.chart diagDir) 0
      = -4 * diagonalInducedForm point family multiplier tightDir diagDir := by
  have hskew := diagonalInducedSkew_transpose point.isSymmetric diagDir
  have hcollapse := averageStraightCoefficient_diagonalTest_eq point family multiplier tightDir
    hskew (fun atomIndex => -diagDir atomIndex) hassembly
  rw [hcollapse, averageCurvature_diagonalInduced_eq point htight hassembly hcommute diagDir,
    diagonalInducedForm, chart_mul_assembly_mul_chart_eq point.isIdempotent hcommute]
  have hslope : ∑ atomIndex, -diagDir atomIndex
        * (chartAssemblyMatrix family multiplier tightDir
          * chartSlopeMatrix point.chart (diagonalInducedSkew point.chart diagDir) 0)
          atomIndex atomIndex
      = -(∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex
            * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
              * point.chart rowIndex colIndex))
        - (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
            * diagDir atomIndex ^ 2
        + 2 * ∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex
            * ((chartAssemblyMatrix family multiplier tightDir * point.chart) rowIndex colIndex
              * point.chart rowIndex colIndex) := by
    rw [← sum_mul_sum_entry_eq diagDir (fun rowIndex colIndex =>
        chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
          * point.chart rowIndex colIndex),
      ← sum_mul_sum_entry_eq diagDir (fun rowIndex colIndex =>
        (chartAssemblyMatrix family multiplier tightDir * point.chart) rowIndex colIndex
          * point.chart rowIndex colIndex),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [assembly_mul_slope_diag_eq point htight hassembly diagDir atomIndex]
    ring
  rw [hslope]
  have hsquare : ∑ rowIndex, ∑ colIndex, -diagDir rowIndex * -diagDir colIndex
        * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
          * point.chart rowIndex colIndex)
      = ∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex
        * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
          * point.chart rowIndex colIndex) :=
    Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring
  have hweight : ∑ atomIndex, (point.weight atomIndex + chartObjective point)
        * (-diagDir atomIndex) ^ 2
      = ∑ atomIndex, (point.weight atomIndex + chartObjective point) * diagDir atomIndex ^ 2 :=
    Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [hsquare, hweight]
  ring

/-- The slope matrix at a weight direction is the slope matrix at zero minus the diagonal. -/
theorem chartSlopeMatrix_eq_sub_diagonal (projection skew : Matrix (Fin 6) (Fin 6) ℝ)
    (weightDir : Fin 6 → ℝ) :
    chartSlopeMatrix projection skew weightDir
      = chartSlopeMatrix projection skew 0 - Matrix.diagonal weightDir := by
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  rw [chartSlopeMatrix, chartSlopeMatrix, hdiagonalZero, sub_zero]

/-- **THE WEIGHT DIRECTION SHIFTS A DIAGONAL TEST VECTOR BY `- (1/3) zeta^T dt`.** -/
theorem averageStraightCoefficient_diagonalTest_weightDir_eq (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (skew : Matrix (Fin 6) (Fin 6) ℝ)
    (zeta weightDir : Fin 6 → ℝ)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) :
    averageStraightCoefficient point family multiplier tightDir
        (fun triple atomIndex => zeta atomIndex * tightDir triple atomIndex) skew weightDir
      = averageStraightCoefficient point family multiplier tightDir
          (fun triple atomIndex => zeta atomIndex * tightDir triple atomIndex) skew 0
        - 2 * (6 : ℝ)⁻¹ * ∑ atomIndex, zeta atomIndex * weightDir atomIndex := by
  have hterm : ∀ triple, straightSecondCoefficient point skew weightDir (tightDir triple)
        (fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
      = straightSecondCoefficient point skew 0 (tightDir triple)
          (fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
        - 2 * ∑ atomIndex,
          zeta atomIndex * weightDir atomIndex * tightDir triple atomIndex ^ 2 := by
    intro triple
    have hleft : (fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
          ⬝ᵥ (Matrix.diagonal weightDir *ᵥ tightDir triple)
        = ∑ atomIndex, zeta atomIndex * weightDir atomIndex * tightDir triple atomIndex ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
    have hright : tightDir triple ⬝ᵥ (Matrix.diagonal weightDir
          *ᵥ fun atomIndex => zeta atomIndex * tightDir triple atomIndex)
        = ∑ atomIndex, zeta atomIndex * weightDir atomIndex * tightDir triple atomIndex ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
    rw [straightSecondCoefficient, straightSecondCoefficient, rayleighCoefficientTwo,
      rayleighCoefficientTwo, chartSlopeMatrix_eq_sub_diagonal, Matrix.sub_mulVec,
      Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, hleft, hright]
    ring
  rw [averageStraightCoefficient, averageStraightCoefficient]
  simp only [hterm, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [show ∑ triple ∈ family, multiplier triple
        * (2 * (zeta atomIndex * weightDir atomIndex * tightDir triple atomIndex ^ 2))
      = 2 * (zeta atomIndex * weightDir atomIndex)
        * ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun triple _ => by ring, hassembly]
  ring

/-- **THE DIAGONAL-INDUCED IDENTITY WITH A WEIGHT DIRECTION.**  At `(K_h, dt, - h ⊙ y_T)` the
average is `- 4 h^T Q h + (1/3) sum_c h_c dt_c`.  The sign of the last term is PLUS in the
conventions of the module. -/
theorem averageStraightCoefficient_diagonalInduced_weight_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (diagDir weightDir : Fin 6 → ℝ) :
    averageStraightCoefficient point family multiplier tightDir
        (fun triple atomIndex => -diagDir atomIndex * tightDir triple atomIndex)
        (diagonalInducedSkew point.chart diagDir) weightDir
      = -4 * diagonalInducedForm point family multiplier tightDir diagDir
        + (3 : ℝ)⁻¹ * ∑ atomIndex, diagDir atomIndex * weightDir atomIndex := by
  have hshift := averageStraightCoefficient_diagonalTest_weightDir_eq point family multiplier
    tightDir (diagonalInducedSkew point.chart diagDir) (fun atomIndex => -diagDir atomIndex)
    weightDir hassembly
  rw [hshift, averageStraightCoefficient_diagonalInduced_eq point htight hassembly hcommute diagDir]
  have hneg : ∑ atomIndex, -diagDir atomIndex * weightDir atomIndex
      = -∑ atomIndex, diagDir atomIndex * weightDir atomIndex := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [hneg]
  ring

/-- The two-sided chart compression of the assembly, entry by entry. -/
theorem chart_mul_assembly_mul_chart_apply (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (rowIndex colIndex : Fin 6) :
    (point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart) rowIndex colIndex
      = ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) rowIndex
          * (point.chart *ᵥ tightDir triple) colIndex) := by
  have hsymmP : ∀ rowIndex colIndex,
      point.chart rowIndex colIndex = point.chart colIndex rowIndex := by
    intro rowIndex colIndex
    have hentry := congrFun (congrFun point.isSymmetric colIndex) rowIndex
    rwa [Matrix.transpose_apply] at hentry
  have hleft : (point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
        rowIndex colIndex
      = ∑ triple ∈ family, ∑ first, ∑ second, multiplier triple * tightDir triple first
          * tightDir triple second * point.chart rowIndex first * point.chart colIndex second := by
    simp only [Matrix.mul_apply, chartAssemblyMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    refine Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun first _ =>
      Finset.sum_congr rfl fun second _ => ?_
    simp only [hsymmP colIndex]
    ring
  have hright : ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) rowIndex * (point.chart *ᵥ tightDir triple) colIndex)
      = ∑ triple ∈ family, ∑ first, ∑ second, multiplier triple * tightDir triple first
          * tightDir triple second * point.chart rowIndex first * point.chart colIndex second := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun first _ => Finset.sum_congr rfl fun second _ => by ring
  rw [hleft, hright]

/-- A quadratic form as a double sum over the entries. -/
theorem dotProduct_mulVec_self_eq_double_sum (form : Matrix (Fin 6) (Fin 6) ℝ) (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (form *ᵥ probe)
      = ∑ rowIndex, ∑ colIndex, probe rowIndex * probe colIndex * form rowIndex colIndex := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring

/-- A scalar product against a summed entry product, with the sum pulled out. -/
theorem sum_mul_entry_helper {family : Finset (Finset (Fin 6))} (left right chartEntry : ℝ)
    (multiplier : Finset (Fin 6) → ℝ) (image : Finset (Fin 6) → (Fin 6 → ℝ))
    (rowIndex colIndex : Fin 6) :
    left * right * ((∑ triple ∈ family, multiplier triple
        * (image triple rowIndex * image triple colIndex)) * chartEntry)
      = ∑ triple ∈ family, multiplier triple
        * (left * right * (image triple rowIndex * image triple colIndex * chartEntry)) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- **THE DIAGONAL-INDUCED FORM AS A SUM OF SQUARES**: `sum_T mu_T u_T^T (1 - P) u_T` with
`u_T = h ⊙ (P y_T)`. -/
theorem diagonalInducedForm_eq_sum (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (diagDir : Fin 6 → ℝ) :
    diagonalInducedForm point family multiplier tightDir diagDir
      = ∑ triple ∈ family, multiplier triple
        * ((fun atomIndex => diagDir atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)
          ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)
            *ᵥ fun atomIndex =>
              diagDir atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)) := by
  have hdiagLaw : (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
        * diagDir atomIndex ^ 2
      = ∑ atomIndex, diagDir atomIndex ^ 2
        * (point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
          atomIndex atomIndex := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [chart_mul_assembly_mul_chart_eq point.isIdempotent hcommute,
      assembly_mul_chart_diag_eq point htight hassembly]
    ring
  have hterm : ∀ triple,
      (fun atomIndex => diagDir atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)
        ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)
          *ᵥ fun atomIndex => diagDir atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)
      = ∑ atomIndex, diagDir atomIndex ^ 2 * (point.chart *ᵥ tightDir triple) atomIndex ^ 2
        - ∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex
          * ((point.chart *ᵥ tightDir triple) rowIndex * (point.chart *ᵥ tightDir triple) colIndex
            * point.chart rowIndex colIndex) := by
    intro triple
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
    · rw [dotProduct_mulVec_self_eq_double_sum]
      exact Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring
  have hL1 : ∑ atomIndex, diagDir atomIndex ^ 2
        * (point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
          atomIndex atomIndex
      = ∑ triple ∈ family, ∑ atomIndex, multiplier triple
          * (diagDir atomIndex ^ 2 * (point.chart *ᵥ tightDir triple) atomIndex ^ 2) := by
    simp only [chart_mul_assembly_mul_chart_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun atomIndex _ => by ring
  have hL2 : ∑ rowIndex, ∑ colIndex, diagDir rowIndex * diagDir colIndex
        * ((point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
            rowIndex colIndex * point.chart rowIndex colIndex)
      = ∑ triple ∈ family, ∑ rowIndex, ∑ colIndex, multiplier triple
          * (diagDir rowIndex * diagDir colIndex
            * ((point.chart *ᵥ tightDir triple) rowIndex * (point.chart *ᵥ tightDir triple) colIndex
              * point.chart rowIndex colIndex)) := by
    have hinner : ∀ rowIndex colIndex, diagDir rowIndex * diagDir colIndex
          * ((point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
              rowIndex colIndex * point.chart rowIndex colIndex)
        = ∑ triple ∈ family, multiplier triple
          * (diagDir rowIndex * diagDir colIndex
            * ((point.chart *ᵥ tightDir triple) rowIndex * (point.chart *ᵥ tightDir triple) colIndex
              * point.chart rowIndex colIndex)) := by
      intro rowIndex colIndex
      rw [chart_mul_assembly_mul_chart_apply]
      exact sum_mul_entry_helper (diagDir rowIndex) (diagDir colIndex)
        (point.chart rowIndex colIndex) multiplier (fun triple => point.chart *ᵥ tightDir triple)
        rowIndex colIndex
    simp only [hinner]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  have hR : ∑ triple ∈ family, multiplier triple
        * ((fun atomIndex => diagDir atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)
          ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)
            *ᵥ fun atomIndex => diagDir atomIndex * (point.chart *ᵥ tightDir triple) atomIndex))
      = (∑ triple ∈ family, ∑ atomIndex, multiplier triple
          * (diagDir atomIndex ^ 2 * (point.chart *ᵥ tightDir triple) atomIndex ^ 2))
        - ∑ triple ∈ family, ∑ rowIndex, ∑ colIndex, multiplier triple
          * (diagDir rowIndex * diagDir colIndex
            * ((point.chart *ᵥ tightDir triple) rowIndex * (point.chart *ᵥ tightDir triple) colIndex
              * point.chart rowIndex colIndex)) := by
    simp only [hterm, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [diagonalInducedForm, hdiagLaw, hL1, hL2, hR]

/-- The complement of the chart is nonnegative as a form. -/
theorem dotProduct_one_sub_chart_mulVec_nonneg (point : ChartPoint 6 3) (probe : Fin 6 → ℝ) :
    0 ≤ probe ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe) := by
  have hidem : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)
      * ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)
      = (1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, point.isIdempotent]
    abel
  have hsymm : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)ᵀ
      = (1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, point.isSymmetric]
  rw [← hidem, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec_transpose, hsymm]
  exact dotProduct_self_nonneg _

/-- **THE DIAGONAL-INDUCED FORM IS NONNEGATIVE.** -/
theorem diagonalInducedForm_nonneg (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (diagDir : Fin 6 → ℝ) :
    0 ≤ diagonalInducedForm point family multiplier tightDir diagDir := by
  rw [diagonalInducedForm_eq_sum point htight hassembly hcommute diagDir]
  exact Finset.sum_nonneg fun triple hmem =>
    mul_nonneg (hnonneg triple hmem) (dotProduct_one_sub_chart_mulVec_nonneg point _)


/-- **THE DIAGONAL PAIR LAW AT ACTIVE COUNT SIX.**  At every crux with the annihilator package
and active count six, some `h` and some weight direction `dt` of sum zero make the pair
`(K_h, dt)` first-order flat on every active block, with `(1/3) h^T dt < 4 h^T Q h`.  The
witness `(K_h, dt, - h ⊙ y_T)` then has a negative second-order average, by
`averageStraightCoefficient_diagonalInduced_weight_eq`, and the count-six rung follows.  The
Prop is stated at count six ONLY, because the measured certificate does not hold at counts
seven to nine.  The measured record is in the section header. -/
def DiagonalPairLawSix : Prop :=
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
      ∃ diagDir weightDir : Fin 6 → ℝ,
        (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart
                (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) weightDir
                (tightDir triple) = 0)
          ∧ (3 : ℝ)⁻¹ * ∑ atomIndex, diagDir atomIndex * weightDir atomIndex
            < 4 * diagonalInducedForm (chartPointOfDesign crux.design)
              (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir diagDir

/-- **THE COUNT-SIX RUNG FROM THE DIAGONAL PAIR LAW**, through
`SixThreeCrux.false_of_neg_average_of_card_eq_six` with the witness `(K_h, dt, - h ⊙ y_T)` and
the diagonal-induced identity with a weight direction. -/
theorem isSixThreeActiveCountExcluded_six_of_diagonalPairLaw (hlaw : DiagonalPairLawSix) :
    IsSixThreeActiveCountExcluded 6 := by
  intro crux hcount
  refine crux.false_of_neg_average_of_card_eq_six hcount fun tightDir multiplier htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute => ?_
  obtain ⟨diagDir, weightDir, hdirSum, hflat, hlt⟩ := hlaw crux tightDir multiplier htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute hcount
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  refine ⟨diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir, weightDir,
    fun triple atomIndex => -diagDir atomIndex * tightDir triple atomIndex,
    diagonalInducedSkew_transpose (chartPointOfDesign crux.design).isSymmetric diagDir, hdirSum,
    fun triple hmem atomIndex hout => ?_, hflat, ?_⟩
  · show -diagDir atomIndex * tightDir triple atomIndex = 0
    rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]
  · have hvalue := averageStraightCoefficient_diagonalInduced_weight_eq
      (chartPointOfDesign crux.design) htight hassembly hcommuteBlock diagDir weightDir
    rw [averageStraightCoefficient] at hvalue
    rw [hvalue]
    linarith

/-- **THE FLAT-CRITICAL DIRECTION FROM A LEAK KERNEL.**  If some `h` makes `K_h` flat on every
active block at weight direction zero, and the diagonal-induced form is positive at `h`, then
the flat-critical descent direction exists at that crux.  This is the pair law with `dt = 0`,
at every active count. -/
theorem flatCriticalDescent_of_leakKernel (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {diagDir : Fin 6 → ℝ}
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart
        (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
        (tightDir triple) = 0)
    (hpos : 0 < diagonalInducedForm (chartPointOfDesign crux.design)
      (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir diagDir) :
    ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
      skewᵀ = -skew
        ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
        ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            chartFlatFunctional (chartPointOfDesign crux.design).chart skew 0
              (tightDir triple) = 0)
        ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
              skew 0 (tightDir triple) (testVec triple) < 0 := by
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  refine ⟨diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir,
    fun triple atomIndex => -diagDir atomIndex * tightDir triple atomIndex,
    diagonalInducedSkew_transpose (chartPointOfDesign crux.design).isSymmetric diagDir,
    fun triple hmem atomIndex hout => ?_, hflat, ?_⟩
  · show -diagDir atomIndex * tightDir triple atomIndex = 0
    rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]
  · have hvalue := averageStraightCoefficient_diagonalInduced_eq (chartPointOfDesign crux.design)
      htight hassembly hcommuteBlock diagDir
    rw [averageStraightCoefficient] at hvalue
    rw [hvalue]
    linarith


/-! ## THE UNIFIED DIAGONAL-TEST FORM OF THE AVERAGE LAW

`DiagonalTestAverageLawSixThree` is the average law with the shape of the test vector fixed.
The skew direction and the weight direction `dt` of sum zero stay free, the pair is flat on
every active block, and one common vector `zeta` gives every active block the test vector
`zeta ⊙ y_T`.  There is NO restriction on the active count.
`averageDescentLawSixThree_of_diagonalTestAverage` is one substitution plus the support fact of
the tight direction, in the shape of `flatCriticalDescentLawSixThree_of_diagonalTest`.

The collapse identity extends to a weight direction
(`averageStraightCoefficient_diagonalTestWeight_eq`).  At `(K, dt, zeta ⊙ y_T)` the average
of the straight coefficients is the expression of the diagonal test-vector section at `(K, 0)`
minus `(1/3) sum_c zeta_c dt_c`.  The sign is MINUS in the conventions of the module.  The
term comes from the two mixed slope terms `- 2 sum_T mu_T (zeta ⊙ y_T)^T (dt ⊙ y_T)` and the
assembly diagonal `sum_T mu_T y_{T,c}^2 = 1/6`.

The record (`scratchpad/fakecrux/logs/qmain_fullS.log`).  On the full critical space
`S = {(X, dt) : G^T X = Y^T dt, sum dt = 0}` of dimension `15 - |A|`, the form
`Curv(X) - rt^T A^+ rt` with `rt = diag(Xi H) - dt / 6`, the optimum over `zeta`, has a
negative direction at 74 of 74 data of counts four to nine.  The least eigenvalue is `-0.16`
to `-0.54` at the window data, three times the chart-only margin.  The trace is negative at
47 of 74.  The form is defined at counts ten to thirteen, where the chart-only flat space is
empty.  This ONE Prop replaces the pair `FlatCriticalDescentLawSixThree` and
`HighCountAverageDescentLawSixThree` on the descent route.  The count-six `DiagonalPairLawSix`
is its special case `zeta = - h` and `skew = K_h`, in the sign of the module. -/

/-- **THE COLLAPSE IDENTITY WITH A WEIGHT DIRECTION.**  At the test vector `zeta ⊙ y_T`, the
skew `K`, and the weight direction `dt`, the average of the straight coefficients is the
average curvature, plus `2 sum_c zeta_c (Xi H)_cc` with `H = chartSlopeMatrix P K 0`, plus
`zeta^T (Xi ∘ P) zeta`, minus `(1/6) sum_c w_c zeta_c^2`, minus `(1/3) sum_c zeta_c dt_c`.
The last sign is MINUS in the conventions of the module.  The identity needs only the
assembly diagonal `1/6` and the skew symmetry of the direction. -/
theorem averageStraightCoefficient_diagonalTestWeight_eq (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) {skew : Matrix (Fin 6) (Fin 6) ℝ}
    (hskew : skewᵀ = -skew) (zeta weightDir : Fin 6 → ℝ)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) :
    averageStraightCoefficient point family multiplier tightDir
        (fun triple atomIndex => zeta atomIndex * tightDir triple atomIndex) skew weightDir
      = averageCurvature point family multiplier tightDir skew
        + 2 * ∑ atomIndex, zeta atomIndex
          * (chartAssemblyMatrix family multiplier tightDir
            * chartSlopeMatrix point.chart skew 0) atomIndex atomIndex
        + ((∑ rowIndex, ∑ colIndex, zeta rowIndex * zeta colIndex
            * (chartAssemblyMatrix family multiplier tightDir rowIndex colIndex
              * point.chart rowIndex colIndex))
          - (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
            * zeta atomIndex ^ 2)
        - (3 : ℝ)⁻¹ * ∑ atomIndex, zeta atomIndex * weightDir atomIndex := by
  rw [averageStraightCoefficient_diagonalTest_weightDir_eq point family multiplier tightDir skew
    zeta weightDir hassembly,
    averageStraightCoefficient_diagonalTest_eq point family multiplier tightDir hskew zeta
      hassembly]
  ring

/-- **THE UNIFIED DIAGONAL-TEST FORM OF THE AVERAGE LAW.**  At every crux with the annihilator
package, some skew direction and some weight direction of sum zero are first-order flat on
every active block, and one common vector `zeta` gives every active block the test vector
`zeta ⊙ y_T` with a negative second-order average.  There is no restriction on the active
count.  The Prop is a SUFFICIENT condition for `AverageDescentLawSixThree`, and its content
is the form of the section header on the full critical space.  The measured record is in the
section header. -/
def DiagonalTestAverageLawSixThree : Prop :=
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
      ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir zeta : Fin 6 → ℝ),
        skewᵀ = -skew
          ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
                (tightDir triple) = 0)
          ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
                skew weightDir (tightDir triple)
                (fun atomIndex => zeta atomIndex * tightDir triple atomIndex) < 0

/-- **THE DIAGONAL-TEST FORM GIVES THE AVERAGE LAW.**  One substitution of the test vector
`zeta ⊙ y_T`, and the support fact of the tight direction. -/
theorem averageDescentLawSixThree_of_diagonalTestAverage
    (hlaw : DiagonalTestAverageLawSixThree) : AverageDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨skew, weightDir, zeta, hskew, hdirSum, hflat, hneg⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  refine ⟨skew, weightDir, fun triple atomIndex => zeta atomIndex * tightDir triple atomIndex,
    hskew, hdirSum, fun triple hmem atomIndex hout => ?_, hflat, hneg⟩
  show zeta atomIndex * tightDir triple atomIndex = 0
  rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]

end Gtz
