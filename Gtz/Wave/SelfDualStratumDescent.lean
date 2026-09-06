/-
# The self-dual stratum descends block by block

A chart `P` is SELF-DUAL for a sign vector `h` in `{-1, +1}^6` when the reflection by
`D = diag h` swaps the chart with its complement: `D P D = 1 - P`. The Naimark dual of a
`(6,3)` design is again a `(6,3)` design, and on this stratum the dual chart is the
reflected chart itself. At a crux of the `(6,3)` chart problem the stratum has one more
equation: every unit tight direction `y_T` of an argmax triple satisfies `sum_c h_c y_{T,c}^2 = 0`.

**The theorem.** No crux is self-dual (`SixThreeCrux.false_of_selfDual`). The proof is a
second-order descent certificate of the STRONG form: ONE direction, the diagonal-induced skew
`K_h = (1/2)(D P - P D)` with no correction and no weight motion, descends at EVERY argmax
triple at the same time, with the test vector `- h ⊙ y_T`. The certificate needs no multiplier,
no assembly law, and no range condition: it feeds `SixThreeCrux.false_of_secondOrderDescentCertificate`
directly. The strong form is false at a general crux datum (it fails at an exact datum with ten
active blocks); on the stratum it is exact.

**The four identities**, with `D D = 1` and `P P = P`:

1. `P D = D - D P`, hence `D P + P D = D` and `P D P = 0`
   (`chart_mul_diagonal_eq_of_selfDual`, `diagonal_mul_chart_add_chart_mul_diagonal`,
   `chart_mul_diagonal_mul_chart_eq_zero`).
2. The slope matrix of `K_h` at weight direction zero is `D P + P D - 2 P D P = D`
   (`chartSlopeMatrix_selfDual`).
3. The straight curvature matrix `4 P K K - 4 K P K` is `1 - 2 P`
   (`chartStraightCurvatureMatrix_selfDual`), because `K = D P - (1/2) D`, `P K = -(1/2)(D - D P)`,
   `K P = (1/2) D P`, `(D P)(D P) = (1 - P) P = 0`.
4. At a tight direction `y` with `sum_c h_c y_c^2 = 0` and the test vector `z = - h ⊙ y`, the
   second Rayleigh coefficient is `z^T G z + z^T D y + y^T D z + y^T (1 - 2 P) y`
   `= (1 - 2 s) - 1 - 1 + (1 - 2 s) = - 4 s` with `s = y^T P y`
   (`rayleighCoefficientTwo_selfDual_eq`). Here `z^T G z = y^T D P D y - sum_c t_c y_c^2 - v`
   `= (1 - s) - (s - v) - v`, since tightness gives `s - sum_c t_c y_c^2 = v`.

The flatness is `y^T D y = sum_c h_c y_c^2 = 0`, the stratum equation. The strict floor
`0 < t_c + v` at a crux gives `s = sum_c (t_c + v) y_c^2 > 0`, so `-4 s < 0`.

**The measured record** (`scratchpad/fakecrux/logs/qld_selfdual.log`, 256 bits). Of the 97
stationary data of the population r2..r6 three are self-dual: `nc_r4_291` (nine active
blocks, `v = (2 - sqrt5)/6`, `h = (1,-1,1,1,-1,-1)`), `nc_r4_1346` (six blocks, the same
level, `h = (1,1,1,-1,-1,-1)`) and `nc_r5_1101` (six blocks, `v = (1 - sqrt2)/3`,
`h = (1,-1,1,1,-1,-1)`); no other datum comes within `1e-3` of the stratum in any of the 32
sign classes. At all three every identity holds to `1e-76`, `sum_c h_c y_c^2 = 0` at every
active block, the test-vector coefficient is `-4 s` at every block (`-0.5093`, `-0.5093`,
`-0.1144`), and the optimal block value `q_T(X_h)` equals the certificate
`1 - 2 s - 1/lambda_max(M_T)` with equality, because `h ⊙ y_T` is the top eigenvector of `M_T`
there.

**What this closure is and is not.** Every self-dual datum is also in the leak-kernel stratum:
`ell_T^T h = (1/2) y_T^T (D P + P D - 2 P D P) y_T = (1/2) y_T^T D y_T = 0`, and
`h^T Q h = sum_T mu_T s_T > 0`. So `flatCriticalDescent_of_leakKernel` already gives the
flat-critical average law there. This module gives MORE on the stratum: the strong form and a
contradiction with no multiplier, no assembly hypothesis and no range condition. It closes no
Prop of the descent chain that was open at a non-self-dual crux.
-/
import Mathlib
import Gtz.Wave.ChartSecondOrderDescent
import Gtz.Wave.CruxNoFloorAtom
import Gtz.LinAlg.CayleyAtlas
import Gtz.LinAlg.PsdKit

namespace Gtz

open Matrix

/-- **A SELF-DUAL CHART**: the reflection by the sign diagonal swaps the chart with its
complement, `D P D = 1 - P`. -/
def IsSelfDualChart (projection : Matrix (Fin 6) (Fin 6) ℝ) (signs : Fin 6 → ℝ) : Prop :=
  Matrix.diagonal signs * projection * Matrix.diagonal signs = 1 - projection

/-! ## The algebra of a self-dual chart -/

section Algebra

variable {projection : Matrix (Fin 6) (Fin 6) ℝ} {signs : Fin 6 → ℝ}

/-- `P D = D - D P` on a self-dual chart: multiply `D P D = 1 - P` by `D` on the left. -/
theorem chart_mul_diagonal_eq_of_selfDual (hsigns : IsSignVector signs)
    (hdual : IsSelfDualChart projection signs) :
    projection * Matrix.diagonal signs
      = Matrix.diagonal signs - Matrix.diagonal signs * projection := by
  have hleft : Matrix.diagonal signs * (Matrix.diagonal signs * projection * Matrix.diagonal signs)
      = Matrix.diagonal signs * (1 - projection) := by rw [hdual]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsigns.diagonal_mul_self, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one] at hleft
  exact hleft

/-- `D P + P D = D` on a self-dual chart. -/
theorem diagonal_mul_chart_add_chart_mul_diagonal (hsigns : IsSignVector signs)
    (hdual : IsSelfDualChart projection signs) :
    Matrix.diagonal signs * projection + projection * Matrix.diagonal signs
      = Matrix.diagonal signs := by
  rw [chart_mul_diagonal_eq_of_selfDual hsigns hdual]
  abel

/-- `P D P = 0` on a self-dual chart: the reflected chart is orthogonal to the chart. -/
theorem chart_mul_diagonal_mul_chart_eq_zero (hidem : projection * projection = projection)
    (hsigns : IsSignVector signs) (hdual : IsSelfDualChart projection signs) :
    projection * Matrix.diagonal signs * projection = 0 := by
  rw [chart_mul_diagonal_eq_of_selfDual hsigns hdual, Matrix.sub_mul, Matrix.mul_assoc, hidem,
    sub_self]

/-- `(D P)(D P) = 0` on a self-dual chart. -/
theorem diagonal_mul_chart_mul_self_eq_zero (hidem : projection * projection = projection)
    (hdual : IsSelfDualChart projection signs) :
    Matrix.diagonal signs * projection * (Matrix.diagonal signs * projection) = 0 := by
  rw [← Matrix.mul_assoc, hdual, Matrix.sub_mul, Matrix.one_mul, hidem, sub_self]

/-- `D (D P) = P`. -/
theorem diagonal_mul_diagonal_mul_chart (hsigns : IsSignVector signs) :
    Matrix.diagonal signs * (Matrix.diagonal signs * projection) = projection := by
  rw [← Matrix.mul_assoc, hsigns.diagonal_mul_self, Matrix.one_mul]

/-- **THE SLOPE OF `K_h` IS THE REFLECTION** on a self-dual chart:
`D P + P D - 2 P D P = D`. -/
theorem chartSlopeMatrix_selfDual (hidem : projection * projection = projection)
    (hsigns : IsSignVector signs) (hdual : IsSelfDualChart projection signs) :
    chartSlopeMatrix projection (diagonalInducedSkew projection signs) 0
      = Matrix.diagonal signs := by
  rw [chartSlopeMatrix_diagonalInducedSkew hidem, chart_mul_diagonal_mul_chart_eq_zero hidem
    hsigns hdual, smul_zero, sub_zero, diagonal_mul_chart_add_chart_mul_diagonal hsigns hdual]

/-- **THE FLAT FUNCTIONAL OF `K_h` ON A SELF-DUAL CHART IS THE STRATUM SUM**
`sum_c h_c y_c^2`.  So a self-dual crux with `sum_c h_c y_{T,c}^2 = 0` at every argmax triple is
in the leak-kernel stratum of `flatCriticalDescent_of_leakKernel`. -/
theorem chartFlatFunctional_selfDual_eq (hidem : projection * projection = projection)
    (hsigns : IsSignVector signs) (hdual : IsSelfDualChart projection signs)
    (tightVec : Fin 6 → ℝ) :
    chartFlatFunctional projection (diagonalInducedSkew projection signs) 0 tightVec
      = ∑ atomIndex, signs atomIndex * tightVec atomIndex ^ 2 := by
  rw [chartFlatFunctional, chartSlopeMatrix_selfDual hidem hsigns hdual,
    dotProduct_diagonal_mulVec_self]

/-- `K_h = D P - (1/2) D` on a self-dual chart. -/
theorem diagonalInducedSkew_eq_of_selfDual (hsigns : IsSignVector signs)
    (hdual : IsSelfDualChart projection signs) :
    diagonalInducedSkew projection signs
      = Matrix.diagonal signs * projection - (1 / 2 : ℝ) • Matrix.diagonal signs := by
  rw [diagonalInducedSkew, chart_mul_diagonal_eq_of_selfDual hsigns hdual]
  module

/-- `P K_h = -(1/2)(D - D P)` on a self-dual chart. -/
theorem chart_mul_diagonalInducedSkew_of_selfDual (hidem : projection * projection = projection)
    (hsigns : IsSignVector signs) (hdual : IsSelfDualChart projection signs) :
    projection * diagonalInducedSkew projection signs
      = -((1 / 2 : ℝ) • (Matrix.diagonal signs - Matrix.diagonal signs * projection)) := by
  rw [diagonalInducedSkew_eq_of_selfDual hsigns hdual, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc, chart_mul_diagonal_mul_chart_eq_zero hidem hsigns hdual,
    chart_mul_diagonal_eq_of_selfDual hsigns hdual]
  module

/-- `K_h P = (1/2) D P` on a self-dual chart. -/
theorem diagonalInducedSkew_mul_chart_of_selfDual (hidem : projection * projection = projection)
    (hsigns : IsSignVector signs) (hdual : IsSelfDualChart projection signs) :
    diagonalInducedSkew projection signs * projection
      = (1 / 2 : ℝ) • (Matrix.diagonal signs * projection) := by
  rw [diagonalInducedSkew_eq_of_selfDual hsigns hdual, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_assoc, hidem]
  module

/-- **THE STRAIGHT CURVATURE OF `K_h` IS `1 - 2 P`** on a self-dual chart. -/
theorem chartStraightCurvatureMatrix_selfDual (hidem : projection * projection = projection)
    (hsigns : IsSignVector signs) (hdual : IsSelfDualChart projection signs) :
    chartStraightCurvatureMatrix projection (diagonalInducedSkew projection signs)
      = 1 - (2 : ℝ) • projection := by
  have hDD : Matrix.diagonal signs * Matrix.diagonal signs = 1 := hsigns.diagonal_mul_self
  have hEE := diagonal_mul_chart_mul_self_eq_zero hidem hdual
  have hDE := diagonal_mul_diagonal_mul_chart (projection := projection) hsigns
  have hED : Matrix.diagonal signs * projection * Matrix.diagonal signs = 1 - projection := hdual
  have hPKK : projection * diagonalInducedSkew projection signs
      * diagonalInducedSkew projection signs = -((1 / 4 : ℝ) • projection) := by
    rw [chart_mul_diagonalInducedSkew_of_selfDual hidem hsigns hdual,
      diagonalInducedSkew_eq_of_selfDual hsigns hdual]
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul]
    rw [hDE, hDD, hEE, hED]
    module
  have hKPK : diagonalInducedSkew projection signs * projection
      * diagonalInducedSkew projection signs = -((1 / 4 : ℝ) • (1 - projection)) := by
    rw [diagonalInducedSkew_mul_chart_of_selfDual hidem hsigns hdual,
      diagonalInducedSkew_eq_of_selfDual hsigns hdual]
    simp only [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul]
    rw [hEE, hED]
    module
  rw [chartStraightCurvatureMatrix, hPKK, hKPK]
  module

end Algebra

/-! ## The block coefficient on the stratum -/

section Block

variable {projection : Matrix (Fin 6) (Fin 6) ℝ} {signs : Fin 6 → ℝ}

/-- The test vector `- h ⊙ y` as a matrix-vector product. -/
theorem neg_signs_mul_eq_neg_diagonal_mulVec (signs tightVec : Fin 6 → ℝ) :
    (fun atomIndex => -signs atomIndex * tightVec atomIndex)
      = -(Matrix.diagonal signs *ᵥ tightVec) := by
  funext atomIndex
  rw [Pi.neg_apply, Matrix.mulVec_diagonal]
  ring

/-- The reflected vector of a sign vector has the same squared length. -/
theorem dotProduct_diagonal_mulVec_self_of_signVector (hsigns : IsSignVector signs)
    (tightVec : Fin 6 → ℝ) :
    (Matrix.diagonal signs *ᵥ tightVec) ⬝ᵥ (Matrix.diagonal signs *ᵥ tightVec)
      = tightVec ⬝ᵥ tightVec := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  have hsq := hsigns.mul_self atomIndex
  calc signs atomIndex * tightVec atomIndex * (signs atomIndex * tightVec atomIndex)
      = (signs atomIndex * signs atomIndex) * (tightVec atomIndex * tightVec atomIndex) := by ring
    _ = tightVec atomIndex * tightVec atomIndex := by rw [hsq, one_mul]

/-- The diagonal weight form of the reflected vector equals that of the vector. -/
theorem dotProduct_diagonal_mulVec_diagonal_mulVec_of_signVector (hsigns : IsSignVector signs)
    (weight tightVec : Fin 6 → ℝ) :
    (Matrix.diagonal signs *ᵥ tightVec)
        ⬝ᵥ (Matrix.diagonal weight *ᵥ (Matrix.diagonal signs *ᵥ tightVec))
      = tightVec ⬝ᵥ (Matrix.diagonal weight *ᵥ tightVec) := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  have hsq := hsigns.mul_self atomIndex
  calc signs atomIndex * tightVec atomIndex
        * (weight atomIndex * (signs atomIndex * tightVec atomIndex))
      = (signs atomIndex * signs atomIndex) * (tightVec atomIndex
          * (weight atomIndex * tightVec atomIndex)) := by ring
    _ = tightVec atomIndex * (weight atomIndex * tightVec atomIndex) := by rw [hsq, one_mul]

/-- The chart form of the reflected vector is the complement form of the vector:
`(D y)^T P (D y) = y^T (1 - P) y`. -/
theorem dotProduct_chart_mulVec_diagonal_mulVec_of_selfDual
    (hdual : IsSelfDualChart projection signs) (tightVec : Fin 6 → ℝ) :
    (Matrix.diagonal signs *ᵥ tightVec) ⬝ᵥ (projection *ᵥ (Matrix.diagonal signs *ᵥ tightVec))
      = tightVec ⬝ᵥ tightVec - tightVec ⬝ᵥ (projection *ᵥ tightVec) := by
  have hkey : (Matrix.diagonal signs *ᵥ tightVec)
      ⬝ᵥ (projection *ᵥ (Matrix.diagonal signs *ᵥ tightVec))
      = tightVec ⬝ᵥ ((Matrix.diagonal signs * projection * Matrix.diagonal signs) *ᵥ tightVec) := by
    have hmove := dotProduct_mulVec_transpose (Matrix.diagonal signs) tightVec
      (projection *ᵥ (Matrix.diagonal signs *ᵥ tightVec))
    rw [Matrix.diagonal_transpose] at hmove
    rw [hmove, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hkey, hdual, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]

/-- **THE TIGHTNESS SUM**: `y^T (P - diag t) y = v` at a unit tight direction of a block. -/
theorem dotProduct_chartStationaryGap_mulVec_eq_value {weight tightVec : Fin 6 → ℝ}
    {value : ℝ} {triple : Finset (Fin 6)}
    (htight : IsChartTightDirection projection weight value triple tightVec) :
    tightVec ⬝ᵥ (chartStationaryGap projection weight *ᵥ tightVec) = value := by
  have hterm : ∀ atomIndex, tightVec atomIndex
      * (chartStationaryGap projection weight *ᵥ tightVec) atomIndex
      = value * (tightVec atomIndex * tightVec atomIndex) := by
    intro atomIndex
    by_cases hmem : atomIndex ∈ triple
    · rw [htight.isTight atomIndex hmem]; ring
    · rw [htight.hasSupport atomIndex hmem]; ring
  rw [dotProduct]
  simp only [hterm]
  rw [← Finset.mul_sum, ← dotProduct, htight.isUnit, mul_one]

/-- The chart mass of a tight direction, `s = y^T P y = sum_c (t_c + v) y_c^2`. -/
theorem dotProduct_chart_mulVec_eq_sum_of_tight {weight tightVec : Fin 6 → ℝ}
    {value : ℝ} {triple : Finset (Fin 6)}
    (htight : IsChartTightDirection projection weight value triple tightVec) :
    tightVec ⬝ᵥ (projection *ᵥ tightVec)
      = ∑ atomIndex, (weight atomIndex + value) * tightVec atomIndex ^ 2 := by
  have hgap := dotProduct_chartStationaryGap_mulVec_eq_value htight
  rw [chartStationaryGap, Matrix.sub_mulVec, dotProduct_sub, dotProduct_diagonal_mulVec_self]
    at hgap
  have hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1 := by
    rw [← htight.isUnit, dotProduct]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  have hsplit : ∑ atomIndex, (weight atomIndex + value) * tightVec atomIndex ^ 2
      = ∑ atomIndex, weight atomIndex * tightVec atomIndex ^ 2
        + value * ∑ atomIndex, tightVec atomIndex ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [hsplit, hunit]
  linarith

/-- **THE CHART MASS IS POSITIVE UNDER THE STRICT FLOOR.** -/
theorem dotProduct_chart_mulVec_pos_of_tight {weight tightVec : Fin 6 → ℝ}
    {value : ℝ} {triple : Finset (Fin 6)}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hfloor : ∀ atomIndex, 0 < weight atomIndex + value) :
    0 < tightVec ⬝ᵥ (projection *ᵥ tightVec) := by
  rw [dotProduct_chart_mulVec_eq_sum_of_tight htight]
  obtain ⟨atomIndex, hne⟩ : ∃ atomIndex, tightVec atomIndex ≠ 0 := by
    by_contra hall
    have hzero : tightVec = 0 := funext fun atomIndex => by
      by_contra hne
      exact hall ⟨atomIndex, hne⟩
    have hunit := htight.isUnit
    rw [hzero, dotProduct_zero] at hunit
    norm_num at hunit
  refine Finset.sum_pos' (fun other _ => mul_nonneg (le_of_lt (hfloor other)) (sq_nonneg _))
    ⟨atomIndex, Finset.mem_univ _, mul_pos (hfloor atomIndex) (by positivity)⟩

/-- **THE SECOND RAYLEIGH COEFFICIENT ON A SELF-DUAL CHART IS `-4 s`.**  At a unit tight
direction `y` of a block, along `K_h` with no weight motion and the test vector `- h ⊙ y`, the
straight second coefficient is `-4 y^T P y`.  The stratum equation `sum_c h_c y_c^2 = 0` is
NOT used here: it enters only through the flatness, which is the first-order coefficient. -/
theorem rayleighCoefficientTwo_selfDual_eq (point : ChartPoint 6 3) (hsigns : IsSignVector signs)
    (hdual : IsSelfDualChart point.chart signs) {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight (chartObjective point) triple
      tightVec) :
    rayleighCoefficientTwo (chartShiftedGap point.chart point.weight (chartObjective point))
        (chartSlopeMatrix point.chart (diagonalInducedSkew point.chart signs) 0)
        (chartStraightCurvatureMatrix point.chart (diagonalInducedSkew point.chart signs))
        tightVec (fun atomIndex => -signs atomIndex * tightVec atomIndex)
      = -4 * (tightVec ⬝ᵥ (point.chart *ᵥ tightVec)) := by
  have hDD : Matrix.diagonal signs * Matrix.diagonal signs = 1 := hsigns.diagonal_mul_self
  rw [rayleighCoefficientTwo, chartSlopeMatrix_selfDual point.isIdempotent hsigns hdual,
    chartStraightCurvatureMatrix_selfDual point.isIdempotent hsigns hdual,
    neg_signs_mul_eq_neg_diagonal_mulVec]
  set reflected : Fin 6 → ℝ := Matrix.diagonal signs *ᵥ tightVec with hreflected
  have hunit := htight.isUnit
  have hgap := dotProduct_chartStationaryGap_mulVec_eq_value htight
  rw [chartStationaryGap, Matrix.sub_mulVec, dotProduct_sub] at hgap
  -- the gap form of the test vector
  have hshift : (-reflected) ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point)
      *ᵥ (-reflected))
      = tightVec ⬝ᵥ tightVec - tightVec ⬝ᵥ (point.chart *ᵥ tightVec)
        - tightVec ⬝ᵥ (Matrix.diagonal point.weight *ᵥ tightVec)
        - chartObjective point * (tightVec ⬝ᵥ tightVec) := by
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, chartShiftedGap,
      chartStationaryGap, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hreflected,
      dotProduct_chart_mulVec_diagonal_mulVec_of_selfDual hdual,
      dotProduct_diagonal_mulVec_diagonal_mulVec_of_signVector hsigns,
      dotProduct_diagonal_mulVec_self_of_signVector hsigns]
  -- the two mixed slope forms
  have hmixedLeft : (-reflected) ⬝ᵥ (Matrix.diagonal signs *ᵥ tightVec) = -1 := by
    rw [neg_dotProduct, hreflected, dotProduct_diagonal_mulVec_self_of_signVector hsigns, hunit]
  have hmixedRight : tightVec ⬝ᵥ (Matrix.diagonal signs *ᵥ (-reflected)) = -1 := by
    rw [Matrix.mulVec_neg, dotProduct_neg, hreflected, Matrix.mulVec_mulVec, hDD,
      Matrix.one_mulVec, hunit]
  -- the curvature form of the tight direction
  have hcurv : tightVec ⬝ᵥ ((1 - (2 : ℝ) • point.chart) *ᵥ tightVec)
      = tightVec ⬝ᵥ tightVec - 2 * (tightVec ⬝ᵥ (point.chart *ᵥ tightVec)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [hshift, hmixedLeft, hmixedRight, hcurv, hunit]
  linarith

end Block

/-! ## The certificate and the closure -/

section Crux

variable (crux : SixThreeCrux)

/-- **THE STRONG-FORM CERTIFICATE ON THE SELF-DUAL STRATUM.**  The skew `K_h`, no correction,
no weight motion, the given tight directions, and the test vectors `- h ⊙ y_T`. -/
noncomputable def selfDualDescentCertificate {signs : Fin 6 → ℝ} (hsigns : IsSignVector signs)
    (hdual : IsSelfDualChart (chartPointOfDesign crux.design).chart signs)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hkernel : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, signs atomIndex * tightDir triple atomIndex ^ 2 = 0)
    (hfloor : ∀ atomIndex, 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) :
    SecondOrderDescentCertificate crux where
  skew := diagonalInducedSkew (chartPointOfDesign crux.design).chart signs
  skew_isSkew := diagonalInducedSkew_transpose (chartPointOfDesign crux.design).isSymmetric signs
  correction := 0
  correction_isSkew := by rw [Matrix.transpose_zero, neg_zero]
  weightDir := 0
  weightDir_sum_zero := by simp
  weightCorr := 0
  weightCorr_sum_zero := by simp
  tightDir := tightDir
  tightDir_isTight := htight
  testVec := fun triple atomIndex => -signs atomIndex * tightDir triple atomIndex
  testVec_hasSupport := fun triple hmem atomIndex hout => by
    show -signs atomIndex * tightDir triple atomIndex = 0
    rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]
  isFlat := fun triple hmem => by
    rw [chartSlopeMatrix_selfDual (chartPointOfDesign crux.design).isIdempotent hsigns hdual,
      dotProduct_diagonal_mulVec_self]
    exact hkernel triple hmem
  descends := fun triple hmem => by
    rw [chartCurvatureMatrix_zero_correction,
      rayleighCoefficientTwo_selfDual_eq (chartPointOfDesign crux.design) hsigns hdual
        (htight triple hmem)]
    have hpos := dotProduct_chart_mulVec_pos_of_tight (htight triple hmem) hfloor
    linarith

/-- **THE STRICT FLOOR AT A CRUX**, read off the tight directions of the argmax family. -/
theorem SixThreeCrux.weight_add_value_pos_of_tightDir
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (atomIndex : Fin 6) :
    0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design) := by
  obtain ⟨multiplier, hdata⟩ :=
    exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData
      crux.isChartStrongStationaryData tightDir (fun triple hmem => htight triple hmem)
  exact crux.weight_add_value_pos hdata atomIndex

/-- **NO CRUX IS SELF-DUAL.**  A sign vector with `D P D = 1 - P` and
`sum_c h_c y_{T,c}^2 = 0` at every argmax triple gives the strong-form certificate, and a crux
with a certificate is a contradiction. -/
theorem SixThreeCrux.false_of_selfDual {signs : Fin 6 → ℝ} (hsigns : IsSignVector signs)
    (hdual : IsSelfDualChart (chartPointOfDesign crux.design).chart signs)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hkernel : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, signs atomIndex * tightDir triple atomIndex ^ 2 = 0) : False :=
  crux.false_of_secondOrderDescentCertificate
    (selfDualDescentCertificate crux hsigns hdual htight hkernel
      (crux.weight_add_value_pos_of_tightDir htight))

/-- **THE STRONG FORM HOLDS ON THE STRATUM**: the certificate exists, so the strong second-order
descent law holds at every self-dual crux. -/
theorem nonempty_secondOrderDescentCertificate_of_selfDual {signs : Fin 6 → ℝ}
    (hsigns : IsSignVector signs)
    (hdual : IsSelfDualChart (chartPointOfDesign crux.design).chart signs)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hkernel : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, signs atomIndex * tightDir triple atomIndex ^ 2 = 0) :
    Nonempty (SecondOrderDescentCertificate crux) :=
  ⟨selfDualDescentCertificate crux hsigns hdual htight hkernel
    (crux.weight_add_value_pos_of_tightDir htight)⟩

end Crux

end Gtz
