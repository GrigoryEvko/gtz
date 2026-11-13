/-
# The transverse-atom descent and the degree law of a crux (agent LA7)

Let a crux have six argmax triples and no more.  Then each label is in three argmax triples or
more.  The six triples hold eighteen labels, and as a result the family is 3-regular.  The hand
proof is the transverse-atom theorem of agent HF4 (report `hf4_report.txt`, section 2).  This
file gives the kernel proof in the `6 × 6` chart language.  The proof uses no atom chart, no
eigenvalue perturbation and no pseudo-inverse.

## The direction

A frame motion is one `6 × 6` matrix `L` (the frame `W` moves by `L W`).  Its skew generator is

    K(L) = ((1 - P) L P - P Lᵀ (1 - P)) / 2            (`Gtz.TransverseAtom.frameMotionSkew`).

`K(diag h)` is the kernel's `Gtz.diagonalInducedSkew P h`, the motion of the atom scalings.  The
new motion is `L = diag h + U`.  Each row of `U` is in the range of `P`, and the row of the
label `c` is orthogonal to the tight vector of each argmax triple that holds `c`.  With the
frame `W` the matrix is `U = τ Wᵀ`: the atom of the label `c` moves along the vector `τ_c`.

## The identity

For a vector `y` put `r = L P y` and `t = Lᵀ (y - P y)`.  The straight second coefficient of the
kernel at the skew `K(L)`, the weight direction zero, the tight vector `y` and a test vector `x`
with `P x = P r - P t` is

    c₂ = - Σ (w + v) x² + 2 x ⬝ r - r ⬝ r + 2 (P r) ⬝ t
    (`Gtz.TransverseAtom.straightSecondCoefficient_frameMotionSkew_eq_of_chart_mulVec`).

The multiplier average of the last term is zero, because the assembly commutes with the chart.

## The count and the sign

Let `d_c` be the number of the argmax triples that hold the label `c`, and `k` the number of the
argmax triples.  The transverse vectors of the label `c` have dimension `3 - d_c` or more.  The
flat functionals have one multiplier relation.  If `k ≤ 5 + Σ_c (3 - d_c)`, a nonzero pair
`(h, τ)` with `h = 0` at one label is flat on each argmax triple
(`Gtz.TransverseAtom.exists_flat_rowMotion`).  The multiplier average of the straight
coefficients at the test vectors is at most `- Σ_T μ_T |U y_T|²`
(`Gtz.TransverseAtom.sum_multiplier_straightSecondCoefficient_rowMotion_le`).  If `τ = 0`, the
direction is a nonconstant flat diagonal direction, and the kernel theorems
`Gtz.SixThreeCrux.diagDir_const_of_diagonalInducedForm_eq_zero` and
`Gtz.flatCriticalDescent_of_leakKernel` give the negative average.

## The results

* `Gtz.SixThreeCrux.exists_flatCriticalDescent_of_degreeDeficit`: the flat-critical descent
  direction at a crux with `k ≤ 5 + Σ_c (3 - d_c)`, for a tight selection with a spanning
  multiplier support.
* `Gtz.SixThreeCrux.three_le_card_filter_mem_chartArgmaxFamily_of_card_eq_six` and
  `Gtz.SixThreeCrux.card_filter_mem_chartArgmaxFamily_eq_three_of_card_eq_six`: the degree law
  at count six, with no hypothesis.  The spanning law and the correction are kernel theorems
  at count six.
* `Gtz.SixThreeCrux.degreeDeficit_add_five_lt_card` and
  `Gtz.SixThreeCrux.dualDegreeDeficit_add_five_lt_card`: the degree law `Σ_c (3 - d_c) < k - 5`
  and its dual `Σ_c (d_c - (k - 3)) < k - 5` at each count.  These two theorems are NOT full
  results.  They have the two named hypotheses `Gtz.SixThreeCrux.HasUniqueAssembly` and
  `Gtz.SixThreeCrux.HasPositiveSpan`.  The kernel does not prove these hypotheses at the counts
  seven and more.  The dual law has them at the level flip `Gtz.levelFlipCrux`.
-/
import Mathlib
import Gtz.Wave.PositiveTightSpan
import Gtz.Wave.DualLeverageCount
import Gtz.Wave.LevelFlip

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace TransverseAtom

/-! ## The skew generator of a frame motion -/

/-- **THE SKEW GENERATOR OF A FRAME MOTION** `K(L) = ((1 - P) L P - P Lᵀ (1 - P)) / 2`.  The
frame `W` of the chart `P = W Wᵀ` moves by `L W`. -/
noncomputable def frameMotionSkew (projection motion : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • ((1 - projection) * motion * projection
    - projection * motionᵀ * (1 - projection))

/-- The skew generator of a frame motion is skew at a symmetric chart. -/
theorem frameMotionSkew_transpose {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) (motion : Matrix (Fin 6) (Fin 6) ℝ) :
    (frameMotionSkew projection motion)ᵀ = -frameMotionSkew projection motion := by
  simp only [frameMotionSkew, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_one, Matrix.transpose_transpose, hsymm, Matrix.mul_assoc]
  module

/-- The skew generator is linear in the frame motion. -/
theorem frameMotionSkew_linear (projection first second : Matrix (Fin 6) (Fin 6) ℝ)
    (firstScale secondScale : ℝ) :
    frameMotionSkew projection (firstScale • first + secondScale • second)
      = firstScale • frameMotionSkew projection first
        + secondScale • frameMotionSkew projection second := by
  simp only [frameMotionSkew, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  module

/-- The skew generator of a diagonal frame motion is the diagonal-induced skew of the kernel. -/
theorem frameMotionSkew_diagonal (projection : Matrix (Fin 6) (Fin 6) ℝ) (diagDir : Fin 6 → ℝ) :
    frameMotionSkew projection (Matrix.diagonal diagDir)
      = diagonalInducedSkew projection diagDir := by
  simp only [frameMotionSkew, diagonalInducedSkew, Matrix.diagonal_transpose, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

/-- **THE SLOPE MATRIX OF A FRAME MOTION** at the weight direction zero is
`(1 - P) L P + P Lᵀ (1 - P)`. -/
theorem chartSlopeMatrix_frameMotionSkew {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection) (motion : Matrix (Fin 6) (Fin 6) ℝ) :
    chartSlopeMatrix projection (frameMotionSkew projection motion) 0
      = (1 - projection) * motion * projection + projection * motionᵀ * (1 - projection) := by
  have hPP : ∀ form : Matrix (Fin 6) (Fin 6) ℝ, projection * (projection * form)
      = projection * form := fun form => by rw [← Matrix.mul_assoc, hidem]
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  rw [chartSlopeMatrix, hdiagonalZero, sub_zero, frameMotionSkew]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    Matrix.one_mul, Matrix.mul_one, hidem, hPP]
  module

/-- **THE STRAIGHT CURVATURE MATRIX OF A FRAME MOTION** is
`(1 - P) L P Lᵀ (1 - P) - P Lᵀ (1 - P) L P`. -/
theorem chartStraightCurvatureMatrix_frameMotionSkew {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection) (motion : Matrix (Fin 6) (Fin 6) ℝ) :
    chartStraightCurvatureMatrix projection (frameMotionSkew projection motion)
      = (1 - projection) * motion * projection * motionᵀ * (1 - projection)
        - projection * motionᵀ * (1 - projection) * motion * projection := by
  have hPP : ∀ form : Matrix (Fin 6) (Fin 6) ℝ, projection * (projection * form)
      = projection * form := fun form => by rw [← Matrix.mul_assoc, hidem]
  rw [chartStraightCurvatureMatrix, frameMotionSkew]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    Matrix.one_mul, Matrix.mul_one, hidem, hPP, smul_sub, smul_smul]
  module

/-! ## The straight second coefficient of a frame motion -/

/-- The image `r = L P y` of the chart part of a vector under a frame motion. -/
def motionImage (projection motion : Matrix (Fin 6) (Fin 6) ℝ) (vec : Fin 6 → ℝ) : Fin 6 → ℝ :=
  motion *ᵥ (projection *ᵥ vec)

/-- The image `t = Lᵀ (y - P y)` of the complement part of a vector under the transpose of a
frame motion. -/
def motionCoImage (projection motion : Matrix (Fin 6) (Fin 6) ℝ) (vec : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  motionᵀ *ᵥ (vec - projection *ᵥ vec)

/-- A symmetric matrix moves across the dot product. -/
theorem dotProduct_mulVec_of_symm {form : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : formᵀ = form)
    (left right : Fin 6 → ℝ) : left ⬝ᵥ (form *ᵥ right) = (form *ᵥ left) ⬝ᵥ right := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]

/-- A matrix moves across the dot product as its transpose. -/
theorem dotProduct_mulVec_eq_transpose (form : Matrix (Fin 6) (Fin 6) ℝ)
    (left right : Fin 6 → ℝ) : left ⬝ᵥ (form *ᵥ right) = (formᵀ *ᵥ left) ⬝ᵥ right := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- The shifted gap form of a vector is its chart form minus the level-weighted squares. -/
theorem dotProduct_chartShiftedGap_mulVec_self (point : ChartPoint 6 3) (vec : Fin 6 → ℝ) :
    vec ⬝ᵥ (chartShiftedGap point.chart point.weight (chartObjective point) *ᵥ vec)
      = vec ⬝ᵥ (point.chart *ᵥ vec)
        - ∑ atomIndex, (point.weight atomIndex + chartObjective point) * vec atomIndex ^ 2 := by
  have hdiag : vec ⬝ᵥ (Matrix.diagonal point.weight *ᵥ vec)
        + chartObjective point * (vec ⬝ᵥ vec)
      = ∑ atomIndex, (point.weight atomIndex + chartObjective point) * vec atomIndex ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [chartShiftedGap, chartStationaryGap, Matrix.sub_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  linarith

/-- **THE STRAIGHT SECOND COEFFICIENT OF A FRAME MOTION, AT EACH TEST VECTOR.**  With
`r = L P y` and `t = Lᵀ (y - P y)`, the coefficient at the skew `K(L)`, the weight direction
zero, the vector `y` and the test vector `x` is
`|P x|² - Σ (w + v) x² + 2 (x ⬝ r - P x ⬝ r + P x ⬝ t) + P t ⬝ t - r ⬝ r + P r ⬝ r`.
The identity has no hypothesis on `y` or on `x`. -/
theorem straightSecondCoefficient_frameMotionSkew_eq (point : ChartPoint 6 3)
    (motion : Matrix (Fin 6) (Fin 6) ℝ) (tightVec testVec : Fin 6 → ℝ) :
    straightSecondCoefficient point (frameMotionSkew point.chart motion) 0 tightVec testVec
      = (point.chart *ᵥ testVec) ⬝ᵥ (point.chart *ᵥ testVec)
        - ∑ atomIndex, (point.weight atomIndex + chartObjective point) * testVec atomIndex ^ 2
        + 2 * (testVec ⬝ᵥ motionImage point.chart motion tightVec
          - (point.chart *ᵥ testVec) ⬝ᵥ motionImage point.chart motion tightVec
          + (point.chart *ᵥ testVec) ⬝ᵥ motionCoImage point.chart motion tightVec)
        + (point.chart *ᵥ motionCoImage point.chart motion tightVec)
          ⬝ᵥ motionCoImage point.chart motion tightVec
        - motionImage point.chart motion tightVec ⬝ᵥ motionImage point.chart motion tightVec
        + (point.chart *ᵥ motionImage point.chart motion tightVec)
          ⬝ᵥ motionImage point.chart motion tightVec := by
  set projection := point.chart with hprojection
  have hsymm : projectionᵀ = projection := point.isSymmetric
  have hidem : projection * projection = projection := point.isIdempotent
  have hskew := frameMotionSkew_transpose hsymm motion
  set imageVec := motionImage projection motion tightVec with himage
  set coImageVec := motionCoImage projection motion tightVec with hcoImage
  have hPdot : ∀ left right : Fin 6 → ℝ,
      left ⬝ᵥ (projection *ᵥ right) = (projection *ᵥ left) ⬝ᵥ right :=
    dotProduct_mulVec_of_symm hsymm
  have hPPvec : ∀ vec : Fin 6 → ℝ, projection *ᵥ (projection *ᵥ vec) = projection *ᵥ vec :=
    fun vec => by rw [Matrix.mulVec_mulVec, hidem]
  -- the slope image of the vector
  have hslopeVec : chartSlopeMatrix projection (frameMotionSkew projection motion) 0 *ᵥ tightVec
      = imageVec - projection *ᵥ imageVec + projection *ᵥ coImageVec := by
    rw [chartSlopeMatrix_frameMotionSkew hidem, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, himage, hcoImage, motionImage,
      motionCoImage]
  -- the curvature image of the vector
  have hcurvVec : chartStraightCurvatureMatrix projection (frameMotionSkew projection motion)
        *ᵥ tightVec
      = (motion *ᵥ (projection *ᵥ coImageVec)
          - projection *ᵥ (motion *ᵥ (projection *ᵥ coImageVec)))
        - projection *ᵥ (motionᵀ *ᵥ (imageVec - projection *ᵥ imageVec)) := by
    rw [chartStraightCurvatureMatrix_frameMotionSkew hidem, Matrix.sub_mulVec]
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [himage, hcoImage, motionImage, motionCoImage]
  -- the four terms of the coefficient
  have hgapTerm := dotProduct_chartShiftedGap_mulVec_self point testVec
  have hchartTerm : testVec ⬝ᵥ (projection *ᵥ testVec)
      = (projection *ᵥ testVec) ⬝ᵥ (projection *ᵥ testVec) := by
    rw [← hPPvec testVec, hPdot, hPPvec]
  have hslopeTerm : testVec ⬝ᵥ (chartSlopeMatrix projection (frameMotionSkew projection motion) 0
        *ᵥ tightVec)
      = testVec ⬝ᵥ imageVec - (projection *ᵥ testVec) ⬝ᵥ imageVec
        + (projection *ᵥ testVec) ⬝ᵥ coImageVec := by
    rw [hslopeVec, dotProduct_add, dotProduct_sub, hPdot, hPdot]
  have hslopeSymm : tightVec ⬝ᵥ (chartSlopeMatrix projection (frameMotionSkew projection motion) 0
        *ᵥ testVec)
      = testVec ⬝ᵥ (chartSlopeMatrix projection (frameMotionSkew projection motion) 0
        *ᵥ tightVec) :=
    dotProduct_mulVec_comm_of_transpose_eq
      (ebRow_chartSlopeMatrix_zero_transpose hsymm hskew) tightVec testVec
  have hcurvTerm : tightVec ⬝ᵥ (chartStraightCurvatureMatrix projection
        (frameMotionSkew projection motion) *ᵥ tightVec)
      = (projection *ᵥ coImageVec) ⬝ᵥ coImageVec - imageVec ⬝ᵥ imageVec
        + (projection *ᵥ imageVec) ⬝ᵥ imageVec := by
    have hfirst : tightVec ⬝ᵥ (motion *ᵥ (projection *ᵥ coImageVec)
          - projection *ᵥ (motion *ᵥ (projection *ᵥ coImageVec)))
        = (projection *ᵥ coImageVec) ⬝ᵥ coImageVec := by
      rw [dotProduct_sub, hPdot, ← sub_dotProduct, dotProduct_mulVec_eq_transpose,
        dotProduct_comm]
      rfl
    have hsecond : tightVec ⬝ᵥ (projection *ᵥ (motionᵀ *ᵥ (imageVec - projection *ᵥ imageVec)))
        = imageVec ⬝ᵥ imageVec - (projection *ᵥ imageVec) ⬝ᵥ imageVec := by
      rw [hPdot, dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose, dotProduct_sub,
        hPdot]
      rfl
    rw [hcurvVec, dotProduct_sub, hfirst, hsecond]
    ring
  rw [straightSecondCoefficient, rayleighCoefficientTwo, hgapTerm, hchartTerm, hslopeSymm,
    hslopeTerm, hcurvTerm]
  ring

/-- **THE STRAIGHT SECOND COEFFICIENT AT THE TEST VECTOR OF THE FIXED NORMAL.**  If the test
vector `x` has `P x = P r - P t`, the coefficient is
`- Σ (w + v) x² + 2 x ⬝ r - r ⬝ r + 2 (P r) ⬝ t`. -/
theorem straightSecondCoefficient_frameMotionSkew_eq_of_chart_mulVec (point : ChartPoint 6 3)
    (motion : Matrix (Fin 6) (Fin 6) ℝ) (tightVec testVec : Fin 6 → ℝ)
    (htest : point.chart *ᵥ testVec
      = point.chart *ᵥ motionImage point.chart motion tightVec
        - point.chart *ᵥ motionCoImage point.chart motion tightVec) :
    straightSecondCoefficient point (frameMotionSkew point.chart motion) 0 tightVec testVec
      = -∑ atomIndex, (point.weight atomIndex + chartObjective point) * testVec atomIndex ^ 2
        + 2 * (testVec ⬝ᵥ motionImage point.chart motion tightVec)
        - motionImage point.chart motion tightVec ⬝ᵥ motionImage point.chart motion tightVec
        + 2 * ((point.chart *ᵥ motionImage point.chart motion tightVec)
          ⬝ᵥ motionCoImage point.chart motion tightVec) := by
  have hsymm : point.chartᵀ = point.chart := point.isSymmetric
  have hidem : point.chart * point.chart = point.chart := point.isIdempotent
  have hPPdot : ∀ left right : Fin 6 → ℝ,
      (point.chart *ᵥ left) ⬝ᵥ (point.chart *ᵥ right) = (point.chart *ᵥ left) ⬝ᵥ right := by
    intro left right
    rw [dotProduct_mulVec_of_symm hsymm, Matrix.mulVec_mulVec, hidem]
  have hswap : (point.chart *ᵥ motionCoImage point.chart motion tightVec)
        ⬝ᵥ motionImage point.chart motion tightVec
      = (point.chart *ᵥ motionImage point.chart motion tightVec)
        ⬝ᵥ motionCoImage point.chart motion tightVec := by
    rw [← dotProduct_mulVec_of_symm hsymm, dotProduct_comm]
  rw [straightSecondCoefficient_frameMotionSkew_eq, htest]
  simp only [sub_dotProduct, dotProduct_sub, hPPdot, hswap]
  ring

/-! ## The motion of the atom scalings and of the transverse atoms -/

/-- The entries of the image `r = L P y` at the motion `diag h + U`, where each row of `U` is in
the range of the chart. -/
theorem motionImage_diagonal_add_apply {projection rowMotion : Matrix (Fin 6) (Fin 6) ℝ}
    (hrange : rowMotion * projection = rowMotion) (diagDir vec : Fin 6 → ℝ)
    (atomIndex : Fin 6) :
    motionImage projection (Matrix.diagonal diagDir + rowMotion) vec atomIndex
      = diagDir atomIndex * (projection *ᵥ vec) atomIndex + (rowMotion *ᵥ vec) atomIndex := by
  rw [motionImage, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Matrix.mulVec_mulVec,
    hrange]

/-- On its triple, the chart image of a tight vector is the level weight times the vector. -/
theorem chart_mulVec_apply_of_isChartTightDirection {projection : Matrix (Fin 6) (Fin 6) ℝ}
    {weight : Fin 6 → ℝ} {value : ℝ} {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    {atomIndex : Fin 6} (hmem : atomIndex ∈ triple) :
    (projection *ᵥ tightVec) atomIndex = (weight atomIndex + value) * tightVec atomIndex := by
  have hrow := htight.isTight atomIndex hmem
  rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal] at hrow
  linarith

/-- **THE BOUND OF ONE BLOCK.**  Let `y` be tight on the triple `T`, let each row of `U` be in
the range of the chart, and let `(U y)_c = 0` at each label `c` of `T`.  At a test vector `x`
with support in `T` and `P x = P r - P t`, the straight second coefficient of the motion
`diag h + U` is at most `Σ (w + v) h² y² - r ⬝ r + 2 (P r) ⬝ t`. -/
theorem straightSecondCoefficient_rowMotion_le (point : ChartPoint 6 3)
    {triple : Finset (Fin 6)} {tightVec testVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight (chartObjective point) triple
      tightVec)
    (hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point)
    (diagDir : Fin 6 → ℝ) {rowMotion : Matrix (Fin 6) (Fin 6) ℝ}
    (hrange : rowMotion * point.chart = rowMotion)
    (hperp : ∀ atomIndex ∈ triple, (rowMotion *ᵥ tightVec) atomIndex = 0)
    (hsupport : ∀ atomIndex, atomIndex ∉ triple → testVec atomIndex = 0)
    (htest : point.chart *ᵥ testVec
      = point.chart *ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) tightVec
        - point.chart
          *ᵥ motionCoImage point.chart (Matrix.diagonal diagDir + rowMotion) tightVec) :
    straightSecondCoefficient point
        (frameMotionSkew point.chart (Matrix.diagonal diagDir + rowMotion)) 0 tightVec testVec
      ≤ ∑ atomIndex, (point.weight atomIndex + chartObjective point) * diagDir atomIndex ^ 2
          * tightVec atomIndex ^ 2
        - motionImage point.chart (Matrix.diagonal diagDir + rowMotion) tightVec
          ⬝ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) tightVec
        + 2 * ((point.chart
            *ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) tightVec)
          ⬝ᵥ motionCoImage point.chart (Matrix.diagonal diagDir + rowMotion) tightVec) := by
  rw [straightSecondCoefficient_frameMotionSkew_eq_of_chart_mulVec point _ tightVec testVec htest]
  set imageVec := motionImage point.chart (Matrix.diagonal diagDir + rowMotion) tightVec
    with himage
  have hkey : -∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * testVec atomIndex ^ 2 + 2 * (testVec ⬝ᵥ imageVec)
      ≤ ∑ atomIndex, (point.weight atomIndex + chartObjective point) * diagDir atomIndex ^ 2
          * tightVec atomIndex ^ 2 := by
    have hsplit : -∑ atomIndex, (point.weight atomIndex + chartObjective point)
            * testVec atomIndex ^ 2 + 2 * (testVec ⬝ᵥ imageVec)
        = ∑ atomIndex, (-((point.weight atomIndex + chartObjective point)
            * testVec atomIndex ^ 2) + 2 * (testVec atomIndex * imageVec atomIndex)) := by
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    rw [hsplit]
    refine Finset.sum_le_sum fun atomIndex _ => ?_
    by_cases hmem : atomIndex ∈ triple
    · have hentry : imageVec atomIndex
          = (point.weight atomIndex + chartObjective point) * diagDir atomIndex
            * tightVec atomIndex := by
        rw [himage, motionImage_diagonal_add_apply hrange,
          chart_mulVec_apply_of_isChartTightDirection htight hmem, hperp atomIndex hmem]
        ring
      rw [hentry]
      have hsquare := mul_nonneg (hfloor atomIndex).le
        (sq_nonneg (testVec atomIndex - diagDir atomIndex * tightVec atomIndex))
      nlinarith [hsquare]
    · rw [hsupport atomIndex hmem]
      have hright : 0 ≤ (point.weight atomIndex + chartObjective point) * diagDir atomIndex ^ 2
          * tightVec atomIndex ^ 2 :=
        mul_nonneg (mul_nonneg (hfloor atomIndex).le (sq_nonneg _)) (sq_nonneg _)
      have hleft : -((point.weight atomIndex + chartObjective point) * (0 : ℝ) ^ 2)
          + 2 * (0 * imageVec atomIndex) = 0 := by ring
      rw [hleft]
      exact hright
  linarith

/-! ## The multiplier averages -/

/-- **THE DIAGONAL OF `P Ξ P`.**  The multiplier average of the squared chart images of the
tight vectors at a label is the level weight over six. -/
theorem sum_multiplier_chart_mulVec_sq_eq (point : ChartPoint 6 3)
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
    ∑ triple ∈ family, multiplier triple * (point.chart *ᵥ tightDir triple) atomIndex ^ 2
      = (point.weight atomIndex + chartObjective point) * (6 : ℝ)⁻¹ := by
  have hentry := chart_mul_assembly_mul_chart_apply point family multiplier tightDir atomIndex
    atomIndex
  rw [chart_mul_assembly_mul_chart_eq point.isIdempotent hcommute,
    assembly_mul_chart_diag_eq point htight hassembly atomIndex] at hentry
  rw [hentry]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- **THE MIXED AVERAGE VANISHES.**  Let `u` be in the range of the chart, with `u ⬝ y_T = 0` at
each triple that holds the label `c`.  Then `Σ_T μ_T (u ⬝ y_T) (P y_T)_c = 0`: the vector
`Ξ u` is in the range of the chart and its entry at `c` is zero. -/
theorem sum_multiplier_dotProduct_mul_chart_mulVec_eq_zero (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hsupportTight : ∀ triple ∈ family, ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      tightDir triple atomIndex = 0)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (label : Fin 6) {rangeVec : Fin 6 → ℝ} (hrange : point.chart *ᵥ rangeVec = rangeVec)
    (hperp : ∀ triple ∈ family, label ∈ triple → rangeVec ⬝ᵥ tightDir triple = 0) :
    ∑ triple ∈ family, multiplier triple
        * ((rangeVec ⬝ᵥ tightDir triple) * (point.chart *ᵥ tightDir triple) label) = 0 := by
  set assemblyVec : Fin 6 → ℝ := chartAssemblyMatrix family multiplier tightDir *ᵥ rangeVec
    with hassemblyVec
  have hexpand : assemblyVec
      = ∑ triple ∈ family,
          (multiplier triple * (rangeVec ⬝ᵥ tightDir triple)) • tightDir triple := by
    rw [hassemblyVec, chartAssemblyMatrix, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq, smul_smul, dotProduct_comm]
  have hentry : assemblyVec label = 0 := by
    rw [hexpand, Finset.sum_apply]
    refine Finset.sum_eq_zero fun triple hmem => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hlabel : label ∈ triple
    · rw [hperp triple hmem hlabel, mul_zero, zero_mul]
    · rw [hsupportTight triple hmem label hlabel, mul_zero]
  have hfixed : point.chart *ᵥ assemblyVec = assemblyVec := by
    rw [hassemblyVec, Matrix.mulVec_mulVec, hcommute, ← Matrix.mulVec_mulVec, hrange]
  have himage : (point.chart *ᵥ assemblyVec) label
      = ∑ triple ∈ family, multiplier triple
        * ((rangeVec ⬝ᵥ tightDir triple) * (point.chart *ᵥ tightDir triple) label) := by
    rw [hexpand, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← himage, hfixed, hentry]

/-- **THE CORRECTION AVERAGE VANISHES.**  For each frame motion `L` the multiplier average of
`(P r_T) ⬝ t_T` is the trace of `(1 - P) L P L P Ξ`, and the commutation of the assembly with
the chart makes it zero. -/
theorem sum_multiplier_chart_motionImage_dotProduct_motionCoImage_eq_zero (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (motion : Matrix (Fin 6) (Fin 6) ℝ) :
    ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ motionImage point.chart motion (tightDir triple))
          ⬝ᵥ motionCoImage point.chart motion (tightDir triple)) = 0 := by
  have hsymm : point.chartᵀ = point.chart := point.isSymmetric
  have hidem : point.chart * point.chart = point.chart := point.isIdempotent
  have hform : ∀ vec : Fin 6 → ℝ,
      (point.chart *ᵥ motionImage point.chart motion vec) ⬝ᵥ motionCoImage point.chart motion vec
        = vec ⬝ᵥ (((1 - point.chart) * motion * point.chart * motion * point.chart) *ᵥ vec) := by
    intro vec
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [dotProduct_sub, dotProduct_mulVec_of_symm hsymm vec, ← sub_dotProduct,
      dotProduct_mulVec_eq_transpose, dotProduct_comm]
    rfl
  rw [Finset.sum_congr rfl fun triple _ => by rw [hform (tightDir triple)],
    sum_coeff_mul_dotProduct_mulVec_eq_trace]
  have hword : (1 - point.chart) * motion * point.chart * motion * point.chart
        * chartAssemblyMatrix family multiplier tightDir
      = (1 - point.chart) * (motion * point.chart * motion
          * chartAssemblyMatrix family multiplier tightDir) * point.chart := by
    simp only [Matrix.mul_assoc, hcommute]
  rw [hword, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hidem,
    sub_self, Matrix.zero_mul, Matrix.trace_zero]

/-- A row of a matrix `U` with `U P = U` is in the range of the symmetric chart `P`. -/
theorem chart_mulVec_row_eq {projection rowMotion : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : projectionᵀ = projection) (hrange : rowMotion * projection = rowMotion)
    (label : Fin 6) :
    projection *ᵥ (fun colIndex => rowMotion label colIndex)
      = fun colIndex => rowMotion label colIndex := by
  funext colIndex
  have hentry := congrFun (congrFun hrange label) colIndex
  rw [Matrix.mul_apply] at hentry
  rw [← hentry, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun otherIndex _ => ?_
  have hflip : projection colIndex otherIndex = projection otherIndex colIndex := by
    have htranspose := congrFun (congrFun hsymm otherIndex) colIndex
    rwa [Matrix.transpose_apply] at htranspose
  rw [hflip]
  ring

/-- **THE AVERAGE OF THE SQUARED IMAGES.**  At the motion `diag h + U`, with each row of `U` in
the range of the chart and `(U y_T)_c = 0` at each label `c` of each triple `T`, the multiplier
average of `r_T ⬝ r_T` is `(1/6) Σ (w + v) h² + Σ_T μ_T |U y_T|²`. -/
theorem sum_multiplier_motionImage_sq_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (diagDir : Fin 6 → ℝ) {rowMotion : Matrix (Fin 6) (Fin 6) ℝ}
    (hrange : rowMotion * point.chart = rowMotion)
    (hperp : ∀ triple ∈ family, ∀ atomIndex ∈ triple,
      (rowMotion *ᵥ tightDir triple) atomIndex = 0) :
    ∑ triple ∈ family, multiplier triple
        * (motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)
          ⬝ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple))
      = (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * diagDir atomIndex ^ 2
        + ∑ triple ∈ family, multiplier triple
          * ((rowMotion *ᵥ tightDir triple) ⬝ᵥ (rowMotion *ᵥ tightDir triple)) := by
  have hblock : ∀ triple : Finset (Fin 6),
      motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)
          ⬝ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)
        = (∑ atomIndex, diagDir atomIndex ^ 2
            * (point.chart *ᵥ tightDir triple) atomIndex ^ 2)
          + 2 * (∑ atomIndex, diagDir atomIndex
            * ((rowMotion *ᵥ tightDir triple) atomIndex
              * (point.chart *ᵥ tightDir triple) atomIndex))
          + (rowMotion *ᵥ tightDir triple) ⬝ᵥ (rowMotion *ᵥ tightDir triple) := by
    intro triple
    have hterm : ∀ atomIndex : Fin 6,
        motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple) atomIndex
          * motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)
            atomIndex
          = diagDir atomIndex ^ 2 * (point.chart *ᵥ tightDir triple) atomIndex ^ 2
            + 2 * (diagDir atomIndex * ((rowMotion *ᵥ tightDir triple) atomIndex
              * (point.chart *ᵥ tightDir triple) atomIndex))
            + (rowMotion *ᵥ tightDir triple) atomIndex
              * (rowMotion *ᵥ tightDir triple) atomIndex := by
      intro atomIndex
      rw [motionImage_diagonal_add_apply hrange]
      ring
    rw [dotProduct, Finset.sum_congr rfl fun atomIndex _ => hterm atomIndex,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have htotal : ∑ triple ∈ family, multiplier triple
        * (motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)
          ⬝ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple))
      = ∑ triple ∈ family,
          (multiplier triple * ∑ atomIndex, diagDir atomIndex ^ 2
              * (point.chart *ᵥ tightDir triple) atomIndex ^ 2
            + 2 * (multiplier triple * ∑ atomIndex, diagDir atomIndex
              * ((rowMotion *ᵥ tightDir triple) atomIndex
                * (point.chart *ᵥ tightDir triple) atomIndex))
            + multiplier triple
              * ((rowMotion *ᵥ tightDir triple) ⬝ᵥ (rowMotion *ᵥ tightDir triple))) :=
    Finset.sum_congr rfl fun triple _ => by
      rw [hblock triple]
      ring
  have hfirst : ∑ triple ∈ family, multiplier triple * ∑ atomIndex, diagDir atomIndex ^ 2
        * (point.chart *ᵥ tightDir triple) atomIndex ^ 2
      = (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
          * diagDir atomIndex ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    have hdiagLaw := sum_multiplier_chart_mulVec_sq_eq point htight hassembly hcommute atomIndex
    have hfold : ∑ triple ∈ family, multiplier triple
          * (diagDir atomIndex ^ 2 * (point.chart *ᵥ tightDir triple) atomIndex ^ 2)
        = diagDir atomIndex ^ 2 * ∑ triple ∈ family, multiplier triple
          * (point.chart *ᵥ tightDir triple) atomIndex ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun triple _ => by ring
    rw [hfold, hdiagLaw]
    ring
  have hmixed : ∀ atomIndex : Fin 6, ∑ triple ∈ family, multiplier triple
      * ((rowMotion *ᵥ tightDir triple) atomIndex
        * (point.chart *ᵥ tightDir triple) atomIndex) = 0 := fun atomIndex =>
    sum_multiplier_dotProduct_mul_chart_mulVec_eq_zero point
      (fun triple hmem => (htight triple hmem).hasSupport) hcommute atomIndex
      (chart_mulVec_row_eq point.isSymmetric hrange atomIndex)
      (fun triple hmem hlabel => hperp triple hmem atomIndex hlabel)
  have hsecond : ∑ triple ∈ family, multiplier triple * ∑ atomIndex, diagDir atomIndex
        * ((rowMotion *ᵥ tightDir triple) atomIndex
          * (point.chart *ᵥ tightDir triple) atomIndex) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun atomIndex _ => ?_
    have hfold : ∑ triple ∈ family, multiplier triple
          * (diagDir atomIndex * ((rowMotion *ᵥ tightDir triple) atomIndex
            * (point.chart *ᵥ tightDir triple) atomIndex))
        = diagDir atomIndex * ∑ triple ∈ family, multiplier triple
          * ((rowMotion *ᵥ tightDir triple) atomIndex
            * (point.chart *ᵥ tightDir triple) atomIndex) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun triple _ => by ring
    rw [hfold, hmixed atomIndex, mul_zero]
  rw [htotal, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hfirst, hsecond,
    mul_zero, add_zero]

/-- **THE AVERAGE BOUND.**  At the motion `diag h + U` and the test vectors of the fixed
normals, the multiplier average of the straight second coefficients is at most
`- Σ_T μ_T |U y_T|²`.  The scaling terms cancel by the assembly diagonal and the diagonal law,
and the two mixed terms vanish by the commutation. -/
theorem sum_multiplier_straightSecondCoefficient_rowMotion_le (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point)
    (diagDir : Fin 6 → ℝ) {rowMotion : Matrix (Fin 6) (Fin 6) ℝ}
    (hrange : rowMotion * point.chart = rowMotion)
    (hperp : ∀ triple ∈ family, ∀ atomIndex ∈ triple,
      (rowMotion *ᵥ tightDir triple) atomIndex = 0)
    (hsupport : ∀ triple ∈ family, ∀ atomIndex, atomIndex ∉ triple → testVec triple atomIndex = 0)
    (htest : ∀ triple ∈ family, point.chart *ᵥ testVec triple
      = point.chart
          *ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)
        - point.chart
          *ᵥ motionCoImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)) :
    ∑ triple ∈ family, multiplier triple
        * straightSecondCoefficient point
          (frameMotionSkew point.chart (Matrix.diagonal diagDir + rowMotion)) 0
          (tightDir triple) (testVec triple)
      ≤ -∑ triple ∈ family, multiplier triple
          * ((rowMotion *ᵥ tightDir triple) ⬝ᵥ (rowMotion *ᵥ tightDir triple)) := by
  have hblock : ∀ triple ∈ family, multiplier triple
        * straightSecondCoefficient point
          (frameMotionSkew point.chart (Matrix.diagonal diagDir + rowMotion)) 0
          (tightDir triple) (testVec triple)
      ≤ multiplier triple * (∑ atomIndex, (point.weight atomIndex + chartObjective point)
            * diagDir atomIndex ^ 2 * tightDir triple atomIndex ^ 2)
        - multiplier triple
          * (motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)
            ⬝ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple))
        + 2 * (multiplier triple
          * ((point.chart
              *ᵥ motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple))
            ⬝ᵥ motionCoImage point.chart (Matrix.diagonal diagDir + rowMotion)
              (tightDir triple))) := by
    intro triple hmem
    have hone := mul_le_mul_of_nonneg_left
      (straightSecondCoefficient_rowMotion_le point (htight triple hmem) hfloor diagDir hrange
        (hperp triple hmem) (hsupport triple hmem) (htest triple hmem))
      (hnonneg triple hmem)
    linarith
  refine (Finset.sum_le_sum hblock).trans (le_of_eq ?_)
  have hfirst := sum_multiplier_mul_blockEnergy_eq hassembly
    (fun atomIndex => (point.weight atomIndex + chartObjective point) * diagDir atomIndex ^ 2)
  have hsecond := sum_multiplier_motionImage_sq_eq point htight hassembly hcommute diagDir hrange
    hperp
  have hthird := sum_multiplier_chart_motionImage_dotProduct_motionCoImage_eq_zero point family
    multiplier tightDir hcommute (Matrix.diagonal diagDir + rowMotion)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hfirst, hsecond, hthird]
  ring

/-! ## The first order: linearity and the multiplier relation -/

/-- The flat functional at the weight direction zero is linear in the skew generator. -/
theorem chartFlatFunctional_linear (projection first second : Matrix (Fin 6) (Fin 6) ℝ)
    (firstCoeff secondCoeff : ℝ) (tightVec : Fin 6 → ℝ) :
    chartFlatFunctional projection (firstCoeff • first + secondCoeff • second) 0 tightVec
      = firstCoeff * chartFlatFunctional projection first 0 tightVec
        + secondCoeff * chartFlatFunctional projection second 0 tightVec := by
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  have hslope : chartSlopeMatrix projection (firstCoeff • first + secondCoeff • second) 0
      = firstCoeff • chartSlopeMatrix projection first 0
        + secondCoeff • chartSlopeMatrix projection second 0 := by
    simp only [chartSlopeMatrix, hdiagonalZero, sub_zero, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [chartFlatFunctional, hslope, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rfl

/-- **THE MULTIPLIER RELATION OF THE FLAT FUNCTIONALS.**  If the assembly commutes with the
chart, the multiplier average of the flat functionals of each generator at the weight direction
zero is zero. -/
theorem sum_multiplier_chartFlatFunctional_eq_zero (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    {projection : Matrix (Fin 6) (Fin 6) ℝ}
    (hcommute : projection * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * projection)
    (skew : Matrix (Fin 6) (Fin 6) ℝ) :
    ∑ triple ∈ family,
        multiplier triple * chartFlatFunctional projection skew 0 (tightDir triple) = 0 := by
  have hweight : ∑ atomIndex : Fin 6, (0 : Fin 6 → ℝ) atomIndex
      * chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex = 0 :=
    Finset.sum_eq_zero fun atomIndex _ => by rw [Pi.zero_apply, zero_mul]
  rw [sum_coeff_mul_chartFlatFunctional_eq, hweight, sub_zero, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc, hcommute, ← Matrix.mul_assoc skew,
    Matrix.trace_mul_comm projection (skew * chartAssemblyMatrix family multiplier tightDir),
    sub_self, mul_zero]

/-! ## The transverse vectors of a label and the count -/

/-- **THE PAIRING OF A LABEL.**  A vector `τ` of `ℝ³` maps to its inner products with the tight
vectors `Wᵀ y_T` of the triples of the family that hold the label. -/
def labelPairing (family : Finset (Finset (Fin 6))) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (frame : Matrix (Fin 6) (Fin 3) ℝ) (label : Fin 6) :
    (Fin 3 → ℝ) →ₗ[ℝ] ({triple // triple ∈ family.filter fun triple => label ∈ triple} → ℝ) where
  toFun tau triple := tau ⬝ᵥ (frameᵀ *ᵥ tightDir triple.1)
  map_add' first second := by
    funext triple
    simp only [add_dotProduct, Pi.add_apply]
  map_smul' coeff tau := by
    funext triple
    simp only [smul_dotProduct, Pi.smul_apply, RingHom.id_apply]

/-- **THE TRANSVERSE SPACE OF A LABEL**: the vectors of `ℝ³` that are orthogonal to the tight
vector of each triple of the family that holds the label. -/
def transverseSpace (family : Finset (Finset (Fin 6))) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (frame : Matrix (Fin 6) (Fin 3) ℝ) (label : Fin 6) : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.ker (labelPairing family tightDir frame label)

/-- A transverse vector of a label is orthogonal to the tight vector of each triple of the
family that holds the label. -/
theorem dotProduct_eq_zero_of_mem_transverseSpace {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {frame : Matrix (Fin 6) (Fin 3) ℝ} {label : Fin 6}
    {tau : Fin 3 → ℝ} (htau : tau ∈ transverseSpace family tightDir frame label)
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) (hlabel : label ∈ triple) :
    tau ⬝ᵥ (frameᵀ *ᵥ tightDir triple) = 0 :=
  congrFun (LinearMap.mem_ker.mp htau) ⟨triple, Finset.mem_filter.mpr ⟨hmem, hlabel⟩⟩

/-- **THE DIMENSION OF THE TRANSVERSE SPACE.**  A label in `d` triples of the family has a
transverse space of dimension `3 - d` or more, by rank-nullity. -/
theorem three_sub_card_le_finrank_transverseSpace (family : Finset (Finset (Fin 6)))
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (frame : Matrix (Fin 6) (Fin 3) ℝ)
    (label : Fin 6) :
    3 - (family.filter fun triple => label ∈ triple).card
      ≤ Module.finrank ℝ (transverseSpace family tightDir frame label) := by
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (labelPairing family tightDir frame label)
  have hdomain : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrange : Module.finrank ℝ (LinearMap.range (labelPairing family tightDir frame label))
      ≤ (family.filter fun triple => label ∈ triple).card := by
    have hle := Submodule.finrank_le (LinearMap.range (labelPairing family tightDir frame label))
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  rw [hdomain] at hrankNullity
  have hker : Module.finrank ℝ (transverseSpace family tightDir frame label)
      = Module.finrank ℝ (LinearMap.ker (labelPairing family tightDir frame label)) := rfl
  omega

/-- **THE MATRIX OF A SELECTION OF TRANSVERSE VECTORS.**  The row of the label `c` is the
transverse vector of `c`. -/
def transverseMatrix {family : Finset (Finset (Fin 6))} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {frame : Matrix (Fin 6) (Fin 3) ℝ}
    (selection : ∀ label : Fin 6, transverseSpace family tightDir frame label) :
    Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun label => (selection label : Fin 3 → ℝ)

/-- The matrix of a selection of transverse vectors is linear in the selection. -/
theorem transverseMatrix_linear {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {frame : Matrix (Fin 6) (Fin 3) ℝ}
    (first second : ∀ label : Fin 6, transverseSpace family tightDir frame label)
    (firstCoeff secondCoeff : ℝ) :
    transverseMatrix (firstCoeff • first + secondCoeff • second)
      = firstCoeff • transverseMatrix first + secondCoeff • transverseMatrix second := by
  ext label coord
  simp only [transverseMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]

/-- The diagonal matrix is linear in its diagonal. -/
theorem diagonal_linear (first second : Fin 6 → ℝ) (firstCoeff secondCoeff : ℝ) :
    Matrix.diagonal (firstCoeff • first + secondCoeff • second)
      = firstCoeff • (Matrix.diagonal first : Matrix (Fin 6) (Fin 6) ℝ)
        + secondCoeff • Matrix.diagonal second := by
  ext rowIndex colIndex
  simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **THE COUNT.**  Let `d_c` be the number of the triples of the family that hold the label
`c`.  Let the family have `5 + Σ_c (3 - d_c)` triples or less, with a nonzero multiplier at one
triple, and let the assembly commute with the chart.  Then some pair `(h, τ) ≠ 0`, with `h = 0`
at a given label and each row `τ_c` transverse, makes the motion `diag h + τ Wᵀ` flat on each
triple of the family.  The pairs have dimension `6 + Σ_c (3 - d_c)` or more.  The flat
functionals on the other triples, together with the coordinate of `h`, have the dimension of
the number of the triples. -/
theorem exists_flat_rowMotion (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (frame : Matrix (Fin 6) (Fin 3) ℝ) {base : Finset (Fin 6)} (hbase : base ∈ family)
    (hbaseNe : multiplier base ≠ 0)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (anchor : Fin 6)
    (hdeficit : family.card
      ≤ 5 + ∑ label : Fin 6, (3 - (family.filter fun triple => label ∈ triple).card)) :
    ∃ (diagDir : Fin 6 → ℝ) (transverse : Matrix (Fin 6) (Fin 3) ℝ),
      (diagDir ≠ 0 ∨ transverse ≠ 0) ∧ diagDir anchor = 0
        ∧ (∀ triple ∈ family, ∀ label ∈ triple,
            (transverse *ᵥ (frameᵀ *ᵥ tightDir triple)) label = 0)
        ∧ ∀ triple ∈ family,
            chartFlatFunctional point.chart
              (frameMotionSkew point.chart (Matrix.diagonal diagDir + transverse * frameᵀ)) 0
              (tightDir triple) = 0 := by
  have hlinear : ∀ (firstDir secondDir : Fin 6 → ℝ)
      (firstSel secondSel : ∀ label : Fin 6, transverseSpace family tightDir frame label)
      (firstCoeff secondCoeff : ℝ) (triple : Finset (Fin 6)),
      chartFlatFunctional point.chart
          (frameMotionSkew point.chart
            (Matrix.diagonal (firstCoeff • firstDir + secondCoeff • secondDir)
              + transverseMatrix (firstCoeff • firstSel + secondCoeff • secondSel) * frameᵀ)) 0
          (tightDir triple)
        = firstCoeff * chartFlatFunctional point.chart
            (frameMotionSkew point.chart
              (Matrix.diagonal firstDir + transverseMatrix firstSel * frameᵀ)) 0
            (tightDir triple)
          + secondCoeff * chartFlatFunctional point.chart
            (frameMotionSkew point.chart
              (Matrix.diagonal secondDir + transverseMatrix secondSel * frameᵀ)) 0
            (tightDir triple) := by
    intro firstDir secondDir firstSel secondSel firstCoeff secondCoeff triple
    have hmotion : Matrix.diagonal (firstCoeff • firstDir + secondCoeff • secondDir)
          + transverseMatrix (firstCoeff • firstSel + secondCoeff • secondSel) * frameᵀ
        = firstCoeff • (Matrix.diagonal firstDir + transverseMatrix firstSel * frameᵀ)
          + secondCoeff • (Matrix.diagonal secondDir + transverseMatrix secondSel * frameᵀ) := by
      rw [diagonal_linear, transverseMatrix_linear, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul]
      module
    rw [hmotion, frameMotionSkew_linear, chartFlatFunctional_linear]
  let reading : ((Fin 6 → ℝ) × (∀ label : Fin 6, transverseSpace family tightDir frame label))
      →ₗ[ℝ] (({triple // triple ∈ family.erase base} → ℝ) × ℝ) :=
    { toFun := fun pair =>
        (fun triple => chartFlatFunctional point.chart
          (frameMotionSkew point.chart
            (Matrix.diagonal pair.1 + transverseMatrix pair.2 * frameᵀ)) 0
          (tightDir triple.1), pair.1 anchor)
      map_add' := by
        rintro ⟨firstDir, firstSel⟩ ⟨secondDir, secondSel⟩
        refine Prod.ext (funext fun triple => ?_) rfl
        have hsum := hlinear firstDir secondDir firstSel secondSel 1 1 triple.1
        simp only [one_smul, one_mul] at hsum
        exact hsum
      map_smul' := by
        rintro coeff ⟨diagDir, selection⟩
        refine Prod.ext (funext fun triple => ?_) rfl
        have hscaled := hlinear diagDir 0 selection 0 coeff 0 triple.1
        simp only [zero_smul, add_zero, zero_mul] at hscaled
        exact hscaled }
  have hdomain : Module.finrank ℝ
        ((Fin 6 → ℝ) × (∀ label : Fin 6, transverseSpace family tightDir frame label))
      = 6 + ∑ label : Fin 6, Module.finrank ℝ (transverseSpace family tightDir frame label) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_pi_fintype]
  have hcodomain : Module.finrank ℝ (({triple // triple ∈ family.erase base} → ℝ) × ℝ)
      = family.card := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_self, Finset.card_erase_of_mem hbase]
    have hpos : 0 < family.card := Finset.card_pos.mpr ⟨base, hbase⟩
    omega
  have hspaces : ∑ label : Fin 6, (3 - (family.filter fun triple => label ∈ triple).card)
      ≤ ∑ label : Fin 6, Module.finrank ℝ (transverseSpace family tightDir frame label) :=
    Finset.sum_le_sum fun label _ =>
      three_sub_card_le_finrank_transverseSpace family tightDir frame label
  have hker : LinearMap.ker reading ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [hdomain, hcodomain]; omega)
  obtain ⟨⟨diagDir, selection⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hzero : reading (diagDir, selection) = 0 := LinearMap.mem_ker.mp hmem
  have hothers : ∀ triple ∈ family.erase base,
      chartFlatFunctional point.chart
        (frameMotionSkew point.chart
          (Matrix.diagonal diagDir + transverseMatrix selection * frameᵀ)) 0
        (tightDir triple) = 0 := fun triple hmemErase =>
    congrFun (congrArg Prod.fst hzero) ⟨triple, hmemErase⟩
  have hanchor : diagDir anchor = 0 := congrArg Prod.snd hzero
  have hrelation := sum_multiplier_chartFlatFunctional_eq_zero family multiplier tightDir hcommute
    (frameMotionSkew point.chart
      (Matrix.diagonal diagDir + transverseMatrix selection * frameᵀ))
  rw [← Finset.add_sum_erase family _ hbase,
    Finset.sum_eq_zero fun triple hmemErase => by rw [hothers triple hmemErase, mul_zero],
    add_zero] at hrelation
  have hbaseFlat := (mul_eq_zero.mp hrelation).resolve_left hbaseNe
  refine ⟨diagDir, transverseMatrix selection, ?_, hanchor, fun triple hmemFamily label hlabel =>
    ?_, fun triple hmemFamily => ?_⟩
  · by_contra hboth
    push Not at hboth
    refine hne (Prod.ext hboth.1 (funext fun label => Subtype.ext (funext fun coord => ?_)))
    exact congrFun (congrFun hboth.2 label) coord
  · exact dotProduct_eq_zero_of_mem_transverseSpace (selection label).2 hmemFamily hlabel
  · by_cases hsame : triple = base
    · rw [hsame]
      exact hbaseFlat
    · exact hothers triple (Finset.mem_erase.mpr ⟨hsame, hmemFamily⟩)

end TransverseAtom

open TransverseAtom

/-! ## The test vector of the fixed normal at an argmax triple of a crux -/

/-- **THERE IS A TEST VECTOR.**  At an argmax triple of a crux, each target vector has a test
vector with support in the triple and the same chart image.  The three frame rows of the triple
are independent (`Gtz.det_scaledAtomRows_submatrix_ne_zero`), and the test vector is the
extension by zero of the solution of the `3 × 3` system. -/
theorem SixThreeCrux.exists_testVec_chart_mulVec_eq (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (target : Fin 6 → ℝ) :
    ∃ testVec : Fin 6 → ℝ, (∀ atomIndex, atomIndex ∉ triple → testVec atomIndex = 0)
      ∧ (chartPointOfDesign crux.design).chart *ᵥ testVec
        = (chartPointOfDesign crux.design).chart *ᵥ target := by
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set frame := scaledAtomRows design with hframe
  have hchart : point.chart = frame * frameᵀ := rfl
  have hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  have hcard : triple.card = 3 := ((mem_chartArgmaxFamily_iff point triple).mp hmem).1
  have hactive : chartBlockValue 3 ((point.chart, point.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple = chartObjective point :=
    le_antisymm (chartBlockValue_le_chartObjective point hcard)
      ((mem_chartArgmaxFamily_iff point triple).mp hmem).2
  have hdetV : (restrictRows hcard frame).det ≠ 0 :=
    det_scaledAtomRows_submatrix_ne_zero design hcard hfloor hactive
  have hunitT : IsUnit (restrictRows hcard frame)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdetV
  set blockVec : Fin 3 → ℝ := ((restrictRows hcard frame)ᵀ)⁻¹ *ᵥ (frameᵀ *ᵥ target)
    with hblockVec
  have hsolve : (restrictRows hcard frame)ᵀ *ᵥ blockVec = frameᵀ *ᵥ target := by
    rw [hblockVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitT, Matrix.one_mulVec]
  have hsupp : ∀ atomIndex, atomIndex ∉ triple → extendVec hcard blockVec atomIndex = 0 :=
    fun atomIndex hnot => extendVec_apply_of_notMem hcard blockVec hnot
  refine ⟨extendVec hcard blockVec, hsupp, ?_⟩
  rw [hchart, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    transpose_frame_mulVec_of_support hcard frame hsupp, restrictVec_extendVec, hsolve]

/-! ## The flat-critical descent direction from the degree deficit -/

/-- **THE FLAT-CRITICAL DESCENT DIRECTION FROM THE DEGREE DEFICIT.**  Let `d_c` be the number of
the argmax triples that hold the label `c`, and let the crux have `5 + Σ_c (3 - d_c)` argmax
triples or less.  For a tight selection with the first-order package and a spanning multiplier
support, some skew direction with the weight direction zero is flat on each argmax triple and
has a negative multiplier average of the straight second coefficients.  This is the conclusion
of `Gtz.FlatCriticalDescentLawSixThree` at this crux and this selection. -/
theorem SixThreeCrux.exists_flatCriticalDescent_of_degreeDeficit (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hspan : ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0)
    (hdeficit : (chartArgmaxFamily (chartPointOfDesign crux.design)).card
      ≤ 5 + ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card)) :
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
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hchart : point.chart = frame * frameᵀ := rfl
  have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
  have hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  -- a block with a positive multiplier
  obtain ⟨base, hbase, hbasePos⟩ : ∃ triple ∈ family, 0 < multiplier triple := by
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hzero : ∑ triple ∈ family, multiplier triple = 0 :=
      Finset.sum_eq_zero fun triple hmem => le_antisymm (hall triple hmem) (hnonneg triple hmem)
    rw [hmulSum] at hzero
    exact one_ne_zero hzero
  -- the flat motion of the scalings and of the transverse atoms
  obtain ⟨diagDir, transverse, hne, hanchor, hperpTransverse, hflat⟩ :=
    exists_flat_rowMotion point frame hbase hbasePos.ne' hcommuteBlock (0 : Fin 6) hdeficit
  by_cases htransverse : transverse = 0
  · -- the direction is a flat diagonal direction, and it is not constant
    have hmotion : frameMotionSkew point.chart (Matrix.diagonal diagDir + transverse * frameᵀ)
        = diagonalInducedSkew point.chart diagDir := by
      rw [htransverse, Matrix.zero_mul, add_zero, frameMotionSkew_diagonal]
    have hflatDiag : ∀ triple ∈ family,
        chartFlatFunctional point.chart (diagonalInducedSkew point.chart diagDir) 0
          (tightDir triple) = 0 := fun triple hmem => by
      rw [← hmotion]
      exact hflat triple hmem
    have hdiagNe : diagDir ≠ 0 := hne.resolve_right (not_not.mpr htransverse)
    have hformNonneg := diagonalInducedForm_nonneg point htight hassembly hnonneg hcommuteBlock
      diagDir
    have hformPos : 0 < diagonalInducedForm point family multiplier tightDir diagDir := by
      rcases lt_or_eq_of_le hformNonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hconst := crux.diagDir_const_of_diagonalInducedForm_eq_zero htight hassembly hnonneg
          hcommuteBlock hspan hzero.symm
        refine hdiagNe (funext fun atomIndex => ?_)
        rw [hconst atomIndex 0, hanchor]
        rfl
    exact flatCriticalDescent_of_leakKernel crux htight hassembly hcommute hflatDiag hformPos
  · -- the direction has a transverse part
    set rowMotion : Matrix (Fin 6) (Fin 6) ℝ := transverse * frameᵀ with hrowMotion
    have hrange : rowMotion * point.chart = rowMotion := by
      rw [hrowMotion, hchart, Matrix.mul_assoc, ← Matrix.mul_assoc frameᵀ, hparseval,
        Matrix.one_mul]
    have hrowApply : ∀ vec : Fin 6 → ℝ, rowMotion *ᵥ vec = transverse *ᵥ (frameᵀ *ᵥ vec) :=
      fun vec => by rw [hrowMotion, Matrix.mulVec_mulVec]
    have hperp : ∀ triple ∈ family, ∀ atomIndex ∈ triple,
        (rowMotion *ᵥ tightDir triple) atomIndex = 0 := fun triple hmem atomIndex hatom => by
      rw [hrowApply]
      exact hperpTransverse triple hmem atomIndex hatom
    -- the test vectors of the fixed normals
    have hexists : ∀ triple ∈ family, ∃ testVec : Fin 6 → ℝ,
        (∀ atomIndex, atomIndex ∉ triple → testVec atomIndex = 0)
          ∧ point.chart *ᵥ testVec
            = point.chart
              *ᵥ (motionImage point.chart (Matrix.diagonal diagDir + rowMotion) (tightDir triple)
                - motionCoImage point.chart (Matrix.diagonal diagDir + rowMotion)
                  (tightDir triple)) :=
      fun triple hmem => crux.exists_testVec_chart_mulVec_eq htight hmem _
    choose! testVec htestSupport htestChart using hexists
    have hbound := sum_multiplier_straightSecondCoefficient_rowMotion_le point htight hassembly
      hnonneg hcommuteBlock hfloor diagDir hrange hperp htestSupport
      (fun triple hmem => by rw [htestChart triple hmem, Matrix.mulVec_sub])
    -- one transverse vector is not zero, and one positive tight vector is not orthogonal to it
    obtain ⟨label, hrow⟩ : ∃ label : Fin 6, transverse label ≠ 0 := by
      by_contra hall
      push Not at hall
      exact htransverse (Matrix.ext fun label coord => congrFun (hall label) coord)
    obtain ⟨witness, hwitness, hwitnessPos, hwitnessNe⟩ : ∃ triple ∈ family,
        0 < multiplier triple ∧ transverse label ⬝ᵥ (frameᵀ *ᵥ tightDir triple) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrow (hspan (transverse label) hall)
    have himageNe : rowMotion *ᵥ tightDir witness ≠ 0 := by
      intro hzero
      refine hwitnessNe ?_
      have hentry := congrFun hzero label
      rw [hrowApply] at hentry
      exact hentry
    have hsumPos : 0 < ∑ triple ∈ family, multiplier triple
        * ((rowMotion *ᵥ tightDir triple) ⬝ᵥ (rowMotion *ᵥ tightDir triple)) :=
      Finset.sum_pos' (fun triple hmem => mul_nonneg (hnonneg triple hmem)
          (dotProduct_self_nonneg _))
        ⟨witness, hwitness, mul_pos hwitnessPos (dotProduct_self_pos_of_ne_zero himageNe)⟩
    refine ⟨frameMotionSkew point.chart (Matrix.diagonal diagDir + rowMotion), testVec,
      frameMotionSkew_transpose point.isSymmetric _, htestSupport, hflat, ?_⟩
    linarith

/-! ## The degree law at count six -/

/-- **A LABEL IN TWO ARGMAX TRIPLES OR LESS KILLS A COUNT-SIX CRUX.**  The degree deficit is one
or more.  Each tight selection then has a flat-critical descent direction.  The spanning
hypothesis is the kernel theorem `Gtz.positiveSpanSixThree`, and the correction is free at six
argmax triples (`Gtz.SixThreeCrux.false_of_neg_average_of_card_eq_six`). -/
theorem SixThreeCrux.false_of_card_filter_mem_le_two_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6) (label : Fin 6)
    (hdegree : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      (fun triple => label ∈ triple)).card ≤ 2) : False := by
  refine crux.false_of_neg_average_of_card_eq_six hsix fun tightDir multiplier htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute => ?_
  have hspan := positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator hnonneg
    hmulSum hweightSum hcommute hsix
  have hsingle : 3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        (fun triple => label ∈ triple)).card
      ≤ ∑ other : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => other ∈ triple).card) :=
    Finset.single_le_sum (f := fun other : Fin 6 =>
      3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => other ∈ triple).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ label)
  obtain ⟨skew, testVec, hskew, hsupport, hflat, hneg⟩ :=
    crux.exists_flatCriticalDescent_of_degreeDeficit htight hassembly hnonneg hmulSum hcommute
      hspan (by rw [hsix]; omega)
  exact ⟨skew, 0, testVec, hskew, by simp, hsupport, hflat, hneg⟩

/-- **THE DEGREE LAW AT COUNT SIX.**  At a crux with six argmax triples and no more, each label
is in three argmax triples or more. -/
theorem SixThreeCrux.three_le_card_filter_mem_chartArgmaxFamily_of_card_eq_six
    (crux : SixThreeCrux)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6) (c : Fin 6) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter (fun T => c ∈ T)).card := by
  by_contra hlt
  exact crux.false_of_card_filter_mem_le_two_of_card_eq_six hcard c (by omega)

/-- **THE ARGMAX FAMILY OF A COUNT-SIX CRUX IS 3-REGULAR.**  Each label is in three argmax
triples, not more and not less.  The six triples hold eighteen labels, and each label is in
three triples or more. -/
theorem SixThreeCrux.card_filter_mem_chartArgmaxFamily_eq_three_of_card_eq_six
    (crux : SixThreeCrux)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6) (c : Fin 6) :
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter (fun T => c ∈ T)).card = 3 := by
  have hge : ∀ label : Fin 6,
      3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        (fun T => label ∈ T)).card :=
    fun label => crux.three_le_card_filter_mem_chartArgmaxFamily_of_card_eq_six hcard label
  have htotal : ∑ label : Fin 6,
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter (fun T => label ∈ T)).card
      = 18 := by
    have hswap : ∑ label : Fin 6,
        ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter (fun T => label ∈ T)).card
        = ∑ T ∈ chartArgmaxFamily (chartPointOfDesign crux.design), T.card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hswap, Finset.sum_congr rfl fun T hmem =>
      ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) T).mp hmem).1,
      Finset.sum_const, hcard]
    rfl
  by_contra hne
  have hgt : 3 < ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      (fun T => c ∈ T)).card := lt_of_le_of_ne (hge c) (Ne.symm hne)
  have hlt : ∑ _label : Fin 6, 3
      < ∑ label : Fin 6, ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        (fun T => label ∈ T)).card :=
    Finset.sum_lt_sum (fun label _ => hge label) ⟨c, Finset.mem_univ c, hgt⟩
  rw [htotal] at hlt
  simp at hlt

/-! ## The degree law at each count, with two named hypotheses

The count-six law uses two kernel theorems that the tree has at count six only: the correction
is free (`Gtz.exists_correction_of_card_eq_six`), and the positive tight vectors span
(`Gtz.positiveSpanSixThree`).  At the counts seven and more the two facts are HYPOTHESES here.
The theorems of this section are not full results, because they have these two open
hypotheses. -/

/-- **THE UNIQUENESS HYPOTHESIS AT ONE CRUX.**  For each tight selection with a constant
assembly diagonal, the assembly is unique up to scale.  This is `Gtz.AssemblyUniqueLawSixThree`
at one crux.  The kernel does not prove it. -/
def SixThreeCrux.HasUniqueAssembly (crux : SixThreeCrux) : Prop :=
  ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
    (∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
    AssemblyUniqueUpToScale (chartPointOfDesign crux.design).chart
      (chartArgmaxFamily (chartPointOfDesign crux.design)) tightDir multiplier

/-- **THE SPANNING HYPOTHESIS AT ONE CRUX.**  For each tight selection with the first-order
package, the tight vectors `Wᵀ y_T` of the triples with a positive multiplier span `ℝ³`.  At
count six this is the kernel theorem `Gtz.positiveSpanSixThree`.  The kernel does not prove it
at the counts seven and more. -/
def SixThreeCrux.HasPositiveSpan (crux : SixThreeCrux) : Prop :=
  ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
    (∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
    (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
    ((chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) →
    ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0

/-- The uniqueness law of the kernel gives the uniqueness hypothesis at each crux. -/
theorem SixThreeCrux.hasUniqueAssembly_of_assemblyUniqueLaw (crux : SixThreeCrux)
    (hlaw : AssemblyUniqueLawSixThree) : crux.HasUniqueAssembly :=
  fun tightDir multiplier htight hassembly => hlaw crux tightDir multiplier htight hassembly

/-- **A DEGREE DEFICIT KILLS A CRUX WITH A UNIQUE ASSEMBLY AND A SPANNING SUPPORT.**  For one
tight selection with the first-order package, a unique assembly and a spanning multiplier
support, a crux with `5 + Σ_c (3 - d_c)` argmax triples or less is a contradiction.  The
correction comes from the uniqueness (`Gtz.exists_correction_of_assemblyUniqueUpToScale`). -/
theorem SixThreeCrux.false_of_degreeDeficit_of_assemblyUnique (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hunique : AssemblyUniqueUpToScale (chartPointOfDesign crux.design).chart
      (chartArgmaxFamily (chartPointOfDesign crux.design)) tightDir multiplier)
    (hspan : ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0)
    (hdeficit : (chartArgmaxFamily (chartPointOfDesign crux.design)).card
      ≤ 5 + ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card)) : False := by
  obtain ⟨skew, testVec, hskew, hsupport, hflat, hneg⟩ :=
    crux.exists_flatCriticalDescent_of_degreeDeficit htight hassembly hnonneg hmulSum hcommute
      hspan hdeficit
  have hdirSum : ∑ atomIndex : Fin 6, (0 : Fin 6 → ℝ) atomIndex = 0 := by simp
  exact (nonempty_secondOrderDescentCertificate_of_neg_average crux hskew hdirSum htight hsupport
    hflat hmulSum
    (fun target hperp => exists_correction_of_assemblyUniqueUpToScale
      (chartPointOfDesign crux.design).isSymmetric hunique target hperp) hneg).elim
    crux.false_of_secondOrderDescentCertificate

/-- **THE DEGREE LAW WITH TWO OPEN HYPOTHESES.**  Let `d_c` be the number of the argmax triples
that hold the label `c` and `k` the number of the argmax triples.  A crux with the uniqueness
hypothesis and the spanning hypothesis has `5 + Σ_c (3 - d_c) < k`, that is
`Σ_c max(0, 3 - d_c) < k - 5`.  The subtraction is the truncated subtraction of the natural
numbers. -/
theorem SixThreeCrux.degreeDeficit_add_five_lt_card (crux : SixThreeCrux)
    (hunique : crux.HasUniqueAssembly) (hspan : crux.HasPositiveSpan) :
    5 + ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card)
      < (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  by_contra hnot
  obtain ⟨tightDir, multiplier, htight, hassembly, -, hnonneg, hmulSum, -, hcommute⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  exact crux.false_of_degreeDeficit_of_assemblyUnique htight hassembly hnonneg hmulSum hcommute
    (hunique tightDir multiplier htight hassembly)
    (hspan tightDir multiplier htight hassembly hnonneg hmulSum hcommute) (by omega)

/-- The number of the argmax triples of the level flip that hold a label is the number of the
argmax triples of the crux that do not hold the label. -/
theorem SixThreeCrux.card_filter_mem_chartArgmaxFamily_levelFlipCrux (crux : SixThreeCrux)
    (label : Fin 6) :
    ((chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).filter
        fun triple => label ∈ triple).card
      = (chartArgmaxFamily (chartPointOfDesign crux.design)).card
        - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := chartArgmaxFamily (chartPointOfDesign crux.design)) (fun triple => label ∈ triple)
  have himage : (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).filter
        (fun triple => label ∈ triple)
      = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => ¬ label ∈ triple).image (·ᶜ) := by
    rw [chartArgmaxFamily_levelFlipCrux, Finset.filter_image]
    refine congrArg (Finset.image (·ᶜ)) (Finset.filter_congr fun triple _ => ?_)
    exact Finset.mem_compl
  rw [himage, Finset.card_image_of_injective _ compl_injective]
  omega

/-- **THE DUAL DEGREE LAW WITH TWO OPEN HYPOTHESES.**  If the level flip of the crux has the
uniqueness hypothesis and the spanning hypothesis, the crux has `5 + Σ_c (d_c + 3 - k) < k`,
that is `Σ_c max(0, d_c - (k - 3)) < k - 5`.  The argmax family of the level flip is the
complement image, and its label counts are `k - d_c`. -/
theorem SixThreeCrux.dualDegreeDeficit_add_five_lt_card (crux : SixThreeCrux)
    (hunique : (levelFlipCrux crux).HasUniqueAssembly)
    (hspan : (levelFlipCrux crux).HasPositiveSpan) :
    5 + ∑ label : Fin 6, (((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card + 3
        - (chartArgmaxFamily (chartPointOfDesign crux.design)).card)
      < (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  have hprimal := (levelFlipCrux crux).degreeDeficit_add_five_lt_card hunique hspan
  rw [card_chartArgmaxFamily_levelFlipCrux] at hprimal
  have hterm : ∀ label : Fin 6,
      3 - ((chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).filter
          fun triple => label ∈ triple).card
        = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
            fun triple => label ∈ triple).card + 3
          - (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
    intro label
    have hle : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card
        ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card :=
      Finset.card_filter_le _ _
    rw [crux.card_filter_mem_chartArgmaxFamily_levelFlipCrux label]
    omega
  rw [Finset.sum_congr rfl fun label _ => hterm label] at hprimal
  exact hprimal

end Gtz
