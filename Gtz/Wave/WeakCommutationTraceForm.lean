import Gtz.Wave.SingleAtomMassFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The weak commutation, and the trace form of law nine under five conditions

The first-order bundle `Gtz.IsChartStationaryData` carries the Grassmannian condition as the
FULL commutation `P Xi = Xi P`, which is nine real equations at size six and rank three.  Every
step of the trace-form chain of `Gtz/Wave/SingleAtomTraceForm.lean` takes that commutation as a
hypothesis.  This module shows that the trace form needs far less.

## The master identity, with no commutation at all

Write `A` for the assembly, `D` for the diagonal of the unit vector of one atom and
`K = (1/2)(D P - P D)` for the diagonal-induced skew of that atom.  Then, with no hypothesis
beyond the symmetry and the idempotence of the chart and the symmetry of the assembly,

  `averageCurvature K = (2 P_aa - 1) (P A P)_aa - 2 P_aa (P A)_aa + P_aa A_aa`.

The whole cost of dropping the commutation is the single number `(P A (1 - P))_aa`, because
`(P A)_aa - (P A P)_aa = (P A (1 - P))_aa`, and the identity above rearranges to

  `averageCurvature K = P_aa A_aa - (P A)_aa + (1 - 2 P_aa) (P A (1 - P))_aa`.

## The weak commutation

`WeakChartCommutation P A` asks only that the SIX DIAGONAL entries of `P A (1 - P)` vanish.  The
full commutation implies it (`weakChartCommutation_of_commute`), and the six conditions sum to
zero identically (`sum_diag_chartCommutatorBlock_eq_zero`), so they are FIVE independent scalar
conditions against the NINE of the full commutation.  Under the weak form alone:

* `averageCurvature_single_eq_of_weak` reproduces the curvature of one single-atom skew,
* `sum_averageCurvature_single_eq_third_sub_of_weak` reproduces the curvature trace `1/3 - v`,
* `chart_mul_assembly_mul_chart_diag_eq_of_weak` reproduces the diagonal of `P A P`, which is
  the only use the spill sum of `Gtz/Wave/SingleAtomMassFloor.lean` makes of the commutation.

## The free half

The symmetrisation half of the commutation costs nothing.  With `Delta = P A - A P`:

* `chartCommutator_transpose`: `Delta` is SKEW, because `P` and `A` are symmetric.
* `diag_chartCommutator_eq_zero`: a skew matrix has a zero diagonal, so `(P A)_cc = (A P)_cc`
  at every atom with no hypothesis at all.
* `chart_mul_chartCommutator_add_eq`: `P Delta + Delta P = Delta`, from `P * P = P`.
* `chart_mul_chartCommutator_mul_chart_eq_zero`: `P Delta P = 0`.
* `trace_sq_skew_mul_chartCommutator_eq_zero`: `tr(K^2 Delta) = 0` for EVERY skew `K`, in
  particular for the single-atom skews.  The reason is one line and it is not special to the
  single-atom directions: `K^2` is symmetric whenever `K` is skew, and the trace of a symmetric
  matrix against a skew matrix vanishes (`trace_mul_eq_zero_of_symm_of_skew`).

The measured record is `scratchpad/fakecrux/logs/sg5_identity_check.stdout`, where the master
identity holds to `6e-16` at 400 random non-commuting samples.
-/

namespace Gtz

open Matrix

variable {size : ℕ}

/-! ## 1. Symmetric against skew, and the single-atom diagonal -/

/-- **THE TRACE OF A SYMMETRIC MATRIX AGAINST A SKEW MATRIX VANISHES.**  Transposing the product
turns it into its own negative. -/
theorem trace_mul_eq_zero_of_symm_of_skew {form skew : Matrix (Fin size) (Fin size) ℝ}
    (hform : formᵀ = form) (hskew : skewᵀ = -skew) :
    Matrix.trace (form * skew) = 0 := by
  have hstep : Matrix.trace (form * skew) = -Matrix.trace (form * skew) := by
    calc Matrix.trace (form * skew)
        = Matrix.trace ((form * skew)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (skewᵀ * formᵀ) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace ((-skew) * form) := by rw [hskew, hform]
      _ = -Matrix.trace (skew * form) := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -Matrix.trace (form * skew) := by rw [Matrix.trace_mul_comm]
  linarith

/-- The square of a skew matrix is symmetric. -/
theorem sq_transpose_of_skew {skew : Matrix (Fin size) (Fin size) ℝ} (hskew : skewᵀ = -skew) :
    (skew * skew)ᵀ = skew * skew := by
  rw [Matrix.transpose_mul, hskew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- **THE SINGLE-ATOM DIAGONAL** `E_a`, the diagonal of the unit vector of one atom. -/
def atomDiagonal (atomIndex : Fin size) : Matrix (Fin size) (Fin size) ℝ :=
  Matrix.diagonal (Pi.single atomIndex (1 : ℝ))

/-- The single-atom diagonal is idempotent. -/
theorem atomDiagonal_mul_self (atomIndex : Fin size) :
    atomDiagonal atomIndex * atomDiagonal atomIndex = atomDiagonal atomIndex := by
  rw [atomDiagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  by_cases h : j = atomIndex <;> simp [h]

/-- **THE SANDWICH LAW** `E_a M E_a = M_aa E_a`. -/
theorem atomDiagonal_sandwich (atomIndex : Fin size) (form : Matrix (Fin size) (Fin size) ℝ) :
    atomDiagonal atomIndex * form * atomDiagonal atomIndex
      = form atomIndex atomIndex • atomDiagonal atomIndex := by
  ext r c
  rcases eq_or_ne r atomIndex with hr | hr
  · rcases eq_or_ne c atomIndex with hc | hc
    · subst hr; subst hc
      simp [atomDiagonal, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply,
        Matrix.smul_apply]
    · subst hr
      simp [atomDiagonal, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply,
        Matrix.smul_apply, hc, Ne.symm hc]
  · simp [atomDiagonal, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply,
      Matrix.smul_apply, hr]

/-- **THE TRACE LAW** `tr(E_a M) = M_aa`. -/
theorem trace_atomDiagonal_mul (atomIndex : Fin size) (form : Matrix (Fin size) (Fin size) ℝ) :
    Matrix.trace (atomDiagonal atomIndex * form) = form atomIndex atomIndex := by
  simp [atomDiagonal, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Pi.single_apply]

/-! ## 2. The commutator, its skewness, and the free half of the commutation -/

/-- **THE CHART COMMUTATOR** `Delta = P Xi - Xi P`. -/
def chartCommutator (projection assembly : Matrix (Fin size) (Fin size) ℝ) :
    Matrix (Fin size) (Fin size) ℝ :=
  projection * assembly - assembly * projection

/-- **THE COMMUTATOR IS SKEW** whenever both factors are symmetric. -/
theorem chartCommutator_transpose {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hproj : projectionᵀ = projection) (hassembly : assemblyᵀ = assembly) :
    (chartCommutator projection assembly)ᵀ = -chartCommutator projection assembly := by
  rw [chartCommutator, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hproj, hassembly, neg_sub]

/-- **THE COMMUTATOR HAS A ZERO DIAGONAL**, so `(P Xi)_cc = (Xi P)_cc` at every atom with no
hypothesis beyond the two symmetries.  This is why the diagonal law `(Xi P)_cc = w_c / 6` reads
equally on either side. -/
theorem diag_chartCommutator_eq_zero {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hproj : projectionᵀ = projection) (hassembly : assemblyᵀ = assembly) (atomIndex : Fin size) :
    chartCommutator projection assembly atomIndex atomIndex = 0 := by
  have hskew := chartCommutator_transpose hproj hassembly
  have hentry := congrFun (congrFun hskew atomIndex) atomIndex
  rw [Matrix.transpose_apply, Matrix.neg_apply] at hentry
  linarith

/-- The diagonal reading of the commutator: `(P Xi)_cc = (Xi P)_cc`. -/
theorem chart_mul_assembly_diag_eq_assembly_mul_chart
    {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hproj : projectionᵀ = projection) (hassembly : assemblyᵀ = assembly) (atomIndex : Fin size) :
    (projection * assembly) atomIndex atomIndex = (assembly * projection) atomIndex atomIndex := by
  have h := diag_chartCommutator_eq_zero hproj hassembly atomIndex
  rw [chartCommutator, Matrix.sub_apply] at h
  linarith

/-- **`P Delta + Delta P = Delta`**, from the idempotence of the chart alone. -/
theorem chart_mul_chartCommutator_add_eq {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hidem : projection * projection = projection) :
    projection * chartCommutator projection assembly
        + chartCommutator projection assembly * projection
      = chartCommutator projection assembly := by
  rw [chartCommutator]
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hidem]
  simp only [Matrix.mul_assoc, hidem]
  abel

/-- **`P Delta P = 0`**, from the idempotence of the chart alone. -/
theorem chart_mul_chartCommutator_mul_chart_eq_zero
    {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hidem : projection * projection = projection) :
    projection * chartCommutator projection assembly * projection = 0 := by
  rw [chartCommutator]
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hidem]
  simp only [Matrix.mul_assoc, hidem]
  abel

/-- **THE CURVATURE TRACE OF EVERY SKEW DIRECTION IS FREE OF THE COMMUTATION.**  For any skew
`K`, `tr(K^2 Delta) = 0`, because `K^2` is symmetric and `Delta` is skew.  In particular the
symmetrisation half of the commutation costs nothing at the single-atom skews. -/
theorem trace_sq_skew_mul_chartCommutator_eq_zero
    {projection assembly skew : Matrix (Fin size) (Fin size) ℝ}
    (hproj : projectionᵀ = projection) (hassembly : assemblyᵀ = assembly)
    (hskew : skewᵀ = -skew) :
    Matrix.trace (skew * skew * chartCommutator projection assembly) = 0 :=
  trace_mul_eq_zero_of_symm_of_skew (sq_transpose_of_skew hskew)
    (chartCommutator_transpose hproj hassembly)

/-! ## 3. The off-block and the weak commutation -/

/-- **THE OFF-BLOCK** `N = P Xi (1 - P)`.  Its diagonal is the exact cost of dropping the
commutation at a single-atom skew. -/
def chartCommutatorBlock (projection assembly : Matrix (Fin size) (Fin size) ℝ) :
    Matrix (Fin size) (Fin size) ℝ :=
  projection * assembly * (1 - projection)

/-- The off-block is the difference of the two diagonal readings: `N_cc = (P Xi)_cc - (P Xi P)_cc`. -/
theorem chartCommutatorBlock_apply (projection assembly : Matrix (Fin size) (Fin size) ℝ)
    (rowIndex colIndex : Fin size) :
    chartCommutatorBlock projection assembly rowIndex colIndex
      = (projection * assembly) rowIndex colIndex
        - (projection * assembly * projection) rowIndex colIndex := by
  rw [chartCommutatorBlock, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]

/-- **THE OFF-BLOCK HAS ZERO TRACE**, always: `tr(P Xi (1 - P)) = tr(P Xi) - tr(P Xi P) = 0`.
So the six weak conditions are FIVE independent scalar conditions. -/
theorem trace_chartCommutatorBlock_eq_zero {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hidem : projection * projection = projection) :
    Matrix.trace (chartCommutatorBlock projection assembly) = 0 := by
  rw [chartCommutatorBlock, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  rw [show projection * assembly * projection = projection * (assembly * projection) from
    Matrix.mul_assoc _ _ _, Matrix.trace_mul_comm projection (assembly * projection)]
  rw [Matrix.mul_assoc, hidem, Matrix.trace_mul_comm assembly projection]
  exact sub_self _

/-- **THE WEAK COMMUTATION**: the six diagonal entries of `P Xi (1 - P)` vanish.  This is the
weakest consequence of the Grassmannian condition that the trace form of law nine needs. -/
def WeakChartCommutation (projection assembly : Matrix (Fin size) (Fin size) ℝ) : Prop :=
  ∀ atomIndex : Fin size, chartCommutatorBlock projection assembly atomIndex atomIndex = 0

/-- **THE FULL COMMUTATION IMPLIES THE WEAK ONE.**  With `P Xi = Xi P` the off-block is
`P Xi - P Xi P = Xi P - Xi P = 0` outright. -/
theorem weakChartCommutation_of_commute {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hidem : projection * projection = projection)
    (hcommute : projection * assembly = assembly * projection) :
    WeakChartCommutation projection assembly := by
  intro atomIndex
  have hzero : chartCommutatorBlock projection assembly = 0 := by
    rw [chartCommutatorBlock, Matrix.mul_sub, Matrix.mul_one, hcommute, Matrix.mul_assoc, hidem]
    exact sub_self _
  rw [hzero]
  rfl

/-- The six weak conditions sum to zero identically, so at most five of them are independent. -/
theorem sum_diag_chartCommutatorBlock_eq_zero
    {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hidem : projection * projection = projection) :
    ∑ atomIndex : Fin size, chartCommutatorBlock projection assembly atomIndex atomIndex = 0 :=
  trace_chartCommutatorBlock_eq_zero hidem

/-- Under the weak commutation the two-sided diagonal agrees with the one-sided one. -/
theorem chart_mul_assembly_mul_chart_diag_eq_of_weak
    {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hweak : WeakChartCommutation projection assembly) (atomIndex : Fin size) :
    (projection * assembly * projection) atomIndex atomIndex
      = (projection * assembly) atomIndex atomIndex := by
  have h := hweak atomIndex
  rw [chartCommutatorBlock_apply] at h
  linarith

/-! ## 4. The master identity at a single-atom skew, with no commutation -/

/-- A word with one single-atom diagonal inside collapses to one entry of the reversed product. -/
theorem trace_mul_atomDiagonal_mul (atomIndex : Fin size)
    (left right : Matrix (Fin size) (Fin size) ℝ) :
    Matrix.trace (left * (atomDiagonal atomIndex * right))
      = (right * left) atomIndex atomIndex := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, trace_atomDiagonal_mul]

/-- A single-atom diagonal between two matrices reads one entry of each. -/
theorem mul_atomDiagonal_mul_apply (atomIndex : Fin size)
    (left right : Matrix (Fin size) (Fin size) ℝ) (rowIndex colIndex : Fin size) :
    (left * atomDiagonal atomIndex * right) rowIndex colIndex
      = left rowIndex atomIndex * right atomIndex colIndex := by
  simp [atomDiagonal, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply,
    Finset.sum_ite_eq']

/-- **THE CURVATURE OF A SINGLE-ATOM SKEW, EXPANDED.**  The tree's five-word form, with the
diagonal direction specialised to the unit vector of one atom. -/
theorem chartStraightCurvatureMatrix_single (projection : Matrix (Fin 6) (Fin 6) ℝ)
    (hidem : projection * projection = projection) (atomIndex : Fin 6) :
    chartStraightCurvatureMatrix projection
        (diagonalInducedSkew projection (Pi.single atomIndex 1))
      = (2 : ℝ) • (projection * (atomDiagonal atomIndex
            * (projection * (atomDiagonal atomIndex * projection))))
        - projection * (atomDiagonal atomIndex * (atomDiagonal atomIndex * projection))
        - atomDiagonal atomIndex * (projection * (atomDiagonal atomIndex * projection))
        + atomDiagonal atomIndex * (projection * atomDiagonal atomIndex)
        - projection * (atomDiagonal atomIndex * (projection * atomDiagonal atomIndex)) := by
  have hPP : ∀ form : Matrix (Fin 6) (Fin 6) ℝ, projection * (projection * form)
      = projection * form := fun form => by rw [← Matrix.mul_assoc, hidem]
  rw [chartStraightCurvatureMatrix, diagonalInducedSkew, atomDiagonal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    hidem, hPP]
  module

/-- **THE MASTER IDENTITY.**  With NO commutation hypothesis of any kind, the average curvature
of the single-atom skew at atom `a` is

  `(2 P_aa - 1) (P Xi P)_aa - 2 P_aa (P Xi)_aa + P_aa Xi_aa`.

Every use the trace form makes of the Grassmannian condition is contained in the difference
`(P Xi)_aa - (P Xi P)_aa`, which is the diagonal of the off-block `P Xi (1 - P)`. -/
theorem averageCurvature_single_master (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (atomIndex : Fin 6) :
    averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = (2 * point.chart atomIndex atomIndex - 1)
          * (point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
            atomIndex atomIndex
        - 2 * point.chart atomIndex atomIndex
          * (point.chart * chartAssemblyMatrix family multiplier tightDir) atomIndex atomIndex
        + point.chart atomIndex atomIndex
          * chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex := by
  set assembly := chartAssemblyMatrix family multiplier tightDir with hassemblyDef
  set projection := point.chart with hprojectionDef
  have hidem : projection * projection = projection := point.isIdempotent
  have hsandwich : atomDiagonal atomIndex * projection * atomDiagonal atomIndex
      = projection atomIndex atomIndex • atomDiagonal atomIndex := atomDiagonal_sandwich atomIndex projection
  have hsq : atomDiagonal atomIndex * atomDiagonal atomIndex = atomDiagonal atomIndex := atomDiagonal_mul_self atomIndex
  -- the five words, each traced against the assembly
  have hw1 : Matrix.trace ((projection * (atomDiagonal atomIndex * (projection * (atomDiagonal atomIndex * projection))))
        * assembly)
      = projection atomIndex atomIndex
        * (projection * assembly * projection) atomIndex atomIndex := by
    have hreduce : projection * (atomDiagonal atomIndex * (projection * (atomDiagonal atomIndex * projection)))
        = projection atomIndex atomIndex • (projection * (atomDiagonal atomIndex * projection)) := by
      rw [show atomDiagonal atomIndex * (projection * (atomDiagonal atomIndex * projection))
          = (atomDiagonal atomIndex * projection * atomDiagonal atomIndex) * projection from by
        simp only [Matrix.mul_assoc], hsandwich, Matrix.smul_mul, Matrix.mul_smul]
    rw [hreduce, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [show projection * (atomDiagonal atomIndex * projection) * assembly
        = projection * (atomDiagonal atomIndex * (projection * assembly)) from by simp only [Matrix.mul_assoc],
      trace_mul_atomDiagonal_mul]
  have hw2 : Matrix.trace ((projection * (atomDiagonal atomIndex * (atomDiagonal atomIndex * projection))) * assembly)
      = (projection * assembly * projection) atomIndex atomIndex := by
    rw [show atomDiagonal atomIndex * (atomDiagonal atomIndex * projection) = atomDiagonal atomIndex * projection from by
      rw [← Matrix.mul_assoc, hsq]]
    rw [show projection * (atomDiagonal atomIndex * projection) * assembly
        = projection * (atomDiagonal atomIndex * (projection * assembly)) from by simp only [Matrix.mul_assoc],
      trace_mul_atomDiagonal_mul]
  have hw3 : Matrix.trace ((atomDiagonal atomIndex * (projection * (atomDiagonal atomIndex * projection))) * assembly)
      = projection atomIndex atomIndex * (projection * assembly) atomIndex atomIndex := by
    rw [show atomDiagonal atomIndex * (projection * (atomDiagonal atomIndex * projection))
        = (atomDiagonal atomIndex * projection * atomDiagonal atomIndex) * projection from by simp only [Matrix.mul_assoc],
      hsandwich, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc, trace_atomDiagonal_mul]
  have hw4 : Matrix.trace ((atomDiagonal atomIndex * (projection * atomDiagonal atomIndex)) * assembly)
      = projection atomIndex atomIndex * assembly atomIndex atomIndex := by
    rw [show atomDiagonal atomIndex * (projection * atomDiagonal atomIndex) = atomDiagonal atomIndex * projection * atomDiagonal atomIndex from by
      simp only [Matrix.mul_assoc], hsandwich, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_atomDiagonal_mul]
  have hw5 : Matrix.trace ((projection * (atomDiagonal atomIndex * (projection * atomDiagonal atomIndex))) * assembly)
      = projection atomIndex atomIndex * (assembly * projection) atomIndex atomIndex := by
    rw [show projection * (atomDiagonal atomIndex * (projection * atomDiagonal atomIndex)) * assembly
        = projection * (atomDiagonal atomIndex * ((projection * atomDiagonal atomIndex) * assembly)) from by
      simp only [Matrix.mul_assoc], trace_mul_atomDiagonal_mul]
    rw [show projection * atomDiagonal atomIndex * assembly * projection
        = projection * atomDiagonal atomIndex * (assembly * projection) from
      Matrix.mul_assoc _ _ _, mul_atomDiagonal_mul_apply]
  have hAP : (assembly * projection) atomIndex atomIndex
      = (projection * assembly) atomIndex atomIndex := by
    have hsymmP : projectionᵀ = projection := point.isSymmetric
    have hsymmA : assemblyᵀ = assembly := by
      rw [hassemblyDef]
      ext rowIndex colIndex
      rw [Matrix.transpose_apply]
      exact chartAssemblyMatrix_symm family multiplier tightDir colIndex rowIndex
    have hstep : (assembly * projection)ᵀ = projection * assembly := by
      rw [Matrix.transpose_mul, hsymmP, hsymmA]
    have hentry := congrFun (congrFun hstep atomIndex) atomIndex
    rwa [Matrix.transpose_apply] at hentry
  rw [averageCurvature, sum_coeff_mul_dotProduct_mulVec_eq_trace,
    chartStraightCurvatureMatrix_single projection hidem atomIndex]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  rw [hw1, hw2, hw3, hw4, hw5, hAP]
  ring

/-! ## 5. The curvature of a single-atom skew, and the trace form, under the weak form -/

/-- **THE DEFECT FORM.**  The master identity, rearranged so that the cost of dropping the
commutation stands alone: the average curvature of the single-atom skew at atom `a` is the
commuting formula plus `(1 - 2 P_aa)` times the off-block diagonal at that atom. -/
theorem averageCurvature_single_eq_add_defect (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (atomIndex : Fin 6) :
    averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex
          * point.chart atomIndex atomIndex
        - (6 : ℝ)⁻¹ * (point.weight atomIndex + chartObjective point)
        + (1 - 2 * point.chart atomIndex atomIndex)
          * chartCommutatorBlock point.chart
            (chartAssemblyMatrix family multiplier tightDir) atomIndex atomIndex := by
  have hsymmP : point.chartᵀ = point.chart := point.isSymmetric
  have hsymmA : (chartAssemblyMatrix family multiplier tightDir)ᵀ
      = chartAssemblyMatrix family multiplier tightDir := by
    ext rowIndex colIndex
    rw [Matrix.transpose_apply]
    exact chartAssemblyMatrix_symm family multiplier tightDir colIndex rowIndex
  have hone : (point.chart * chartAssemblyMatrix family multiplier tightDir) atomIndex atomIndex
      = (6 : ℝ)⁻¹ * (point.weight atomIndex + chartObjective point) := by
    rw [chart_mul_assembly_diag_eq_assembly_mul_chart hsymmP hsymmA atomIndex,
      assembly_mul_chart_diag_eq point htight hassembly atomIndex]
    ring
  rw [averageCurvature_single_master point family multiplier tightDir atomIndex,
    chartCommutatorBlock_apply, hone]
  ring

/-- **THE TRACE DEFECT** `sum_a P_aa (P Xi (1 - P))_aa`, the ONE scalar the curvature trace of
law nine needs to vanish.  The six diagonal entries of the off-block sum to zero identically, so
the per-atom weak form gives this at once, and this is strictly weaker than the per-atom form. -/
def chartCommutatorTraceDefect (projection assembly : Matrix (Fin size) (Fin size) ℝ) : ℝ :=
  ∑ atomIndex : Fin size,
    projection atomIndex atomIndex * chartCommutatorBlock projection assembly atomIndex atomIndex

/-- The weak commutation kills the trace defect. -/
theorem chartCommutatorTraceDefect_eq_zero_of_weak
    {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hweak : WeakChartCommutation projection assembly) :
    chartCommutatorTraceDefect projection assembly = 0 := by
  rw [chartCommutatorTraceDefect]
  refine Finset.sum_eq_zero fun atomIndex _ => ?_
  rw [hweak atomIndex, mul_zero]

/-- **THE CURVATURE TRACE, WITH ITS DEFECT.**  Over the six single-atom skews, with no
commutation of any kind, the curvature trace is the commuting value minus twice the trace defect.
The off-block's own trace cancels, which is why only `sum_a P_aa N_aa` survives. -/
theorem sum_averageCurvature_single_eq_sub_defect (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) :
    ∑ atomIndex, averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = (6 : ℝ)⁻¹ * Matrix.trace point.chart
        - (6 : ℝ)⁻¹ * ∑ atomIndex, (point.weight atomIndex + chartObjective point)
        - 2 * chartCommutatorTraceDefect point.chart
          (chartAssemblyMatrix family multiplier tightDir) := by
  have hdiagA : ∀ atomIndex : Fin 6,
      chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex = (6 : ℝ)⁻¹ := by
    intro atomIndex
    rw [chartAssemblyMatrix_diagonal_eq]
    exact hassembly atomIndex
  have hzero : ∑ atomIndex : Fin 6,
      chartCommutatorBlock point.chart (chartAssemblyMatrix family multiplier tightDir)
        atomIndex atomIndex = 0 := sum_diag_chartCommutatorBlock_eq_zero point.isIdempotent
  simp_rw [averageCurvature_single_eq_add_defect point htight hassembly, hdiagA]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [show ∑ atomIndex : Fin 6, (1 - 2 * point.chart atomIndex atomIndex)
        * chartCommutatorBlock point.chart (chartAssemblyMatrix family multiplier tightDir)
          atomIndex atomIndex
      = (∑ atomIndex : Fin 6, chartCommutatorBlock point.chart
          (chartAssemblyMatrix family multiplier tightDir) atomIndex atomIndex)
        - 2 * chartCommutatorTraceDefect point.chart
          (chartAssemblyMatrix family multiplier tightDir) from by
    rw [chartCommutatorTraceDefect, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring]
  rw [hzero, Matrix.trace]
  simp only [Matrix.diag_apply]
  ring

/-- **THE CURVATURE TRACE IS ONE THIRD MINUS THE VALUE UNDER THE TRACE DEFECT ALONE.**  This is
the sharpest form: ONE scalar condition in place of the nine of the full commutation. -/
theorem sum_averageCurvature_single_eq_third_sub_of_traceDefect (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hdefect : chartCommutatorTraceDefect point.chart
      (chartAssemblyMatrix family multiplier tightDir) = 0) :
    ∑ atomIndex, averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = 1 / 3 - chartObjective point := by
  rw [sum_averageCurvature_single_eq_sub_defect point htight hassembly, hdefect,
    point.hasTraceRank, Finset.sum_add_distrib, point.weight_sum_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The curvature trace under the per-atom weak commutation. -/
theorem sum_averageCurvature_single_eq_third_sub_of_weak (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweak : WeakChartCommutation point.chart
      (chartAssemblyMatrix family multiplier tightDir)) :
    ∑ atomIndex, averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = 1 / 3 - chartObjective point :=
  sum_averageCurvature_single_eq_third_sub_of_traceDefect point htight hassembly
    (chartCommutatorTraceDefect_eq_zero_of_weak hweak)

/-- **THE CURVATURE OF ONE SINGLE-ATOM SKEW UNDER THE WEAK FORM** reproduces the tree's
`averageCurvature_single_eq` with five conditions in place of nine. -/
theorem averageCurvature_single_eq_of_weak (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweak : WeakChartCommutation point.chart
      (chartAssemblyMatrix family multiplier tightDir))
    (atomIndex : Fin 6) :
    averageCurvature point family multiplier tightDir
        (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
      = chartAssemblyMatrix family multiplier tightDir atomIndex atomIndex
          * point.chart atomIndex atomIndex
        - (6 : ℝ)⁻¹ * (point.weight atomIndex + chartObjective point) := by
  rw [averageCurvature_single_eq_add_defect point htight hassembly atomIndex, hweak atomIndex,
    mul_zero, add_zero]

/-- **THE TRACE FORM OF LAW NINE UNDER THE WEAK COMMUTATION.**  The single-atom total is one
third minus the value minus the pseudo-inverse mass, with the Grassmannian condition weakened
from nine equations to the five of `WeakChartCommutation`.  The decomposition
`singleAtomTotal_eq_sub` needs no commutation at all, so this is the whole debt. -/
theorem singleAtomTotal_eq_third_sub_sub_of_weak (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweak : WeakChartCommutation point.chart
      (chartAssemblyMatrix family multiplier tightDir))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir
      = 1 / 3 - chartObjective point
        - pseudoInverseMass point family multiplier tightDir inv weightDir := by
  rw [singleAtomTotal_eq_sub,
    sum_averageCurvature_single_eq_third_sub_of_weak point htight hassembly hweak]

/-- The same under the single trace-defect scalar. -/
theorem singleAtomTotal_eq_third_sub_sub_of_traceDefect (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hdefect : chartCommutatorTraceDefect point.chart
      (chartAssemblyMatrix family multiplier tightDir) = 0)
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir
      = 1 / 3 - chartObjective point
        - pseudoInverseMass point family multiplier tightDir inv weightDir := by
  rw [singleAtomTotal_eq_sub,
    sum_averageCurvature_single_eq_third_sub_of_traceDefect point htight hassembly hdefect]

/-- **THE TOTAL IS AT MOST ONE THIRD MINUS THE VALUE**, under the weak commutation. -/
theorem singleAtomTotal_le_third_sub_of_weak (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweak : WeakChartCommutation point.chart
      (chartAssemblyMatrix family multiplier tightDir))
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir
      ≤ 1 / 3 - chartObjective point := by
  rw [singleAtomTotal_eq_third_sub_sub_of_weak point htight hassembly hweak]
  linarith [pseudoInverseMass_nonneg point hnonneg hpi weightDir]

/-! ## 6. The spill sum under the weak form -/

/-- **THE SPILL SUM UNDER THE WEAK COMMUTATION.**  The tree's `sum_multiplier_mul_spill_sq_eq`
uses the commutation only to read the diagonal of `P Xi P`, and the weak form supplies exactly
that reading.  So the second genuine use of the Grassmannian condition in the mass chain also
runs on five conditions. -/
theorem sum_multiplier_mul_spill_sq_eq_of_weak (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweak : WeakChartCommutation point.chart
      (chartAssemblyMatrix family multiplier tightDir))
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) atomIndex ^ 2
          - (point.weight atomIndex + chartObjective point) ^ 2 * tightDir triple atomIndex ^ 2)
      = (point.weight atomIndex + chartObjective point)
          * (1 - (point.weight atomIndex + chartObjective point)) * (6 : ℝ)⁻¹ := by
  have hsymmP : point.chartᵀ = point.chart := point.isSymmetric
  have hsymmA : (chartAssemblyMatrix family multiplier tightDir)ᵀ
      = chartAssemblyMatrix family multiplier tightDir := by
    ext rowIndex colIndex
    rw [Matrix.transpose_apply]
    exact chartAssemblyMatrix_symm family multiplier tightDir colIndex rowIndex
  have hentry : (point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
        atomIndex atomIndex
      = ∑ triple ∈ family, multiplier triple * (point.chart *ᵥ tightDir triple) atomIndex ^ 2 := by
    rw [chart_mul_assembly_mul_chart_eq_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hdiag := assembly_mul_chart_diag_eq point htight hassembly atomIndex
  rw [chart_mul_assembly_mul_chart_diag_eq_of_weak hweak atomIndex,
    chart_mul_assembly_diag_eq_assembly_mul_chart hsymmP hsymmA atomIndex, hdiag] at hentry
  have hsq : ∑ triple ∈ family, multiplier triple
        * ((point.weight atomIndex + chartObjective point) ^ 2 * tightDir triple atomIndex ^ 2)
      = (point.weight atomIndex + chartObjective point) ^ 2 * (6 : ℝ)⁻¹ := by
    rw [← hassembly atomIndex, Finset.mul_sum]
    exact Finset.sum_congr rfl fun triple _ => by ring
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← hentry, hsq]
  ring

/-! ## 7. The field-blind pair cut -/

/-- **THE OFF-DIAGONAL HADAMARD MASS** `sum_{c != d} |P_cd| |Xi_cd|`, twice the record's `Phi`. -/
def offDiagonalHadamardMass (projection assembly : Matrix (Fin size) (Fin size) ℝ) : ℝ :=
  ∑ rowIndex : Fin size, ∑ colIndex : Fin size,
    if rowIndex = colIndex then 0
    else |projection rowIndex colIndex| * |assembly rowIndex colIndex|

/-- The mass is nonnegative. -/
theorem offDiagonalHadamardMass_nonneg (projection assembly : Matrix (Fin size) (Fin size) ℝ) :
    0 ≤ offDiagonalHadamardMass projection assembly := by
  refine Finset.sum_nonneg fun rowIndex _ => Finset.sum_nonneg fun colIndex _ => ?_
  by_cases h : rowIndex = colIndex
  · simp [h]
  · simp only [h, ite_false]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- **THE PAIR CUT.**  With a constant assembly diagonal `1/6` and a symmetric assembly, the
trace against the chart is at least one sixth of the chart's trace minus the off-diagonal
Hadamard mass. -/
theorem trace_mul_ge_of_diag_of_symm {projection assembly : Matrix (Fin size) (Fin size) ℝ}
    (hsymm : assemblyᵀ = assembly)
    (hdiag : ∀ atomIndex : Fin size, assembly atomIndex atomIndex = (6 : ℝ)⁻¹) :
    (6 : ℝ)⁻¹ * Matrix.trace projection - offDiagonalHadamardMass projection assembly
      ≤ Matrix.trace (projection * assembly) := by
  have hsymmEntry : ∀ rowIndex colIndex : Fin size,
      assembly colIndex rowIndex = assembly rowIndex colIndex := by
    intro rowIndex colIndex
    have hentry := congrFun (congrFun hsymm rowIndex) colIndex
    rwa [Matrix.transpose_apply] at hentry
  have hexpand : Matrix.trace (projection * assembly)
      = ∑ rowIndex : Fin size, ∑ colIndex : Fin size,
          projection rowIndex colIndex * assembly colIndex rowIndex := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hrow : ∀ rowIndex : Fin size,
      ∑ colIndex : Fin size,
          (if rowIndex = colIndex then (0 : ℝ)
            else projection rowIndex colIndex * assembly colIndex rowIndex)
        = (∑ colIndex : Fin size, projection rowIndex colIndex * assembly colIndex rowIndex)
          - projection rowIndex rowIndex * assembly rowIndex rowIndex := by
    intro rowIndex
    have hterm : ∀ colIndex : Fin size,
        (if rowIndex = colIndex then (0 : ℝ)
          else projection rowIndex colIndex * assembly colIndex rowIndex)
          = projection rowIndex colIndex * assembly colIndex rowIndex
            - (if rowIndex = colIndex
                then projection rowIndex colIndex * assembly colIndex rowIndex else 0) := by
      intro colIndex
      by_cases h : rowIndex = colIndex <;> simp [h]
    rw [Finset.sum_congr rfl fun colIndex _ => hterm colIndex, Finset.sum_sub_distrib,
      Finset.sum_ite_eq]
    simp
  have hbound : ∀ rowIndex colIndex : Fin size,
      -(if rowIndex = colIndex then (0 : ℝ)
          else |projection rowIndex colIndex| * |assembly rowIndex colIndex|)
        ≤ (if rowIndex = colIndex then (0 : ℝ)
          else projection rowIndex colIndex * assembly colIndex rowIndex) := by
    intro rowIndex colIndex
    by_cases h : rowIndex = colIndex
    · simp [h]
    · simp only [h, ite_false, hsymmEntry rowIndex colIndex]
      rw [← abs_mul]
      exact neg_abs_le _
  have hsum : -offDiagonalHadamardMass projection assembly
      ≤ ∑ rowIndex : Fin size, ∑ colIndex : Fin size,
          (if rowIndex = colIndex then (0 : ℝ)
            else projection rowIndex colIndex * assembly colIndex rowIndex) := by
    rw [offDiagonalHadamardMass, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun rowIndex _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun colIndex _ => hbound rowIndex colIndex
  have hdiagSum : ∑ rowIndex : Fin size,
      projection rowIndex rowIndex * assembly rowIndex rowIndex
      = (6 : ℝ)⁻¹ * Matrix.trace projection := by
    rw [Matrix.trace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun rowIndex _ => by
      rw [hdiag rowIndex, Matrix.diag_apply]; ring
  rw [hexpand]
  have hrewrite : ∑ rowIndex : Fin size, ∑ colIndex : Fin size,
        (if rowIndex = colIndex then (0 : ℝ)
          else projection rowIndex colIndex * assembly colIndex rowIndex)
      = (∑ rowIndex : Fin size, ∑ colIndex : Fin size,
          projection rowIndex colIndex * assembly colIndex rowIndex)
        - (6 : ℝ)⁻¹ * Matrix.trace projection := by
    rw [Finset.sum_congr rfl fun rowIndex _ => hrow rowIndex, Finset.sum_sub_distrib, hdiagSum]
  rw [hrewrite] at hsum
  linarith

/-- **THE FIELD-BLIND CUT `F >= 1/3 - 2 Phi`.**  At a chart of rank three whose assembly has the
constant diagonal `1/6` and whose alignment trace is `value + 1/6`, the value is at least one
third minus the off-diagonal Hadamard mass.  The record writes the mass as `2 Phi` with
`Phi = sum_{c < d} |Xi_cd| |P_cd|`, so the reading is `F >= 1/3 - 2 Phi`. -/
theorem chartValue_ge_third_sub_hadamardMass {projection assembly : Matrix (Fin 6) (Fin 6) ℝ}
    {value : ℝ} (htrace : Matrix.trace projection = 3)
    (hsymm : assemblyᵀ = assembly)
    (hdiag : ∀ atomIndex : Fin 6, assembly atomIndex atomIndex = (6 : ℝ)⁻¹)
    (halign : Matrix.trace (projection * assembly) = value + (6 : ℝ)⁻¹) :
    1 / 3 - offDiagonalHadamardMass projection assembly ≤ value := by
  have hcut := trace_mul_ge_of_diag_of_symm (projection := projection) hsymm hdiag
  rw [halign, htrace] at hcut
  linarith

/-- **THE CUT IN ITS USABLE FORM**: a small enough pair mass forces a nonnegative value.  With
the record's `Phi`, this reads `Phi <= 1/6 implies F >= 0`. -/
theorem chartValue_nonneg_of_hadamardMass_le {projection assembly : Matrix (Fin 6) (Fin 6) ℝ}
    {value : ℝ} (htrace : Matrix.trace projection = 3)
    (hsymm : assemblyᵀ = assembly)
    (hdiag : ∀ atomIndex : Fin 6, assembly atomIndex atomIndex = (6 : ℝ)⁻¹)
    (halign : Matrix.trace (projection * assembly) = value + (6 : ℝ)⁻¹)
    (hmass : offDiagonalHadamardMass projection assembly ≤ 1 / 3) :
    0 ≤ value := by
  have h := chartValue_ge_third_sub_hadamardMass htrace hsymm hdiag halign
  linarith

end Gtz
