/-
# The ambient normal projection of the five-three positive balance

The active chart Riesz vectors of a primitive `(5,3)` tie span the normal
space used by the finite deflation wedge.  The pointwise coercivity theorem
was initially stated only for probes already living in that span, whereas a
finite deflation displacement is an ambient chart vector.

This module removes that mismatch.  We use the Euclidean norm on the finite
coordinate space, project an arbitrary ambient displacement onto the span of
the Riesz vectors, and prove that projection preserves every active reading.
The resulting rate composes directly with the scalar finite-weight wedge.
-/
import Gtz.Wave.FiveThreePositiveNormalCoercivity
import Gtz.Quantitative.PositiveBalanceFiniteWedge
import Gtz.Wave.DiamondNeighborhoodMirror
import Gtz.Quantitative.ChartDescentFromMinimality
import Gtz.Wave.RefusalFirstOrderLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- The Euclidean span of a finite family of ordinary coordinate vectors. -/
def positiveBalanceEuclideanSpan
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (vector : index → coord → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ coord) :=
  Submodule.span ℝ
    ((fun i => (WithLp.toLp 2 (vector i) : EuclideanSpace ℝ coord)) ''
      (↑active : Set index))

/-- Every active Euclidean generator belongs to its span. -/
theorem positiveBalanceEuclideanSpan_generator_mem
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (vector : index → coord → ℝ)
    {i : index} (hi : i ∈ active) :
    (WithLp.toLp 2 (vector i) : EuclideanSpace ℝ coord) ∈
      positiveBalanceEuclideanSpan active vector :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- A balance against every probe in the algebraic generator span forces the
weighted vector sum itself to vanish. -/
theorem positiveBalanceSpan_weighted_sum_eq_zero
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (vector : index → coord → ℝ)
    (multiplier : index → ℝ)
    (hBalance : ∀ probe : positiveBalanceSpan active vector,
      ∑ i ∈ active, multiplier i * (vector i ⬝ᵥ probe.1) = 0) :
    ∑ i ∈ active, multiplier i • vector i = 0 := by
  let combined : coord → ℝ := ∑ i ∈ active, multiplier i • vector i
  have hcombinedMem : combined ∈ positiveBalanceSpan active vector := by
    dsimp only [combined]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hbalanced := hBalance ⟨combined, hcombinedMem⟩
  have hself : combined ⬝ᵥ combined = 0 := by
    calc
      combined ⬝ᵥ combined
          = (∑ i ∈ active, multiplier i • vector i) ⬝ᵥ combined := rfl
      _ = ∑ i ∈ active,
          (multiplier i • vector i) ⬝ᵥ combined := by
            rw [sum_dotProduct]
      _ = ∑ i ∈ active,
          multiplier i * (vector i ⬝ᵥ combined) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [smul_dotProduct, smul_eq_mul]
      _ = 0 := hbalanced
  have hcombinedZero : combined = 0 :=
    eq_zero_of_dotProduct_self_eq_zero_fintype hself
  exact hcombinedZero

/-- **ORTHOGONAL PROJECTION PRESERVES EVERY ACTIVE READING.** -/
theorem positiveBalanceEuclideanSpan_dot_projection_eq
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (vector : index → coord → ℝ)
    {i : index} (hi : i ∈ active) (probe : coord → ℝ) :
    vector i ⬝ᵥ
        ((positiveBalanceEuclideanSpan active vector).orthogonalProjectionOnto
          (WithLp.toLp 2 probe)).1.ofLp
      = vector i ⬝ᵥ probe := by
  let span := positiveBalanceEuclideanSpan active vector
  let generator : EuclideanSpace ℝ coord := WithLp.toLp 2 (vector i)
  let ambient : EuclideanSpace ℝ coord := WithLp.toLp 2 probe
  have hmem : generator ∈ span :=
    positiveBalanceEuclideanSpan_generator_mem active vector hi
  have horthogonal := span.starProjection_inner_eq_zero ambient generator hmem
  have hinner : inner ℝ (span.starProjection ambient) generator
      = inner ℝ ambient generator := by
    rw [inner_sub_left] at horthogonal
    linarith
  simpa only [generator, ambient, span, PiLp.inner_apply, dotProduct,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, RCLike.ofReal_mul,
    RCLike.re_to_real,
    Submodule.coe_orthogonalProjectionOnto_apply, mul_comm] using hinner

/-- A positive-definite real symmetric matrix has strictly positive smallest
Rayleigh value. -/
theorem lambdaMinMat_pos_of_posDef
    {size : ℕ} [Nonempty (Fin size)]
    {matrix : Matrix (Fin size) (Fin size) ℝ} (hpos : matrix.PosDef) :
    0 < lambdaMinMat matrix := by
  have hnonneg : 0 ≤ lambdaMinMat matrix := by
    rw [le_lambdaMinMat_iff_forall_dotProduct]
    intro probe
    have hform :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos.posSemidef).2 probe
    simpa only [zero_mul, star_trivial] using hform
  by_contra hnot
  have hzero : lambdaMinMat matrix = 0 :=
    le_antisymm (not_lt.mp hnot) hnonneg
  obtain ⟨probe, hprobeNe, hminimum⟩ :=
    exists_lambdaMinMat_eq_rayleigh matrix
  have hplainNe : probe.ofLp ≠ 0 := by
    intro hzeroPlain
    apply hprobeNe
    apply WithLp.ofLp_injective
    simpa using hzeroPlain
  have hnormPos : 0 < probe.ofLp ⬝ᵥ probe.ofLp :=
    dotProduct_self_pos hplainNe
  have hminimumPlain :
      lambdaMinMat matrix =
        (probe.ofLp ⬝ᵥ (matrix *ᵥ probe.ofLp)) /
          (probe.ofLp ⬝ᵥ probe.ofLp) := by
    simpa only [rayleigh_toEuclideanCLM_eq,
      euclid_norm_sq_eq_dotProduct] using hminimum
  have hcleared := (eq_div_iff (ne_of_gt hnormPos)).mp hminimumPlain
  rw [hzero, zero_mul] at hcleared
  have hstrict := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hplainNe
  rw [star_trivial, hcleared.symm] at hstrict
  exact (lt_irrefl 0) hstrict

/-- A positive-semidefinite form with a unit one-dimensional kernel becomes
positive definite after adding the projector onto that kernel. -/
theorem posDef_add_nullAtom_of_posSemidef_of_kernelIsLine
    {size : ℕ} {base : Matrix (Fin size) (Fin size) ℝ}
    {nullProbe : Fin size → ℝ}
    (hbase : base.PosSemidef)
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hkernelLine : KernelIsLine base nullProbe) :
    (base + atomMatrix nullProbe).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨hbase.isHermitian.add (posSemidef_atomMatrix nullProbe).isHermitian,
      fun probe hprobeNe => ?_⟩
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add,
    atomMatrix_mulVec_eq_smul, dotProduct_smul, smul_eq_mul]
  have hbaseForm : 0 ≤ probe ⬝ᵥ (base *ᵥ probe) := by
    have hraw := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hbase).2 probe
    simpa only [star_trivial] using hraw
  have hreadSq :
      (nullProbe ⬝ᵥ probe) * (probe ⬝ᵥ nullProbe)
        = (probe ⬝ᵥ nullProbe) ^ 2 := by
    rw [dotProduct_comm nullProbe probe]
    ring
  rw [hreadSq]
  by_contra hnotPos
  have hsumNonpos := not_lt.mp hnotPos
  have hbaseZero : probe ⬝ᵥ (base *ᵥ probe) = 0 := by
    nlinarith [sq_nonneg (probe ⬝ᵥ nullProbe)]
  have hreadZero : probe ⬝ᵥ nullProbe = 0 := by
    nlinarith [sq_nonneg (probe ⬝ᵥ nullProbe)]
  have hprobeKernel : base *ᵥ probe = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_zero hbase hbaseZero
  obtain ⟨coefficient, hprobe⟩ := hkernelLine probe hprobeKernel
  have hcoefficientZero : coefficient = 0 := by
    rw [hprobe, smul_dotProduct, smul_eq_mul, hnullUnit, mul_one] at hreadZero
    exact hreadZero
  apply hprobeNe
  rw [hprobe, hcoefficientZero, zero_smul]

/-- **PSD PLUS A SIMPLE UNIT NULL HAS A POSITIVE TRANSVERSE FLOOR.**

The floor is the smallest Rayleigh value of `base + uuᵀ`.  On the hyperplane
orthogonal to `u`, the added rank-one form vanishes, leaving exactly `base`. -/
theorem exists_transverseFloor_of_posSemidef_of_kernelIsLine
    {size : ℕ} [Nonempty (Fin size)]
    {base : Matrix (Fin size) (Fin size) ℝ}
    {nullProbe : Fin size → ℝ}
    (hbase : base.PosSemidef)
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hkernelLine : KernelIsLine base nullProbe) :
    ∃ floor : ℝ, 0 < floor ∧ ∀ probe : Fin size → ℝ,
      probe ⬝ᵥ nullProbe = 0 →
        floor * (probe ⬝ᵥ probe) ≤ probe ⬝ᵥ (base *ᵥ probe) := by
  let augmented := base + atomMatrix nullProbe
  have haugmentedPos : augmented.PosDef :=
    posDef_add_nullAtom_of_posSemidef_of_kernelIsLine
      hbase hnullUnit hkernelLine
  let floor := lambdaMinMat augmented
  have hfloorPos : 0 < floor := lambdaMinMat_pos_of_posDef haugmentedPos
  refine ⟨floor, hfloorPos, fun probe horthogonal => ?_⟩
  have hrayleigh :=
    lambdaMinMat_mul_dotProduct_self_le augmented probe
  have haugmentedForm : probe ⬝ᵥ (augmented *ᵥ probe)
      = probe ⬝ᵥ (base *ᵥ probe) := by
    dsimp only [augmented]
    rw [Matrix.add_mulVec, dotProduct_add, atomMatrix_mulVec_eq_smul,
      dotProduct_smul, smul_eq_mul, dotProduct_comm nullProbe probe,
      horthogonal, zero_mul, add_zero]
  simpa only [floor, haugmentedForm] using hrayleigh

/-- **EVERY WEAK DOMINATOR OF A `(5,3)` TIE HAS A UNIT SIMPLE NULL AND A
POSITIVE TRANSVERSE FLOOR.**

The tie refuses strict domination, so the PSD triple gap has a nonzero kernel
vector.  Any fourth label gives a strictly positive four-set gap; adjoining
its atom therefore makes the triple gap positive definite and forces the old
kernel to be a line.  The preceding spectral theorem supplies the floor. -/
theorem exists_unitNull_transverseFloor_of_dominates_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (selected : Finset (Fin 5)) (hcard : selected.card = 3)
    (hdominates : Dominates design selected) :
    ∃ nullProbe : Fin 3 → ℝ, ∃ floor : ℝ,
      nullProbe ⬝ᵥ nullProbe = 1
      ∧ (subsetSum design selected - 1) *ᵥ nullProbe = 0
      ∧ KernelIsLine (subsetSum design selected - 1) nullProbe
      ∧ 0 < floor
      ∧ ∀ probe : Fin 3 → ℝ, probe ⬝ᵥ nullProbe = 0 →
          floor * (probe ⬝ᵥ probe)
            ≤ probe ⬝ᵥ ((subsetSum design selected - 1) *ᵥ probe) := by
  let base := subsetSum design selected - 1
  have hbaseSymmetric : baseᵀ = base :=
    transpose_subsetSum_sub_one design selected
  have hnotPosDef : ¬ base.PosDef := htie.2 selected hcard
  obtain ⟨rawNull, hrawNullNe, hrawNull⟩ :=
    exists_kernelVec_of_posSemidef_not_posDef
      hbaseSymmetric hdominates hnotPosDef
  obtain ⟨scale, _hscaleNe, hnull, hunit⟩ :=
    exists_unit_null_of_mulVec_eq_zero hrawNull hrawNullNe
  let nullProbe := scale • rawNull
  have hcomplCard : selectedᶜ.card = 2 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  have hcomplNonempty : selectedᶜ.Nonempty :=
    Finset.card_pos.mp (by omega : 0 < selectedᶜ.card)
  obtain ⟨outside, houtsideCompl⟩ := hcomplNonempty
  have houtside : outside ∉ selected := by
    simpa only [Finset.mem_compl] using houtsideCompl
  have hinsertCard : (insert outside selected).card = 4 := by
    rw [Finset.card_insert_of_notMem houtside, hcard]
  have hlift : (base + atomMatrix (design.atom outside)).PosDef := by
    rw [← insertGap_eq_gap_add_atomMatrix design houtside]
    exact posDef_fourSet_of_isTie_fiveThree design htie
      (insert outside selected) hinsertCard
  have hkernelLine : KernelIsLine base nullProbe :=
    kernelIsLine_of_posDef_add_atomMatrix hnull hunit hlift
  obtain ⟨floor, hfloorPos, hfloor⟩ :=
    exists_transverseFloor_of_posSemidef_of_kernelIsLine
      hdominates hunit hkernelLine
  exact ⟨nullProbe, floor, hunit, hnull, hkernelLine, hfloorPos, hfloor⟩

/-- **A REFUSED CORANK-ONE BLOCK HAS A QUADRATIC FROZEN-NULL FORM.**

`base` kills the unit vector `nullProbe` and has transverse floor `floor`.
The perturbation may spend at most `loss` of that floor.  If the perturbed
block is still not positive definite, the frozen-null form times the remaining
transverse rate, PLUS its own square, is bounded by the squared perturbation
image of the null vector.

This is the individual Taylor mechanism needed by the finite wedge.  It is a
direct consequence of `probe_coercivity_pinch`; the off-null coupling is
the perturbation. -/
theorem nullForm_mul_transverseRate_add_sq_le_image_of_not_posDef
    {size : ℕ} {base perturbation : Matrix (Fin size) (Fin size) ℝ}
    {nullProbe : Fin size → ℝ} {floor loss : ℝ}
    (hbaseSymmetric : baseᵀ = base)
    (hperturbationSymmetric : perturbationᵀ = perturbation)
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hnull : base *ᵥ nullProbe = 0)
    (hbaseFloor : ∀ probe : Fin size → ℝ,
      probe ⬝ᵥ nullProbe = 0 →
        floor * (probe ⬝ᵥ probe) ≤ probe ⬝ᵥ (base *ᵥ probe))
    (hperturbationLoss : ∀ probe : Fin size → ℝ,
      probe ⬝ᵥ nullProbe = 0 →
        -(loss * (probe ⬝ᵥ probe))
          ≤ probe ⬝ᵥ (perturbation *ᵥ probe))
    (hRatePos : 0 < floor - loss)
    (hRefused : ¬ (base + perturbation).PosDef) :
    (nullProbe ⬝ᵥ (perturbation *ᵥ nullProbe)) * (floor - loss)
        + (nullProbe ⬝ᵥ (perturbation *ᵥ nullProbe)) ^ 2
      ≤ (perturbation *ᵥ nullProbe) ⬝ᵥ
        (perturbation *ᵥ nullProbe) := by
  have hsumSymmetric : (base + perturbation)ᵀ = base + perturbation := by
    rw [Matrix.transpose_add, hbaseSymmetric, hperturbationSymmetric]
  have hsumCoercive : ∀ probe : Fin size → ℝ,
      probe ⬝ᵥ nullProbe = 0 →
        (floor - loss) * (probe ⬝ᵥ probe)
          ≤ probe ⬝ᵥ ((base + perturbation) *ᵥ probe) := by
    intro probe horthogonal
    have hbase := hbaseFloor probe horthogonal
    have hloss := hperturbationLoss probe horthogonal
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith
  have hpinch := probe_coercivity_pinch hsumSymmetric hnullUnit hRatePos
    hsumCoercive hRefused
  have hsumNull : (base + perturbation) *ᵥ nullProbe
      = perturbation *ᵥ nullProbe := by
    rw [Matrix.add_mulVec, hnull, zero_add]
  rw [hsumNull] at hpinch
  let image := perturbation *ᵥ nullProbe
  let reading := nullProbe ⬝ᵥ image
  have hresidual :
      (image - reading • nullProbe) ⬝ᵥ (image - reading • nullProbe)
        = image ⬝ᵥ image - reading ^ 2 := by
    dsimp only [reading]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hnullUnit]
    rw [dotProduct_comm image nullProbe]
    ring
  change reading * (floor - loss)
      ≤ (image - reading • nullProbe) ⬝ᵥ
        (image - reading • nullProbe) at hpinch
  rw [hresidual] at hpinch
  change reading * (floor - loss) + reading ^ 2 ≤ image ⬝ᵥ image
  linarith

/-- Frobenius consequence of the sharp refused-block quadratic bound. -/
theorem nullForm_mul_transverseRate_le_frobenius_of_not_posDef
    {size : ℕ} {base perturbation : Matrix (Fin size) (Fin size) ℝ}
    {nullProbe : Fin size → ℝ} {floor loss : ℝ}
    (hbaseSymmetric : baseᵀ = base)
    (hperturbationSymmetric : perturbationᵀ = perturbation)
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hnull : base *ᵥ nullProbe = 0)
    (hbaseFloor : ∀ probe : Fin size → ℝ,
      probe ⬝ᵥ nullProbe = 0 →
        floor * (probe ⬝ᵥ probe) ≤ probe ⬝ᵥ (base *ᵥ probe))
    (hperturbationLoss : ∀ probe : Fin size → ℝ,
      probe ⬝ᵥ nullProbe = 0 →
        -(loss * (probe ⬝ᵥ probe))
          ≤ probe ⬝ᵥ (perturbation *ᵥ probe))
    (hRatePos : 0 < floor - loss)
    (hRefused : ¬ (base + perturbation).PosDef) :
    (nullProbe ⬝ᵥ (perturbation *ᵥ nullProbe)) * (floor - loss)
      ≤ chartFrobeniusSquare perturbation := by
  have hsharp :=
    nullForm_mul_transverseRate_add_sq_le_image_of_not_posDef
      hbaseSymmetric hperturbationSymmetric hnullUnit hnull hbaseFloor
      hperturbationLoss hRatePos hRefused
  have himage :=
    mulVec_dotProduct_self_le_chartFrobeniusSquare perturbation nullProbe
  rw [hnullUnit, mul_one] at himage
  nlinarith [sq_nonneg (nullProbe ⬝ᵥ (perturbation *ᵥ nullProbe))]

/-- Division form of the refused-block quadratic Taylor bound. -/
theorem nullForm_le_frobenius_div_transverseRate_of_not_posDef
    {size : ℕ} {base perturbation : Matrix (Fin size) (Fin size) ℝ}
    {nullProbe : Fin size → ℝ} {floor loss : ℝ}
    (hbaseSymmetric : baseᵀ = base)
    (hperturbationSymmetric : perturbationᵀ = perturbation)
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hnull : base *ᵥ nullProbe = 0)
    (hbaseFloor : ∀ probe : Fin size → ℝ,
      probe ⬝ᵥ nullProbe = 0 →
        floor * (probe ⬝ᵥ probe) ≤ probe ⬝ᵥ (base *ᵥ probe))
    (hperturbationLoss : ∀ probe : Fin size → ℝ,
      probe ⬝ᵥ nullProbe = 0 →
        -(loss * (probe ⬝ᵥ probe))
          ≤ probe ⬝ᵥ (perturbation *ᵥ probe))
    (hRatePos : 0 < floor - loss)
    (hRefused : ¬ (base + perturbation).PosDef) :
    nullProbe ⬝ᵥ (perturbation *ᵥ nullProbe)
      ≤ chartFrobeniusSquare perturbation / (floor - loss) := by
  exact (le_div_iff₀ hRatePos).2
    (nullForm_mul_transverseRate_le_frobenius_of_not_posDef
      hbaseSymmetric hperturbationSymmetric hnullUnit hnull hbaseFloor
      hperturbationLoss hRatePos hRefused)

/-- **A POSITIVE BALANCE PRICES THE NORMAL COMPONENT OF EVERY AMBIENT
DISPLACEMENT.**

The normal component is the Euclidean orthogonal projection onto the active
generator span.  The right side is evaluated on the original ambient probe;
no assumption that the probe already lies in the span remains. -/
theorem exists_oneSided_coercivity_on_positiveBalanceNormalProjection
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (hactive : active.Nonempty)
    (vector : index → coord → ℝ) (multiplier : index → ℝ)
    (hMultiplierPos : ∀ i ∈ active, 0 < multiplier i)
    (hVectorBalance : ∑ i ∈ active, multiplier i • vector i = 0)
    (hNonzero : ∃ i ∈ active, vector i ≠ 0) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ probe : coord → ℝ,
      rate *
          ‖(positiveBalanceEuclideanSpan active vector).orthogonalProjectionOnto
            (WithLp.toLp 2 probe)‖
        ≤ active.sup' hactive (fun i => vector i ⬝ᵥ probe) := by
  let span := positiveBalanceEuclideanSpan active vector
  let row : index → span →L[ℝ] ℝ := fun i =>
    (innerSL ℝ (WithLp.toLp 2 (vector i) : EuclideanSpace ℝ coord)).comp
      span.subtypeL
  have hRowApply : ∀ i (projected : span),
      row i projected = vector i ⬝ᵥ projected.1.ofLp := by
    intro i projected
    simp [row, PiLp.inner_apply, dotProduct, mul_comm]
  have hBalance : ∀ projected : span,
      ∑ i ∈ active, multiplier i * row i projected = 0 := by
    intro projected
    have hdot := congrArg
      (fun candidate : coord → ℝ => candidate ⬝ᵥ projected.1.ofLp)
      hVectorBalance
    simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul,
      zero_dotProduct, hRowApply] using hdot
  have hCommonKernel : ∀ projected : span,
      (∀ i ∈ active, row i projected = 0) → projected = 0 := by
    intro projected hflat
    have hkills : ∀ candidate ∈ span,
        inner ℝ candidate projected.1 = 0 := by
      intro candidate hcandidate
      induction hcandidate using Submodule.span_induction with
      | mem generator hgenerator =>
          obtain ⟨i, hi, rfl⟩ := hgenerator
          simpa [row, PiLp.inner_apply, dotProduct, mul_comm] using hflat i hi
      | zero => simp
      | add left right _ _ hleft hright =>
          rw [inner_add_left, hleft, hright, add_zero]
      | smul scalar candidate _ hcandidate =>
          rw [real_inner_smul_left, hcandidate, mul_zero]
    apply Subtype.ext
    exact inner_self_eq_zero.mp (hkills projected.1 projected.2)
  have hspanNontrivial : Nontrivial span := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    obtain ⟨i, hi, hvector⟩ := hNonzero
    intro hbot
    have hmem : (WithLp.toLp 2 (vector i) : EuclideanSpace ℝ coord) ∈ span :=
      positiveBalanceEuclideanSpan_generator_mem active vector hi
    rw [hbot] at hmem
    apply hvector
    exact (WithLp.toLp_eq_zero (p := 2)).mp (by simpa using hmem)
  obtain ⟨rate, hrate, hcoercive⟩ :=
    exists_oneSided_coercivity_of_positive_balance
      active hactive row multiplier hMultiplierPos hBalance hCommonKernel
  refine ⟨rate, hrate, fun probe => ?_⟩
  let projected : span :=
    span.orthogonalProjectionOnto (WithLp.toLp 2 probe)
  have hbound := hcoercive projected
  refine hbound.trans ?_
  apply Finset.sup'_le
  intro i hi
  rw [hRowApply]
  exact (le_of_eq
    (positiveBalanceEuclideanSpan_dot_projection_eq active vector hi probe)).trans
      (Finset.le_sup' (fun j => vector j ⬝ᵥ probe) hi)

/-- **THE VECTOR-VALUED POSITIVE-BALANCE WEDGE.**

This is the direct semantic consumer missing from the scalar wedge.  It
chooses one coercivity rate from a strictly positive balanced vector family.
For any ambient displacement, the Taylor remainder is measured against the
norm of its orthogonal projection onto the active span.  Under the same two
smallness conditions as the scalar theorem, all finite refusals are
impossible. -/
theorem exists_normalProjection_wedgeRate_of_positiveBalance
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (hactive : active.Nonempty)
    (vector : index → coord → ℝ) (multiplier : index → ℝ)
    (hMultiplierPos : ∀ i ∈ active, 0 < multiplier i)
    (hMultiplierSum : ∑ i ∈ active, multiplier i = 1)
    (hVectorBalance : ∑ i ∈ active, multiplier i • vector i = 0)
    (hNonzero : ∃ i ∈ active, vector i ≠ 0) :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ (slope : index → ℝ) (probe : coord → ℝ)
        (smallWeight slopeCap remainder slopeMargin rateRatio : ℝ),
        slopeMargin ≤ ∑ i ∈ active, multiplier i * slope i →
        (∀ i ∈ active, -slope i ≤ slopeCap) →
        (∀ i ∈ active,
          vector i ⬝ᵥ probe + smallWeight * slope i
            ≤ remainder *
              (‖(positiveBalanceEuclideanSpan active vector).orthogonalProjectionOnto
                  (WithLp.toLp 2 probe)‖ + smallWeight) ^ 2) →
        0 < smallWeight → 0 ≤ remainder → 0 ≤ rateRatio →
        rate + 2 * slopeCap ≤ rate * rateRatio →
        2 * remainder *
            (‖(positiveBalanceEuclideanSpan active vector).orthogonalProjectionOnto
                (WithLp.toLp 2 probe)‖ + smallWeight) ≤ rate →
        remainder * (rateRatio + 1) ^ 2 * smallWeight < slopeMargin →
        False := by
  obtain ⟨rate, hrate, hcoercive⟩ :=
    exists_oneSided_coercivity_on_positiveBalanceNormalProjection
      active hactive vector multiplier hMultiplierPos hVectorBalance hNonzero
  refine ⟨rate, hrate, ?_⟩
  intro slope probe smallWeight slopeCap remainder slopeMargin rateRatio
    hSlopeAverage hSlopeCap hTaylor hWeightPos hRemainderNonneg
    hRateRatioNonneg hRateRatio hTaylorSmall hWeightSmall
  have hRowBalance :
      ∑ i ∈ active, multiplier i * (vector i ⬝ᵥ probe) = 0 := by
    calc
      ∑ i ∈ active, multiplier i * (vector i ⬝ᵥ probe)
          = (∑ i ∈ active, multiplier i • vector i) ⬝ᵥ probe := by
              rw [sum_dotProduct]
              apply Finset.sum_congr rfl
              intro i _
              rw [smul_dotProduct, smul_eq_mul]
      _ = 0 := by rw [hVectorBalance, zero_dotProduct]
  exact false_of_positiveBalance_oneSidedRate_quadraticRefusals
    active hactive multiplier (fun i => vector i ⬝ᵥ probe) slope
    ‖(positiveBalanceEuclideanSpan active vector).orthogonalProjectionOnto
      (WithLp.toLp 2 probe)‖
    smallWeight rate slopeCap remainder slopeMargin rateRatio
    (fun i hi => (hMultiplierPos i hi).le) hMultiplierSum hRowBalance
    hSlopeAverage hSlopeCap hTaylor (hcoercive probe) (norm_nonneg _)
    hWeightPos hrate hRemainderNonneg hRateRatioNonneg hRateRatio
    hTaylorSmall hWeightSmall

/-- **AMBIENT NORMAL COERCIVITY AT EVERY PRIMITIVE `(5,3)` TIE.**

At each tie every ambient chart displacement has a Euclidean normal component
whose norm is priced linearly by one of the eight active slopes. -/
theorem exists_positive_ambientNormal_coercivity_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5)) (multiplier : Fin 8 → ℝ)
      (tightRow : Fin 8 → Fin 5 → ℝ) (rate : ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
      ∧ (∀ active, 0 < multiplier active)
      ∧ 0 < rate
      ∧ ∀ probe : (Fin 5 × Fin 5 ⊕ Fin 5) → ℝ,
        rate *
            ‖(positiveBalanceEuclideanSpan (Finset.univ : Finset (Fin 8))
              (fun active => chartTangentRiesz (projectionOfDesign design)
                (tightRow active))).orthogonalProjectionOnto
                  (WithLp.toLp 2 probe)‖
          ≤ (Finset.univ : Finset (Fin 8)).sup' Finset.univ_nonempty
            (fun active => chartTangentRiesz (projectionOfDesign design)
              (tightRow active) ⬝ᵥ probe) := by
  obtain ⟨relabel, multiplier, tightRow, hstationary, hpositive⟩ :=
    exists_positive_finEight_stationary_fiveThree design htie hprimitive
  let vector := fun active =>
    chartTangentRiesz (projectionOfDesign design) (tightRow active)
  have hvectorBalance :
      ∑ active ∈ (Finset.univ : Finset (Fin 8)),
          multiplier active • vector active = 0 :=
    positiveBalanceSpan_weighted_sum_eq_zero
      (Finset.univ : Finset (Fin 8)) vector multiplier
      (fiveThree_positiveStationary_Riesz_balance hstationary)
  obtain ⟨rate, hrate, hcoercive⟩ :=
    exists_oneSided_coercivity_on_positiveBalanceNormalProjection
      (Finset.univ : Finset (Fin 8)) Finset.univ_nonempty vector multiplier
      (fun active _ => hpositive active) hvectorBalance
      ⟨0, Finset.mem_univ _, fiveThree_chartTangentRiesz_nonzero hstationary⟩
  exact ⟨relabel, multiplier, tightRow, rate, hstationary, hpositive,
    hrate, hcoercive⟩

/-- **THE FINITE-WEIGHT NORMAL WEDGE AT EVERY PRIMITIVE `(5,3)` TIE.**

All multiplier-selection, balance, nontriviality, scalar/vector-interface and
normal-coercivity obligations are discharged inside this theorem.  A future
finite-deflation consumer supplies only its eight weight slopes, the eight
individual quadratic Taylor refusals, and the displayed scalar smallness
bounds. -/
theorem exists_positive_normalProjection_wedgeRate_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5)) (multiplier : Fin 8 → ℝ)
      (tightRow : Fin 8 → Fin 5 → ℝ) (rate : ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
      ∧ (∀ active, 0 < multiplier active)
      ∧ 0 < rate
      ∧ ∀ (slope : Fin 8 → ℝ)
          (probe : (Fin 5 × Fin 5 ⊕ Fin 5) → ℝ)
          (smallWeight slopeCap remainder slopeMargin rateRatio : ℝ),
        slopeMargin ≤ ∑ active : Fin 8, multiplier active * slope active →
        (∀ active : Fin 8, -slope active ≤ slopeCap) →
        (∀ active : Fin 8,
          chartTangentRiesz (projectionOfDesign design) (tightRow active) ⬝ᵥ probe
              + smallWeight * slope active
            ≤ remainder *
              (‖(positiveBalanceEuclideanSpan (Finset.univ : Finset (Fin 8))
                (fun label => chartTangentRiesz (projectionOfDesign design)
                  (tightRow label))).orthogonalProjectionOnto
                    (WithLp.toLp 2 probe)‖ + smallWeight) ^ 2) →
        0 < smallWeight → 0 ≤ remainder → 0 ≤ rateRatio →
        rate + 2 * slopeCap ≤ rate * rateRatio →
        2 * remainder *
            (‖(positiveBalanceEuclideanSpan (Finset.univ : Finset (Fin 8))
              (fun label => chartTangentRiesz (projectionOfDesign design)
                (tightRow label))).orthogonalProjectionOnto
                  (WithLp.toLp 2 probe)‖ + smallWeight) ≤ rate →
        remainder * (rateRatio + 1) ^ 2 * smallWeight < slopeMargin →
        False := by
  obtain ⟨relabel, multiplier, tightRow, hstationary, hpositive⟩ :=
    exists_positive_finEight_stationary_fiveThree design htie hprimitive
  let vector := fun active =>
    chartTangentRiesz (projectionOfDesign design) (tightRow active)
  have hvectorBalance :
      ∑ active ∈ (Finset.univ : Finset (Fin 8)),
          multiplier active • vector active = 0 :=
    positiveBalanceSpan_weighted_sum_eq_zero
      (Finset.univ : Finset (Fin 8)) vector multiplier
      (fiveThree_positiveStationary_Riesz_balance hstationary)
  obtain ⟨rate, hrate, hkill⟩ :=
    exists_normalProjection_wedgeRate_of_positiveBalance
      (Finset.univ : Finset (Fin 8)) Finset.univ_nonempty vector multiplier
      (fun active _ => hpositive active) hstationary.activeWeight_sum_one
      hvectorBalance
      ⟨0, Finset.mem_univ _, fiveThree_chartTangentRiesz_nonzero hstationary⟩
  refine ⟨relabel, multiplier, tightRow, rate, hstationary, hpositive,
    hrate, ?_⟩
  intro slope probe smallWeight slopeCap remainder slopeMargin rateRatio
    hSlopeAverage hSlopeCap hTaylor hWeightPos hRemainderNonneg
    hRateRatioNonneg hRateRatio hTaylorSmall hWeightSmall
  exact hkill slope probe smallWeight slopeCap remainder slopeMargin rateRatio
    (by simpa using hSlopeAverage)
    (fun active _ => hSlopeCap active) (fun active _ => hTaylor active)
    hWeightPos hRemainderNonneg hRateRatioNonneg hRateRatio hTaylorSmall
    hWeightSmall

end

end Gtz
