/-
# The planar law in chart coordinates, and the icosahedral closed door

The planar frame law of `Gtz/Wave/PlanarFrameLaw.lean` lives in DESIGN
coordinates: the plane projector `axisPlaneProjector` is a three by three matrix
on the atom space, and the planar frame `planarFrame` is a three by three matrix.
The icosahedral witness of `Gtz/Wave/IcosahedralFakeCrux.lean` states its planar
clause in CHART coordinates, with the six by six `planeProjector` and the range
gap `planarRangeGap`. The two statements are about the same plane, but no lemma
connected them, so the closed door `closed_laws_do_not_exclude_negative_value`
did not certify the LANDED law.

This module repairs that, and it also removes the stress-free side hypothesis from the
crux form of the summed conic law. It has four parts.

## The transport

`planeProjector_mul_scaledAtomRows` is the exact correspondence: with
`V = scaledAtomRows design` the six by three matrix of the scaled atoms,

    planeProjector (chartPointOfDesign design) c * V = V * axisPlaneProjector design c.

The proof is Parseval (`VᵀV = 1`) and the identity
`chartCol (chartPointOfDesign design) c = V *ᵥ (V c)`.
`cornerPaddedWeightRaw_eq_planarPaddedWeight` is the second half of the
correspondence: the padded weight of the design module and the padded weight of
the chart module are the SAME number, with no factor between them, because
`P_ec² = t_e t_c (g_e ⬝ g_c)²` and `P_cc = t_c l_c`.

## The strict trace certificate

A positive semidefinite matrix has a nonnegative trace against `BᵀB`. So a
negative trace forbids positive semidefiniteness
(`not_posSemidef_of_trace_certificate`). With `B` the plane projector the trace
of the planar gap is closed:

    (Π (F₂ − λ Π)).trace = Σ_i ν_i t_i |p_i|² − 2 λ,

because `Π` is a rank two idempotent and each planar atom is fixed by it
(`trace_axisPlaneProjector_mul_planarFrame_sub`). A frame whose weighted planar
mass falls below `2 λ` is therefore never above `λ Π`
(`not_posSemidef_planarFrame_sub_of_mass_lt`).

## The icosahedral closed door with the landed law

At the icosahedral point every atom has `|g_c|² = 3`, every pair has
`(g_c ⬝ g_e)² = 9/5`, and every planar atom has `|p_i|² = 12/5`. The padded
weight is `1/5` at the level `v*`, so the planar mass is `(2/5) Σ ν` and the
padded level is `(1/5) Σ ν`. The trace is `(2/5) Σ ν − 2 λ`, negative exactly
when `λ` is above the padded level. So the LANDED planar frame law holds at the
witness for EVERY `ν`, with no positivity hypothesis
(`ico_planarFrame_not_posSemidef`), and
`icosahedral_closed_laws_landed` restates the closed door with the landed law
in place of the chart analogue.

## The summed conic at a crux

`Gtz.SixThreeCrux.summedConic_posSemidef` of `Gtz/Wave/SummedConicPositive.lean`
takes `IsStressFreeDesign` as a hypothesis, and its only producer in the tree
runs through `IsTie`, which a crux never satisfies. But
`Gtz.stress_eq_zero_of_chartObjective_neg` produces stress-freeness from a
strictly negative chart value alone, and that is a crux field. So
`SixThreeCrux.isStressFreeDesign` is a crux-side producer, and
`SixThreeCrux.summedConic_posSemidef_of_crux` carries no side hypothesis.
-/
import Gtz.Wave.PlanarClosedLaws
import Gtz.Wave.SummedConicPositive
import Gtz.Quantitative.DeformationAndCurvature

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ### The strict trace certificate -/

/-- The trace of `Bᵀ B M` is the sum of the quadratic forms of `M` at the rows of `B`. -/
theorem trace_transpose_mul_mul_eq_sum_rows {size : Type*} [Fintype size] [DecidableEq size]
    (form probe : Matrix size size ℝ) :
    (probeᵀ * probe * form).trace = ∑ rowIndex, probe rowIndex ⬝ᵥ (form *ᵥ probe rowIndex) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun rowIndex _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun first _ => Finset.sum_congr rfl fun second _ => ?_
  ring

/-- **A STRICT TRACE CERTIFICATE FORBIDS POSITIVE SEMIDEFINITENESS.** If the trace of
`Bᵀ B M` is negative, then `M` is not positive semidefinite, because that trace is the
sum of the quadratic forms of `M` at the rows of `B`, and each of them is nonnegative. -/
theorem not_posSemidef_of_trace_certificate {size : Type*} [Fintype size] [DecidableEq size]
    (form probe : Matrix size size ℝ) (htrace : (probeᵀ * probe * form).trace < 0) :
    ¬ form.PosSemidef := by
  intro hform
  rw [trace_transpose_mul_mul_eq_sum_rows] at htrace
  have hnonneg : ∀ rowIndex, 0 ≤ probe rowIndex ⬝ᵥ (form *ᵥ probe rowIndex) := by
    intro rowIndex
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hform).2 (probe rowIndex)
  exact absurd (Finset.sum_nonneg fun rowIndex _ => hnonneg rowIndex) (not_le.mpr htrace)

/-! ### The trace of the planar gap -/

/-- The trace of the plane projector is two. -/
theorem axisPlaneProjector_trace (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) :
    (axisPlaneProjector design axisIndex).trace = 2 := by
  rw [axisPlaneProjector, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, trace_atomMatrix,
    leverageOf_eq_dotProduct, smul_eq_mul]
  field_simp
  norm_num

/-- The trace of the plane projector against the planar frame is the weighted planar mass. -/
theorem trace_axisPlaneProjector_mul_planarFrame (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ) :
    (axisPlaneProjector design axisIndex * planarFrame design axisIndex nu).trace
      = ∑ index : Fin 5, nu index * design.weight (axisIndex.succAbove index)
          * (planarAtom design axisIndex index ⬝ᵥ planarAtom design axisIndex index) := by
  rw [planarFrame, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_atomMatrix, smul_eq_mul,
    axisPlaneProjector_mulVec_of_planar design axisIndex
      (axis_dotProduct_planarAtom design axisIndex haxis index)]

/-- **THE CLOSED TRACE OF THE PLANAR GAP.** The trace of the plane projector against the
planar frame minus its level is the weighted planar mass minus twice the level. -/
theorem trace_axisPlaneProjector_mul_planarFrame_sub (design : WeightedDesign 6 3)
    (axisIndex : Fin 6) (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (nu : Fin 5 → ℝ) (lam : ℝ) :
    (axisPlaneProjector design axisIndex
        * (planarFrame design axisIndex nu - lam • axisPlaneProjector design axisIndex)).trace
      = (∑ index : Fin 5, nu index * design.weight (axisIndex.succAbove index)
          * (planarAtom design axisIndex index ⬝ᵥ planarAtom design axisIndex index)) - 2 * lam := by
  rw [Matrix.mul_sub, Matrix.trace_sub, trace_axisPlaneProjector_mul_planarFrame _ _ haxis,
    Matrix.mul_smul, Matrix.trace_smul,
    axisPlaneProjector_mul_self design axisIndex haxis, axisPlaneProjector_trace _ _ haxis,
    smul_eq_mul]
  ring

/-- **THE MASS LAW.** A planar frame whose weighted planar mass is below twice the level
is not above the level times the plane projector. -/
theorem not_posSemidef_planarFrame_sub_of_mass_lt (design : WeightedDesign 6 3)
    (axisIndex : Fin 6) (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (nu : Fin 5 → ℝ) (lam : ℝ)
    (hmass : (∑ index : Fin 5, nu index * design.weight (axisIndex.succAbove index)
        * (planarAtom design axisIndex index ⬝ᵥ planarAtom design axisIndex index)) < 2 * lam) :
    ¬ (planarFrame design axisIndex nu - lam • axisPlaneProjector design axisIndex).PosSemidef := by
  refine not_posSemidef_of_trace_certificate _ (axisPlaneProjector design axisIndex) ?_
  rw [axisPlaneProjector_transpose, axisPlaneProjector_mul_self design axisIndex haxis,
    trace_axisPlaneProjector_mul_planarFrame_sub _ _ haxis]
  linarith

/-! ### The transport between the chart plane and the design plane -/

/-- The chart column at an atom is the scaled frame applied to that atom's row. -/
theorem chartCol_chartPointOfDesign (design : WeightedDesign 6 3) (axisIndex : Fin 6) :
    chartCol (chartPointOfDesign design) axisIndex
      = scaledAtomRows design *ᵥ scaledAtomRows design axisIndex := by
  funext rowIndex
  simp only [chartCol, chartPointOfDesign, projectionOfDesign, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct]

/-- The outer square of a row of the scaled frame is the weighted atom matrix. -/
theorem atomMatrix_scaledAtomRows_row (design : WeightedDesign 6 3) (axisIndex : Fin 6) :
    atomMatrix (scaledAtomRows design axisIndex)
      = design.weight axisIndex • atomMatrix (design.atom axisIndex) := by
  rw [scaledAtomRows_row, atomMatrix_smul, Real.sq_sqrt (design.weight_pos axisIndex).le]

/-- **THE TRANSPORT OF THE PLANE PROJECTOR.** The six by six plane projector of the chart
and the three by three plane projector of the design are the same operator, read through
the scaled frame `V`. -/
theorem planeProjector_mul_scaledAtomRows (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) :
    planeProjector (chartPointOfDesign design) axisIndex * scaledAtomRows design
      = scaledAtomRows design * axisPlaneProjector design axisIndex := by
  have hweight : design.weight axisIndex ≠ 0 := (design.weight_pos axisIndex).ne'
  have hchart : (chartPointOfDesign design).chart axisIndex axisIndex
      = design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex) := by
    show projectionOfDesign design axisIndex axisIndex = _
    rw [projectionOfDesign_apply, Real.mul_self_sqrt (design.weight_pos axisIndex).le]
  have hframe : (chartPointOfDesign design).chart * scaledAtomRows design
      = scaledAtomRows design := by
    show projectionOfDesign design * scaledAtomRows design = _
    rw [projectionOfDesign, Matrix.mul_assoc, transpose_mul_scaledAtomRows, Matrix.mul_one]
  have houter : Matrix.vecMulVec (chartCol (chartPointOfDesign design) axisIndex)
        (chartCol (chartPointOfDesign design) axisIndex) * scaledAtomRows design
      = scaledAtomRows design
        * (design.weight axisIndex • atomMatrix (design.atom axisIndex)) := by
    rw [chartCol_chartPointOfDesign, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, transpose_mul_scaledAtomRows, Matrix.one_mulVec,
      ← atomMatrix_scaledAtomRows_row, atomMatrix, Matrix.mul_vecMulVec]
  rw [planeProjector, Matrix.sub_mul, Matrix.smul_mul, hframe, houter, hchart,
    axisPlaneProjector, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_smul,
    Matrix.mul_smul]
  congr 2
  field_simp

/-- **THE TWO PADDED WEIGHTS AGREE.** The padded weight of the design module and the padded
weight of the chart module are the same number, with no factor between them. -/
theorem cornerPaddedWeightRaw_eq_planarPaddedWeight (design : WeightedDesign 6 3)
    (axisIndex : Fin 6) (value : ℝ) (index : Fin 5) :
    cornerPaddedWeightRaw design axisIndex value index
      = planarPaddedWeight (chartPointOfDesign design) axisIndex
          (axisIndex.succAbove index) value := by
  have hweight : design.weight axisIndex ≠ 0 := (design.weight_pos axisIndex).ne'
  have hcc : (chartPointOfDesign design).chart axisIndex axisIndex
      = design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex) := by
    show projectionOfDesign design axisIndex axisIndex = _
    rw [projectionOfDesign_apply, Real.mul_self_sqrt (design.weight_pos axisIndex).le]
  have hec : (chartPointOfDesign design).chart (axisIndex.succAbove index) axisIndex ^ 2
      = design.weight (axisIndex.succAbove index) * design.weight axisIndex
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove index)) ^ 2 := by
    show projectionOfDesign design (axisIndex.succAbove index) axisIndex ^ 2 = _
    rw [projectionOfDesign_apply, dotProduct_comm, mul_pow, mul_pow,
      Real.sq_sqrt (design.weight_pos _).le, Real.sq_sqrt (design.weight_pos axisIndex).le]
  have key : ∀ mass base lever cosine shift : ℝ, base ≠ 0 →
      2 * mass * cosine ^ 2 * ((base + shift) / (lever * (base * lever - base - shift)))
        = 2 * (base + shift) * (mass * base * cosine ^ 2)
            / (base * lever * (base * lever - base - shift)) := by
    intro mass base lever cosine shift hbase
    by_cases hden : lever * (base * lever - base - shift) = 0
    · have hzero : base * lever * (base * lever - base - shift) = 0 := by
        rw [show base * lever * (base * lever - base - shift)
          = base * (lever * (base * lever - base - shift)) by ring, hden, mul_zero]
      rw [hden, hzero, div_zero, div_zero, mul_zero]
    · have hne : base * lever * (base * lever - base - shift) ≠ 0 := by
        rw [show base * lever * (base * lever - base - shift)
          = base * (lever * (base * lever - base - shift)) by ring]
        exact mul_ne_zero hbase hden
      field_simp
  rw [cornerPaddedWeightRaw, cornerFactor, cornerEntry, planarPaddedWeight, hcc, hec,
    key _ _ _ _ _ hweight]
  rfl

/-- **THE PLANAR FRAME FORM AT A PLANAR PROBE.** The projections drop out: on the plane the
planar frame reads the plain atoms.

No consumer at this time. The icosahedral clause below reads the planar frame through
`cornerPaddedWeightRaw_eq_planarPaddedWeight` and not through this identity. -/
theorem planarFrame_quadForm_eq (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) {probe : Fin 3 → ℝ} (hprobe : design.atom axisIndex ⬝ᵥ probe = 0) :
    probe ⬝ᵥ (planarFrame design axisIndex nu *ᵥ probe)
      = ∑ index : Fin 5, nu index * design.weight (axisIndex.succAbove index)
          * (design.atom (axisIndex.succAbove index) ⬝ᵥ probe) ^ 2 := by
  rw [planarFrame, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_atomMatrix_mulVec]
  congr 2
  rw [planarAtom, dotProduct_comm, dotProduct_planeProject, hprobe, zero_mul, zero_div, sub_zero,
    dotProduct_comm]

/-! ### The landed planar law at the icosahedral witness -/

variable {design : WeightedDesign 6 3}

/-- Every design over the icosahedral point has the uniform weight. -/
theorem ico_design_weight (hdesign : chartPointOfDesign design = icoPoint) (atomIndex : Fin 6) :
    design.weight atomIndex = 1 / 6 := by
  have hpoint : design.weight atomIndex = icoPoint.weight atomIndex :=
    congrArg (fun point : ChartPoint 6 3 => point.weight atomIndex) hdesign
  simpa [icoWeight] using hpoint

/-- Every design over the icosahedral point has leverage three at every atom. -/
theorem ico_design_leverage (hdesign : chartPointOfDesign design = icoPoint) (atomIndex : Fin 6) :
    design.atom atomIndex ⬝ᵥ design.atom atomIndex = 3 := by
  have hpoint := congrArg (fun point : ChartPoint 6 3 => point.chart atomIndex atomIndex) hdesign
  simp only [icoPoint_chart, icoChart_diag] at hpoint
  rw [show (chartPointOfDesign design).chart atomIndex atomIndex
    = projectionOfDesign design atomIndex atomIndex from rfl, projectionOfDesign_apply,
    Real.mul_self_sqrt (design.weight_pos atomIndex).le,
    ico_design_weight hdesign atomIndex] at hpoint
  linarith

/-- Every design over the icosahedral point has squared cosine `9/5` at every pair. -/
theorem ico_design_cosine_sq (hdesign : chartPointOfDesign design = icoPoint)
    {left right : Fin 6} (hne : left ≠ right) :
    (design.atom left ⬝ᵥ design.atom right) ^ 2 = 9 / 5 := by
  have hpoint := congrArg (fun point : ChartPoint 6 3 => point.chart left right) hdesign
  simp only [icoPoint_chart] at hpoint
  rw [show (chartPointOfDesign design).chart left right
    = projectionOfDesign design left right from rfl, projectionOfDesign_apply,
    ico_design_weight hdesign left, ico_design_weight hdesign right] at hpoint
  have hroot : Real.sqrt (1 / 6 : ℝ) * Real.sqrt (1 / 6 : ℝ) = 1 / 6 :=
    Real.mul_self_sqrt (by norm_num)
  rw [hroot] at hpoint
  have hsq := icoChart_sq_eq hne
  rw [← hpoint] at hsq
  nlinarith [hsq]

/-- Every planar atom of a design over the icosahedral point has squared norm `12/5`. -/
theorem ico_planarAtom_sq (hdesign : chartPointOfDesign design = icoPoint) (axisIndex : Fin 6)
    (index : Fin 5) :
    planarAtom design axisIndex index ⬝ᵥ planarAtom design axisIndex index = 12 / 5 := by
  have haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0 := by
    rw [ico_design_leverage hdesign axisIndex]
    norm_num
  rw [planarAtom, planeProject_dotProduct_planeProject _ _ _ haxis,
    ico_design_leverage hdesign (axisIndex.succAbove index), ico_design_leverage hdesign axisIndex,
    ← sq, ico_design_cosine_sq hdesign (Fin.succAbove_ne axisIndex index).symm]
  norm_num

/-- Every padded weight of a design over the icosahedral point is `1/5` at the level. -/
theorem ico_cornerPaddedWeightRaw (hdesign : chartPointOfDesign design = icoPoint)
    (axisIndex : Fin 6) (index : Fin 5) :
    cornerPaddedWeightRaw design axisIndex icoValue index = 1 / 5 := by
  rw [cornerPaddedWeightRaw_eq_planarPaddedWeight, hdesign,
    ico_planarPaddedWeight (Fin.succAbove_ne axisIndex index)]

/-- **THE LANDED PLANAR FRAME LAW AT THE WITNESS.** At the icosahedral point, for every
design over it, every axis, every weight vector, and every level above the padded level,
the planar frame minus that level times the plane projector is not positive semidefinite.
The weight vector needs no positivity, so this is stronger than the crux law of
`Gtz.SixThreeCrux.planarFrame_not_posSemidef`. -/
theorem ico_planarFrame_not_posSemidef (hdesign : chartPointOfDesign design = icoPoint)
    (axisIndex : Fin 6) (nu : Fin 5 → ℝ) {lam : ℝ}
    (hgap : planarLevel design axisIndex nu icoValue < lam) :
    ¬ (planarFrame design axisIndex nu
        - lam • axisPlaneProjector design axisIndex).PosSemidef := by
  have haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0 := by
    rw [ico_design_leverage hdesign axisIndex]
    norm_num
  refine not_posSemidef_planarFrame_sub_of_mass_lt design axisIndex haxis nu lam ?_
  have hmass : (∑ index : Fin 5, nu index * design.weight (axisIndex.succAbove index)
      * (planarAtom design axisIndex index ⬝ᵥ planarAtom design axisIndex index))
      = 2 * planarLevel design axisIndex nu icoValue := by
    rw [planarLevel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun index _ => ?_
    rw [ico_planarAtom_sq hdesign axisIndex index,
      ico_design_weight hdesign (axisIndex.succAbove index),
      ico_cornerPaddedWeightRaw hdesign axisIndex index]
    ring
  rw [hmass]
  linarith

/-! ### The closed door with the landed laws -/

/-- **THE CLOSED DOOR, WITH THE LANDED LAWS.** There is a chart point of size six and rank
three and a negative level at which the strict floor, the heavy law, the corner slack law,
the pair averaging bound, the LANDED five-atom frame law of
`Gtz/Wave/FiveAtomFrameLaw.lean`, and the LANDED planar frame law of
`Gtz/Wave/PlanarFrameLaw.lean` all hold, while the chart objective is strictly above the
level. Every clause is the statement that the landed law proves at a crux, so no
combination of those laws excludes a negative level. -/
theorem icosahedral_closed_laws_landed :
    ∃ (point : ChartPoint 6 3) (value : ℝ),
      value < 0
        ∧ (∀ atomIndex, 0 < point.weight atomIndex + value)
        ∧ (∀ atomIndex, point.weight atomIndex < point.chart atomIndex atomIndex)
        ∧ (∀ atomIndex,
            (point.chart atomIndex atomIndex - point.weight atomIndex - value)
                * (point.weight atomIndex - 5 * value)
              ≤ 2 * (point.weight atomIndex + value) * (1 - point.chart atomIndex atomIndex))
        ∧ (∀ left right, left ≠ right → outsideMinorSum point value left right ≤ 0)
        ∧ (∃ design : WeightedDesign 6 3, chartPointOfDesign design = point)
        ∧ (∀ design : WeightedDesign 6 3, chartPointOfDesign design = point →
            ∀ (dropIndex : Fin 6) (nu : Fin 6 → ℝ), (∀ atomIndex, 0 ≤ nu atomIndex) →
              nu dropIndex = 0 →
              ¬ (fiveFrame design nu
                  - fiveFrameLevel design nu value • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
        ∧ (∀ design : WeightedDesign 6 3, chartPointOfDesign design = point →
            ∀ (axisIndex : Fin 6) (nu : Fin 5 → ℝ), (∀ index, 0 < nu index) →
              ∀ lam : ℝ, planarLevel design axisIndex nu value < lam →
                ¬ (planarFrame design axisIndex nu
                    - lam • axisPlaneProjector design axisIndex).PosSemidef)
        ∧ value < chartObjective point :=
  ⟨icoPoint, icoValue, icoValue_neg, ico_floor, ico_heavy, ico_corner_slack,
    fun _ _ hne => ico_outsideMinorSum_nonpos hne, ico_exists_design,
    fun design hdesign dropIndex nu hnu hdrop =>
      ico_fiveFrame_not_posDef design hdesign dropIndex nu hnu hdrop,
    fun _ hdesign axisIndex nu _ _ hgap => ico_planarFrame_not_posSemidef hdesign axisIndex nu hgap,
    icoValue_lt_chartObjective⟩

/-! ### The summed conic of a crux, with no stress-free hypothesis -/

/-- **A CRUX DESIGN IS STRESS-FREE.** Only the strictly negative chart value is used:
a nonzero stress puts a dominating triple at the design
(`Gtz.stress_eq_zero_of_chartObjective_neg`), which a negative chart value forbids. -/
theorem SixThreeCrux.isStressFreeDesign (crux : SixThreeCrux) :
    IsStressFreeDesign crux.design :=
  fun stress hstress =>
    stress_eq_zero_of_chartObjective_neg crux.design crux.hasNegativeChartValue stress hstress

/-- **THE SUMMED CONIC OF A CRUX IS POSITIVE SEMIDEFINITE, WITH NO SIDE HYPOTHESIS.**
The stress-free hypothesis of `Gtz.SixThreeCrux.summedConic_posSemidef` has a crux-side
producer, so the law at a crux is unconditional. -/
theorem SixThreeCrux.summedConic_posSemidef_of_crux (crux : SixThreeCrux)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic crux.design conic) :
    conic.PosSemidef :=
  crux.summedConic_posSemidef crux.isStressFreeDesign conic hconic

/-- **A CRUX CARRIES A POSITIVE SEMIDEFINITE SUMMED CONIC OF TRACE ONE.** -/
theorem SixThreeCrux.exists_posSemidef_summedConic (crux : SixThreeCrux) :
    ∃ conic : Matrix (Fin 3) (Fin 3) ℝ,
      IsSummedConic crux.design conic ∧ conic.PosSemidef ∧ Matrix.trace conic = 1 := by
  obtain ⟨conic, hconic⟩ := exists_summedConic_of_stressFree crux.design crux.isStressFreeDesign
  exact ⟨conic, hconic, crux.summedConic_posSemidef_of_crux conic hconic,
    trace_summedConic crux.design conic hconic⟩

end Gtz
