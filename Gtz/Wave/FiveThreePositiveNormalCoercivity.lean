/-
# One-sided normal coercivity at every primitive five-three tie

A positive balance is coercive after restricting the active Riesz rows to
their own linear span. On that span the common kernel is automatically
trivial: a vector orthogonal to every generator is orthogonal to itself.
-/
import Gtz.Wave.FiveThreePositiveMultiplier
import Gtz.Quantitative.PositiveBalanceCoercivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- The span of the active vectors of a finite family. -/
def positiveBalanceSpan
    {index coord : Type*} [DecidableEq index]
    (active : Finset index) (vector : index → coord → ℝ) :
    Submodule ℝ (coord → ℝ) :=
  Submodule.span ℝ (vector '' (↑active : Set index))

/-- Dot product with one generator, restricted to the generator span. -/
def positiveBalanceSpanRow
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (vector : index → coord → ℝ) (i : index) :
    positiveBalanceSpan active vector →L[ℝ] ℝ := by
  let linear : positiveBalanceSpan active vector →ₗ[ℝ] ℝ :=
    { toFun := fun probe => vector i ⬝ᵥ probe.1
      map_add' := by
        intro left right
        change vector i ⬝ᵥ (left.1+right.1)
          = vector i ⬝ᵥ left.1+vector i ⬝ᵥ right.1
        rw [dotProduct_add]
      map_smul' := by
        intro scalar probe
        change vector i ⬝ᵥ (scalar•probe.1)
          = (RingHom.id ℝ) scalar • (vector i ⬝ᵥ probe.1)
        rw [dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
  exact ⟨linear, linear.continuous_of_finiteDimensional⟩

theorem positiveBalanceSpanRow_apply
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (vector : index → coord → ℝ)
    (i : index) (probe : positiveBalanceSpan active vector) :
    positiveBalanceSpanRow active vector i probe = vector i ⬝ᵥ probe.1 := rfl

/-- **A POSITIVELY BALANCED FINITE FAMILY IS ONE-SIDED COERCIVE ON ITS OWN
SPAN.** -/
theorem exists_oneSided_coercivity_on_positiveBalanceSpan
    {index coord : Type*} [DecidableEq index] [Fintype coord]
    (active : Finset index) (hactive : active.Nonempty)
    (vector : index → coord → ℝ) (multiplier : index → ℝ)
    (hMultiplierPos : ∀ i ∈ active, 0 < multiplier i)
    (hBalance : ∀ probe : positiveBalanceSpan active vector,
      ∑ i ∈ active, multiplier i * (vector i ⬝ᵥ probe.1) = 0)
    (hNonzero : ∃ i ∈ active, vector i ≠ 0) :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ probe : positiveBalanceSpan active vector,
        rate * ‖probe‖ ≤ active.sup' hactive
          (fun i => vector i ⬝ᵥ probe.1) := by
  let span := positiveBalanceSpan active vector
  have hspanNe : span ≠ ⊥ := by
    obtain ⟨i, hi, hvector⟩ := hNonzero
    intro hbot
    have hmem : vector i ∈ span := Submodule.subset_span ⟨i, hi, rfl⟩
    rw [hbot] at hmem
    exact hvector (by simpa using hmem)
  have : Nontrivial span := Submodule.nontrivial_iff_ne_bot.mpr hspanNe
  have hCommonKernel : ∀ probe : span,
      (∀ i ∈ active, positiveBalanceSpanRow active vector i probe = 0) →
        probe = 0 := by
    intro probe hflat
    have hkills : ∀ candidate ∈ span, candidate ⬝ᵥ probe.1 = 0 := by
      intro candidate hcandidate
      induction hcandidate using Submodule.span_induction with
      | mem generator hgenerator =>
          obtain ⟨i, hi, rfl⟩ := hgenerator
          exact hflat i hi
      | zero => exact zero_dotProduct _
      | add left right _ _ hleft hright =>
          rw [add_dotProduct, hleft, hright, add_zero]
      | smul scalar candidate _ hcandidate =>
          rw [smul_dotProduct, hcandidate, smul_eq_mul, mul_zero]
    apply Subtype.ext
    exact eq_zero_of_dotProduct_self_eq_zero_fintype (hkills probe.1 probe.2)
  obtain ⟨rate, hrate, hcoercive⟩ :=
    exists_oneSided_coercivity_of_positive_balance
      active hactive (positiveBalanceSpanRow active vector) multiplier
      hMultiplierPos hBalance hCommonKernel
  exact ⟨rate, hrate, fun probe => by
    simpa only [positiveBalanceSpanRow_apply] using hcoercive probe⟩

/-- Every explicit five-three Riesz family contains a nonzero row. -/
theorem fiveThree_chartTangentRiesz_nonzero
    {design : WeightedDesign 5 3} {relabel : Equiv.Perm (Fin 5)}
    {multiplier : Fin 8 → ℝ} {tightRow : Fin 8 → Fin 5 → ℝ}
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) multiplier tightRow) :
    chartTangentRiesz (projectionOfDesign design) (tightRow 0) ≠ 0 := by
  have hoff : relabel 2 ∉ relabeledFiveThreeActiveTriple relabel 0 := by
    simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple]
  have hrowZero : tightRow 0 (relabel 2) = 0 :=
    hstationary.tightDir_support 0 (Finset.mem_univ _) (relabel 2) hoff
  intro hzero
  have hcoord := congrFun hzero (Sum.inr (relabel 2))
  simp [chartTangentRiesz, hrowZero] at hcoord

/-- The positive stationary datum balances the Riesz rows against every probe
in their span. -/
theorem fiveThree_positiveStationary_Riesz_balance
    {design : WeightedDesign 5 3} {relabel : Equiv.Perm (Fin 5)}
    {multiplier : Fin 8 → ℝ} {tightRow : Fin 8 → Fin 5 → ℝ}
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) multiplier tightRow)
    (probe : positiveBalanceSpan (Finset.univ : Finset (Fin 8))
      (fun active => chartTangentRiesz (projectionOfDesign design)
        (tightRow active))) :
    ∑ active ∈ (Finset.univ : Finset (Fin 8)),
      multiplier active *
        (chartTangentRiesz (projectionOfDesign design) (tightRow active) ⬝ᵥ
          probe.1) = 0 := by
  let directionMatrix := chartOffBlockDirection (projectionOfDesign design)
    (Matrix.of fun row col => probe.1 (Sum.inl (row,col)))
  let directionWeight := chartCenteredWeight
    (fun label => probe.1 (Sum.inr label))
  have htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix directionWeight :=
    ⟨(isChartTangent_chartOffBlockDirection hstationary.isSymmetric
        hstationary.isIdempotent _).isSymmetric,
      (isChartTangent_chartOffBlockDirection hstationary.isSymmetric
        hstationary.isIdempotent _).rangeBlock_eq_zero,
      (isChartTangent_chartOffBlockDirection hstationary.isSymmetric
        hstationary.isIdempotent _).kernelBlock_eq_zero,
      sum_chartCenteredWeight_eq_zero _⟩
  have hbalanced : IsChartBalancedMultiplier (projectionOfDesign design)
      (Finset.univ : Finset (Fin 8)) multiplier tightRow :=
    (isChartBalancedMultiplier_iff hstationary.isSymmetric hstationary.isIdempotent
      (by norm_num : 0 < 5)
      hstationary.activeWeight_nonneg hstationary.activeWeight_sum_one
      hstationary.tightDir_unit).mpr
        ⟨hstationary.assembly_diagonal, hstationary.assembly_commutes⟩
  have hvanish := hbalanced.2.2 directionMatrix directionWeight htangent
  dsimp only [directionMatrix, directionWeight] at hvanish
  simp_rw [← sum_chartTangentRiesz_mul_eq_chartTangentSlope
    hstationary.isSymmetric (hstationary.tightDir_unit _ (Finset.mem_univ _))
      (by norm_num : 0 < 5) probe.1] at hvanish
  exact hvanish

/-- **POINTWISE NORMAL COERCIVITY AT EVERY PRIMITIVE `(5,3)` TIE.**

The normal space is the span of the eight chart Riesz rows of the positive
stationary datum. Some active first-order slope grows at least linearly with
the norm in that normal space. -/
theorem exists_positive_normal_coercivity_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5)) (multiplier : Fin 8 → ℝ)
      (tightRow : Fin 8 → Fin 5 → ℝ) (rate : ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
      ∧ (∀ active, 0 < multiplier active)
      ∧ 0 < rate
      ∧ ∀ probe : positiveBalanceSpan (Finset.univ : Finset (Fin 8))
          (fun active => chartTangentRiesz (projectionOfDesign design)
            (tightRow active)),
        rate * ‖probe‖ ≤ (Finset.univ : Finset (Fin 8)).sup'
          Finset.univ_nonempty
          (fun active => chartTangentRiesz (projectionOfDesign design)
            (tightRow active) ⬝ᵥ probe.1) := by
  obtain ⟨relabel, multiplier, tightRow, hstationary, hpositive⟩ :=
    exists_positive_finEight_stationary_fiveThree design htie hprimitive
  let vector := fun active =>
    chartTangentRiesz (projectionOfDesign design) (tightRow active)
  obtain ⟨rate, hrate, hcoercive⟩ :=
    exists_oneSided_coercivity_on_positiveBalanceSpan
      (Finset.univ : Finset (Fin 8)) Finset.univ_nonempty vector multiplier
      (fun active _ => hpositive active)
      (fiveThree_positiveStationary_Riesz_balance hstationary)
      ⟨0, Finset.mem_univ _, fiveThree_chartTangentRiesz_nonzero hstationary⟩
  exact ⟨relabel, multiplier, tightRow, rate, hstationary, hpositive,
    hrate, hcoercive⟩

end

end Gtz
