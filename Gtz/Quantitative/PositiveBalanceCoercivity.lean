/-
# One-sided coercivity from a strictly positive balance

For finitely many continuous linear functionals, a strictly positive
annihilating multiplier makes their maximum nonnegative.  If their common
kernel is trivial, that maximum is strictly positive on the unit sphere.
Finite-dimensional compactness therefore upgrades the qualitative Farkas
alternative to a linear norm bound.

This is the abstract normal-space estimate used by a finite-weight
sensitivity argument: after restricting the active derivatives to a normal
subspace, injectivity of the derivative family and a positive balanced
multiplier force some active derivative to rise at a rate proportional to the
normal displacement.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Finset

noncomputable section

/-- **ONE-SIDED COERCIVITY FROM A POSITIVE BALANCE.**

Let `row i` be finitely many continuous linear functionals on a nontrivial
finite-dimensional real normed space.  Suppose strictly positive multipliers
annihilate their weighted sum, and the rows have trivial common kernel.  Then
their pointwise maximum dominates the ambient norm by a strictly positive
constant.

The conclusion is deliberately one-sided.  The positive balance converts the
usual absolute-value singular floor into a firing statement: no nonzero
direction can make every active row nonpositive. -/
theorem exists_oneSided_coercivity_of_positive_balance
    {index E : Type*} [DecidableEq index]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E]
    (active : Finset index) (hactive : active.Nonempty)
    (row : index → E →L[ℝ] ℝ) (multiplier : index → ℝ)
    (hMultiplierPos : ∀ i ∈ active, 0 < multiplier i)
    (hBalance : ∀ v : E, ∑ i ∈ active, multiplier i * row i v = 0)
    (hCommonKernel : ∀ v : E, (∀ i ∈ active, row i v = 0) → v = 0) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ v : E,
      rate * ‖v‖ ≤ active.sup' hactive (fun i ↦ row i v) := by
  let firing : E → ℝ := fun v ↦ active.sup' hactive (fun i ↦ row i v)
  have hFiringContinuous : Continuous firing := by
    dsimp only [firing]
    exact Continuous.finset_sup'_apply hactive fun i _ ↦ (row i).continuous
  have hFiringPos : ∀ v ∈ Metric.sphere (0 : E) 1, 0 < firing v := by
    intro v hv
    by_contra hnotPos
    have hFiringNonpos : firing v ≤ 0 := not_lt.mp hnotPos
    have htermNonpos : ∀ i ∈ active, multiplier i * row i v ≤ 0 := by
      intro i hi
      have hrowLe : row i v ≤ firing v := by
        exact Finset.le_sup' (fun j ↦ row j v) hi
      exact mul_nonpos_of_nonneg_of_nonpos (hMultiplierPos i hi).le
        (hrowLe.trans hFiringNonpos)
    have htermZero : ∀ i ∈ active, multiplier i * row i v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos htermNonpos).mp (hBalance v)
    have hrowZero : ∀ i ∈ active, row i v = 0 := by
      intro i hi
      exact (mul_eq_zero.mp (htermZero i hi)).resolve_left
        (ne_of_gt (hMultiplierPos i hi))
    have hvZero : v = 0 := hCommonKernel v hrowZero
    have hvNorm : ‖v‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv
    rw [hvZero, norm_zero] at hvNorm
    norm_num at hvNorm
  have hSphereCompact : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hSphereNonempty : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨minimizer, hminimizerMem, hminimizer⟩ :=
    hSphereCompact.exists_isMinOn hSphereNonempty hFiringContinuous.continuousOn
  refine ⟨firing minimizer, hFiringPos minimizer hminimizerMem, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst v
    simp [firing]
  · have hvNormPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let unitVec : E := (‖v‖⁻¹ : ℝ) • v
    have hunitNorm : ‖unitVec‖ = 1 := by
      dsimp only [unitVec]
      exact norm_smul_inv_norm hv
    have hunitMem : unitVec ∈ Metric.sphere (0 : E) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hunitNorm
    have hminimumLe : firing minimizer ≤ firing unitVec :=
      isMinOn_iff.mp hminimizer unitVec hunitMem
    change firing minimizer ≤ active.sup' hactive (fun i ↦ row i unitVec) at hminimumLe
    rw [Finset.le_sup'_iff] at hminimumLe
    obtain ⟨chosen, hchosenMem, hchosen⟩ := hminimumLe
    have hchosenScaled : firing minimizer ≤ row chosen v / ‖v‖ := by
      simpa [unitVec, div_eq_mul_inv, mul_comm] using hchosen
    have hscaled : firing minimizer * ‖v‖ ≤ row chosen v :=
      (le_div_iff₀ hvNormPos).mp hchosenScaled
    exact hscaled.trans (Finset.le_sup' (fun i ↦ row i v) hchosenMem)

/-- **UNIFORM ONE-SIDED COERCIVITY ON A COMPACT FAMILY.**

Suppose the rows vary jointly continuously with a parameter in a nonempty
compact space.  If every parameter carries a strictly positive annihilating
balance and a trivial common kernel, then one coercivity rate works for every
parameter.

Continuity of the multipliers is not needed: they are used only to prove that
the continuous firing maximum is pointwise positive on the parameterized unit
sphere.  Compactness then makes that positivity uniform. -/
theorem exists_uniform_oneSided_coercivity_of_positive_balance
    {parameter index E : Type*} [TopologicalSpace parameter]
    [CompactSpace parameter] [Nonempty parameter] [DecidableEq index]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E]
    (active : Finset index) (hactive : active.Nonempty)
    (row : index → parameter → E →L[ℝ] ℝ)
    (multiplier : index → parameter → ℝ)
    (hRowContinuous : ∀ i ∈ active,
      Continuous fun point : parameter × E => row i point.1 point.2)
    (hMultiplierPos : ∀ p i, i ∈ active → 0 < multiplier i p)
    (hBalance : ∀ (p : parameter) (v : E),
      ∑ i ∈ active, multiplier i p * row i p v = 0)
    (hCommonKernel : ∀ (p : parameter) (v : E),
      (∀ i ∈ active, row i p v = 0) → v = 0) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ (p : parameter) (v : E),
      rate * ‖v‖ ≤ active.sup' hactive (fun i ↦ row i p v) := by
  let firing : parameter × E → ℝ := fun point ↦
    active.sup' hactive (fun i ↦ row i point.1 point.2)
  have hFiringContinuous : Continuous firing := by
    dsimp only [firing]
    exact Continuous.finset_sup'_apply hactive hRowContinuous
  let unitCarrier : Set (parameter × E) :=
    Set.univ ×ˢ Metric.sphere (0 : E) 1
  have hCarrierCompact : IsCompact unitCarrier := by
    dsimp only [unitCarrier]
    exact isCompact_univ.prod (isCompact_sphere 0 1)
  have hCarrierNonempty : unitCarrier.Nonempty := by
    let p : parameter := Classical.choice (inferInstance : Nonempty parameter)
    obtain ⟨v, hv⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    exact ⟨(p, v), Set.mem_prod.mpr ⟨Set.mem_univ p, hv⟩⟩
  have hFiringPos : ∀ point ∈ unitCarrier, 0 < firing point := by
    rintro ⟨p, v⟩ hpoint
    have hvSphere : v ∈ Metric.sphere (0 : E) 1 := (Set.mem_prod.mp hpoint).2
    by_contra hnotPos
    have hFiringNonpos : firing (p, v) ≤ 0 := not_lt.mp hnotPos
    have htermNonpos : ∀ i ∈ active, multiplier i p * row i p v ≤ 0 := by
      intro i hi
      have hrowLe : row i p v ≤ firing (p, v) := by
        exact Finset.le_sup' (fun j ↦ row j p v) hi
      exact mul_nonpos_of_nonneg_of_nonpos (hMultiplierPos p i hi).le
        (hrowLe.trans hFiringNonpos)
    have htermZero : ∀ i ∈ active, multiplier i p * row i p v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos htermNonpos).mp (hBalance p v)
    have hrowZero : ∀ i ∈ active, row i p v = 0 := by
      intro i hi
      exact (mul_eq_zero.mp (htermZero i hi)).resolve_left
        (ne_of_gt (hMultiplierPos p i hi))
    have hvZero : v = 0 := hCommonKernel p v hrowZero
    have hvNorm : ‖v‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hvSphere
    rw [hvZero, norm_zero] at hvNorm
    norm_num at hvNorm
  obtain ⟨minimizer, hminimizerMem, hminimizer⟩ :=
    hCarrierCompact.exists_isMinOn hCarrierNonempty hFiringContinuous.continuousOn
  refine ⟨firing minimizer, hFiringPos minimizer hminimizerMem, fun p v ↦ ?_⟩
  by_cases hv : v = 0
  · subst v
    simp [firing]
  · have hvNormPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let unitVec : E := (‖v‖⁻¹ : ℝ) • v
    have hunitNorm : ‖unitVec‖ = 1 := by
      dsimp only [unitVec]
      exact norm_smul_inv_norm hv
    have hunitMem : (p, unitVec) ∈ unitCarrier := by
      refine Set.mem_prod.mpr ⟨Set.mem_univ p, ?_⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hunitNorm
    have hminimumLe : firing minimizer ≤ firing (p, unitVec) :=
      isMinOn_iff.mp hminimizer (p, unitVec) hunitMem
    change firing minimizer ≤ active.sup' hactive (fun i ↦ row i p unitVec) at hminimumLe
    rw [Finset.le_sup'_iff] at hminimumLe
    obtain ⟨chosen, hchosenMem, hchosen⟩ := hminimumLe
    have hchosenScaled : firing minimizer ≤ row chosen p v / ‖v‖ := by
      simpa [unitVec, div_eq_mul_inv, mul_comm] using hchosen
    have hscaled : firing minimizer * ‖v‖ ≤ row chosen p v :=
      (le_div_iff₀ hvNormPos).mp hchosenScaled
    exact hscaled.trans (Finset.le_sup' (fun i ↦ row i p v) hchosenMem)

end

end Gtz
