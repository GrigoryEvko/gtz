/-
# The drain of a pole: the algebra along the move that produces a pinned tie

`Gtz.exists_isTie_dominatorsPinnedAt_of_not_hasDominatingSubset` moves the weight of a long atom
(the pole) onto one sink atom at a fixed chart, and stops at the first covered weight. This
module records the exact algebra along that move.

* `Gtz.drainWeight` is the moved weight vector, with its three coordinate forms and positivity.
* `Gtz.drain_gapForm_le_of_pole_not_mem`: for a subset that misses the pole, the gap form at every
  time of the drain is at most the gap form of the start design. Every reading ratio is at most
  one. So a failure certificate of the start design transfers to every time of the drain
  (`Gtz.drain_gapForm_neg_of_pole_not_mem`, `Gtz.not_dominates_drain_of_probe`).
* `Gtz.drain_gapForm_of_pole_mem_of_sink_not_mem`: for a subset that holds the pole and misses
  the sink, the gap form is the start form of the other atoms plus `(1 - s)⁻¹` times the pole
  reading squared. The domination of such a subset is monotone along the drain
  (`Gtz.dominates_drain_mono`).

The chart-level threshold of a through-pole triple is the weight-free projection form in the
docstring of `Gtz.dominates_insert_iff_loewnerSlack`. Along the drain it reads: the triple
`{x, u, v}` dominates exactly when the pole weight is at most `s_x / (1 + T_uv)`, with `T_uv` the
tilt of the pole column against the deflated pair block. That form is not restated here.
-/
import Mathlib
import Gtz.Reduction.PinnedParallelPair

namespace Gtz

open Matrix

variable {m k : ℕ}

/-- The weights of `E` after the fraction `s` of the pole weight moves onto the sink. -/
noncomputable def drainWeight (E : WeightedDesign m k) (pole sink : Fin m) (s : ℝ) :
    Fin m → ℝ :=
  fun c => E.weight c + s * poleDrainDirection E pole sink c

theorem drainWeight_pole (E : WeightedDesign m k) {pole sink : Fin m} (hne : sink ≠ pole)
    (s : ℝ) : drainWeight E pole sink s pole = (1 - s) * E.weight pole := by
  simp [drainWeight, poleDrainDirection, Ne.symm hne]
  ring

theorem drainWeight_sink (E : WeightedDesign m k) {pole sink : Fin m} (hne : sink ≠ pole)
    (s : ℝ) : drainWeight E pole sink s sink = E.weight sink + s * E.weight pole := by
  simp [drainWeight, poleDrainDirection, hne]

theorem drainWeight_other (E : WeightedDesign m k) {pole sink c : Fin m} (hcPole : c ≠ pole)
    (hcSink : c ≠ sink) (s : ℝ) : drainWeight E pole sink s c = E.weight c := by
  simp [drainWeight, poleDrainDirection, hcPole, hcSink]

/-- The drained weights are positive for `0 ≤ s < 1`. -/
theorem drainWeight_pos (E : WeightedDesign m k) {pole sink : Fin m} (hne : sink ≠ pole)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (c : Fin m) : 0 < drainWeight E pole sink s c := by
  by_cases hcPole : c = pole
  · rw [hcPole, drainWeight_pole E hne]
    exact mul_pos (by linarith) (E.weight_pos pole)
  by_cases hcSink : c = sink
  · rw [hcSink, drainWeight_sink E hne]
    nlinarith [E.weight_pos sink, E.weight_pos pole]
  · rw [drainWeight_other E hcPole hcSink]
    exact E.weight_pos c

/-- The drained weights sum to one. -/
theorem drainWeight_sum (E : WeightedDesign m k) (pole sink : Fin m) (s : ℝ) :
    ∑ c, drainWeight E pole sink s c = 1 :=
  sum_add_smul_eq_one E _ (sum_poleDrainDirection E pole sink) s

/-- Along the drain every atom other than the pole keeps or gains weight. -/
theorem weight_le_drainWeight (E : WeightedDesign m k) {pole sink : Fin m} (hne : sink ≠ pole)
    {s : ℝ} (hs0 : 0 ≤ s) {c : Fin m} (hcPole : c ≠ pole) :
    E.weight c ≤ drainWeight E pole sink s c := by
  by_cases hcSink : c = sink
  · rw [hcSink, drainWeight_sink E hne]
    nlinarith [E.weight_pos pole]
  · rw [drainWeight_other E hcPole hcSink]

/-- **A SUBSET THAT MISSES THE POLE ONLY LOSES ALONG THE DRAIN.** Its gap form at every drain
time is at most its gap form at the start design, probe by probe. -/
theorem drain_gapForm_le_of_pole_not_mem (E : WeightedDesign m k) {pole sink : Fin m}
    (hne : sink ≠ pole) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {C : Finset (Fin m)}
    (hpole : pole ∉ C) (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((atomFamilySum (reweightAtoms E (drainWeight E pole sink s)) C - 1) *ᵥ probe)
      ≤ probe ⬝ᵥ ((atomFamilySum E.atom C - 1) *ᵥ probe) := by
  rw [gapForm_reweightAtoms E _ (drainWeight_pos E hne hs0 hs1), gapForm_eq]
  gcongr with c hc
  have hcPole : c ≠ pole := fun h => hpole (h ▸ hc)
  have hw := drainWeight_pos E hne hs0 hs1 c
  have hle := weight_le_drainWeight E hne hs0 hcPole
  have hratio : E.weight c / drainWeight E pole sink s c ≤ 1 := by
    rw [div_le_one hw]
    exact hle
  have hsq : 0 ≤ (E.atom c ⬝ᵥ probe) ^ 2 := sq_nonneg _
  nlinarith

/-- **A FAILURE CERTIFICATE TRANSFERS ALONG THE DRAIN.** A probe that shows the failure of a
subset missing the pole at the start design shows it at every drain time, with the same or a
larger deficit. -/
theorem drain_gapForm_neg_of_pole_not_mem (E : WeightedDesign m k) {pole sink : Fin m}
    (hne : sink ≠ pole) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {C : Finset (Fin m)}
    (hpole : pole ∉ C) {probe : Fin k → ℝ}
    (hfail : probe ⬝ᵥ ((subsetSum E C - 1) *ᵥ probe) < 0) :
    probe ⬝ᵥ ((atomFamilySum (reweightAtoms E (drainWeight E pole sink s)) C - 1) *ᵥ probe)
      < 0 :=
  lt_of_le_of_lt (drain_gapForm_le_of_pole_not_mem E hne hs0 hs1 hpole probe) hfail

/-- The certificate form of the transfer: the drained design does not dominate on `C`. -/
theorem not_dominates_drain_of_probe (E : WeightedDesign m k) {pole sink : Fin m}
    (hne : sink ≠ pole) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {C : Finset (Fin m)}
    (hpole : pole ∉ C) {probe : Fin k → ℝ}
    (hfail : probe ⬝ᵥ ((subsetSum E C - 1) *ᵥ probe) < 0) :
    ¬ Dominates (reweight E (drainWeight E pole sink s) (drainWeight_pos E hne hs0 hs1)
      (drainWeight_sum E pole sink s)) C := by
  intro hdom
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 probe
  rw [star_trivial] at hpsd
  have hneg := drain_gapForm_neg_of_pole_not_mem E hne hs0 hs1 hpole hfail
  exact absurd hpsd (not_le.mpr hneg)

/-- **THE CLOSED FORM OF A THROUGH-POLE SUBSET THAT MISSES THE SINK.** Along the drain the pole
reading is scaled by `(1 - s)⁻¹` and every other reading keeps its start value. -/
theorem drain_gapForm_of_pole_mem_of_sink_not_mem (E : WeightedDesign m k) {pole sink : Fin m}
    (hne : sink ≠ pole) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {C : Finset (Fin m)}
    (hpole : pole ∈ C) (hsink : sink ∉ C) (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((atomFamilySum (reweightAtoms E (drainWeight E pole sink s)) C - 1) *ᵥ probe)
      = (∑ c ∈ C.erase pole, (E.atom c ⬝ᵥ probe) ^ 2)
          + (1 - s)⁻¹ * (E.atom pole ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe := by
  rw [gapForm_reweightAtoms E _ (drainWeight_pos E hne hs0 hs1),
    ← Finset.add_sum_erase C _ hpole]
  have hpoleRatio : E.weight pole / drainWeight E pole sink s pole = (1 - s)⁻¹ := by
    rw [drainWeight_pole E hne]
    have hw := E.weight_pos pole
    have h1 : (1 - s) ≠ 0 := by linarith
    field_simp
  have hrest : ∑ c ∈ C.erase pole, E.weight c / drainWeight E pole sink s c
      * (E.atom c ⬝ᵥ probe) ^ 2 = ∑ c ∈ C.erase pole, (E.atom c ⬝ᵥ probe) ^ 2 := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcPole : c ≠ pole := Finset.ne_of_mem_erase hc
    have hcSink : c ≠ sink := fun h => hsink (h ▸ Finset.mem_of_mem_erase hc)
    rw [drainWeight_other E hcPole hcSink, div_self (E.weight_pos c).ne', one_mul]
  rw [hpoleRatio, hrest]
  ring

/-- **THROUGH-POLE DOMINATION IS MONOTONE ALONG THE DRAIN.** A subset that holds the pole and
misses the sink and dominates at one drain time dominates at every later time. -/
theorem dominates_drain_mono (E : WeightedDesign m k) {pole sink : Fin m} (hne : sink ≠ pole)
    {s₁ s₂ : ℝ} (hs0 : 0 ≤ s₁) (hle : s₁ ≤ s₂) (hs1 : s₂ < 1) {C : Finset (Fin m)}
    (hsink : sink ∉ C)
    (hdom : Dominates (reweight E (drainWeight E pole sink s₁)
      (drainWeight_pos E hne hs0 (lt_of_le_of_lt hle hs1)) (drainWeight_sum E pole sink s₁)) C) :
    Dominates (reweight E (drainWeight E pole sink s₂)
      (drainWeight_pos E hne (le_trans hs0 hle) hs1) (drainWeight_sum E pole sink s₂)) C := by
  refine dominates_reweight_of_le E C _ _ _ _ _ _ (fun c hc => ?_) hdom
  by_cases hcPole : c = pole
  · rw [hcPole, drainWeight_pole E hne, drainWeight_pole E hne]
    have := E.weight_pos pole
    nlinarith
  · have hcSink : c ≠ sink := fun h => hsink (h ▸ hc)
    rw [drainWeight_other E hcPole hcSink, drainWeight_other E hcPole hcSink]

/-! ## The entrance criterion at the first covered point -/

/-- A vector orthogonal to the kernel of a real symmetric matrix is in its range. -/
theorem exists_mulVec_eq_of_forall_ker (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.IsHermitian)
    (a : Fin k → ℝ) (ha : ∀ v, M *ᵥ v = 0 → a ⬝ᵥ v = 0) : ∃ z, M *ᵥ z = a := by
  classical
  have hT : (Matrix.toEuclideanLin M).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hmem : (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin k))
      ∈ (LinearMap.ker (Matrix.toEuclideanLin M))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hker : M *ᵥ WithLp.ofLp u = 0 := by
      have h := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hu)
      simpa using h
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct_comm] using ha _ hker
  rw [← hT.orthogonal_range, Submodule.orthogonal_orthogonal] at hmem
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hmem
  refine ⟨WithLp.ofLp u, ?_⟩
  have h := congrArg WithLp.ofLp hu
  simpa using h

/-- The Cauchy-Schwarz inequality of a positive semidefinite form, read on a range vector. -/
theorem sq_mulVec_dotProduct_le (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosSemidef)
    (z v : Fin k → ℝ) :
    ((M *ᵥ z) ⬝ᵥ v) ^ 2 ≤ (z ⬝ᵥ (M *ᵥ z)) * (v ⬝ᵥ (M *ᵥ v)) := by
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2
  have hsymm : z ⬝ᵥ (M *ᵥ v) = (M *ᵥ z) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hM.1]
  have hquad : ∀ x : ℝ, 0 ≤ (v ⬝ᵥ (M *ᵥ v)) * (x * x) + (2 * ((M *ᵥ z) ⬝ᵥ v)) * x
      + z ⬝ᵥ (M *ᵥ z) := by
    intro x
    have h := hform (z + x • v)
    rw [star_trivial] at h
    have hexp : (z + x • v) ⬝ᵥ (M *ᵥ (z + x • v))
        = (v ⬝ᵥ (M *ᵥ v)) * (x * x) + (2 * ((M *ᵥ z) ⬝ᵥ v)) * x + z ⬝ᵥ (M *ᵥ z) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hsymm, dotProduct_comm v (M *ᵥ z)]
      ring
    linarith [hexp ▸ h]
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  nlinarith

/-- **THE ENTRANCE CRITERION ALONG THE DRAIN.** Take a subset that holds the pole and misses the
sink, and dominates at the drain time `sStar > 0`. If every null vector of its gap matrix is
orthogonal to the pole atom, then the subset dominates at an earlier drain time. So at the first
covered time, each dominating subset of this type has a null vector that reads the pole. -/
theorem exists_earlier_dominates_of_forall_ker (E : WeightedDesign m k) {pole sink : Fin m}
    (hne : sink ≠ pole) {sStar : ℝ} (hs0 : 0 < sStar) (hs1 : sStar < 1) {C : Finset (Fin m)}
    (hpole : pole ∈ C) (hsink : sink ∉ C)
    (hdom : (atomFamilySum (reweightAtoms E (drainWeight E pole sink sStar)) C - 1).PosSemidef)
    (hker : ∀ v, (atomFamilySum (reweightAtoms E (drainWeight E pole sink sStar)) C - 1) *ᵥ v = 0
      → E.atom pole ⬝ᵥ v = 0) :
    ∃ s, 0 ≤ s ∧ s < sStar ∧
      (atomFamilySum (reweightAtoms E (drainWeight E pole sink s)) C - 1).PosSemidef := by
  set M := atomFamilySum (reweightAtoms E (drainWeight E pole sink sStar)) C - 1 with hMdef
  set a := E.atom pole
  obtain ⟨z, hz⟩ := exists_mulVec_eq_of_forall_ker M hdom.1 a hker
  set κ := z ⬝ᵥ (M *ᵥ z) with hκ
  have hκ0 : 0 ≤ κ := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 z
    rwa [star_trivial] at h
  have hbound : ∀ v, (a ⬝ᵥ v) ^ 2 ≤ κ * (v ⬝ᵥ (M *ᵥ v)) := by
    intro v
    calc (a ⬝ᵥ v) ^ 2 = ((M *ᵥ z) ⬝ᵥ v) ^ 2 := by rw [hz]
      _ ≤ κ * (v ⬝ᵥ (M *ᵥ v)) := sq_mulVec_dotProduct_le M hdom z v
  set αStar := (1 - sStar)⁻¹ with hαStar
  have hαStar1 : 1 < αStar := by
    rw [hαStar]
    exact one_lt_inv₀ (by linarith) |>.mpr (by linarith)
  set α := max 1 (αStar - 1 / (κ + 1)) with hα
  have hα1 : 1 ≤ α := le_max_left _ _
  have hαlt : α < αStar := by
    have h1 : 0 < 1 / (κ + 1) := by positivity
    exact max_lt hαStar1 (by linarith)
  have hgap : (αStar - α) * κ ≤ 1 := by
    have h2 : αStar - 1 / (κ + 1) ≤ α := le_max_right _ _
    have h3 : αStar - α ≤ 1 / (κ + 1) := by linarith
    have h4 : 0 ≤ αStar - α := by linarith
    calc (αStar - α) * κ ≤ 1 / (κ + 1) * κ := mul_le_mul_of_nonneg_right h3 hκ0
      _ ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
        linarith
  set s := 1 - α⁻¹ with hs
  have hαpos : 0 < α := by linarith
  have hs0' : 0 ≤ s := by
    rw [hs, sub_nonneg]
    exact inv_le_one_of_one_le₀ hα1
  have hsinv : (1 - s)⁻¹ = α := by rw [hs, sub_sub_cancel, inv_inv]
  have hslt : s < sStar := by
    have h1 : αStar⁻¹ < α⁻¹ := inv_strictAnti₀ hαpos hαlt
    rw [hαStar, inv_inv] at h1
    rw [hs]
    linarith
  have hs1' : s < 1 := lt_trans hslt hs1
  refine ⟨s, hs0', hslt, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_gap _ C, fun v => ?_⟩⟩
  rw [star_trivial, drain_gapForm_of_pole_mem_of_sink_not_mem E hne hs0' hs1' hpole hsink, hsinv]
  have hStar := drain_gapForm_of_pole_mem_of_sink_not_mem E hne hs0.le hs1 hpole hsink v
  have hFnonneg : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 v
    rwa [star_trivial] at h
  have hb := hbound v
  have hsq : 0 ≤ (a ⬝ᵥ v) ^ 2 := sq_nonneg _
  -- The form at `s` is the form at `sStar` minus `(αStar - α)` times the pole reading squared.
  have hkey : (αStar - α) * (a ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ (M *ᵥ v) := by
    have h4 : 0 ≤ αStar - α := by linarith
    calc (αStar - α) * (a ⬝ᵥ v) ^ 2 ≤ (αStar - α) * (κ * (v ⬝ᵥ (M *ᵥ v))) :=
          mul_le_mul_of_nonneg_left hb h4
      _ = ((αStar - α) * κ) * (v ⬝ᵥ (M *ᵥ v)) := by ring
      _ ≤ 1 * (v ⬝ᵥ (M *ᵥ v)) := mul_le_mul_of_nonneg_right hgap hFnonneg
      _ = v ⬝ᵥ (M *ᵥ v) := one_mul _
  rw [hStar] at hkey
  linarith

end Gtz
