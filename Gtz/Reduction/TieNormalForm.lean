/-
# The tie-normal form of the weighted conjecture

This module gives an exact reformulation of `GtzWeighted m k` at every size and every
rank. The reformulation is a local statement at the ties.

## Reweighting at a fixed chart

`Gtz.reweight D t'` keeps the chart of `D` and moves the weights to `t'`. The atoms
become `√(t_c / t'_c) • a_c`, so the atom sum of a subset `C` is
`Σ_{c ∈ C} (t_c / t'_c) a_c a_cᵀ` (`Gtz.gapForm_reweightAtoms`). Domination of `C` reads
only the weights on `C`. A smaller weight on `C` keeps domination.

## The exit engine

Take a design `D` and a weight direction `d` with `Σ d = 0`. Suppose that every dominating
`k`-subset `C` has a tight probe `w` with `Σ_{c ∈ C} (d_c / t_c) (a_c · w)² > 0`. Then the
weights `t + ε d` for a small `ε > 0` leave every dominating subset, and no subset enters.
So the reweighted design has no dominating `k`-subset (`Gtz.exists_reweight_without_dominator`).

## The three consequences

* `Gtz.exists_dominating_nonpos_readout_of_gtzWeighted`: the first-order Gordan condition at
  every tie, for every weight direction.
* `Gtz.exists_dominating_mem_kernel_not_orthogonal_of_gtzWeighted`: the kernel covering law.
  At every tie, every atom lies in a dominating `k`-subset whose gap kernel is not orthogonal
  to the atom. At `(5,3)` this is `Gtz.fiveThree_isTie_kernel_not_orthogonal`.
* `Gtz.gtzWeighted_iff_forall_isTie_not_hasProximalCommonNormal`: THE EXACT FORM. The
  conjecture holds iff no tie has a nonzero weight direction that is a proximal normal of
  every dominating cap. The backward direction takes a nearest covered weight to an
  uncovered weight, at a fixed chart.

## Realness

Every input here holds over any ordered field of reals and reads no field structure of the
atoms beyond the dot product. The module is field-blind. It moves the whole conjecture onto
the tie stratum, where a proof must spend realness.
-/
import Mathlib
import Gtz.Reduction.ConnectednessRoute

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. The reweighted atoms -/

/-- The atoms of `D` after a move of the weights to `newWeight`, at a fixed chart. The
function is total. It agrees with `Gtz.reweight` when `newWeight` is positive. -/
noncomputable def reweightAtoms (D : WeightedDesign m k) (newWeight : Fin m → ℝ) :
    Fin m → Fin k → ℝ :=
  fun c => Real.sqrt (D.weight c / newWeight c) • D.atom c

theorem reweight_atom_eq_reweightAtoms (D : WeightedDesign m k) (newWeight : Fin m → ℝ)
    (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1) :
    (reweight D newWeight hpos hsum).atom = reweightAtoms D newWeight := rfl

/-- The weights of `D` give back the atoms of `D`. -/
theorem reweightAtoms_self (D : WeightedDesign m k) : reweightAtoms D D.weight = D.atom := by
  funext c
  simp [reweightAtoms, div_self (ne_of_gt (D.weight_pos c))]

/-- **Reweighting composes.** A move to `t*` and then to `t'` has the atoms of the direct
move to `t'`. -/
theorem reweightAtoms_reweight (D : WeightedDesign m k) (midWeight newWeight : Fin m → ℝ)
    (hmidPos : ∀ c, 0 < midWeight c) (hmidSum : ∑ c, midWeight c = 1)
    (hnewPos : ∀ c, 0 < newWeight c) :
    reweightAtoms (reweight D midWeight hmidPos hmidSum) newWeight
      = reweightAtoms D newWeight := by
  funext c
  simp only [reweightAtoms, reweight_atom, smul_smul]
  congr 1
  have hmid := hmidPos c
  have hnew := hnewPos c
  have hD := D.weight_pos c
  change Real.sqrt (midWeight c / newWeight c) * Real.sqrt (D.weight c / midWeight c)
      = Real.sqrt (D.weight c / newWeight c)
  rw [← Real.sqrt_mul (le_of_lt (div_pos hmid hnew))]
  congr 1
  field_simp

/-- The gap form of a subset under a move of the weights: the reading of each atom is scaled
by the weight ratio `t_c / t'_c`. -/
theorem gapForm_reweightAtoms (D : WeightedDesign m k) (newWeight : Fin m → ℝ)
    (hpos : ∀ c, 0 < newWeight c) (C : Finset (Fin m)) (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((atomFamilySum (reweightAtoms D newWeight) C - 1) *ᵥ probe)
      = (∑ c ∈ C, D.weight c / newWeight c * (D.atom c ⬝ᵥ probe) ^ 2)
          - probe ⬝ᵥ probe := by
  rw [gapForm_eq]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hratio : 0 ≤ D.weight c / newWeight c := le_of_lt (div_pos (D.weight_pos c) (hpos c))
  simp only [reweightAtoms, smul_dotProduct, smul_eq_mul]
  rw [mul_pow, Real.sq_sqrt hratio]

/-- The gap form of a subset of `D` itself. -/
theorem gapForm_subsetSum (D : WeightedDesign m k) (C : Finset (Fin m)) (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe)
      = (∑ c ∈ C, (D.atom c ⬝ᵥ probe) ^ 2) - probe ⬝ᵥ probe :=
  gapForm_eq D.atom C probe

/-- **Domination is down-closed in the weights of the subset.** When `C` dominates after a
move to `t'`, it dominates after a move to any `t''` that is at most `t'` on `C`. -/
theorem dominates_reweight_of_le (D : WeightedDesign m k) (C : Finset (Fin m))
    (weightA weightB : Fin m → ℝ) (hposA : ∀ c, 0 < weightA c) (hsumA : ∑ c, weightA c = 1)
    (hposB : ∀ c, 0 < weightB c) (hsumB : ∑ c, weightB c = 1)
    (hle : ∀ c ∈ C, weightB c ≤ weightA c)
    (hdom : Dominates (reweight D weightA hposA hsumA) C) :
    Dominates (reweight D weightB hposB hsumB) C := by
  have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_gap (reweightAtoms D weightB) C, fun probe => ?_⟩
  have hA := hpsd.2 probe
  rw [star_trivial] at hA ⊢
  change 0 ≤ probe ⬝ᵥ ((atomFamilySum (reweightAtoms D weightB) C - 1) *ᵥ probe)
  change 0 ≤ probe ⬝ᵥ ((atomFamilySum (reweightAtoms D weightA) C - 1) *ᵥ probe) at hA
  rw [gapForm_reweightAtoms D weightB hposB]
  rw [gapForm_reweightAtoms D weightA hposA] at hA
  have hmono : ∑ c ∈ C, D.weight c / weightA c * (D.atom c ⬝ᵥ probe) ^ 2
      ≤ ∑ c ∈ C, D.weight c / weightB c * (D.atom c ⬝ᵥ probe) ^ 2 := by
    refine Finset.sum_le_sum fun c hc => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left (le_of_lt (D.weight_pos c)) (hposB c) (hle c hc)
  linarith

/-! ## 2. Topology of the weight moves -/

/-- The move of the weights is continuous at every positive weight vector. -/
theorem continuousAt_reweightAtoms (D : WeightedDesign m k) {newWeight : Fin m → ℝ}
    (hpos : ∀ c, 0 < newWeight c) :
    ContinuousAt (reweightAtoms D) newWeight := by
  refine continuousAt_pi.mpr fun c => continuousAt_pi.mpr fun i => ?_
  simp only [reweightAtoms, Pi.smul_apply, smul_eq_mul]
  refine ContinuousAt.mul ?_ continuousAt_const
  refine Real.continuous_sqrt.continuousAt.comp ?_
  exact ContinuousAt.div continuousAt_const (continuous_apply c).continuousAt
    (ne_of_gt (hpos c))

/-- The weak domination of ONE fixed subset is a closed condition on the atoms. -/
theorem isClosed_setOf_posSemidef_atomGap (C : Finset (Fin m)) :
    IsClosed {atoms : Fin m → Fin k → ℝ | (atomFamilySum atoms C - 1).PosSemidef} := by
  have hrewrite : {atoms : Fin m → Fin k → ℝ | (atomFamilySum atoms C - 1).PosSemidef}
      = ⋂ probe : Fin k → ℝ,
          {atoms : Fin m → Fin k → ℝ |
            0 ≤ probe ⬝ᵥ ((atomFamilySum atoms C - 1) *ᵥ probe)} := by
    ext atoms
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hpsd probe
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 probe
    · intro hall
      exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨isHermitian_gap atoms C, fun probe => by simpa using hall probe⟩
  rw [hrewrite]
  refine isClosed_iInter fun probe => isClosed_le continuous_const ?_
  exact (continuous_gapForm_pair (m := m) (k := k) C).comp
    (Continuous.prodMk continuous_id continuous_const)

/-- A subset that fails to dominate `D` still fails after every small move of the weights. -/
theorem eventually_not_dominates_reweightAtoms (D : WeightedDesign m k) (C : Finset (Fin m))
    (hnot : ¬ Dominates D C) {path : ℝ → Fin m → ℝ} (hpathCont : ContinuousAt path 0)
    (hpathZero : path 0 = D.weight) :
    ∀ᶠ ε in nhds (0 : ℝ),
      ¬ (atomFamilySum (reweightAtoms D (path ε)) C - 1).PosSemidef := by
  have hopen : IsOpen {atoms : Fin m → Fin k → ℝ | (atomFamilySum atoms C - 1).PosSemidef}ᶜ :=
    (isClosed_setOf_posSemidef_atomGap C).isOpen_compl
  have hcont : ContinuousAt (fun ε => reweightAtoms D (path ε)) 0 := by
    have hat : ContinuousAt (reweightAtoms D) (path 0) := by
      rw [hpathZero]
      exact continuousAt_reweightAtoms D D.weight_pos
    exact hat.comp hpathCont
  have hmem : reweightAtoms D (path 0)
      ∈ {atoms : Fin m → Fin k → ℝ | (atomFamilySum atoms C - 1).PosSemidef}ᶜ := by
    rw [hpathZero, reweightAtoms_self]
    exact hnot
  exact hcont.eventually (hopen.mem_nhds hmem)

/-- The straight move `t + ε d` stays positive for every small `ε`. -/
theorem eventually_pos_add_smul (D : WeightedDesign m k) (direction : Fin m → ℝ) :
    ∀ᶠ ε in nhds (0 : ℝ), ∀ c, 0 < D.weight c + ε * direction c := by
  rw [Filter.eventually_all]
  intro c
  have hcont : ContinuousAt (fun ε : ℝ => D.weight c + ε * direction c) 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  have hzero : (fun ε : ℝ => D.weight c + ε * direction c) 0 = D.weight c := by simp
  exact hcont.eventually (lt_mem_nhds (by rw [hzero]; exact D.weight_pos c))

/-- A move along a direction of zero sum keeps the total weight at one. -/
theorem sum_add_smul_eq_one (D : WeightedDesign m k) (direction : Fin m → ℝ)
    (hsum : ∑ c, direction c = 0) (ε : ℝ) :
    ∑ c, (D.weight c + ε * direction c) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero, D.weight_sum_one]

/-- Along the straight move, the gap form of a tight probe changes by the first-order term
`-ε Σ_{c ∈ C} d_c / (t_c + ε d_c) · (a_c · w)²`. -/
theorem gapForm_reweightAtoms_add_smul_of_tight (D : WeightedDesign m k)
    (direction : Fin m → ℝ) (ε : ℝ) (hpos : ∀ c, 0 < D.weight c + ε * direction c)
    (C : Finset (Fin m)) (probe : Fin k → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    probe ⬝ᵥ ((atomFamilySum (reweightAtoms D (fun c => D.weight c + ε * direction c)) C - 1)
        *ᵥ probe)
      = -ε * ∑ c ∈ C, direction c / (D.weight c + ε * direction c)
          * (D.atom c ⬝ᵥ probe) ^ 2 := by
  rw [gapForm_reweightAtoms D _ hpos]
  rw [gapForm_subsetSum] at htight
  have hprobe : probe ⬝ᵥ probe = ∑ c ∈ C, (D.atom c ⬝ᵥ probe) ^ 2 := by linarith
  rw [hprobe, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hne : D.weight c + ε * direction c ≠ 0 := ne_of_gt (hpos c)
  field_simp
  ring

/-! ## 3. The exit engine -/

/-- **THE EXIT ENGINE.** Take a direction `d` of zero sum. Suppose every dominating
`k`-subset has a tight probe whose weighted reading `Σ_{c ∈ C} (d_c / t_c) (a_c · w)²` is
positive. Then a small move of the weights along `d` gives a design with no dominating
`k`-subset. -/
theorem exists_reweight_without_dominator (D : WeightedDesign m k) (direction : Fin m → ℝ)
    (hsum : ∑ c, direction c = 0)
    (hexit : ∀ C : Finset (Fin m), C.card = k → Dominates D C →
      ∃ probe : Fin k → ℝ, probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0 ∧
        0 < ∑ c ∈ C, direction c / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2) :
    ∃ (newWeight : Fin m → ℝ) (hpos : ∀ c, 0 < newWeight c) (hsumOne : ∑ c, newWeight c = 1),
      ∀ C : Finset (Fin m), C.card = k → ¬ Dominates (reweight D newWeight hpos hsumOne) C := by
  classical
  set path : ℝ → Fin m → ℝ := fun ε c => D.weight c + ε * direction c with hpath
  have hpathCont : ContinuousAt path 0 := by
    refine continuousAt_pi.mpr fun c => ?_
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  have hpathZero : path 0 = D.weight := by
    funext c
    simp [hpath]
  -- every subset has an eventual obstruction to domination along the path, or is never met
  have hper : ∀ C : Finset (Fin m), ∀ᶠ ε in nhds (0 : ℝ),
      0 < ε → C.card = k → (∀ c, 0 < path ε c) →
        ¬ (atomFamilySum (reweightAtoms D (path ε)) C - 1).PosSemidef := by
    intro C
    by_cases hdom : C.card = k ∧ Dominates D C
    · obtain ⟨probe, htight, hread⟩ := hexit C hdom.1 hdom.2
      -- the weighted reading is continuous in ε and positive at zero
      have hreadCont : ContinuousAt (fun ε : ℝ => ∑ c ∈ C,
          direction c / (D.weight c + ε * direction c) * (D.atom c ⬝ᵥ probe) ^ 2) 0 := by
        refine tendsto_finsetSum C fun c _ => ?_
        refine ContinuousAt.mul ?_ continuousAt_const
        refine ContinuousAt.div continuousAt_const
          (continuous_const.add (continuous_id.mul continuous_const)).continuousAt ?_
        simpa using ne_of_gt (D.weight_pos c)
      have hreadZero : (fun ε : ℝ => ∑ c ∈ C,
          direction c / (D.weight c + ε * direction c) * (D.atom c ⬝ᵥ probe) ^ 2) 0
            = ∑ c ∈ C, direction c / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 := by simp
      have hev := hreadCont.eventually (lt_mem_nhds (by rw [hreadZero]; exact hread))
      filter_upwards [hev] with ε hεread hεpos _ hposPath hpsd
      have hform := gapForm_reweightAtoms_add_smul_of_tight D direction ε hposPath C probe htight
      have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 probe
      rw [star_trivial] at hnonneg
      change 0 ≤ probe ⬝ᵥ ((atomFamilySum
          (reweightAtoms D (fun c => D.weight c + ε * direction c)) C - 1) *ᵥ probe) at hnonneg
      rw [hform] at hnonneg
      have : 0 < ε * ∑ c ∈ C, direction c / (D.weight c + ε * direction c)
          * (D.atom c ⬝ᵥ probe) ^ 2 := mul_pos hεpos hεread
      linarith
    · by_cases hcard : C.card = k
      · have hnotDom : ¬ Dominates D C := fun h => hdom ⟨hcard, h⟩
        filter_upwards [eventually_not_dominates_reweightAtoms D C hnotDom hpathCont hpathZero]
          with ε hε _ _ _ using hε
      · exact Filter.Eventually.of_forall fun ε _ hcard' => absurd hcard' hcard
  have hall : ∀ᶠ ε in nhds (0 : ℝ), (∀ c, 0 < path ε c) ∧ ∀ C : Finset (Fin m),
      0 < ε → C.card = k → (∀ c, 0 < path ε c) →
        ¬ (atomFamilySum (reweightAtoms D (path ε)) C - 1).PosSemidef :=
    (eventually_pos_add_smul D direction).and (Filter.eventually_all.mpr hper)
  obtain ⟨radius, hradiusPos, hball⟩ := Metric.eventually_nhds_iff.mp hall
  set ε : ℝ := radius / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hεdist : dist ε 0 < radius := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos, hε]
    linarith
  obtain ⟨hposε, hnoDom⟩ := hball hεdist
  refine ⟨path ε, hposε, ?_, fun C hcard hdomC => ?_⟩
  · exact sum_add_smul_eq_one D direction hsum ε
  · exact hnoDom C hεpos hcard hposε hdomC

/-- The exit engine as a refutation: an exit direction at any design refutes the weighted
conjecture at its size. -/
theorem not_gtzWeighted_of_exitDirection (D : WeightedDesign m k) (direction : Fin m → ℝ)
    (hsum : ∑ c, direction c = 0)
    (hexit : ∀ C : Finset (Fin m), C.card = k → Dominates D C →
      ∃ probe : Fin k → ℝ, probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0 ∧
        0 < ∑ c ∈ C, direction c / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2) :
    ¬ GtzWeighted m k := by
  intro hgtz
  obtain ⟨newWeight, hpos, hsumOne, hnoDom⟩ := exists_reweight_without_dominator D direction
    hsum hexit
  obtain ⟨C, hcard, hdom⟩ := hgtz (reweight D newWeight hpos hsumOne)
  exact hnoDom C hcard hdom

/-! ## 4. The first-order Gordan condition and the kernel covering law -/

/-- A weakly dominating subset that fails strict domination has a nonzero tight probe. -/
theorem exists_tight_probe_of_dominates_of_not_posDef (D : WeightedDesign m k)
    (C : Finset (Fin m)) (hdom : Dominates D C) (hnot : ¬ (subsetSum D C - 1).PosDef) :
    ∃ probe : Fin k → ℝ, probe ≠ 0 ∧ probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hnot
  push Not at hnot
  obtain ⟨probe, hne, hle⟩ := hnot hdom.1
  rw [star_trivial] at hle
  have hge : 0 ≤ probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) := by
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 probe
    rwa [star_trivial] at hpsd
  exact ⟨probe, hne, le_antisymm hle hge⟩

/-- At a weakly dominating subset a tight probe is a kernel vector of the gap. -/
theorem mulVec_eq_zero_of_tight (D : WeightedDesign m k) (C : Finset (Fin m))
    (hdom : Dominates D C) (probe : Fin k → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    (subsetSum D C - 1) *ᵥ probe = 0 := by
  have := (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hdom probe).mp
  rw [star_trivial] at this
  exact this htight

/-- A kernel vector of the gap is a tight probe. -/
theorem tight_of_mulVec_eq_zero (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) (hker : (subsetSum D C - 1) *ᵥ probe = 0) :
    probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0 := by
  rw [hker, dotProduct_zero]

/-- A nonzero tight probe has a positive reading sum with any positive coefficients: the
readings of the subset add up to the squared length of the probe. -/
theorem pos_sum_inv_weight_mul_sq_of_tight (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) (hne : probe ≠ 0)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    0 < ∑ c ∈ C, 1 / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 := by
  classical
  rw [gapForm_subsetSum] at htight
  have hlen : 0 < probe ⬝ᵥ probe := selfDotProduct_pos hne
  have hsumPos : 0 < ∑ c ∈ C, (D.atom c ⬝ᵥ probe) ^ 2 := by linarith
  obtain ⟨witness, hwmem, hwne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsumPos)
  refine Finset.sum_pos' (fun c _ => mul_nonneg (le_of_lt (one_div_pos.mpr (D.weight_pos c)))
    (sq_nonneg _)) ⟨witness, hwmem, ?_⟩
  exact mul_pos (one_div_pos.mpr (D.weight_pos witness))
    (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hwne))

/-- **THE FIRST-ORDER GORDAN CONDITION AT A TIE.** Assume the weighted conjecture at
`(m, k)`. Take a tie and any weight direction `d` of zero sum. Some dominating `k`-subset has
a nonzero kernel vector `w` of its gap with `Σ_{c ∈ C} (d_c / t_c) (a_c · w)² ≤ 0`. So no
weight direction leaves every dominating subset at the first order. -/
theorem exists_dominating_nonpos_readout_of_gtzWeighted (hgtz : GtzWeighted m k)
    (D : WeightedDesign m k) (htie : IsTie D) (direction : Fin m → ℝ)
    (hsum : ∑ c, direction c = 0) :
    ∃ C : Finset (Fin m), C.card = k ∧ Dominates D C ∧
      ∃ probe : Fin k → ℝ, probe ≠ 0 ∧ (subsetSum D C - 1) *ᵥ probe = 0 ∧
        ∑ c ∈ C, direction c / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 ≤ 0 := by
  by_contra hcontra
  push Not at hcontra
  refine not_gtzWeighted_of_exitDirection D direction hsum (fun C hcard hdom => ?_) hgtz
  obtain ⟨probe, hne, htight⟩ :=
    exists_tight_probe_of_dominates_of_not_posDef D C hdom (htie.2 C hcard)
  exact ⟨probe, htight,
    hcontra C hcard hdom probe hne (mulVec_eq_zero_of_tight D C hdom probe htight)⟩

/-- The direction that lowers the weight of one atom `x` and raises every other weight by
the same amount. Its sum is zero. -/
noncomputable def atomDropDirection (x : Fin m) : Fin m → ℝ :=
  fun c => if c = x then -((m : ℝ) - 1) else 1

theorem sum_atomDropDirection (x : Fin m) : ∑ c, atomDropDirection x c = 0 := by
  classical
  have hsplit : ∀ c, atomDropDirection x c = 1 + (if c = x then -(m : ℝ) else 0) := by
    intro c
    by_cases hc : c = x
    · simp [atomDropDirection, hc]
      ring
    · simp [atomDropDirection, hc]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **THE KERNEL COVERING LAW, EVERY SIZE AND RANK.** Assume the weighted conjecture at
`(m, k)`. At a tie, every atom `x` lies in a dominating `k`-subset `B` whose gap kernel is
not orthogonal to `a_x`: every nonzero kernel vector has a nonzero reading against `a_x`.
At `(5,3)` this is the statement of `Gtz.fiveThree_isTie_kernel_not_orthogonal`. -/
theorem exists_dominating_mem_kernel_not_orthogonal_of_gtzWeighted (hgtz : GtzWeighted m k)
    (D : WeightedDesign m k) (htie : IsTie D) (x : Fin m) :
    ∃ B : Finset (Fin m), B.card = k ∧ x ∈ B ∧ Dominates D B ∧
      ∀ probe : Fin k → ℝ, (subsetSum D B - 1) *ᵥ probe = 0 → probe ≠ 0 →
        D.atom x ⬝ᵥ probe ≠ 0 := by
  classical
  by_contra hcontra
  push Not at hcontra
  refine not_gtzWeighted_of_exitDirection D (atomDropDirection x) (sum_atomDropDirection x)
    (fun C hcard hdom => ?_) hgtz
  -- in both cases the direction reads like the plain inverse weights on the tight probe
  have hreduce : ∀ probe : Fin k → ℝ, (x ∈ C → D.atom x ⬝ᵥ probe = 0) →
      ∑ c ∈ C, atomDropDirection x c / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2
        = ∑ c ∈ C, 1 / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 := by
    intro probe horth
    refine Finset.sum_congr rfl fun c hc => ?_
    by_cases hcx : c = x
    · subst hcx
      rw [horth hc]
      ring
    · simp [atomDropDirection, hcx]
  by_cases hxC : x ∈ C
  · obtain ⟨probe, hker, hne, horth⟩ := hcontra C hcard hxC hdom
    have htight := tight_of_mulVec_eq_zero D C probe hker
    refine ⟨probe, htight, ?_⟩
    rw [hreduce probe fun _ => horth]
    exact pos_sum_inv_weight_mul_sq_of_tight D C probe hne htight
  · obtain ⟨probe, hne, htight⟩ :=
      exists_tight_probe_of_dominates_of_not_posDef D C hdom (htie.2 C hcard)
    refine ⟨probe, htight, ?_⟩
    rw [hreduce probe fun hmem => absurd hmem hxC]
    exact pos_sum_inv_weight_mul_sq_of_tight D C probe hne htight

/-- **Every atom of a tie lies in a dominating subset**, under the weighted conjecture. -/
theorem exists_dominating_mem_of_gtzWeighted (hgtz : GtzWeighted m k)
    (D : WeightedDesign m k) (htie : IsTie D) (x : Fin m) :
    ∃ B : Finset (Fin m), B.card = k ∧ x ∈ B ∧ Dominates D B := by
  obtain ⟨B, hcard, hmem, hdom, _⟩ :=
    exists_dominating_mem_kernel_not_orthogonal_of_gtzWeighted hgtz D htie x
  exact ⟨B, hcard, hmem, hdom⟩

/-- **A tie has two dominating subsets**, under the weighted conjecture, when `k < m`. A
counterexample to the conjecture therefore shows up as a tie with ONE dominating subset,
or as a tie whose dominating subsets all miss a common atom. -/
theorem exists_two_dominating_of_gtzWeighted (hgtz : GtzWeighted m k)
    (D : WeightedDesign m k) (htie : IsTie D) (hlt : k < m) :
    ∃ B B' : Finset (Fin m), B ≠ B' ∧ B.card = k ∧ B'.card = k ∧
      Dominates D B ∧ Dominates D B' := by
  classical
  obtain ⟨B, hcard, hdom⟩ := htie.1
  have hproper : B ≠ Finset.univ := by
    intro heq
    have := congrArg Finset.card heq
    rw [hcard, Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨x, hxnot⟩ : ∃ x, x ∉ B := by
    by_contra hall
    push Not at hall
    exact hproper (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨B', hcard', hmem', hdom'⟩ := exists_dominating_mem_of_gtzWeighted hgtz D htie x
  exact ⟨B, B', fun heq => hxnot (heq ▸ hmem'), hcard, hcard', hdom, hdom'⟩

/-! ## 5. A spanning subset and a covered weight -/

/-- The atoms detect every vector: a vector with zero reading against every atom is zero.
Parseval is `Gtz.dotProduct_self_eq_sum_weight_mul_sq`. -/
theorem eq_zero_of_forall_atom_dotProduct_eq_zero (D : WeightedDesign m k)
    (probe : Fin k → ℝ) (hzero : ∀ c, D.atom c ⬝ᵥ probe = 0) : probe = 0 := by
  have hself := dotProduct_self_eq_sum_weight_mul_sq D probe
  simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero] at hself
  exact dotProduct_self_eq_zero.mp hself

/-- **A spanning `k`-subset.** Every design has a `k`-subset of atoms that detects every
vector. -/
theorem exists_card_eq_detecting_subset (D : WeightedDesign m k) :
    ∃ B : Finset (Fin m), B.card = k ∧
      ∀ probe : Fin k → ℝ, (∀ c ∈ B, D.atom c ⬝ᵥ probe = 0) → probe = 0 := by
  classical
  obtain ⟨κ, sel, hinj, hspan, hli⟩ := exists_linearIndependent' ℝ D.atom
  let _ : Fintype κ := Fintype.ofInjective sel hinj
  have hdetect : ∀ probe : Fin k → ℝ, (∀ i : κ, D.atom (sel i) ⬝ᵥ probe = 0) → probe = 0 := by
    intro probe hprobe
    refine eq_zero_of_forall_atom_dotProduct_eq_zero D probe fun c => ?_
    have hmem : D.atom c ∈ Submodule.span ℝ (Set.range (D.atom ∘ sel)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨c, rfl⟩
    refine Submodule.span_induction (p := fun u _ => u ⬝ᵥ probe = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      exact hprobe i
    · simp
    · intro u v _ _ hu hv
      rw [add_dotProduct, hu, hv, add_zero]
    · intro scalar u _ hu
      rw [smul_dotProduct, hu, smul_zero]
  have hle : Fintype.card κ ≤ k := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using this
  have hge : k ≤ Fintype.card κ := by
    let rows : Matrix κ (Fin k) ℝ := fun i => D.atom (sel i)
    have hinjL : Function.Injective (Matrix.mulVecLin rows) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro probe hprobe
      refine hdetect probe fun i => ?_
      exact congrFun hprobe i
    have := LinearMap.finrank_le_finrank_of_injective hinjL
    simpa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] using this
  refine ⟨Finset.univ.image sel, ?_, fun probe hprobe => hdetect probe fun i => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    omega
  · exact hprobe (sel i) (Finset.mem_image_of_mem sel (Finset.mem_univ i))

/-- A detecting subset has a uniform positive floor of its readings on unit vectors. -/
theorem exists_pos_floor_of_detecting (D : WeightedDesign m k) (B : Finset (Fin m))
    (hdetect : ∀ probe : Fin k → ℝ, (∀ c ∈ B, D.atom c ⬝ᵥ probe = 0) → probe = 0) :
    ∃ floorValue : ℝ, 0 < floorValue ∧
      ∀ probe ∈ unitLevel k, floorValue ≤ ∑ c ∈ B, (D.atom c ⬝ᵥ probe) ^ 2 := by
  rcases (unitLevel k).eq_empty_or_nonempty with hempty | hne
  · exact ⟨1, one_pos, fun probe hmem => by rw [hempty] at hmem; exact absurd hmem id⟩
  · have hcont : Continuous fun probe : Fin k → ℝ => ∑ c ∈ B, (D.atom c ⬝ᵥ probe) ^ 2 := by
      exact continuous_finsetSum B fun c _ =>
        (continuous_const.dotProduct continuous_id).pow 2
    obtain ⟨least, hleastMem, hmin⟩ :=
      (isCompact_unitLevel k).exists_isMinOn hne hcont.continuousOn
    refine ⟨∑ c ∈ B, (D.atom c ⬝ᵥ least) ^ 2, ?_, fun probe hmem => hmin hmem⟩
    refine lt_of_le_of_ne (Finset.sum_nonneg fun c _ => sq_nonneg _) fun hzero => ?_
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp hzero.symm
    have hleastZero : least = 0 := hdetect least fun c hc => pow_eq_zero_iff (n := 2)
      (by norm_num) |>.mp (hall c hc)
    have hone : least ⬝ᵥ least = 1 := hleastMem
    rw [hleastZero, dotProduct_zero] at hone
    exact zero_ne_one hone

/-- The full atom set dominates every design. -/
theorem dominates_univ (D : WeightedDesign m k) : Dominates D Finset.univ := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_gap D.atom Finset.univ, fun probe => ?_⟩
  rw [star_trivial]
  change 0 ≤ probe ⬝ᵥ ((subsetSum D Finset.univ - 1) *ᵥ probe)
  rw [gapForm_subsetSum, dotProduct_self_eq_sum_weight_mul_sq D probe,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun c _ => ?_
  have hle : D.weight c ≤ 1 := by
    rw [← D.weight_sum_one]
    exact Finset.single_le_sum (fun i _ => le_of_lt (D.weight_pos i)) (Finset.mem_univ c)
  nlinarith [sq_nonneg (D.atom c ⬝ᵥ probe)]

/-- **A covered weight at every chart.** When no `k`-subset dominates `D`, some move of the
weights gives a design with a dominating `k`-subset: small weights on a detecting subset. -/
theorem exists_weight_with_dominating_subset (D : WeightedDesign m k)
    (hno : ∀ C : Finset (Fin m), C.card = k → ¬ Dominates D C) :
    ∃ (newWeight : Fin m → ℝ) (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1),
      HasDominatingSubset (reweight D newWeight hpos hsum) := by
  classical
  obtain ⟨B, hcard, hdetect⟩ := exists_card_eq_detecting_subset D
  have hproper : B ≠ Finset.univ := by
    intro heq
    exact hno B hcard (heq ▸ dominates_univ D)
  obtain ⟨outside, houtside⟩ : ∃ y, y ∉ B := by
    by_contra hall
    push Not at hall
    exact hproper (Finset.eq_univ_iff_forall.mpr hall)
  set rest : Finset (Fin m) := Finset.univ.filter fun c => c ∉ B with hrest
  have hrestPos : (0 : ℝ) < rest.card := by
    have : outside ∈ rest := by simp [hrest, houtside]
    exact_mod_cast Finset.card_pos.mpr ⟨outside, this⟩
  set spread : Fin m → ℝ := fun c => if c ∈ B then 0 else 1 / (rest.card : ℝ) with hspread
  have hspreadNonneg : ∀ c, 0 ≤ spread c := by
    intro c
    by_cases hc : c ∈ B
    · simp [hspread, hc]
    · simp only [hspread, hc, ite_false]
      exact le_of_lt (one_div_pos.mpr hrestPos)
  have hspreadSum : ∑ c, spread c = 1 := by
    rw [hspread, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul]
    rw [← hrest]
    field_simp
  obtain ⟨floorValue, hfloorPos, hfloor⟩ := exists_pos_floor_of_detecting D B hdetect
  set ε : ℝ := min (floorValue / 2) (1 / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεle : ε ≤ floorValue / 2 := min_le_left _ _
  have hεhalf : ε ≤ 1 / 2 := min_le_right _ _
  set newWeight : Fin m → ℝ := fun c => ε * D.weight c + (1 - ε) * spread c with hnew
  have hpos : ∀ c, 0 < newWeight c := by
    intro c
    have h1 : 0 < ε * D.weight c := mul_pos hεpos (D.weight_pos c)
    have h2 : 0 ≤ (1 - ε) * spread c := mul_nonneg (by linarith) (hspreadNonneg c)
    simp only [hnew]
    linarith
  have hsum : ∑ c, newWeight c = 1 := by
    simp only [hnew, Finset.sum_add_distrib, ← Finset.mul_sum, D.weight_sum_one, hspreadSum]
    ring
  refine ⟨newWeight, hpos, hsum, B, hcard, ?_⟩
  have hstrict : (atomFamilySum (reweightAtoms D newWeight) B - 1).PosDef := by
    refine posDef_gap_of_pos_on_unitLevel fun probe hmem => ?_
    rw [gapForm_reweightAtoms D newWeight hpos]
    have hratio : ∀ c ∈ B, D.weight c / newWeight c = 1 / ε := by
      intro c hc
      have hw := D.weight_pos c
      simp only [hnew, hspread, hc, ite_true, mul_zero, add_zero]
      field_simp
    rw [Finset.sum_congr rfl fun c hc => by rw [hratio c hc], ← Finset.mul_sum]
    have hone : probe ⬝ᵥ probe = 1 := hmem
    rw [hone]
    have hread := hfloor probe hmem
    have hbig : 2 ≤ 1 / ε * floorValue := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hεpos]
      linarith
    have : 1 / ε * floorValue ≤ 1 / ε * ∑ c ∈ B, (D.atom c ⬝ᵥ probe) ^ 2 :=
      mul_le_mul_of_nonneg_left hread (le_of_lt (one_div_pos.mpr hεpos))
    linarith
  exact hstrict.posSemidef

/-! ## 6. The exact form -/

/-- **A PROXIMAL COMMON NORMAL OF THE DOMINATING CAPS.** A nonzero weight direction `d` of
zero sum such that every dominating `k`-subset `C` of `D` keeps its domination only at weights
`t'` with `2 ⟪t' - t, d⟫ ≤ ‖t' - t‖²`. Such a direction leaves every dominating cap at once. -/
def HasProximalCommonNormal (D : WeightedDesign m k) : Prop :=
  ∃ direction : Fin m → ℝ, direction ≠ 0 ∧ ∑ c, direction c = 0 ∧
    ∀ C : Finset (Fin m), C.card = k → Dominates D C →
      ∀ (newWeight : Fin m → ℝ) (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1),
        Dominates (reweight D newWeight hpos hsum) C →
          2 * ∑ c, (newWeight c - D.weight c) * direction c
            ≤ ∑ c, (newWeight c - D.weight c) ^ 2

/-- **A PROXIMAL NORMAL OF THE COVERED SET.** The stronger form: the inequality holds at every
weight where SOME `k`-subset dominates, not only at the caps that dominate `D`. -/
def HasProximalCoveredNormal (D : WeightedDesign m k) : Prop :=
  ∃ direction : Fin m → ℝ, direction ≠ 0 ∧ ∑ c, direction c = 0 ∧
    ∀ (newWeight : Fin m → ℝ) (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1),
      HasDominatingSubset (reweight D newWeight hpos hsum) →
        2 * ∑ c, (newWeight c - D.weight c) * direction c
          ≤ ∑ c, (newWeight c - D.weight c) ^ 2

theorem hasProximalCommonNormal_of_hasProximalCoveredNormal {D : WeightedDesign m k}
    (hcovered : HasProximalCoveredNormal D) : HasProximalCommonNormal D := by
  obtain ⟨direction, hne, hsum, hall⟩ := hcovered
  exact ⟨direction, hne, hsum, fun C hcard _ newWeight hpos hsumOne hdom =>
    hall newWeight hpos hsumOne ⟨C, hcard, hdom⟩⟩

/-- **THE FORWARD HALF.** Under the weighted conjecture no design has a proximal common
normal. The move `t + ε d` with `0 < ε ≤ 1` would leave every dominating cap, and no other
subset enters for small `ε`. -/
theorem not_hasProximalCommonNormal_of_gtzWeighted (hgtz : GtzWeighted m k)
    (D : WeightedDesign m k) : ¬ HasProximalCommonNormal D := by
  classical
  rintro ⟨direction, hne, hsum, hnormal⟩
  set path : ℝ → Fin m → ℝ := fun ε c => D.weight c + ε * direction c with hpath
  have hpathCont : ContinuousAt path 0 := by
    refine continuousAt_pi.mpr fun c => ?_
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  have hpathZero : path 0 = D.weight := by
    funext c
    simp [hpath]
  have hper : ∀ C : Finset (Fin m), ∀ᶠ ε in nhds (0 : ℝ),
      ¬ Dominates D C → ¬ (atomFamilySum (reweightAtoms D (path ε)) C - 1).PosSemidef := by
    intro C
    by_cases hdom : Dominates D C
    · exact Filter.Eventually.of_forall fun _ hnot => absurd hdom hnot
    · filter_upwards [eventually_not_dominates_reweightAtoms D C hdom hpathCont hpathZero]
        with ε hε _ using hε
  have hall := (eventually_pos_add_smul D direction).and (Filter.eventually_all.mpr hper)
  obtain ⟨radius, hradiusPos, hball⟩ := Metric.eventually_nhds_iff.mp hall
  set ε : ℝ := min (radius / 2) 1 with hε
  have hεpos : 0 < ε := lt_min (by linarith) one_pos
  have hεle : ε ≤ 1 := min_le_right _ _
  have hεdist : dist ε 0 < radius := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨hposε, hnoDom⟩ := hball hεdist
  have hsumε := sum_add_smul_eq_one D direction hsum ε
  obtain ⟨C, hcard, hdomNew⟩ := hgtz (reweight D (path ε) hposε hsumε)
  by_cases hdom : Dominates D C
  · have hineq := hnormal C hcard hdom (path ε) hposε hsumε hdomNew
    have hdiff : ∀ c, path ε c - D.weight c = ε * direction c := fun c => by simp [hpath]
    simp only [hdiff] at hineq
    have hlen : 0 < ∑ c, direction c ^ 2 := by
      have := selfDotProduct_pos hne
      simpa [dotProduct, pow_two] using this
    have hleft : 2 * ∑ c, ε * direction c * direction c = 2 * ε * ∑ c, direction c ^ 2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hright : ∑ c, (ε * direction c) ^ 2 = ε ^ 2 * ∑ c, direction c ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hleft, hright] at hineq
    nlinarith [mul_pos hεpos hlen]
  · exact hnoDom C hdom hdomNew

/-- Every positive vector on a finite index set has a positive half-floor. -/
theorem exists_pos_two_mul_le (weights : Fin m → ℝ) (hpos : ∀ c, 0 < weights c) :
    ∃ floorValue : ℝ, 0 < floorValue ∧ ∀ c, 2 * floorValue ≤ weights c := by
  rcases isEmpty_or_nonempty (Fin m) with hempty | hnonempty
  · exact ⟨1, one_pos, fun c => (IsEmpty.false c).elim⟩
  · set least := Finset.univ.inf' Finset.univ_nonempty weights with hleast
    have hleastPos : 0 < least := by
      rw [hleast, Finset.lt_inf'_iff]
      exact fun c _ => hpos c
    refine ⟨least / 2, by linarith, fun c => ?_⟩
    have := Finset.inf'_le weights (Finset.mem_univ c)
    rw [← hleast] at this
    linarith

/-- **THE BACKWARD HALF, THE NEAREST TIE.** When the weighted conjecture fails, some tie has a
proximal normal of its covered set. Fix the chart of a design with no dominating subset. Walk
from its weights to a covered weight, stop just before the first covered point, and take the
covered weight nearest to that uncovered weight. The nearest covered weight is a tie, and the
direction to the uncovered weight is a proximal normal. -/
theorem exists_isTie_hasProximalCoveredNormal_of_not_gtzWeighted (hfail : ¬ GtzWeighted m k) :
    ∃ D : WeightedDesign m k, IsTie D ∧ HasProximalCoveredNormal D := by
  classical
  unfold GtzWeighted at hfail
  push Not at hfail
  obtain ⟨D0, hno⟩ := hfail
  obtain ⟨endWeight, hendPos, hendSum, hendCov⟩ := exists_weight_with_dominating_subset D0 hno
  set startWeight : Fin m → ℝ := D0.weight with hstart
  set seg : ℝ → Fin m → ℝ := fun s c => (1 - s) * startWeight c + s * endWeight c with hseg
  have hsegPos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c, 0 < seg s c := by
    intro s hs c
    obtain ⟨hs0, hs1⟩ := hs
    have hmin : 0 < min (startWeight c) (endWeight c) := lt_min (D0.weight_pos c) (hendPos c)
    have ha : (1 - s) * min (startWeight c) (endWeight c) ≤ (1 - s) * startWeight c :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have hb : s * min (startWeight c) (endWeight c) ≤ s * endWeight c :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hs0
    simp only [hseg]
    nlinarith
  have hsegSum : ∀ s, ∑ c, seg s c = 1 := by
    intro s
    simp only [hseg, Finset.sum_add_distrib, ← Finset.mul_sum, hstart, D0.weight_sum_one,
      hendSum]
    ring
  have hsegCont : Continuous seg := by
    refine continuous_pi fun c => ?_
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  set covered : Set (Fin m → Fin k → ℝ) := {atoms | AtomsWeak k atoms} with hcovered
  have hcoveredClosed : IsClosed covered := isClosed_atomsWeak m k
  set stopSet : Set ℝ :=
    Set.Icc (0 : ℝ) 1 ∩ (fun s => reweightAtoms D0 (seg s)) ⁻¹' covered with hstopSet
  have hstopClosed : IsClosed stopSet := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc hcoveredClosed
    intro s hs
    exact ((continuousAt_reweightAtoms D0 (hsegPos s hs)).comp
      hsegCont.continuousAt).continuousWithinAt
  have hsegOne : seg 1 = endWeight := by
    funext c
    simp [hseg]
  have hsegZero : seg 0 = startWeight := by
    funext c
    simp [hseg]
  have honeMem : (1 : ℝ) ∈ stopSet := by
    refine ⟨⟨zero_le_one, le_refl 1⟩, ?_⟩
    show AtomsWeak k (reweightAtoms D0 (seg 1))
    rw [hsegOne]
    exact hendCov
  have hbdd : BddBelow stopSet := ⟨0, fun s hs => hs.1.1⟩
  set stopTime : ℝ := sInf stopSet with hstopTime
  have hstopMem : stopTime ∈ stopSet := hstopClosed.csInf_mem ⟨1, honeMem⟩ hbdd
  have hbefore : ∀ s ∈ Set.Icc (0 : ℝ) 1, s < stopTime → s ∉ stopSet :=
    fun s _ hlt hmem => absurd (csInf_le hbdd hmem) (not_le.mpr hlt)
  have hzeroNot : (0 : ℝ) ∉ stopSet := by
    rintro ⟨_, hmem⟩
    have hweak : AtomsWeak k (reweightAtoms D0 (seg 0)) := hmem
    rw [hsegZero, hstart, reweightAtoms_self] at hweak
    obtain ⟨C, hcard, hdom⟩ := hweak
    exact hno C hcard hdom
  have hstopPos : 0 < stopTime := by
    rcases lt_or_eq_of_le hstopMem.1.1 with hlt | heq
    · exact hlt
    · exact absurd (heq ▸ hstopMem) hzeroNot
  set stopWeight : Fin m → ℝ := seg stopTime with hstopWeight
  have hstopWeightPos : ∀ c, 0 < stopWeight c := hsegPos stopTime hstopMem.1
  obtain ⟨floorValue, hfloorPos, hfloorLe⟩ := exists_pos_two_mul_le stopWeight hstopWeightPos
  set spreadSq : ℝ := ∑ c, (endWeight c - startWeight c) ^ 2 with hspreadSq
  have hspreadNonneg : 0 ≤ spreadSq := Finset.sum_nonneg fun c _ => sq_nonneg _
  set backStep : ℝ := min stopTime (floorValue / (2 * (spreadSq + 1))) with hbackStep
  have hbackPos : 0 < backStep := lt_min hstopPos (by positivity)
  have hbackLe : backStep ≤ stopTime := min_le_left _ _
  have hbackSmall : backStep * (2 * (spreadSq + 1)) ≤ floorValue := by
    have := min_le_right stopTime (floorValue / (2 * (spreadSq + 1)))
    rw [← hbackStep, le_div_iff₀ (by positivity)] at this
    exact this
  have hanchorIcc : stopTime - backStep ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [hstopMem.1.2]⟩
  have hanchorNot : stopTime - backStep ∉ stopSet := hbefore _ hanchorIcc (by linarith)
  set anchor : Fin m → ℝ := seg (stopTime - backStep) with hanchor
  have hanchorPos : ∀ c, 0 < anchor c := hsegPos _ hanchorIcc
  set distSq : (Fin m → ℝ) → ℝ := fun weights => ∑ c, (weights c - anchor c) ^ 2 with hdistSq
  have hdistCont : Continuous distSq := by
    refine continuous_finsetSum _ fun c _ => ?_
    exact ((continuous_apply c).sub continuous_const).pow 2
  have hstopDiff : ∀ c, stopWeight c - anchor c = backStep * (endWeight c - startWeight c) := by
    intro c
    simp only [hstopWeight, hanchor, hseg]
    ring
  have hstopDist : distSq stopWeight ≤ floorValue ^ 2 / 4 := by
    have hval : distSq stopWeight = backStep ^ 2 * spreadSq := by
      simp only [hdistSq, hstopDiff, hspreadSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hval]
    have hsq : (backStep * (2 * (spreadSq + 1))) ^ 2 ≤ floorValue ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbackSmall 2
    nlinarith [sq_nonneg backStep, sq_nonneg (spreadSq + 1), hspreadNonneg]
  -- the compact search region around the anchor
  set region : Set (Fin m → ℝ) :=
    {weights | ∀ c, floorValue ≤ weights c} ∩ {weights | ∑ c, weights c = 1}
      ∩ {weights | distSq weights ≤ distSq stopWeight} with hregion
  have hregionClosed : IsClosed region := by
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_le hdistCont continuous_const)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
    · exact isClosed_eq (continuous_finsetSum _ fun c _ => continuous_apply c) continuous_const
  set searchSet : Set (Fin m → ℝ) := region ∩ reweightAtoms D0 ⁻¹' covered with hsearchSet
  have hsearchClosed : IsClosed searchSet := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hregionClosed hcoveredClosed
    intro weights hmem
    exact (continuousAt_reweightAtoms D0
      fun c => lt_of_lt_of_le hfloorPos (hmem.1.1 c)).continuousWithinAt
  have hsearchBounded : Bornology.IsBounded searchSet := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset ?_
    intro weights hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun c => ?_
    have hnonneg : ∀ i, 0 ≤ weights i := fun i => le_trans hfloorPos.le (hmem.1.1.1 i)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg c), ← hmem.1.1.2]
    exact Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ c)
  have hsearchCompact : IsCompact searchSet :=
    Metric.isCompact_of_isClosed_isBounded hsearchClosed hsearchBounded
  have hstopInSearch : stopWeight ∈ searchSet := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show ∀ c, floorValue ≤ stopWeight c
      intro c
      linarith [hfloorLe c]
    · show ∑ c, stopWeight c = 1
      exact hsegSum stopTime
    · show distSq stopWeight ≤ distSq stopWeight
      exact le_refl _
    · exact hstopMem.2
  obtain ⟨nearest, hnearestMem, hnearestMin⟩ :=
    hsearchCompact.exists_isMinOn ⟨stopWeight, hstopInSearch⟩ hdistCont.continuousOn
  -- every covered weight is at least as far from the anchor as the nearest one
  have hfar : ∀ weights : Fin m → ℝ, (∀ c, 0 < weights c) → ∑ c, weights c = 1 →
      AtomsWeak k (reweightAtoms D0 weights) → distSq nearest ≤ distSq weights := by
    intro weights hpos hsum hcov
    by_cases hclose : distSq weights ≤ distSq stopWeight
    · refine hnearestMin ⟨⟨⟨fun c => ?_, hsum⟩, hclose⟩, hcov⟩
      have hterm : ∀ other : Fin m → ℝ, (other c - anchor c) ^ 2 ≤ distSq other := fun other =>
        Finset.single_le_sum (f := fun i => (other i - anchor i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ c)
      have h1 : (weights c - anchor c) ^ 2 ≤ floorValue ^ 2 / 4 :=
        le_trans (hterm weights) (le_trans hclose hstopDist)
      have h2 : (stopWeight c - anchor c) ^ 2 ≤ floorValue ^ 2 / 4 :=
        le_trans (hterm stopWeight) hstopDist
      have h3 := hfloorLe c
      by_contra hlow
      push Not at hlow
      nlinarith [sq_nonneg ((anchor c - weights c) - (stopWeight c - anchor c))]
    · exact le_trans (hnearestMin hstopInSearch) (le_of_lt (not_le.mp hclose))
  have hnearestPos : ∀ c, 0 < nearest c :=
    fun c => lt_of_lt_of_le hfloorPos (hnearestMem.1.1.1 c)
  have hnearestSum : ∑ c, nearest c = 1 := hnearestMem.1.1.2
  have hnearestCov : AtomsWeak k (reweightAtoms D0 nearest) := hnearestMem.2
  have hnearestNe : nearest ≠ anchor := by
    intro heq
    apply hanchorNot
    refine ⟨hanchorIcc, ?_⟩
    show AtomsWeak k (reweightAtoms D0 (seg (stopTime - backStep)))
    rw [← hanchor, ← heq]
    exact hnearestCov
  have hdistPos : 0 < distSq nearest := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hnearestNe
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨c, Finset.mem_univ c, ?_⟩
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hc)))
  set Dstar : WeightedDesign m k := reweight D0 nearest hnearestPos hnearestSum with hDstar
  refine ⟨Dstar, ?_, ?_⟩
  · -- the nearest covered weight is a tie
    rw [isTie_iff_dominating_and_not_strict]
    refine ⟨hnearestCov, fun hstrict => ?_⟩
    have hstrictAtoms : AtomsStrict k (reweightAtoms D0 nearest) := hstrict
    set pull : ℝ → Fin m → ℝ := fun θ c => nearest c + θ * (anchor c - nearest c) with hpull
    have hpullCont : ContinuousAt pull 0 := by
      refine continuousAt_pi.mpr fun c => ?_
      exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    have hpullZero : pull 0 = nearest := by
      funext c
      simp [hpull]
    have hev : ∀ᶠ θ in nhds (0 : ℝ), AtomsStrict k (reweightAtoms D0 (pull θ)) := by
      have hcomp : ContinuousAt (fun θ => reweightAtoms D0 (pull θ)) 0 :=
        ContinuousAt.comp_of_eq (continuousAt_reweightAtoms D0 hnearestPos) hpullCont
          hpullZero
      have hmem : reweightAtoms D0 (pull 0) ∈ {atoms | AtomsStrict k atoms} := by
        rw [hpullZero]
        exact hstrictAtoms
      exact hcomp.eventually ((isOpen_atomsStrict m k).mem_nhds hmem)
    obtain ⟨radius, hradiusPos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set θ : ℝ := min (radius / 2) (1 / 2) with hθ
    have hθpos : 0 < θ := lt_min (by linarith) (by norm_num)
    have hθhalf : θ ≤ 1 / 2 := min_le_right _ _
    have hθdist : dist θ 0 < radius := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hpullPos : ∀ c, 0 < pull θ c := by
      intro c
      have h1 := hnearestPos c
      have h2 := hanchorPos c
      have hform : pull θ c = (1 - θ) * nearest c + θ * anchor c := by
        simp only [hpull]
        ring
      rw [hform]
      nlinarith
    have hpullSum : ∑ c, pull θ c = 1 := by
      simp only [hpull, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hnearestSum]
      have hanchorSum : ∑ c, anchor c = 1 := hsegSum _
      rw [hanchorSum]
      ring
    have hcovθ : AtomsWeak k (reweightAtoms D0 (pull θ)) :=
      atomsWeak_of_atomsStrict (hball hθdist)
    have hle := hfar (pull θ) hpullPos hpullSum hcovθ
    have hpullDist : distSq (pull θ) = (1 - θ) ^ 2 * distSq nearest := by
      simp only [hdistSq, hpull, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hpullDist] at hle
    nlinarith [mul_pos (mul_pos hθpos hdistPos) (by linarith : (0 : ℝ) < 2 - θ)]
  · -- the direction to the anchor is a proximal normal of the covered set
    refine ⟨fun c => anchor c - nearest c, ?_, ?_, ?_⟩
    · intro hzero
      apply hnearestNe
      funext c
      have hc : anchor c - nearest c = 0 := congrFun hzero c
      linarith
    · rw [Finset.sum_sub_distrib, hnearestSum, hsegSum]
      ring
    · intro weights hpos hsum hcov
      have hatoms : (reweight Dstar weights hpos hsum).atom = reweightAtoms D0 weights := by
        rw [reweight_atom_eq_reweightAtoms]
        exact reweightAtoms_reweight D0 nearest weights hnearestPos hnearestSum hpos
      have hcovD0 : AtomsWeak k (reweightAtoms D0 weights) := by
        rw [← hatoms]
        exact hcov
      have hle := hfar weights hpos hsum hcovD0
      show 2 * ∑ c, (weights c - nearest c) * (anchor c - nearest c)
          ≤ ∑ c, (weights c - nearest c) ^ 2
      have hexpand : distSq weights = ∑ c, (weights c - nearest c) ^ 2
          - 2 * ∑ c, (weights c - nearest c) * (anchor c - nearest c) + distSq nearest := by
        simp only [hdistSq]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      linarith

/-- **THE TIE-NORMAL FORM OF THE WEIGHTED CONJECTURE, EVERY SIZE AND RANK.** The weighted
conjecture at `(m, k)` holds iff no tie has a proximal common normal of its dominating caps. -/
theorem gtzWeighted_iff_forall_isTie_not_hasProximalCommonNormal :
    GtzWeighted m k ↔ ∀ D : WeightedDesign m k, IsTie D → ¬ HasProximalCommonNormal D := by
  constructor
  · intro hgtz D _
    exact not_hasProximalCommonNormal_of_gtzWeighted hgtz D
  · intro hties
    by_contra hfail
    obtain ⟨D, htie, hnormal⟩ := exists_isTie_hasProximalCoveredNormal_of_not_gtzWeighted hfail
    exact hties D htie (hasProximalCommonNormal_of_hasProximalCoveredNormal hnormal)

/-- The same equivalence with the covered-set form of the normal. -/
theorem gtzWeighted_iff_forall_isTie_not_hasProximalCoveredNormal :
    GtzWeighted m k ↔ ∀ D : WeightedDesign m k, IsTie D → ¬ HasProximalCoveredNormal D := by
  constructor
  · intro hgtz D _ hnormal
    exact not_hasProximalCommonNormal_of_gtzWeighted hgtz D
      (hasProximalCommonNormal_of_hasProximalCoveredNormal hnormal)
  · intro hties
    by_contra hfail
    obtain ⟨D, htie, hnormal⟩ := exists_isTie_hasProximalCoveredNormal_of_not_gtzWeighted hfail
    exact hties D htie hnormal

/-- **The open segment of a proximal covered normal is uncovered.** At a design with a
proximal covered normal `d`, every positive weight `t + θ d` with `0 < θ < 2` has no
dominating `k`-subset. At the nearest tie of the backward half this is the segment to the
uncovered anchor. -/
theorem not_hasDominatingSubset_of_hasProximalCoveredNormal (D : WeightedDesign m k)
    (direction : Fin m → ℝ) (hne : direction ≠ 0)
    (hnormal : ∀ (newWeight : Fin m → ℝ) (hpos : ∀ c, 0 < newWeight c)
      (hsum : ∑ c, newWeight c = 1),
      HasDominatingSubset (reweight D newWeight hpos hsum) →
        2 * ∑ c, (newWeight c - D.weight c) * direction c
          ≤ ∑ c, (newWeight c - D.weight c) ^ 2)
    (θ : ℝ) (hθpos : 0 < θ) (hθlt : θ < 2)
    (hpos : ∀ c, 0 < D.weight c + θ * direction c)
    (hsum : ∑ c, (D.weight c + θ * direction c) = 1) :
    ¬ HasDominatingSubset (reweight D (fun c => D.weight c + θ * direction c) hpos hsum) := by
  intro hcov
  have hineq := hnormal _ hpos hsum hcov
  simp only [add_sub_cancel_left] at hineq
  have hlen : 0 < ∑ c, direction c ^ 2 := by
    have := selfDotProduct_pos hne
    simpa [dotProduct, pow_two] using this
  have hleft : 2 * ∑ c, θ * direction c * direction c = 2 * θ * ∑ c, direction c ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hright : ∑ c, (θ * direction c) ^ 2 = θ ^ 2 * ∑ c, direction c ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hleft, hright] at hineq
  nlinarith [mul_pos hθpos hlen]

/-! ## 7. The `(6,3)` cell -/

/-- **THE TIE-NORMAL FORM AT `(6,3)`.** No `(6,3)` tie has a nonzero weight direction of zero
sum that is a proximal normal of all its dominating caps. This Prop is EQUIVALENT to
`GtzWeighted 6 3` (`Gtz.gtzWeighted_six_three_iff_tieNormalFormSixThree`). -/
def TieNormalFormSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → ¬ HasProximalCommonNormal D

theorem gtzWeighted_six_three_iff_tieNormalFormSixThree :
    GtzWeighted 6 3 ↔ TieNormalFormSixThree :=
  gtzWeighted_iff_forall_isTie_not_hasProximalCommonNormal

/-- Under `GtzWeighted 6 3`, every atom of a `(6,3)` tie lies in a dominating triple whose
gap kernel is not orthogonal to the atom: the `(6,3)` form of the `(5,3)` kernel law. -/
theorem sixThree_isTie_kernel_not_orthogonal_of_gtzWeighted (hgtz : GtzWeighted 6 3)
    (D : WeightedDesign 6 3) (htie : IsTie D) (x : Fin 6) :
    ∃ B : Finset (Fin 6), B.card = 3 ∧ x ∈ B ∧ Dominates D B ∧
      ∀ probe : Fin 3 → ℝ, (subsetSum D B - 1) *ᵥ probe = 0 → probe ≠ 0 →
        D.atom x ⬝ᵥ probe ≠ 0 :=
  exists_dominating_mem_kernel_not_orthogonal_of_gtzWeighted hgtz D htie x

/-- **A counterexample to `(6,3)` has a tie with one dominating triple, or with dominating
triples that miss a common atom.** The contrapositive of the kernel covering law: when some
`(6,3)` tie has an atom in no dominating triple, `GtzWeighted 6 3` fails. -/
theorem not_gtzWeighted_six_three_of_isTie_of_uncovered_atom (D : WeightedDesign 6 3)
    (htie : IsTie D) (x : Fin 6)
    (huncovered : ∀ B : Finset (Fin 6), B.card = 3 → Dominates D B → x ∉ B) :
    ¬ GtzWeighted 6 3 := by
  intro hgtz
  obtain ⟨B, hcard, hmem, hdom⟩ := exists_dominating_mem_of_gtzWeighted hgtz D htie x
  exact huncovered B hcard hdom hmem

/-! ## 8. The dominating family at a proximal normal is an upper family -/

/-- **A DOMINATING CAP IS AN UPPER SET OF THE NORMAL.** Take a proximal normal `d` of one
dominating cap `C`. Then `d` is at least as large on `C` as off `C`: a small move of weight
from `c ∈ C` to `x ∉ C` keeps `C` dominating (domination is down-closed on `C`), and the
proximal inequality reads `d_x - d_c ≤ ε` for every small `ε > 0`. -/
theorem le_of_mem_of_not_mem_of_proximal (D : WeightedDesign m k) (C : Finset (Fin m))
    (hdom : Dominates D C) (direction : Fin m → ℝ)
    (hprox : ∀ (newWeight : Fin m → ℝ) (hpos : ∀ c, 0 < newWeight c)
      (hsum : ∑ c, newWeight c = 1), Dominates (reweight D newWeight hpos hsum) C →
        2 * ∑ c, (newWeight c - D.weight c) * direction c
          ≤ ∑ c, (newWeight c - D.weight c) ^ 2)
    (inside : Fin m) (hinside : inside ∈ C) (outside : Fin m) (houtside : outside ∉ C) :
    direction outside ≤ direction inside := by
  classical
  by_contra hlt
  push Not at hlt
  have hne : outside ≠ inside := fun heq => houtside (heq ▸ hinside)
  set ε : ℝ := min (D.weight inside / 2) ((direction outside - direction inside) / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith [D.weight_pos inside]) (by linarith)
  have hεweight : ε ≤ D.weight inside / 2 := min_le_left _ _
  have hεgap : ε ≤ (direction outside - direction inside) / 2 := min_le_right _ _
  set shift : Fin m → ℝ := fun i => (if i = outside then ε else 0) - (if i = inside then ε else 0)
    with hshift
  have hshiftOut : shift outside = ε := by simp [hshift, hne]
  have hshiftIn : shift inside = -ε := by simp [hshift, hne.symm]
  have hshiftElse : ∀ i, i ≠ outside → i ≠ inside → shift i = 0 := by
    intro i ho hi
    simp [hshift, ho, hi]
  set newWeight : Fin m → ℝ := fun i => D.weight i + shift i with hnew
  have hpos : ∀ i, 0 < newWeight i := by
    intro i
    have hw := D.weight_pos i
    simp only [hnew]
    by_cases hi : i = inside
    · subst hi
      rw [hshiftIn]
      linarith
    · by_cases ho : i = outside
      · subst ho
        rw [hshiftOut]
        linarith
      · rw [hshiftElse i ho hi]
        linarith
  have hshiftSum : ∑ i, shift i = 0 := by
    simp only [hshift, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hsum : ∑ i, newWeight i = 1 := by
    simp only [hnew, Finset.sum_add_distrib, hshiftSum, D.weight_sum_one, add_zero]
  have hbase : Dominates (reweight D D.weight D.weight_pos D.weight_sum_one) C := by
    show (atomFamilySum (reweightAtoms D D.weight) C - 1).PosSemidef
    rw [reweightAtoms_self]
    exact hdom
  have hdomNew : Dominates (reweight D newWeight hpos hsum) C := by
    refine dominates_reweight_of_le D C D.weight newWeight D.weight_pos D.weight_sum_one hpos
      hsum (fun i hi => ?_) hbase
    have hio : i ≠ outside := fun heq => houtside (heq ▸ hi)
    simp only [hnew]
    by_cases hii : i = inside
    · subst hii
      rw [hshiftIn]
      linarith
    · rw [hshiftElse i hio hii]
      linarith
  have hineq := hprox newWeight hpos hsum hdomNew
  have hdiff : ∀ i, newWeight i - D.weight i = shift i := fun i => by simp [hnew]
  simp only [hdiff] at hineq
  have hlin : ∑ i, shift i * direction i = ε * direction outside - ε * direction inside := by
    simp only [hshift, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hquad : ∑ i, shift i ^ 2 = 2 * ε ^ 2 := by
    have hpoint : ∀ i, shift i ^ 2
        = (if i = outside then ε ^ 2 else 0) + (if i = inside then ε ^ 2 else 0) := by
      intro i
      simp only [hshift]
      by_cases ho : i = outside
      · have hi : i ≠ inside := ho ▸ hne
        simp [ho, hne]
      · by_cases hi : i = inside
        · simp [hi, hne.symm]
        · simp [ho, hi]
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hlin, hquad] at hineq
  nlinarith

/-- **AN UPPER FAMILY IS PINNED OR AVOIDING.** Take a nonconstant vector `d` and a family of
`k`-subsets, each an upper set of `d`. Either every member contains one common atom (an
argmax of `d`), or every member misses one common atom (an argmin of `d`). -/
theorem pinned_or_avoiding_of_upper (direction : Fin m → ℝ)
    (hnonconst : ∃ a b, direction a ≠ direction b) (member : Finset (Fin m) → Prop)
    (hcard : ∀ C, member C → C.card = k)
    (hupper : ∀ C, member C → ∀ c ∈ C, ∀ x, x ∉ C → direction x ≤ direction c) :
    (∃ x, ∀ C, member C → x ∈ C) ∨ (∃ x, ∀ C, member C → x ∉ C) := by
  classical
  obtain ⟨a, b, hab⟩ := hnonconst
  have hnonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨a, Finset.mem_univ a⟩
  obtain ⟨top, _, htop⟩ := Finset.exists_max_image Finset.univ direction hnonempty
  obtain ⟨bottom, _, hbottom⟩ := Finset.exists_min_image Finset.univ direction hnonempty
  have hgap : direction bottom < direction top := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact lt_of_le_of_lt (hbottom a (Finset.mem_univ a))
        (lt_of_lt_of_le hlt (htop b (Finset.mem_univ b)))
    · exact lt_of_le_of_lt (hbottom b (Finset.mem_univ b))
        (lt_of_lt_of_le hlt (htop a (Finset.mem_univ a)))
  set peak : Finset (Fin m) := Finset.univ.filter fun i => direction i = direction top
    with hpeak
  by_cases hsmall : peak.card ≤ k
  · refine Or.inl ⟨top, fun C hC => ?_⟩
    by_contra hnot
    have hsub : C ⊆ peak := by
      intro c hc
      have := hupper C hC c hc top hnot
      simp only [hpeak, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_antisymm (htop c (Finset.mem_univ c)) this
    have heq : C = peak := Finset.eq_of_subset_of_card_le hsub (by rw [hcard C hC]; exact hsmall)
    exact hnot (heq ▸ by simp [hpeak])
  · refine Or.inr ⟨bottom, fun C hC hmem => ?_⟩
    have hsup : peak ⊆ C := by
      intro z hz
      by_contra hzC
      have hval : direction z = direction top := by
        simpa [hpeak] using hz
      have := hupper C hC bottom hmem z hzC
      linarith
    have := Finset.card_le_card hsup
    rw [hcard C hC] at this
    exact hsmall this

/-- A nonzero vector of zero sum is nonconstant. -/
theorem exists_ne_of_ne_zero_of_sum_eq_zero (direction : Fin m → ℝ) (hne : direction ≠ 0)
    (hsum : ∑ c, direction c = 0) : ∃ a b, direction a ≠ direction b := by
  classical
  by_contra hconst
  push Not at hconst
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  have hall : ∀ c, direction c = direction a := fun c => hconst c a
  have : ∑ c, direction c = (Fintype.card (Fin m) : ℝ) * direction a := by
    simp [hall, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at this
  have hcardPos : (0 : ℝ) < Fintype.card (Fin m) := by
    have : 0 < Fintype.card (Fin m) := Fintype.card_pos_iff.mpr ⟨a⟩
    exact_mod_cast this
  have : direction a = 0 := by
    rcases mul_eq_zero.mp this.symm with h | h
    · linarith
    · exact h
  exact ha this

/-- **THE COUNTEREXAMPLE SHAPE, EVERY SIZE AND RANK.** When the weighted conjecture fails, some
tie has its dominating `k`-subsets PINNED (all contain one atom) or AVOIDING (all miss one
atom). Under the conjecture the avoiding shape never occurs
(`Gtz.exists_dominating_mem_of_gtzWeighted`). -/
theorem exists_isTie_pinned_or_avoiding_of_not_gtzWeighted (hfail : ¬ GtzWeighted m k) :
    ∃ D : WeightedDesign m k, IsTie D ∧
      ((∃ x, ∀ C : Finset (Fin m), C.card = k → Dominates D C → x ∈ C) ∨
        (∃ x, ∀ C : Finset (Fin m), C.card = k → Dominates D C → x ∉ C)) := by
  obtain ⟨D, htie, direction, hne, hsum, hcovered⟩ :=
    exists_isTie_hasProximalCoveredNormal_of_not_gtzWeighted hfail
  refine ⟨D, htie, ?_⟩
  have hup := pinned_or_avoiding_of_upper direction
    (exists_ne_of_ne_zero_of_sum_eq_zero direction hne hsum)
    (fun C => C.card = k ∧ Dominates D C) (fun C hC => hC.1)
    (fun C hC c hc x hx => le_of_mem_of_not_mem_of_proximal D C hC.2 direction
      (fun newWeight hpos hsumOne hdom => hcovered newWeight hpos hsumOne ⟨C, hC.1, hdom⟩)
      c hc x hx)
  rcases hup with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact Or.inl ⟨x, fun C hcard hdom => hx C ⟨hcard, hdom⟩⟩
  · exact Or.inr ⟨x, fun C hcard hdom => hx C ⟨hcard, hdom⟩⟩

/-- **THE PINNED REDUCTION.** The weighted conjecture holds as soon as no tie has its
dominating `k`-subsets pinned at one atom: the avoiding shape is excluded by the kernel
covering law only under the conjecture, so both shapes enter the hypothesis. -/
theorem gtzWeighted_of_forall_isTie_not_pinned_not_avoiding
    (hties : ∀ D : WeightedDesign m k, IsTie D →
      (¬ ∃ x, ∀ C : Finset (Fin m), C.card = k → Dominates D C → x ∈ C) ∧
      (¬ ∃ x, ∀ C : Finset (Fin m), C.card = k → Dominates D C → x ∉ C)) :
    GtzWeighted m k := by
  by_contra hfail
  obtain ⟨D, htie, hshape⟩ := exists_isTie_pinned_or_avoiding_of_not_gtzWeighted hfail
  rcases hshape with hpin | havoid
  · exact (hties D htie).1 hpin
  · exact (hties D htie).2 havoid

end Gtz
