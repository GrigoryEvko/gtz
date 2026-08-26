/-
# Compactness under a LEVERAGE CAP, with zero weights admitted

`Gtz.isCompact_collaredSet` (Gtz/Design/CollaredCompact.lean:165) compactifies
the configuration space with a WEIGHT FLOOR.  A weight floor is the incorrect
hypothesis for a lane that must include the boundary of the weight simplex.  This
file gives the analogue under a LEVERAGE CAP, and it admits a weight of zero.

## Why the cap is the weaker hypothesis, and why the lane asks for the weaker one

`Gtz.leverage_le_inv_floor_of_parseval` (:86) proves that Parseval plus a weight
floor caps every leverage at `1 / weightFloor`.  The implication runs ONE WAY.
`Gtz.collaredSet_subset_cappedSet` records that direction in the kernel.

The opposite direction is FALSE, and `Gtz.cappedSet_not_subset_collaredSet` is
the kernel witness.  A configuration can send a weight to zero and keep every
leverage inside the cap.  Zero is less than every positive weight floor.  The cap
is strictly weaker, and the escape stratum of the residual lane is exactly there.

## What this file establishes

* `Gtz.cappedSet` — Parseval, nonnegative weights, unit weight sum, and a
  leverage cap, as a subset of the ambient product space
* `Gtz.isClosed_cappedSet` — every defining clause is a non-strict polynomial
  condition
* `Gtz.isCompact_cappedSet` — closed and bounded in a finite-dimensional space
* `Gtz.exists_isMinOn_cappedSet` — a continuous objective attains its minimum
* `Gtz.design_mem_cappedSet` — the bridge from a `Gtz.WeightedDesign`
* `Gtz.collaredSet_subset_cappedSet` and `Gtz.cappedSet_not_subset_collaredSet`
  — the one-way relation between the two hypotheses.

## The cap asks for no positivity

`Gtz.isCompact_cappedSet` takes no sign hypothesis on the cap.  A negative cap
gives the empty set, because a leverage is a sum of squares.  The empty set is
compact.  A call site that carries `0 < leverageCap` does not pass it.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Design.CollaredCompact

namespace Gtz

open Matrix

/-- The capped configuration set: atom families with weights that satisfy
Parseval, weight nonnegativity, the weight-sum normalization, and a leverage
cap.  The weights are NOT bounded away from zero. -/
def cappedSet (m k : ℕ) (leverageCap : ℝ) :
    Set ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) :=
  { config |
      (∑ c, config.2 c • atomMatrix (config.1 c)) = 1
      ∧ (∀ c, 0 ≤ config.2 c)
      ∧ (∑ c, config.2 c) = 1
      ∧ ∀ c, leverageOf (config.1 c) ≤ leverageCap }

/-- Every design whose leverages respect the cap has its configuration in the
set.  A design has strictly positive weights, and the set asks only for
nonnegative ones. -/
theorem design_mem_cappedSet {m k : ℕ} (D : WeightedDesign m k)
    {leverageCap : ℝ} (hcap : ∀ c, leverageOf (D.atom c) ≤ leverageCap) :
    (D.atom, D.weight) ∈ cappedSet m k leverageCap :=
  ⟨D.isParseval, fun c => (D.weight_pos c).le, D.weight_sum_one, hcap⟩

/-- **A WEIGHT FLOOR GIVES A LEVERAGE CAP.**  This is the one direction that
holds.  The cap is `1 / weightFloor`, and `Gtz.leverage_le_inv_floor_of_parseval`
supplies it. -/
theorem collaredSet_subset_cappedSet (m k : ℕ) {weightFloor : ℝ}
    (hfloor : 0 < weightFloor) :
    collaredSet m k weightFloor ⊆ cappedSet m k (1 / weightFloor) := by
  rintro ⟨atoms, weights⟩ ⟨hparseval, hsum, hweights, _hheavy⟩
  exact ⟨hparseval, fun c => le_trans hfloor.le (hweights c), hsum,
    fun c => leverage_le_inv_floor_of_parseval hparseval hfloor hweights c⟩

/-! ## The cap is strictly weaker

One configuration of size two and rank one carries a weight of zero.  It sits
inside every leverage cap at one, and inside no positive weight floor. -/

/-- The two atoms of the witness: one unit vector, and the zero vector. -/
def capWitnessAtoms : Fin 2 → Fin 1 → ℝ := ![![1], ![0]]

/-- The two weights of the witness: all the mass on the first atom. -/
def capWitnessWeights : Fin 2 → ℝ := ![1, 0]

/-- The witness satisfies Parseval at rank one. -/
theorem capWitness_isParseval :
    (∑ c, capWitnessWeights c • atomMatrix (capWitnessAtoms c)) = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [capWitnessAtoms, capWitnessWeights, Fin.sum_univ_two, atomMatrix]

/-- The witness lies in the capped set at cap one. -/
theorem capWitness_mem_cappedSet :
    (capWitnessAtoms, capWitnessWeights) ∈ cappedSet 2 1 1 := by
  refine ⟨capWitness_isParseval, ?_, ?_, ?_⟩
  · intro c
    fin_cases c <;> norm_num [capWitnessWeights]
  · norm_num [capWitnessWeights, Fin.sum_univ_two]
  · intro c
    fin_cases c <;>
      norm_num [capWitnessAtoms, leverageOf, Fin.sum_univ_one]

/-- **A LEVERAGE CAP DOES NOT GIVE A WEIGHT FLOOR.**  The witness has a weight of
zero, and zero is less than every positive weight floor.  The capped set is not
inside any collared set, and the two hypotheses are not interchangeable. -/
theorem cappedSet_not_subset_collaredSet {weightFloor : ℝ} (hfloor : 0 < weightFloor) :
    ¬ cappedSet 2 1 1 ⊆ collaredSet 2 1 weightFloor := by
  intro hsubset
  have hmem := hsubset capWitness_mem_cappedSet
  have hsecond : weightFloor ≤ capWitnessWeights 1 := hmem.2.2.1 1
  rw [show capWitnessWeights 1 = 0 by norm_num [capWitnessWeights]] at hsecond
  exact absurd hsecond (not_le.mpr hfloor)

/-! ## Closedness and compactness -/

/-- **The capped class is closed**: Parseval, weight nonnegativity, the weight
sum and the leverage cap are all non-strict polynomial conditions.  The set is an
intersection of preimages of closed sets under continuous maps. -/
theorem isClosed_cappedSet (m k : ℕ) (leverageCap : ℝ) :
    IsClosed (cappedSet m k leverageCap) := by
  have hatomEntryCont : ∀ (c : Fin m) (i : Fin k),
      Continuous fun config : (Fin m → Fin k → ℝ) × (Fin m → ℝ)
        => config.1 c i :=
    fun c i => by fun_prop
  have hweightCont : ∀ c : Fin m,
      Continuous fun config : (Fin m → Fin k → ℝ) × (Fin m → ℝ)
        => config.2 c :=
    fun c => by fun_prop
  have hparsevalCont :
      Continuous fun config : (Fin m → Fin k → ℝ) × (Fin m → ℝ)
        => ∑ c, config.2 c • atomMatrix (config.1 c) := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun c _ =>
      (hweightCont c).mul ((hatomEntryCont c i).mul (hatomEntryCont c j))
  have hparsevalClosed :
      IsClosed {config : (Fin m → Fin k → ℝ) × (Fin m → ℝ) |
        (∑ c, config.2 c • atomMatrix (config.1 c)) = 1} :=
    isClosed_eq hparsevalCont continuous_const
  have hnonnegClosed :
      IsClosed {config : (Fin m → Fin k → ℝ) × (Fin m → ℝ) |
        ∀ c, 0 ≤ config.2 c} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun c =>
      isClosed_le continuous_const (hweightCont c)
  have hsumClosed :
      IsClosed {config : (Fin m → Fin k → ℝ) × (Fin m → ℝ) |
        (∑ c, config.2 c) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun c _ => hweightCont c)
      continuous_const
  have hcapClosed :
      IsClosed {config : (Fin m → Fin k → ℝ) × (Fin m → ℝ) |
        ∀ c, leverageOf (config.1 c) ≤ leverageCap} := by
    rw [Set.setOf_forall]
    refine isClosed_iInter fun c => isClosed_le ?_ continuous_const
    simp only [leverageOf]
    exact continuous_finsetSum _ fun i _ => (hatomEntryCont c i).pow 2
  exact hparsevalClosed.inter (hnonnegClosed.inter
    (hsumClosed.inter hcapClosed))

/-- **THE CAPPED CLASS IS COMPACT.**  Closed by `Gtz.isClosed_cappedSet`.
Bounded because the cap bounds every squared atom entry directly, and the weight
simplex bounds every weight by one.  Closed and bounded in a finite-dimensional
space gives compact.

The cap carries no sign hypothesis.  A negative cap gives the empty set. -/
theorem isCompact_cappedSet (m k : ℕ) (leverageCap : ℝ) :
    IsCompact (cappedSet m k leverageCap) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_cappedSet m k leverageCap) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (Real.sqrt leverageCap) 1, ?_⟩
  rintro ⟨atoms, weights⟩ ⟨_hparseval, hnonneg, hsum, hcap⟩
  have hatomsNorm : ‖atoms‖ ≤ Real.sqrt leverageCap := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro c
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (le_trans (atom_entry_sq_le_leverage (atoms c) i) (hcap c))
  have hweightsNorm : ‖weights‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro c
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg c)]
    exact weight_le_one_of_sum_one hsum hnonneg c
  calc ‖((atoms, weights) : (Fin m → Fin k → ℝ) × (Fin m → ℝ))‖
      = max ‖atoms‖ ‖weights‖ := rfl
    _ ≤ max (Real.sqrt leverageCap) 1 :=
        max_le_max hatomsNorm hweightsNorm

/-! ## Attainment, which is the form the lane consumes -/

/-- One design that respects the cap makes the capped class nonempty. -/
theorem cappedSet_nonempty_of_design {m k : ℕ} (D : WeightedDesign m k)
    {leverageCap : ℝ} (hcap : ∀ c, leverageOf (D.atom c) ≤ leverageCap) :
    (cappedSet m k leverageCap).Nonempty :=
  ⟨(D.atom, D.weight), design_mem_cappedSet D hcap⟩

/-- **ATTAINMENT ON THE CAPPED CLASS.**  The extreme value theorem against
`Gtz.isCompact_cappedSet`.  A continuous objective attains its minimum on the
capped class.  A weight of zero is admitted at the minimiser. -/
theorem exists_isMinOn_cappedSet {m k : ℕ} {leverageCap : ℝ}
    (hnonempty : (cappedSet m k leverageCap).Nonempty)
    {objective : ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) → ℝ}
    (hcontinuous : Continuous objective) :
    ∃ minimiser ∈ cappedSet m k leverageCap,
      ∀ other ∈ cappedSet m k leverageCap, objective minimiser ≤ objective other := by
  obtain ⟨minimiser, hmember, hmin⟩ :=
    (isCompact_cappedSet m k leverageCap).exists_isMinOn hnonempty hcontinuous.continuousOn
  exact ⟨minimiser, hmember, fun other hother => isMinOn_iff.mp hmin other hother⟩

end Gtz
