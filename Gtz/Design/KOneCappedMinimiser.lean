/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Design.CappedCompact
import Gtz.Quantitative.MarginContinuity
import Gtz.Quantitative.StrictDomination
import Gtz.Design.StratumEmptinessLedger
import Gtz.Wave.KOneRealPredicate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The anchored-pair margin attains its minimum on the capped class

`Gtz.isCompact_cappedSet` (Gtz/Design/CappedCompact.lean) compactifies the
configuration space under a LEVERAGE CAP, with a weight of zero admitted.  That
theorem asks a continuous objective of its caller, and the anchored-pair lane owns
the objective.  This module supplies it, and it converts the lane's target from a
statement about ALL configurations into a statement about ONE configuration.

## The objective

`Gtz.kOne_isTie_iff_avoidingRefusals_of_hasKOneDominator` says that a design with
an anchored-pair dominator is a boundary system exactly when every triple that
MISSES the live pair refuses.  At `(6,3)` sixteen of the twenty triples carry the
whole stratum.  `Gtz.kOneMargin` is the largest gap eigenvalue over that gate
family, and the refusal condition is exactly `Gtz.kOneMargin ≤ 0`.

## What this module establishes

* `Gtz.avoidingGates` — the gate family, and `Gtz.avoidingGates_nonempty`
* `Gtz.kOneMargin` — the objective, and `Gtz.continuous_kOneMargin`
* `Gtz.kOneClass` — the four closed side conditions of the lane, and
  `Gtz.isClosed_kOneClass`
* `Gtz.exists_isMinOn_kOneCappedSet` — the minimiser, from
  `Gtz.exists_isMinOn_cappedSet_inter`
* `Gtz.kOneMargin_nonpos_of_isTie` — a boundary system pushes the margin down
* `Gtz.kOneCappedSet_hasNoTie_of_min_pos` — **THE CONVERSION.**  A positive margin
  at ONE minimiser empties the whole class of boundary systems
* `Gtz.exists_admissible_constants` — every primitive boundary system of the
  stratum supplies its own cap, separation and pair floor
* `Gtz.not_hasKOneDominator_sixThree_of_forall_heavyClass_pos` — **THE HEADLINE.**
  The missing theorem of the lane at six labels, reduced to one minimiser for each
  class, with NO heaviness hypothesis and NO weight floor
* `Gtz.design_mem_heavyClass_of_isTie_six` — why the heavy clause is free at six
  labels: `Gtz.leverage_one_le_of_isTie_sixThree` gives it from the tie alone
* `Gtz.lambdaMinMat_mono` — the least eigenvalue is monotone for the Loewner order
* `Gtz.erasure_le_of_weight_zero` — the trap that the heavy clause repairs.

## The margin is stated in the shifted form of the survey

`Gtz.lambdaMinMat_sub_one` records that `λ_min(M - 1) = λ_min(M) - 1`, so the
`sup'` form used here and the survey's `max λ_min(S_T - 1)` are the same number.

## WHAT THE CAP DOES NOT DO, and this is a trap

A weight of zero is admitted, and at a zero weight the Parseval ledger says
NOTHING about the atom.  `Gtz.erasure_le_of_weight_zero` sends such an atom to the
ZERO VECTOR inside the capped class and lowers no gate.  So the capped class of
size `m` REACHES the cell of size `m - 1`, and a positivity claim under a cap
alone also claims positivity for the smaller cell.

The proportionality separation of `Gtz.kOneClass` blocks the erasure, but a design
supplies that constant as a positive and ARBITRARILY SMALL number.  So a claim of
positivity on every admissible class is a claim about the smaller cells too.

`Gtz.heavyClass` is the repair, and it needs no weight floor.  A zero atom carries
leverage zero and fails the heavy clause
(`Gtz.not_mem_heavyClass_of_atom_eq_zero`).  The clause is closed
(`Gtz.isClosed_heavyClass`), every all-heavy design satisfies it, and
`Gtz.exists_isMinOn_kOneCappedSet_heavy` is the repaired attainment.

The heavy clause removes the ERASURE and not the whole boundary.  A weight of zero
at an atom of leverage one or more is still admitted.  What the clause buys is
this: the triples through such an atom are no longer free refusals, because the
refusal of a triple through an atom of small leverage came from that leverage.  So
the heavy class is a strict strengthening of the lane's target, and it is not yet
a proof that the cell of size `m` is separated from its predecessor.

## The cap carries no field information

A leverage cap is field-blind, and the complex `(6,3)` witness inhabits this
stratum.  So a positive minimum under a cap ALONE cannot be the whole kill.  The
attainment is a reduction of the search space, not a proof of emptiness.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the gate family -/

/-- **THE GATE FAMILY OF THE ANCHORED-PAIR STRATUM.**  The triples of three labels
that do NOT contain the whole live pair.  At `(6,3)` this family has sixteen
members, and the four triples that it drops are the free refusals of
`Gtz.kOne_not_posDef_pairTriple_of_hasKOneDominator`. -/
def avoidingGates (m : ℕ) (liveLeft liveRight : Fin m) : Finset (Finset (Fin m)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (Fin m))).filter
    (fun T => ¬ (liveLeft ∈ T ∧ liveRight ∈ T))

theorem mem_avoidingGates {liveLeft liveRight : Fin m} {T : Finset (Fin m)} :
    T ∈ avoidingGates m liveLeft liveRight ↔
      T.card = 3 ∧ ¬ (liveLeft ∈ T ∧ liveRight ∈ T) := by
  rw [avoidingGates, Finset.mem_filter, Finset.mem_powersetCard_univ]

/-- **THE GATE FAMILY IS NOT EMPTY.**  From four labels or more, three labels that
miss the right live one are available. -/
theorem avoidingGates_nonempty (hm : 4 ≤ m) (liveLeft liveRight : Fin m) :
    (avoidingGates m liveLeft liveRight).Nonempty := by
  classical
  have hcard : 3 ≤ ((Finset.univ : Finset (Fin m)).erase liveRight).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨T, mem_avoidingGates.mpr ⟨hTcard, ?_⟩⟩
  rintro ⟨_, hright⟩
  exact (Finset.notMem_erase liveRight Finset.univ) (hsub hright)

/-- At six labels the family has exactly sixteen members. -/
theorem card_avoidingGates_six (liveLeft liveRight : Fin 6) (hlr : liveLeft ≠ liveRight) :
    (avoidingGates 6 liveLeft liveRight).card = 16 := by
  revert hlr
  revert liveLeft liveRight
  decide

/-! ## Part 2 — the objective -/

/-- **THE ANCHORED-PAIR MARGIN.**  The largest gap eigenvalue over the triples that
miss the live pair.  A boundary system with an anchored-pair dominator has this
number at zero or less. -/
noncomputable def kOneMargin (liveLeft liveRight : Fin m)
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)) : ℝ :=
  ((avoidingGates m liveLeft liveRight).sup' hNe
    fun T => lambdaMinMat (subsetSumRaw config T)) - 1

/-- **THE MARGIN IS CONTINUOUS.**  The shipped Weyl bound of
`Gtz.lipschitzWith_lambdaMinCLM` through the matrix bridge and a finite `sup'`.
This is the hypothesis that `Gtz.exists_isMinOn_cappedSet` asks of its caller. -/
theorem continuous_kOneMargin (liveLeft liveRight : Fin m)
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty) :
    Continuous (kOneMargin liveLeft liveRight hNe) :=
  continuous_dominationMargin (avoidingGates m liveLeft liveRight) hNe

/-- The raw subset moment at a design's configuration is the design's subset sum. -/
theorem subsetSumRaw_design {k : ℕ} (D : WeightedDesign m k) (C : Finset (Fin m)) :
    subsetSumRaw (D.atom, D.weight) C = subsetSum D C := rfl

/-! ## Part 3 — the shifted form of the survey -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

omit [Nontrivial E] in
/-- The Rayleigh value of the identity at a nonzero vector is one. -/
theorem rayleighQuotient_id (x : E) (hx : x ≠ 0) :
    (ContinuousLinearMap.id ℝ E).rayleighQuotient x = 1 := by
  show (ContinuousLinearMap.id ℝ E).reApplyInnerSelf x / ‖x‖ ^ 2 = 1
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  simp only [ContinuousLinearMap.id_apply, RCLike.re_to_real, real_inner_self_eq_norm_sq]
  exact div_self (by positivity)

/-- **THE SHIFT LAW FOR THE RAYLEIGH INFIMUM.**  Subtracting the identity lowers
every Rayleigh value by one, so it lowers the infimum by one. -/
theorem lambdaMinCLM_sub_id (T : E →L[ℝ] E) :
    lambdaMinCLM (T - ContinuousLinearMap.id ℝ E) = lambdaMinCLM T - 1 := by
  have hval : ∀ x : {x : E // x ≠ 0},
      (T - ContinuousLinearMap.id ℝ E).rayleighQuotient (x : E)
        = T.rayleighQuotient (x : E) - 1 := by
    intro x
    have hdecomp : T = (T - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E := by
      abel
    have hsum : T.rayleighQuotient (x : E)
        = (T - ContinuousLinearMap.id ℝ E).rayleighQuotient (x : E)
          + (ContinuousLinearMap.id ℝ E).rayleighQuotient (x : E) := by
      conv_lhs => rw [hdecomp]
      rw [ContinuousLinearMap.rayleighQuotient_add]
    rw [hsum, rayleighQuotient_id (x : E) x.2]
    ring
  refine le_antisymm ?_ ?_
  · have hbound : ∀ x : {x : E // x ≠ 0},
        lambdaMinCLM (T - ContinuousLinearMap.id ℝ E) + 1 ≤ T.rayleighQuotient (x : E) := by
      intro x
      have h := ciInf_le (rayleigh_bddBelow (T - ContinuousLinearMap.id ℝ E)) x
      rw [hval x] at h
      simp only [lambdaMinCLM] at h ⊢
      linarith
    have := le_ciInf hbound
    simp only [lambdaMinCLM] at this ⊢
    linarith
  · have hbound : ∀ x : {x : E // x ≠ 0},
        lambdaMinCLM T - 1 ≤ (T - ContinuousLinearMap.id ℝ E).rayleighQuotient (x : E) := by
      intro x
      have h := ciInf_le (rayleigh_bddBelow T) x
      rw [hval x]
      simp only [lambdaMinCLM] at h ⊢
      linarith
    have := le_ciInf hbound
    simpa only [lambdaMinCLM] using this

end Shift

/-- **THE MATRIX SHIFT LAW.**  `λ_min(M - 1) = λ_min(M) - 1`.  So the `sup'` form
of `Gtz.kOneMargin` and the survey's `max λ_min(S_T - 1)` are one number. -/
theorem lambdaMinMat_sub_one {k : ℕ} [Nonempty (Fin k)] (M : Matrix (Fin k) (Fin k) ℝ) :
    lambdaMinMat (M - 1) = lambdaMinMat M - 1 := by
  have hmap : Matrix.toEuclideanCLM (𝕜 := ℝ) (M - 1)
      = Matrix.toEuclideanCLM (𝕜 := ℝ) M - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [map_sub, map_one]
    rfl
  rw [lambdaMinMat, hmap, lambdaMinCLM_sub_id, lambdaMinMat]

/-- A finite supremum of real values shifts with a constant. -/
theorem sup'_sub_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    s.sup' hs f - c = s.sup' hs fun a => f a - c := by
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le hs _ fun a ha => ?_
    have hle := Finset.le_sup' (fun a => f a - c) ha
    linarith
  · refine Finset.sup'_le hs _ fun a ha => ?_
    have hle := Finset.le_sup' f ha
    linarith

/-- The margin in the survey's own shifted vocabulary. -/
theorem kOneMargin_eq_sup'_gap (liveLeft liveRight : Fin m)
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)) :
    kOneMargin liveLeft liveRight hNe config
      = (avoidingGates m liveLeft liveRight).sup' hNe
          fun T => lambdaMinMat (subsetSumRaw config T - 1) := by
  rw [kOneMargin, sup'_sub_const]
  exact Finset.sup'_congr _ rfl fun T _ => (lambdaMinMat_sub_one _).symm

/-! ## Part 4 — the closed side conditions of the lane -/

/-- Every atom entry is continuous in the configuration. -/
theorem continuous_configEntry (i : Fin m) (r : Fin 3) :
    Continuous fun config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) => config.1 i r := by
  fun_prop

/-- The leverage of one atom is continuous in the configuration. -/
theorem continuous_configLeverage (i : Fin m) :
    Continuous fun config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
      leverageOf (config.1 i) := by
  simp only [leverageOf]
  exact continuous_finsetSum _ fun r _ => (continuous_configEntry i r).pow 2

/-- The reading of one atom against another is continuous in the configuration. -/
theorem continuous_configDot (i j : Fin m) :
    Continuous fun config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
      config.1 i ⬝ᵥ config.1 j := by
  simp only [dotProduct]
  exact continuous_finsetSum _ fun r _ =>
    (continuous_configEntry i r).mul (continuous_configEntry j r)

/-- The squared pair area is continuous in the configuration. -/
theorem continuous_configCrossNormSq (i j : Fin m) :
    Continuous fun config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
      crossNormSq (config.1 i) (config.1 j) := by
  simp only [crossNormSq_eq_leverage_mul_sub_sq]
  exact ((continuous_configLeverage i).mul (continuous_configLeverage j)).sub
    ((continuous_configDot i j).pow 2)

/-- The pair gap minor is continuous in the configuration. -/
theorem continuous_configPairGapMinor (i j : Fin m) :
    Continuous fun config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
      pairGapMinor (config.1 i) (config.1 j) := by
  simp only [pairGapMinor]
  exact (((continuous_configLeverage i).sub continuous_const).mul
    ((continuous_configLeverage j).sub continuous_const)).sub
    ((continuous_configDot i j).pow 2)

/-- **THE SIDE CONDITIONS OF THE ANCHORED-PAIR LANE.**  A proportionality
separation on every pair, the vanishing pair quantity of the live pair, a floor
that keeps the two other pair quantities of the dominator away from zero, and the
domination of the chosen triple.  Every clause is non-strict or an equality, so
the class is closed. -/
def kOneClass (m : ℕ) (separation pairFloor : ℝ) (erased liveLeft liveRight : Fin m) :
    Set ((Fin m → Fin 3 → ℝ) × (Fin m → ℝ)) :=
  { config |
      (∀ i j : Fin m, i ≠ j → separation ≤ crossNormSq (config.1 i) (config.1 j))
      ∧ pairGapMinor (config.1 liveLeft) (config.1 liveRight) = 0
      ∧ pairFloor ≤ pairGapMinor (config.1 erased) (config.1 liveLeft)
      ∧ pairFloor ≤ pairGapMinor (config.1 erased) (config.1 liveRight)
      ∧ 1 ≤ lambdaMinMat
          (subsetSumRaw config ({erased, liveLeft, liveRight} : Finset (Fin m))) }

theorem isClosed_kOneClass (m : ℕ) (separation pairFloor : ℝ)
    (erased liveLeft liveRight : Fin m) :
    IsClosed (kOneClass m separation pairFloor erased liveLeft liveRight) := by
  have hsep : IsClosed {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) |
      ∀ i j : Fin m, i ≠ j → separation ≤ crossNormSq (config.1 i) (config.1 j)} := by
    rw [Set.setOf_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.setOf_forall]
    refine isClosed_iInter fun j => ?_
    by_cases hij : i = j
    · have hall : {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) |
          i ≠ j → separation ≤ crossNormSq (config.1 i) (config.1 j)} = Set.univ := by
        ext config; simp [hij]
      rw [hall]; exact isClosed_univ
    · have hplain : {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) |
          i ≠ j → separation ≤ crossNormSq (config.1 i) (config.1 j)}
          = {config | separation ≤ crossNormSq (config.1 i) (config.1 j)} := by
        ext config; simp [hij]
      rw [hplain]
      exact isClosed_le continuous_const (continuous_configCrossNormSq i j)
  have hzero : IsClosed {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) |
      pairGapMinor (config.1 liveLeft) (config.1 liveRight) = 0} :=
    isClosed_eq (continuous_configPairGapMinor liveLeft liveRight) continuous_const
  have hleft : IsClosed {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) |
      pairFloor ≤ pairGapMinor (config.1 erased) (config.1 liveLeft)} :=
    isClosed_le continuous_const (continuous_configPairGapMinor erased liveLeft)
  have hright : IsClosed {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) |
      pairFloor ≤ pairGapMinor (config.1 erased) (config.1 liveRight)} :=
    isClosed_le continuous_const (continuous_configPairGapMinor erased liveRight)
  have hdom : IsClosed {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) |
      1 ≤ lambdaMinMat
        (subsetSumRaw config ({erased, liveLeft, liveRight} : Finset (Fin m)))} :=
    isClosed_le continuous_const
      (continuous_lambdaMinMat.comp (continuous_subsetSumRaw _))
  exact hsep.inter (hzero.inter (hleft.inter (hright.inter hdom)))

/-- **THE COMPACT CLASS OF THE LANE.**  The capped configurations that carry the
anchored-pair normal form. -/
def kOneCappedSet (m : ℕ) (leverageCap separation pairFloor : ℝ)
    (erased liveLeft liveRight : Fin m) :
    Set ((Fin m → Fin 3 → ℝ) × (Fin m → ℝ)) :=
  cappedSet m 3 leverageCap ∩ kOneClass m separation pairFloor erased liveLeft liveRight

/-! ## Part 5 — attainment -/

/-- **ATTAINMENT ON A CLOSED SLICE OF THE CAPPED CLASS.**  The capped class is
compact, and an intersection with a closed set stays compact. -/
theorem exists_isMinOn_cappedSet_inter {k : ℕ} {leverageCap : ℝ}
    {extra : Set ((Fin m → Fin k → ℝ) × (Fin m → ℝ))} (hclosed : IsClosed extra)
    (hnonempty : (cappedSet m k leverageCap ∩ extra).Nonempty)
    {objective : ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) → ℝ}
    (hcontinuous : Continuous objective) :
    ∃ minimiser ∈ cappedSet m k leverageCap ∩ extra,
      ∀ other ∈ cappedSet m k leverageCap ∩ extra,
        objective minimiser ≤ objective other := by
  obtain ⟨minimiser, hmember, hmin⟩ :=
    ((isCompact_cappedSet m k leverageCap).inter_right hclosed).exists_isMinOn
      hnonempty hcontinuous.continuousOn
  exact ⟨minimiser, hmember, fun other hother => isMinOn_iff.mp hmin other hother⟩

/-- **THE MINIMISER OF THE ANCHORED-PAIR MARGIN.**  The lane's target becomes a
statement about ONE configuration. -/
theorem exists_isMinOn_kOneCappedSet {leverageCap separation pairFloor : ℝ}
    {erased liveLeft liveRight : Fin m}
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    (hnonempty :
      (kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight).Nonempty) :
    ∃ minimiser ∈ kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight,
      ∀ other ∈ kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight,
        kOneMargin liveLeft liveRight hNe minimiser
          ≤ kOneMargin liveLeft liveRight hNe other :=
  exists_isMinOn_cappedSet_inter
    (isClosed_kOneClass m separation pairFloor erased liveLeft liveRight)
    hnonempty (continuous_kOneMargin liveLeft liveRight hNe)

/-! ## Part 6 — the bridge to the stratum -/

/-- **A DESIGN OF THE STRATUM LIES IN THE CLASS.**  The cap, the separation and the
pair floor are read off the design itself, so every boundary system of this type
supplies its own admissible constants. -/
theorem design_mem_kOneCappedSet (D : WeightedDesign m 3)
    {leverageCap separation pairFloor : ℝ} {erased liveLeft liveRight : Fin m}
    (hcap : ∀ c, leverageOf (D.atom c) ≤ leverageCap)
    (hsep : ∀ i j : Fin m, i ≠ j → separation ≤ crossNormSq (D.atom i) (D.atom j))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hleft : pairFloor ≤ pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hright : pairFloor ≤ pairGapMinor (D.atom erased) (D.atom liveRight))
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m))) :
    (D.atom, D.weight)
      ∈ kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight :=
  ⟨design_mem_cappedSet D hcap,
    hsep, hzero, hleft, hright,
    (dominates_iff_one_le_lambdaMinMat D _).mp hdom⟩

/-- **A BOUNDARY SYSTEM PUSHES THE MARGIN DOWN.**  At a boundary system with an
anchored-pair dominator every triple that misses the live pair refuses, so the
margin is not positive.  This is the refusal budget of
`Gtz.kOne_isTie_iff_avoidingRefusals_of_hasKOneDominator`, read as a number. -/
theorem kOneMargin_nonpos_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    {erased liveLeft liveRight : Fin m}
    (hel : erased ≠ liveLeft) (her : erased ≠ liveRight) (hlr : liveLeft ≠ liveRight)
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight))
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty) :
    kOneMargin liveLeft liveRight hNe (D.atom, D.weight) ≤ 0 := by
  by_contra hcontra
  rw [not_le] at hcontra
  obtain ⟨T, hT, hpd⟩ :=
    (margin_pos_iff_exists_strictDominates (D.atom, D.weight)
      (avoidingGates m liveLeft liveRight) hNe).mp hcontra
  obtain ⟨hcard, hmiss⟩ := mem_avoidingGates.mp hT
  refine (kOne_isTie_iff_avoidingRefusals_of_hasKOneDominator D htie hel her hlr hdom
    hzero hposLeft hposRight).mp htie T hcard hmiss ?_
  rwa [subsetSumRaw_design] at hpd

/-- **THE CONVERSION.**  A positive margin at ONE minimiser of the class empties
the whole class of boundary systems.  Every design of the stratum that respects
the cap, the separation and the pair floor is then not a boundary system.

This is the exact purpose of the compactification: the lane's target is a
statement about one extremal configuration, and no longer about all of them. -/
theorem kOneCappedSet_hasNoTie_of_min_pos {leverageCap separation pairFloor : ℝ}
    {erased liveLeft liveRight : Fin m}
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    {minimiser : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)}
    (hmin : ∀ other ∈ kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight,
      kOneMargin liveLeft liveRight hNe minimiser ≤ kOneMargin liveLeft liveRight hNe other)
    (hpos : 0 < kOneMargin liveLeft liveRight hNe minimiser)
    (D : WeightedDesign m 3)
    (hel : erased ≠ liveLeft) (her : erased ≠ liveRight) (hlr : liveLeft ≠ liveRight)
    (hcap : ∀ c, leverageOf (D.atom c) ≤ leverageCap)
    (hsep : ∀ i j : Fin m, i ≠ j → separation ≤ crossNormSq (D.atom i) (D.atom j))
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hleft : pairFloor ≤ pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hright : pairFloor ≤ pairGapMinor (D.atom erased) (D.atom liveRight))
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight)) :
    ¬ IsTie D := by
  intro htie
  have hmember := design_mem_kOneCappedSet D hcap hsep hzero hleft hright hdom
  have hgap : 0 < kOneMargin liveLeft liveRight hNe (D.atom, D.weight) :=
    lt_of_lt_of_le hpos (hmin _ hmember)
  exact absurd (kOneMargin_nonpos_of_isTie D htie hel her hlr hdom hzero hposLeft
    hposRight hNe) (not_le.mpr hgap)

/-! ## Part 7 — every boundary system supplies its own constants -/

/-- Two vectors that are not parallel span a positive area. -/
theorem crossNormSq_pos_of_not_parallel (leftVec rightVec : Fin 3 → ℝ)
    (hleftNe : leftVec ≠ 0) (hnotParallel : ∀ ratio : ℝ, rightVec ≠ ratio • leftVec) :
    0 < crossNormSq leftVec rightVec := by
  have hne := bracketNormal_ne_zero_of_not_parallel leftVec rightVec hleftNe hnotParallel
  rcases (crossNormSq_nonneg leftVec rightVec).lt_or_eq with hlt | heq
  · exact hlt
  · rw [crossNormSq] at heq
    exact absurd (dotProduct_self_eq_zero.mp heq.symm) hne

/-- **A PRIMITIVE DESIGN SUPPLIES ITS OWN SEPARATION.**  The finite minimum of the
pair areas over the distinct pairs is strictly positive. -/
theorem exists_separation_of_isPrimitiveDesign (hsize : 2 ≤ m) (D : WeightedDesign m 3)
    (hprimitive : IsPrimitiveDesign D) :
    ∃ separation : ℝ, 0 < separation
      ∧ ∀ i j : Fin m, i ≠ j → separation ≤ crossNormSq (D.atom i) (D.atom j) := by
  classical
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨seed⟩ := hne
  have huniv : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(seed, seed), Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' huniv (fun p : Fin m × Fin m =>
      if p.1 = p.2 then (1 : ℝ) else crossNormSq (D.atom p.1) (D.atom p.2)), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro p _
    by_cases hp : p.1 = p.2
    · rw [if_pos hp]; norm_num
    · rw [if_neg hp]
      exact crossNormSq_pos_of_not_parallel _ _
        (atom_ne_zero_of_isPrimitiveDesign hsize D hprimitive p.1)
        (fun ratio => hprimitive p.1 p.2 ratio hp)
  · intro i j hij
    have hle : (Finset.univ.inf' huniv (fun p : Fin m × Fin m =>
        if p.1 = p.2 then (1 : ℝ) else crossNormSq (D.atom p.1) (D.atom p.2)))
        ≤ (if i = j then (1 : ℝ) else crossNormSq (D.atom i) (D.atom j)) :=
      Finset.inf'_le _ (Finset.mem_univ (i, j))
    rwa [if_neg hij] at hle

/-- **EVERY DESIGN SUPPLIES ITS OWN LEVERAGE CAP.**  The finite maximum of the
leverages. -/
theorem exists_leverageCap (D : WeightedDesign m 3) (hsize : 1 ≤ m) :
    ∃ leverageCap : ℝ, ∀ c, leverageOf (D.atom c) ≤ leverageCap := by
  classical
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨seed⟩ := hne
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨seed, Finset.mem_univ _⟩
  exact ⟨Finset.univ.sup' huniv fun c => leverageOf (D.atom c),
    fun c => Finset.le_sup' (fun c => leverageOf (D.atom c)) (Finset.mem_univ c)⟩

/-- **EVERY PRIMITIVE BOUNDARY SYSTEM OF THE STRATUM LIES IN AN ADMISSIBLE CLASS.**
The cap, the separation and the pair floor come from the design itself, and the
separation and the pair floor are strictly positive.  So positivity of the margin
on EVERY admissible class empties the stratum. -/
theorem exists_admissible_constants (hsize : 2 ≤ m) (D : WeightedDesign m 3)
    (hprimitive : IsPrimitiveDesign D) {erased liveLeft liveRight : Fin m}
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight)) :
    ∃ leverageCap separation pairFloor : ℝ, 0 < separation ∧ 0 < pairFloor
      ∧ (D.atom, D.weight)
        ∈ kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight := by
  obtain ⟨leverageCap, hcap⟩ := exists_leverageCap D (by omega)
  obtain ⟨separation, hsepPos, hsep⟩ :=
    exists_separation_of_isPrimitiveDesign hsize D hprimitive
  refine ⟨leverageCap, separation,
    min (pairGapMinor (D.atom erased) (D.atom liveLeft))
      (pairGapMinor (D.atom erased) (D.atom liveRight)),
    hsepPos, lt_min hposLeft hposRight, ?_⟩
  exact design_mem_kOneCappedSet D hcap hsep hzero (min_le_left _ _) (min_le_right _ _) hdom

/-- **THE MISSING THEOREM, REDUCED TO ONE POINT FOR EACH CLASS.**  If the
anchored-pair margin is positive on every admissible class, then no primitive
boundary system has an anchored-pair dominator.

By `Gtz.exists_isMinOn_kOneCappedSet` the hypothesis is decided at ONE minimiser
of each class, and by `Gtz.exists_admissible_constants` every boundary system of
the stratum lies in one such class. -/
theorem not_hasKOneDominator_of_forall_class_pos (hsize : 2 ≤ m) (hm : 4 ≤ m)
    (hclass : ∀ (leverageCap separation pairFloor : ℝ) (erased liveLeft liveRight : Fin m),
      0 < separation → 0 < pairFloor →
      ∀ config ∈ kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight,
        0 < kOneMargin liveLeft liveRight (avoidingGates_nonempty hm liveLeft liveRight) config)
    (D : WeightedDesign m 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ¬ HasKOneDominator D := by
  rintro ⟨erased, liveLeft, liveRight, hel, her, hlr, hdom, hzero, hposLeft, hposRight⟩
  obtain ⟨leverageCap, separation, pairFloor, hsepPos, hfloorPos, hmember⟩ :=
    exists_admissible_constants hsize D hprimitive hdom hzero hposLeft hposRight
  have hgap := hclass leverageCap separation pairFloor erased liveLeft liveRight
    hsepPos hfloorPos _ hmember
  exact absurd (kOneMargin_nonpos_of_isTie D htie hel her hlr hdom hzero hposLeft hposRight
    (avoidingGates_nonempty hm liveLeft liveRight)) (not_le.mpr hgap)

/-! ## Part 8 — the least eigenvalue is monotone, and the zero-weight shrink -/

/-- **THE LEAST EIGENVALUE IS MONOTONE FOR THE LOEWNER ORDER.**  Every Rayleigh
value of the smaller operator is at most the Rayleigh value of the larger one, so
the two infima compare.  The proof reads the Rayleigh quotient directly and uses
no spectral theorem. -/
theorem lambdaMinMat_mono {k : ℕ} [Nonempty (Fin k)]
    {smaller larger : Matrix (Fin k) (Fin k) ℝ} (hle : (larger - smaller).PosSemidef) :
    lambdaMinMat smaller ≤ lambdaMinMat larger := by
  have hstep : ∀ y : EuclideanSpace ℝ (Fin k),
      (Matrix.toEuclideanCLM (𝕜 := ℝ) smaller).rayleighQuotient y
        ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) larger).rayleighQuotient y := by
    intro y
    rw [rayleigh_toEuclideanCLM_eq, rayleigh_toEuclideanCLM_eq]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hnorm : 0 < ‖y‖ ^ 2 := by positivity
      refine div_le_div_of_nonneg_right ?_ hnorm.le
      have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 (y : Fin k → ℝ)
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hform
      linarith
  simp only [lambdaMinMat, lambdaMinCLM]
  refine le_ciInf fun x => ?_
  exact le_trans (ciInf_le (rayleigh_bddBelow _) x) (hstep (x : EuclideanSpace ℝ (Fin k)))

/-- Adding one rank-one atom does not lower the least eigenvalue. -/
theorem lambdaMinMat_le_add_atomMatrix {k : ℕ} [Nonempty (Fin k)]
    (base : Matrix (Fin k) (Fin k) ℝ) (vec : Fin k → ℝ) :
    lambdaMinMat base ≤ lambdaMinMat (base + atomMatrix vec) :=
  lambdaMinMat_mono (by simpa using posSemidef_atomMatrix vec)

/-- **THE MARGIN IS MONOTONE FOR THE LOEWNER ORDER, GATE BY GATE.** -/
theorem kOneMargin_mono (liveLeft liveRight : Fin m)
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    {smaller larger : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)}
    (hle : ∀ T ∈ avoidingGates m liveLeft liveRight,
      (subsetSumRaw larger T - subsetSumRaw smaller T).PosSemidef) :
    kOneMargin liveLeft liveRight hNe smaller ≤ kOneMargin liveLeft liveRight hNe larger := by
  rw [kOneMargin, kOneMargin, sub_le_sub_iff_right]
  refine Finset.sup'_le hNe _ fun T hT => ?_
  exact le_trans (lambdaMinMat_mono (hle T hT))
    (Finset.le_sup' (fun T => lambdaMinMat (subsetSumRaw larger T)) hT)

/-- The configuration with one atom scaled and every weight kept. -/
def shrinkAtom (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)) (label : Fin m) (scale : ℝ) :
    (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) :=
  (Function.update config.1 label (scale • config.1 label), config.2)

@[simp] theorem shrinkAtom_weight (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ))
    (label : Fin m) (scale : ℝ) : (shrinkAtom config label scale).2 = config.2 := rfl

@[simp] theorem shrinkAtom_atom_self (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ))
    (label : Fin m) (scale : ℝ) :
    (shrinkAtom config label scale).1 label = scale • config.1 label := by
  simp [shrinkAtom]

@[simp] theorem shrinkAtom_atom_other (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ))
    {label other : Fin m} (hne : other ≠ label) (scale : ℝ) :
    (shrinkAtom config label scale).1 other = config.1 other := by
  simp [shrinkAtom, Function.update_of_ne hne]

/-- **THE SHRINK LOWERS EVERY GATE.**  A scale of absolute value at most one
removes a nonnegative multiple of one rank-one atom from every subset moment. -/
theorem subsetSumRaw_shrinkAtom_le (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ))
    (label : Fin m) {scale : ℝ} (hscale : scale ^ 2 ≤ 1) (T : Finset (Fin m)) :
    (subsetSumRaw config T - subsetSumRaw (shrinkAtom config label scale) T).PosSemidef := by
  classical
  by_cases hmem : label ∈ T
  · have hsplit : ∀ atoms : Fin m → Fin 3 → ℝ,
        (∑ c ∈ T, atomMatrix (atoms c))
          = atomMatrix (atoms label) + ∑ c ∈ T.erase label, atomMatrix (atoms c) :=
      fun atoms => (Finset.add_sum_erase T (fun c => atomMatrix (atoms c)) hmem).symm
    have herase : (∑ c ∈ T.erase label, atomMatrix ((shrinkAtom config label scale).1 c))
        = ∑ c ∈ T.erase label, atomMatrix (config.1 c) :=
      Finset.sum_congr rfl fun c hc => by
        rw [shrinkAtom_atom_other config (Finset.ne_of_mem_erase hc) scale]
    have hdiff : subsetSumRaw config T - subsetSumRaw (shrinkAtom config label scale) T
        = (1 - scale ^ 2) • atomMatrix (config.1 label) := by
      simp only [subsetSumRaw, hsplit, herase, shrinkAtom_atom_self, atomMatrix_smul]
      rw [sub_smul, one_smul]
      abel
    rw [hdiff]
    exact (posSemidef_atomMatrix (config.1 label)).smul (by linarith)
  · have heq : subsetSumRaw (shrinkAtom config label scale) T = subsetSumRaw config T :=
      Finset.sum_congr rfl fun c hc => by
        rw [shrinkAtom_atom_other config (ne_of_mem_of_not_mem hc hmem) scale]
    rw [heq, sub_self]
    exact Matrix.PosSemidef.zero

/-- **THE SHRINK DOES NOT RAISE THE MARGIN.** -/
theorem kOneMargin_shrinkAtom_le (liveLeft liveRight : Fin m)
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)) (label : Fin m) {scale : ℝ}
    (hscale : scale ^ 2 ≤ 1) :
    kOneMargin liveLeft liveRight hNe (shrinkAtom config label scale)
      ≤ kOneMargin liveLeft liveRight hNe config :=
  kOneMargin_mono liveLeft liveRight hNe
    fun T _ => subsetSumRaw_shrinkAtom_le config label hscale T

/-- **A ZERO-WEIGHT ATOM SHRINKS INSIDE THE CAPPED CLASS.**  At a label of weight
zero the Parseval ledger says nothing about the atom, and a shrink lowers the
leverage.  So the capped class is closed under the shrink at such a label.

This is the exact place where the leverage cap and a weight floor part company:
no weight floor admits the configuration at all. -/
theorem shrinkAtom_mem_cappedSet {leverageCap : ℝ}
    {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)}
    (hmem : config ∈ cappedSet m 3 leverageCap) {label : Fin m}
    (hzero : config.2 label = 0) {scale : ℝ} (hscale : scale ^ 2 ≤ 1) :
    shrinkAtom config label scale ∈ cappedSet m 3 leverageCap := by
  classical
  obtain ⟨hparseval, hnonneg, hsum, hcap⟩ := hmem
  refine ⟨?_, hnonneg, hsum, ?_⟩
  · rw [← hparseval]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c = label
    · subst hc
      simp only [shrinkAtom_weight, hzero, zero_smul]
    · rw [shrinkAtom_atom_other config hc scale, shrinkAtom_weight]
  · intro c
    by_cases hc : c = label
    · subst hc
      rw [shrinkAtom_atom_self, leverageOf_smul]
      have hlev : 0 ≤ leverageOf (config.1 c) := leverageOf_nonneg _
      nlinarith [hcap c]
    · rw [shrinkAtom_atom_other config hc scale]
      exact hcap c

/-- **THE MARGIN IS FLAT ALONG A ZERO-WEIGHT SHRINK AT A MINIMISER.**  A minimiser
cannot be lowered, and the shrink cannot raise the margin.  So the margin does not
move.  A minimiser of the anchored-pair margin therefore never sits against the
leverage cap at a zero-weight label: it sits against the side conditions of
`Gtz.kOneClass`, and the proportionality separation is the binding one. -/
theorem kOneMargin_shrinkAtom_eq_of_min {leverageCap separation pairFloor : ℝ}
    {erased liveLeft liveRight : Fin m}
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    {minimiser : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)}
    (hmem : minimiser
      ∈ kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight)
    (hmin : ∀ other ∈ kOneCappedSet m leverageCap separation pairFloor erased liveLeft liveRight,
      kOneMargin liveLeft liveRight hNe minimiser ≤ kOneMargin liveLeft liveRight hNe other)
    {label : Fin m} (hzero : minimiser.2 label = 0) {scale : ℝ} (hscale : scale ^ 2 ≤ 1)
    (hstay : shrinkAtom minimiser label scale
      ∈ kOneClass m separation pairFloor erased liveLeft liveRight) :
    kOneMargin liveLeft liveRight hNe (shrinkAtom minimiser label scale)
      = kOneMargin liveLeft liveRight hNe minimiser :=
  le_antisymm
    (kOneMargin_shrinkAtom_le liveLeft liveRight hNe minimiser label hscale)
    (hmin _ ⟨shrinkAtom_mem_cappedSet hmem.1 hzero hscale, hstay⟩)

/-! ## Part 9 — the zero-weight boundary, and what the cap does NOT do -/

/-- **THE PARSEVAL LEDGER OF A ZERO-WEIGHT LABEL IS CARRIED BY THE OTHERS.** -/
theorem parseval_erase_of_weight_zero {leverageCap : ℝ}
    {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)}
    (hmem : config ∈ cappedSet m 3 leverageCap) {label : Fin m}
    (hzero : config.2 label = 0) :
    (∑ c ∈ Finset.univ.erase label, config.2 c • atomMatrix (config.1 c)) = 1 := by
  classical
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun c => config.2 c • atomMatrix (config.1 c)) (Finset.mem_univ label)
  rw [hzero, zero_smul, zero_add] at hsplit
  rw [hsplit]
  exact hmem.1

/-- **THE WEIGHT LEDGER OF A ZERO-WEIGHT LABEL IS CARRIED BY THE OTHERS.** -/
theorem weight_sum_erase_of_weight_zero {leverageCap : ℝ}
    {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)}
    (hmem : config ∈ cappedSet m 3 leverageCap) {label : Fin m}
    (hzero : config.2 label = 0) :
    (∑ c ∈ Finset.univ.erase label, config.2 c) = 1 := by
  classical
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun c => config.2 c) (Finset.mem_univ label)
  rw [hzero, zero_add] at hsplit
  rw [hsplit]
  exact hmem.2.2.1

@[simp] theorem shrinkAtom_zero_atom (config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ))
    (label : Fin m) : (shrinkAtom config label 0).1 label = 0 := by
  simp

/-- **THE LEVERAGE CAP DOES NOT SEPARATE THE CELL FROM ITS PREDECESSOR.**  At a
label of weight zero the atom goes to the ZERO VECTOR inside the capped class, and
the margin does not rise.  So the least margin over the capped class of size `m`
is at most its least margin over the configurations that carry only `m - 1` live
atoms.

`Gtz.parseval_erase_of_weight_zero` and `Gtz.weight_sum_erase_of_weight_zero` show
that the survivor of such an erasure is a Parseval configuration of the smaller
cell.  So a positivity claim under a cap ALONE also claims positivity for the
smaller cell.

The proportionality separation of `Gtz.kOneClass` is the ONLY clause that blocks
the erasure, and a design supplies it as a positive but ARBITRARILY SMALL
constant.  A reader of `Gtz.not_hasKOneDominator_of_forall_class_pos` must check
that its hypothesis is satisfiable at every separation, and not at one convenient
separation. -/
theorem erasure_le_of_weight_zero {leverageCap : ℝ} (liveLeft liveRight : Fin m)
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)}
    (hmem : config ∈ cappedSet m 3 leverageCap) {label : Fin m}
    (hzero : config.2 label = 0) :
    shrinkAtom config label 0 ∈ cappedSet m 3 leverageCap
      ∧ (shrinkAtom config label 0).1 label = 0
      ∧ kOneMargin liveLeft liveRight hNe (shrinkAtom config label 0)
        ≤ kOneMargin liveLeft liveRight hNe config :=
  ⟨shrinkAtom_mem_cappedSet hmem hzero (by norm_num),
    shrinkAtom_zero_atom config label,
    kOneMargin_shrinkAtom_le liveLeft liveRight hNe config label (by norm_num)⟩

/-- **THE ALL-HEAVY CLAUSE, AS A CLOSED SET.**  `Gtz.AllHeavy` asks for a STRICT
leverage floor, which is not closed.  Its non-strict companion is closed, and it
is the clause a compact class can carry. -/
def heavyClass (m : ℕ) : Set ((Fin m → Fin 3 → ℝ) × (Fin m → ℝ)) :=
  { config | ∀ c, 1 ≤ leverageOf (config.1 c) }

theorem isClosed_heavyClass (m : ℕ) : IsClosed (heavyClass m) := by
  rw [heavyClass, Set.setOf_forall]
  exact isClosed_iInter fun c => isClosed_le continuous_const (continuous_configLeverage c)

/-- Every all-heavy design lies in the closed heavy class. -/
theorem design_mem_heavyClass (D : WeightedDesign m 3) (hheavy : AllHeavy D) :
    (D.atom, D.weight) ∈ heavyClass m :=
  fun c => (hheavy c).le

/-- **THE HEAVY CLASS BLOCKS THE ERASURE.**  A zero atom has leverage zero, so it
fails the heavy clause.  Adding `Gtz.heavyClass` to the side conditions removes
the erasure of Part 9 without any weight floor.

This is the recommended repair of the class, and `Gtz.exists_isMinOn_cappedSet_inter`
accepts it directly: the intersection of `Gtz.kOneClass` with `Gtz.heavyClass` is
closed, so the minimiser still exists. -/
theorem not_mem_heavyClass_of_atom_eq_zero
    {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)} {label : Fin m}
    (hzero : config.1 label = 0) : config ∉ heavyClass m := by
  intro hheavy
  have hlev := hheavy label
  rw [hzero] at hlev
  simp only [leverageOf, Pi.zero_apply] at hlev
  norm_num at hlev

/-- **THE MINIMISER OF THE HEAVY ANCHORED-PAIR CLASS.**  The repaired attainment:
the cap, the anchored-pair side conditions and the heavy clause together. -/
theorem exists_isMinOn_kOneCappedSet_heavy {leverageCap separation pairFloor : ℝ}
    {erased liveLeft liveRight : Fin m}
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    (hnonempty : (cappedSet m 3 leverageCap
      ∩ (kOneClass m separation pairFloor erased liveLeft liveRight ∩ heavyClass m)).Nonempty) :
    ∃ minimiser ∈ cappedSet m 3 leverageCap
        ∩ (kOneClass m separation pairFloor erased liveLeft liveRight ∩ heavyClass m),
      ∀ other ∈ cappedSet m 3 leverageCap
        ∩ (kOneClass m separation pairFloor erased liveLeft liveRight ∩ heavyClass m),
        kOneMargin liveLeft liveRight hNe minimiser
          ≤ kOneMargin liveLeft liveRight hNe other :=
  exists_isMinOn_cappedSet_inter
    ((isClosed_kOneClass m separation pairFloor erased liveLeft liveRight).inter
      (isClosed_heavyClass m))
    hnonempty (continuous_kOneMargin liveLeft liveRight hNe)

/-- **THE CONSTANTS OF A PRIMITIVE ALL-HEAVY BOUNDARY SYSTEM.**  The repaired
companion of `Gtz.exists_admissible_constants`.  The heavy clause costs nothing at
a design, because `Gtz.AllHeavy` is the standing hypothesis of the cell. -/
theorem exists_admissible_constants_heavy (hsize : 2 ≤ m) (D : WeightedDesign m 3)
    (hprimitive : IsPrimitiveDesign D) (hheavy : AllHeavy D)
    {erased liveLeft liveRight : Fin m}
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin m)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight)) :
    ∃ leverageCap separation pairFloor : ℝ, 0 < separation ∧ 0 < pairFloor
      ∧ (D.atom, D.weight) ∈ cappedSet m 3 leverageCap
        ∩ (kOneClass m separation pairFloor erased liveLeft liveRight ∩ heavyClass m) := by
  obtain ⟨leverageCap, separation, pairFloor, hsepPos, hfloorPos, hmember⟩ :=
    exists_admissible_constants hsize D hprimitive hdom hzero hposLeft hposRight
  exact ⟨leverageCap, separation, pairFloor, hsepPos, hfloorPos,
    hmember.1, hmember.2, design_mem_heavyClass D hheavy⟩

/-- **THE MISSING THEOREM, REPAIRED.**  The heavy clause removes the erasure of
Part 9, so the hypothesis speaks about the cell of size `m` and not about its
predecessors.  If the anchored-pair margin is positive on every admissible HEAVY
class, then no primitive all-heavy boundary system has an anchored-pair dominator.

`Gtz.exists_isMinOn_kOneCappedSet_heavy` decides the hypothesis at ONE minimiser
of each class. -/
theorem not_hasKOneDominator_of_forall_heavyClass_pos (hsize : 2 ≤ m) (hm : 4 ≤ m)
    (hclass : ∀ (leverageCap separation pairFloor : ℝ) (erased liveLeft liveRight : Fin m),
      0 < separation → 0 < pairFloor →
      ∀ config ∈ cappedSet m 3 leverageCap
        ∩ (kOneClass m separation pairFloor erased liveLeft liveRight ∩ heavyClass m),
        0 < kOneMargin liveLeft liveRight (avoidingGates_nonempty hm liveLeft liveRight) config)
    (D : WeightedDesign m 3) (hprimitive : IsPrimitiveDesign D) (hheavy : AllHeavy D)
    (htie : IsTie D) :
    ¬ HasKOneDominator D := by
  rintro ⟨erased, liveLeft, liveRight, hel, her, hlr, hdom, hzero, hposLeft, hposRight⟩
  obtain ⟨leverageCap, separation, pairFloor, hsepPos, hfloorPos, hmember⟩ :=
    exists_admissible_constants_heavy hsize D hprimitive hheavy hdom hzero hposLeft hposRight
  have hgap := hclass leverageCap separation pairFloor erased liveLeft liveRight
    hsepPos hfloorPos _ hmember
  exact absurd (kOneMargin_nonpos_of_isTie D htie hel her hlr hdom hzero hposLeft hposRight
    (avoidingGates_nonempty hm liveLeft liveRight)) (not_le.mpr hgap)

/-! ## Part 10 — at six labels the heavy clause is free -/

/-- **AT SIX LABELS THE HEAVY CLAUSE COSTS NOTHING.**  Every atom of a `(6,3)`
boundary system carries leverage one or more, because `Gtz.GtzWeighted 5 3` is
landed.  `Gtz.leverage_one_le_of_isTie_sixThree` is that floor, and it asks for no
heaviness hypothesis of its own.

So the repair of Part 9 is FREE at the cell the lane fights.  The heavy class is
not an extra assumption at six labels: it is a theorem of every boundary system
there. -/
theorem design_mem_heavyClass_of_isTie_six (D : WeightedDesign 6 3) (htie : IsTie D) :
    (D.atom, D.weight) ∈ heavyClass 6 :=
  fun label => leverage_one_le_of_isTie_sixThree D htie label

/-- **THE CONSTANTS OF A PRIMITIVE `(6,3)` BOUNDARY SYSTEM, HEAVY CLASS INCLUDED.**
No heaviness hypothesis: the tie supplies it. -/
theorem exists_admissible_constants_six (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) {erased liveLeft liveRight : Fin 6}
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin 6)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight)) :
    ∃ leverageCap separation pairFloor : ℝ, 0 < separation ∧ 0 < pairFloor
      ∧ (D.atom, D.weight) ∈ cappedSet 6 3 leverageCap
        ∩ (kOneClass 6 separation pairFloor erased liveLeft liveRight ∩ heavyClass 6) := by
  obtain ⟨leverageCap, separation, pairFloor, hsepPos, hfloorPos, hmember⟩ :=
    exists_admissible_constants (by norm_num) D hprimitive hdom hzero hposLeft hposRight
  exact ⟨leverageCap, separation, pairFloor, hsepPos, hfloorPos,
    hmember.1, hmember.2, design_mem_heavyClass_of_isTie_six D htie⟩

/-- **THE MISSING THEOREM AT SIX LABELS.**  The lane's target, with no heaviness
hypothesis and no weight floor.

If the anchored-pair margin is positive on every admissible heavy class of six
labels, then no primitive `(6,3)` boundary system has an anchored-pair dominator.
`Gtz.exists_isMinOn_kOneCappedSet_heavy` decides the hypothesis at ONE minimiser
of each class, and `Gtz.exists_admissible_constants_six` puts every boundary
system of the stratum into one class.

The remaining gap to `Gtz.GtzWeighted 6 3` is the OTHER two dominator types, and
the field control: a leverage cap is blind to the field, and the complex `(6,3)`
witness lives in this stratum. -/
theorem not_hasKOneDominator_sixThree_of_forall_heavyClass_pos
    (hclass : ∀ (leverageCap separation pairFloor : ℝ) (erased liveLeft liveRight : Fin 6),
      0 < separation → 0 < pairFloor →
      ∀ config ∈ cappedSet 6 3 leverageCap
        ∩ (kOneClass 6 separation pairFloor erased liveLeft liveRight ∩ heavyClass 6),
        0 < kOneMargin liveLeft liveRight
          (avoidingGates_nonempty (by norm_num) liveLeft liveRight) config)
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ¬ HasKOneDominator D := by
  rintro ⟨erased, liveLeft, liveRight, hel, her, hlr, hdom, hzero, hposLeft, hposRight⟩
  obtain ⟨leverageCap, separation, pairFloor, hsepPos, hfloorPos, hmember⟩ :=
    exists_admissible_constants_six D htie hprimitive hdom hzero hposLeft hposRight
  have hgap := hclass leverageCap separation pairFloor erased liveLeft liveRight
    hsepPos hfloorPos _ hmember
  exact absurd (kOneMargin_nonpos_of_isTie D htie hel her hlr hdom hzero hposLeft hposRight
    (avoidingGates_nonempty (by norm_num) liveLeft liveRight)) (not_le.mpr hgap)

end Gtz





