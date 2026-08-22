/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.TieStratumClassification
import Gtz.Wave.TotalGapSpectralFloor
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Ties.TotalTieCorankOne
import Gtz.Reduction.RealVolumeFloor
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The planar complement of a corner: the normal reading ledger

A corner of a `(6,3)` tie is a triple `C` that dominates with the gap
`lam • u uᵀ`.  The complement moment `subsetSum D Cᶜ` is singular exactly when
the three outside atoms are in one plane.  The plane has a normal `w`, and no
outside atom reads `w`.  This module records the exact ledger of the readings
of `w` at a primitive tie.

Only the inside atoms read `w`, and each inside reading is nonzero.  The
weighted inside readings total the squared length of `w`.  The unweighted
inside readings total that plus the gap term `lam * (u . w) ^ 2`.  The gap
term is more than the squared length of `w`.  Some inside reading is more than
the squared length of `w`, and each inside reading is less than the gap term.

The refusals at `w` itself: the outside triple, and each subset of the union
of one LOW inside atom with the outside triple.  The residual of the stratum
is the set of mixed triples through a TALL inside atom.  Each of those triples
waits for a witness direction away from `w`.

Realness comes from the package.  The floor on the atom sum and the strictness
of each five set are real clauses.  The five set clause fails at the complex
witness (`Gtz.not_complexDominates_complexHingeSixDesign_erase_spike`).
No step of this ledger is available over the complex field.
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-- Only inside atoms read the normal.  The complement reading is zero. -/
theorem planarCorner_compl_reading_zero (D : WeightedDesign m k)
    (C : Finset (Fin m)) {w : Fin k → ℝ}
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∑ d ∈ Cᶜ, (D.atom d ⬝ᵥ w) ^ 2 = 0 :=
  Finset.sum_eq_zero fun d hd => by rw [hplanar d hd]; ring

/-- The inside readings of each direction total the squared length of the
direction plus the gap term.  Only the corner equation is necessary. -/
theorem planarCorner_inside_reading_sum (D : WeightedDesign m k)
    (C : Finset (Fin m)) {lam : ℝ} {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (w : Fin k → ℝ) :
    ∑ a ∈ C, (D.atom a ⬝ᵥ w) ^ 2 = w ⬝ᵥ w + lam * (u ⬝ᵥ w) ^ 2 := by
  have hform := dominationGap_form D C w
  rw [hgap, Matrix.smul_mulVec, dotProduct_smul, dotProduct_atomMatrix_mulVec,
    smul_eq_mul] at hform
  linarith

/-- On the planar branch the full reading of the normal is the inside reading. -/
theorem planarCorner_univ_reading_sum (D : WeightedDesign m k)
    (C : Finset (Fin m)) {lam : ℝ} {u w : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∑ c, (D.atom c ⬝ᵥ w) ^ 2 = w ⬝ᵥ w + lam * (u ⬝ᵥ w) ^ 2 := by
  have hsplit := Finset.sum_add_sum_compl C fun c => (D.atom c ⬝ᵥ w) ^ 2
  rw [planarCorner_inside_reading_sum D C hgap w,
    planarCorner_compl_reading_zero D C hplanar, add_zero] at hsplit
  rw [← hsplit]

/-- **THE GAP TERM CLEARS THE NORMAL.**  At a primitive tie the atom sum clears
twice the identity, and only the corner reads the normal.  The gap term is
more than the squared length of the normal. -/
theorem planarCorner_lt_lam_mul_sq (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    w ⬝ᵥ w < lam * (u ⬝ᵥ w) ^ 2 := by
  have hpd := posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  have hpos := hpd.dotProduct_mulVec_pos hw
  have htwo : ((2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) = w + w := by
    rw [two_smul, Matrix.add_mulVec, Matrix.one_mulVec]
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, htwo, dotProduct_add,
    dotProduct_subsetSum_mulVec_of_finset,
    planarCorner_univ_reading_sum D C hgap hplanar] at hpos
  linarith

/-- The axis reads the normal.  The perpendicular condition is empty. -/
theorem planarCorner_axis_dot_ne_zero (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) : u ⬝ᵥ w ≠ 0 := by
  intro hzero
  have hlt := planarCorner_lt_lam_mul_sq D hprimitive htie C hw hgap hplanar
  rw [hzero] at hlt
  have hwpos := dotProduct_self_pos hw
  nlinarith

/-- **EACH INSIDE ATOM READS THE NORMAL.**  A zero inside reading puts four
atoms in one plane, and the coplanar cap refuses four coplanar atoms at a
primitive tie. -/
theorem planarCorner_inside_reading_ne_zero (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) {a : Fin 6} (ha : a ∈ C) :
    D.atom a ⬝ᵥ w ≠ 0 := by
  intro hzero
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]
    rfl
  have hnotmem : a ∉ (Cᶜ : Finset (Fin 6)) := by
    rw [Finset.mem_compl]
    exact fun hcontra => hcontra ha
  have hcap := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie D hprimitive htie
    (insert a Cᶜ) hw ?_
  · rw [Finset.card_insert_of_notMem hnotmem, hcompl] at hcap
    omega
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcc
    · exact hzero
    · exact hplanar c hcc

/-- **THE WEIGHTED INSIDE LEDGER.**  The weighted inside readings of the normal
total the squared length of the normal, because the outside Parseval terms are
zero. -/
theorem planarCorner_weighted_ledger (D : WeightedDesign m k)
    (C : Finset (Fin m)) {w : Fin k → ℝ}
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ w) ^ 2 = w ⬝ᵥ w := by
  have hparseval := sum_weight_mul_dotProduct_sq D w
  have hsplit := Finset.sum_add_sum_compl C
    fun c => D.weight c * (D.atom c ⬝ᵥ w) ^ 2
  have hzero : ∑ d ∈ Cᶜ, D.weight d * (D.atom d ⬝ᵥ w) ^ 2 = 0 :=
    Finset.sum_eq_zero fun d hd => by rw [hplanar d hd]; ring
  rw [hzero, add_zero] at hsplit
  rw [hsplit, hparseval]

/-- **THE COWEIGHT INSIDE LEDGER.**  The coweighted inside readings total the
gap term exactly. -/
theorem planarCorner_coweight_ledger (D : WeightedDesign m k)
    (C : Finset (Fin m)) {lam : ℝ} {u w : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∑ a ∈ C, (1 - D.weight a) * (D.atom a ⬝ᵥ w) ^ 2 = lam * (u ⬝ᵥ w) ^ 2 := by
  have hun := planarCorner_inside_reading_sum D C hgap w
  have hwt := planarCorner_weighted_ledger D C hplanar
  have hexpand : ∑ a ∈ C, (1 - D.weight a) * (D.atom a ⬝ᵥ w) ^ 2
      = (∑ a ∈ C, (D.atom a ⬝ᵥ w) ^ 2)
        - ∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ w) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hexpand, hun, hwt]
  ring

/-- **EACH INSIDE READING IS LESS THAN THE GAP TERM.**  Five set strictness,
read at the normal.  The erased atom is the only missing reader. -/
theorem planarCorner_inside_sq_lt_gapTerm (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) (a : Fin 6) :
    (D.atom a ⬝ᵥ w) ^ 2 < lam * (u ⬝ᵥ w) ^ 2 := by
  have hfive : (subsetSum D (Finset.univ.erase a) - 1).PosDef :=
    (posDef_gap_erase_iff D (by norm_num) a).mpr
      (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie a)
  have hpos := hfive.dotProduct_mulVec_pos hw
  rw [star_trivial, dominationGap_form] at hpos
  have herase : (∑ c ∈ Finset.univ.erase a, (D.atom c ⬝ᵥ w) ^ 2)
      + (D.atom a ⬝ᵥ w) ^ 2 = ∑ c, (D.atom c ⬝ᵥ w) ^ 2 :=
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a)
  have huniv := planarCorner_univ_reading_sum D C hgap hplanar
  linarith

/-- **THE OUTSIDE TRIPLE REFUSES AT THE NORMAL.**  The outside reading of the
normal is zero.  The outside gap reads the normal at minus the squared
length. -/
theorem planarCorner_compl_not_posDef (D : WeightedDesign m k)
    (C : Finset (Fin m)) {w : Fin k → ℝ} (hw : w ≠ 0)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ¬ (subsetSum D Cᶜ - 1).PosDef := by
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos hw
  rw [star_trivial, dominationGap_form,
    planarCorner_compl_reading_zero D C hplanar] at hpos
  have hwpos := dotProduct_self_pos hw
  linarith

/-- **EACH SUBSET OF A LOW ATOM AND THE OUTSIDE REFUSES AT THE NORMAL.**  A
subset of the union of one inside atom with the outside triple reads the
normal at most at that atom.  A low reading refuses the full subset at the
normal. -/
theorem planarCorner_not_posDef_of_low_reading (D : WeightedDesign m k)
    (C : Finset (Fin m)) {w : Fin k → ℝ} (hw : w ≠ 0)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) {a : Fin m}
    (hlow : (D.atom a ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w) {T : Finset (Fin m)}
    (hT : T ⊆ insert a Cᶜ) : ¬ (subsetSum D T - 1).PosDef := by
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos hw
  rw [star_trivial, dominationGap_form] at hpos
  have hbound : ∑ c ∈ T, (D.atom c ⬝ᵥ w) ^ 2 ≤ (D.atom a ⬝ᵥ w) ^ 2 := by
    by_cases hmem : a ∈ T
    · have hrest : ∑ c ∈ T.erase a, (D.atom c ⬝ᵥ w) ^ 2 = 0 :=
        Finset.sum_eq_zero fun c hc => by
          rcases Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase hc)) with hceq | hcc
          · exact absurd hceq (Finset.ne_of_mem_erase hc)
          · rw [hplanar c hcc]
            ring
      have hsum := Finset.sum_erase_add T (fun c => (D.atom c ⬝ᵥ w) ^ 2) hmem
      linarith
    · have hall : ∑ c ∈ T, (D.atom c ⬝ᵥ w) ^ 2 = 0 :=
        Finset.sum_eq_zero fun c hc => by
          rcases Finset.mem_insert.mp (hT hc) with hceq | hcc
          · exact absurd (hceq ▸ hc) hmem
          · rw [hplanar c hcc]
            ring
      rw [hall]
      exact sq_nonneg _
  linarith

/-- **SOME INSIDE ATOM IS TALL.**  The weighted ledger totals the squared
length of the normal, and the inside weights total less than one.  Some inside
reading is more than the squared length. -/
theorem planarCorner_exists_tall_inside (D : WeightedDesign 6 3)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∃ a ∈ C, w ⬝ᵥ w < (D.atom a ⬝ᵥ w) ^ 2 := by
  by_contra hall
  simp only [not_exists, not_and, not_lt] at hall
  have hled := planarCorner_weighted_ledger D C hplanar
  have hwpos := dotProduct_self_pos hw
  have hcompl : (Cᶜ : Finset (Fin 6)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, hcard]
    norm_num
  have houtPos : 0 < ∑ d ∈ Cᶜ, D.weight d :=
    Finset.sum_pos (fun d _ => D.weight_pos d) hcompl
  have hinsideLt : ∑ a ∈ C, D.weight a < 1 := by
    have hsplit := Finset.sum_add_sum_compl C D.weight
    rw [D.weight_sum_one] at hsplit
    linarith
  have hbound : ∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ w) ^ 2
      ≤ (w ⬝ᵥ w) * ∑ a ∈ C, D.weight a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have := hall a ha
    have hwa := (D.weight_pos a).le
    nlinarith
  nlinarith

/-- **THE WEIGHT MASS IDENTITY.**  The weighted total of the inside reading
gaps equals the squared length of the normal times the outside weight
total. -/
theorem planarCorner_weight_mass_identity (D : WeightedDesign m k)
    (C : Finset (Fin m)) {w : Fin k → ℝ}
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∑ a ∈ C, D.weight a * ((D.atom a ⬝ᵥ w) ^ 2 - w ⬝ᵥ w)
      = (w ⬝ᵥ w) * ∑ d ∈ Cᶜ, D.weight d := by
  have hled := planarCorner_weighted_ledger D C hplanar
  have hsplit := Finset.sum_add_sum_compl C D.weight
  rw [D.weight_sum_one] at hsplit
  have hexpand : ∑ a ∈ C, D.weight a * ((D.atom a ⬝ᵥ w) ^ 2 - w ⬝ᵥ w)
      = (∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ w) ^ 2)
        - (w ⬝ᵥ w) * ∑ a ∈ C, D.weight a := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hexpand, hled]
  have hcompl : ∑ d ∈ Cᶜ, D.weight d = 1 - ∑ a ∈ C, D.weight a := by linarith
  rw [hcompl]
  ring

/-- **THE RESIDUAL OF THE PLANAR BRANCH.**  Some inside atom reads the normal
in the open window between the squared length and the gap term.  The mixed
triples through that atom are the only refusals that wait for a witness away
from the normal. -/
theorem planarCorner_exists_tall_inside_window (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∃ a ∈ C, w ⬝ᵥ w < (D.atom a ⬝ᵥ w) ^ 2
      ∧ (D.atom a ⬝ᵥ w) ^ 2 < lam * (u ⬝ᵥ w) ^ 2 := by
  obtain ⟨a, ha, htall⟩ := planarCorner_exists_tall_inside D C hcard hw hplanar
  exact ⟨a, ha, htall,
    planarCorner_inside_sq_lt_gapTerm D hprimitive htie C hw hgap hplanar a⟩

end Gtz
