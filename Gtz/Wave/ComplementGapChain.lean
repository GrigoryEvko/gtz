/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CoTripleAggregate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The co-reading minors are the complementary gap determinants

`Gtz.det_totalGap_mul_coTripleMinor` reads one co-triple minor as the gap
determinant of the complementary triple.  The same commutation works at every
selection size, and this module states it once.

The consequence is a chain.  For distinct labels `a`, `b`, `c` the three leading
minors of the co-triple block are, up to the common positive factor
`det (totalGap D)`, the gap determinants of three nested sets:

* the five-set that omits `a`
* the four-set that omits `a` and `b`
* the triple that omits `a`, `b` and `c`.

The five-set case is `Gtz.det_gap_erase_eq` and the triple case is
`Gtz.det_totalGap_mul_coTripleMinor`.  The four-set case is the hole this module
fills.

The reading that follows removes the inverse metric from the criterion for
strict domination.  A triple dominates strictly exactly when three gap
determinants are positive, of sets of size three, four and five that form a
chain.  No co-reading chart and no matrix inverse appear in that statement.
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the law at every selection size -/

/-- **THE COMPLEMENTARY GAP DETERMINANT AT EVERY SIZE.**  One commutation turns
the co-reading block of a selection into the moment of that selection, and the
total gap less that moment is the gap of the complement.

At size one this is `Gtz.det_gap_erase_eq`, at size two it is the four-set law
below, and at size three it is `Gtz.det_totalGap_mul_coTripleMinor`. -/
theorem det_totalGap_mul_det_one_sub_coReadingMatrix (D : WeightedDesign m k) (hm : 2 ≤ m)
    {size : ℕ} {pick : Fin size → Fin m} (hpick : Function.Injective pick)
    (selected : Finset (Fin m)) (hcompl : Finset.image pick Finset.univ = selectedᶜ) :
    (totalGap D).det
        * ((1 : Matrix (Fin size) (Fin size) ℝ) - coReadingMatrix D pick).det
      = (subsetSum D selected - 1).det := by
  classical
  have hunit : IsUnit (totalGap D).det := isUnit_det_totalGap D hm
  have hrows : (selectedAtomRows D pick)ᵀ * selectedAtomRows D pick
      = subsetSum D (Finset.image pick Finset.univ) :=
    transpose_mul_selectedAtomRows D pick hpick
  have hgap : subsetSum D selected - 1
      = totalGap D - (selectedAtomRows D pick)ᵀ * selectedAtomRows D pick :=
    gap_eq_totalGap_sub_rows D hpick selected hcompl
  -- The commutation, in the shape Mathlib supplies.
  have hcomm : ((1 : Matrix (Fin size) (Fin size) ℝ) - coReadingMatrix D pick).det
      = ((1 : Matrix (Fin k) (Fin k) ℝ)
          - (totalGap D)⁻¹ * ((selectedAtomRows D pick)ᵀ * selectedAtomRows D pick)).det := by
    have hleft : (1 : Matrix (Fin size) (Fin size) ℝ) - coReadingMatrix D pick
        = 1 + selectedAtomRows D pick * (-((totalGap D)⁻¹ * (selectedAtomRows D pick)ᵀ)) := by
      rw [coReadingMatrix, Matrix.mul_neg, ← Matrix.mul_assoc]
      abel
    have hright : (1 : Matrix (Fin k) (Fin k) ℝ)
          - (totalGap D)⁻¹ * ((selectedAtomRows D pick)ᵀ * selectedAtomRows D pick)
        = 1 + (-((totalGap D)⁻¹ * (selectedAtomRows D pick)ᵀ)) * selectedAtomRows D pick := by
      rw [Matrix.neg_mul, Matrix.mul_assoc]
      abel
    rw [hleft, hright]
    exact Matrix.det_one_add_mul_comm _ _
  -- Factor the inverse out of the right side.
  have hfactor : (1 : Matrix (Fin k) (Fin k) ℝ)
        - (totalGap D)⁻¹ * ((selectedAtomRows D pick)ᵀ * selectedAtomRows D pick)
      = (totalGap D)⁻¹
          * (totalGap D - (selectedAtomRows D pick)ᵀ * selectedAtomRows D pick) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hunit]
  have hprod : (totalGap D).det * ((totalGap D)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.det_one]
  rw [hcomm, hfactor, Matrix.det_mul, ← hgap, ← mul_assoc, hprod, one_mul]

/-! ## Part 2 — the four-set instance, which the tree did not carry -/

/-- **THE CO-PAIR MINOR IS THE COMPLEMENTARY FOUR-SET GAP DETERMINANT.**  This is
the middle rung of the chain.  The five-set rung is `Gtz.det_gap_erase_eq` and
the triple rung is `Gtz.det_totalGap_mul_coTripleMinor`. -/
theorem det_totalGap_mul_coPairMinor (D : WeightedDesign m k) (hm : 2 ≤ m)
    {leftLabel rightLabel : Fin m} (hne : leftLabel ≠ rightLabel) :
    (totalGap D).det * coPairMinor D leftLabel rightLabel
      = (subsetSum D (({leftLabel, rightLabel} : Finset (Fin m))ᶜ) - 1).det := by
  classical
  have hcompl : Finset.image (pairPick leftLabel rightLabel) Finset.univ
      = ((({leftLabel, rightLabel} : Finset (Fin m))ᶜ)ᶜ) := by
    rw [compl_compl]; exact image_pairPick
  have hsymm : D.atom rightLabel ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom leftLabel)
      = D.atom leftLabel ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom rightLabel) :=
    coPairing_comm D rightLabel leftLabel
  have hblock : ((1 : Matrix (Fin 2) (Fin 2) ℝ)
        - coReadingMatrix D (pairPick leftLabel rightLabel)).det
      = coPairMinor D leftLabel rightLabel := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, coReadingMatrix_apply, pairPick]
    norm_num [coPairMinor, coPairing, totalGapReading]
    rw [hsymm]
    ring
  rw [← hblock]
  exact det_totalGap_mul_det_one_sub_coReadingMatrix D hm
    (pairPick_injective hne) _ hcompl

/-- The four-set gap determinant is positive exactly when the co-pair minor is. -/
theorem det_gap_compl_pair_pos_iff (D : WeightedDesign m k) (hm : 2 ≤ m)
    {leftLabel rightLabel : Fin m} (hne : leftLabel ≠ rightLabel) :
    0 < (subsetSum D (({leftLabel, rightLabel} : Finset (Fin m))ᶜ) - 1).det
      ↔ 0 < coPairMinor D leftLabel rightLabel := by
  rw [← det_totalGap_mul_coPairMinor D hm hne]
  exact mul_pos_iff_of_pos_left (posDef_totalGap D hm).det_pos

/-- The five-set gap determinant is positive exactly when the reading is below
one.  This is `Gtz.det_gap_erase_eq` read as a sign. -/
theorem det_gap_erase_pos_iff (D : WeightedDesign m k) (hm : 2 ≤ m) (label : Fin m) :
    0 < (subsetSum D (Finset.univ.erase label) - 1).det
      ↔ totalGapReading D label < 1 := by
  rw [det_gap_erase_eq D hm label]
  rw [mul_pos_iff_of_pos_left (posDef_totalGap D hm).det_pos]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- The triple gap determinant is positive exactly when the co-triple minor is. -/
theorem det_gap_compl_triple_pos_iff (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 < (subsetSum D (({a, b, c} : Finset (Fin 6))ᶜ) - 1).det
      ↔ 0 < coTripleMinor D a b c := by
  rw [← det_totalGap_mul_coTripleMinor D hab hac hbc]
  exact mul_pos_iff_of_pos_left (posDef_totalGap D (by norm_num)).det_pos

/-! ## Part 3 — strict domination without the inverse metric -/

/-- **A TRIPLE DOMINATES STRICTLY EXACTLY WHEN THREE NESTED GAP DETERMINANTS ARE
POSITIVE.**  The three sets omit `a`, then `a` and `b`, then `a`, `b` and `c`, so
they form a chain of sizes five, four and three that ends at the triple itself.

This is Sylvester read on the co-triple block and then traded through the chain.
The statement carries no co-reading chart and no matrix inverse, which is what
makes it usable against the landed gap-determinant machinery. -/
theorem posDef_gap_compl_triple_iff_nested_det_pos (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (subsetSum D (({a, b, c} : Finset (Fin 6))ᶜ) - 1).PosDef
      ↔ 0 < (subsetSum D (Finset.univ.erase a) - 1).det
        ∧ 0 < (subsetSum D (({a, b} : Finset (Fin 6))ᶜ) - 1).det
        ∧ 0 < (subsetSum D (({a, b, c} : Finset (Fin 6))ᶜ) - 1).det := by
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  rw [posDef_gap_compl_triple_iff D hab hac hbc, posDef_coTripleBlock_iff,
    det_gap_erase_pos_iff D hm a, det_gap_compl_pair_pos_iff D hm hab,
    det_gap_compl_triple_pos_iff D hab hac hbc]

/-! ## Part 4 — one gap determinant of a tie is pinned at zero -/

/-- **A WEAK DOMINATOR HAS A VANISHING GAP DETERMINANT.**  Its gap is positive
semidefinite and not positive definite, so it is singular. -/
theorem det_gap_eq_zero_of_dominates_of_not_posDef (D : WeightedDesign m k)
    {C : Finset (Fin m)} (hdom : Dominates D C)
    (hnot : ¬ (subsetSum D C - 1).PosDef) :
    (subsetSum D C - 1).det = 0 := by
  by_contra hne
  have hpsd : (subsetSum D C - 1).PosSemidef := hdom
  exact hnot (hpsd.posDef_iff_det_ne_zero.mpr hne)

/-- **EVERY TIE PINS ONE OF ITS GAP DETERMINANTS AT ZERO.**  The weak dominator
supplies it, and at `(6,3)` that is one of the twenty. -/
theorem exists_card_eq_det_gap_eq_zero_of_isTie (D : WeightedDesign m k) (htie : IsTie D) :
    ∃ C : Finset (Fin m), C.card = k ∧ (subsetSum D C - 1).det = 0 := by
  obtain ⟨⟨C, hcard, hdom⟩, hnostrict⟩ := htie
  exact ⟨C, hcard, det_gap_eq_zero_of_dominates_of_not_posDef D hdom (hnostrict C hcard)⟩

/-! ## Part 5 — a sharper floor on the inverse trace -/

/-- **THE AGGREGATE, REARRANGED.**  On the first horn the twenty gap determinants
total at most zero, and the second minor sum reads the inverse trace.  What comes
out is one linear inequality, with no arithmetic-geometric mean and no cubic.

`Gtz.twentySeven_le_trace_totalGap_inv_cubic_of_forall_coTripleMinor_nonpos`
spends the same aggregate through a coarser route. -/
theorem det_totalGap_add_le_three_mul_trace_totalGap_inv_mul_det
    (D : WeightedDesign 6 3)
    (hnonpos : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → coTripleMinor D a b c ≤ 0) :
    (totalGap D).det + 3 * Matrix.trace (totalGap D) - 1
      ≤ 3 * (Matrix.trace (totalGap D)⁻¹ * (totalGap D).det) := by
  classical
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  have hpd := posDef_totalGap D hm
  have hdetpos : 0 < (totalGap D).det := hpd.det_pos
  have hsum : ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      (subsetSum D selected - 1).det ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro selected hmem
    exact det_gap_triple_nonpos_of_forall_coTripleMinor_nonpos D hnonpos selected
      (Finset.mem_powersetCard.mp hmem).2
  rw [sum_det_gap_triple_totalGap D] at hsum
  have hsecond : secondMinorSum (totalGap D)
      = Matrix.trace (totalGap D)⁻¹ * (totalGap D).det := by
    have h := trace_inv_eq_secondMinorSum_div_det hpd
    field_simp at h
    linarith [h]
  rw [hsecond] at hsum
  linarith [hsum]

/-- **THE INVERSE TRACE PASSES ONE THIRD ON THE FIRST HORN.**  The floor is
strictly sharper than the cubic threshold, and its proof is one rearrangement of
the aggregate.

The hypothesis on the trace is free at a primitive tie, where the leverage total
passes twelve. -/
theorem one_third_lt_trace_totalGap_inv_of_forall_coTripleMinor_nonpos
    (D : WeightedDesign 6 3)
    (hnonpos : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → coTripleMinor D a b c ≤ 0)
    (htrace : 1 < 3 * Matrix.trace (totalGap D)) :
    1 / 3 < Matrix.trace (totalGap D)⁻¹ := by
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  have hdetpos : 0 < (totalGap D).det := (posDef_totalGap D hm).det_pos
  have hkey := det_totalGap_add_le_three_mul_trace_totalGap_inv_mul_det D hnonpos
  nlinarith [hkey, hdetpos, htrace]

/-- The floor at a primitive tie, with the trace hypothesis discharged. -/
theorem one_third_lt_trace_totalGap_inv_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hnonpos : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → coTripleMinor D a b c ≤ 0) :
    1 / 3 < Matrix.trace (totalGap D)⁻¹ := by
  refine one_third_lt_trace_totalGap_inv_of_forall_coTripleMinor_nonpos D hnonpos ?_
  have hlev := twelve_lt_sum_leverage_of_isPrimitiveDesign_of_isTie D hprimitive htie
  rw [trace_totalGap D]
  norm_num
  linarith [hlev]

end Gtz
