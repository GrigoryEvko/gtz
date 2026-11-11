/-
# Weighted Case I of the `(6,3)` cell: the pair form, the inertia bound, and the chain

`Gtz/Reduction/UniformCaseOneChain.lean` proves Case I at the uniform weight.  This module gives
the statements of the same step at general weights, and it proves the parts that need no new
mathematics.  It does not prove weighted Case I.

## Notation

A bisection of the six atoms is a triple `T` and its complement `Tᶜ`.  The two gaps are
`A = S_T - 1` and `A' = S_{Tᶜ} - 1`, with `S_C = subsetSum D C`.  The atom matrix of the atom `c`
is `G_c`.

## The results

* **The pair form.**  `Gtz.dominates_singleExchange_iff`: the triple `T - c + d` dominates if and
  only if `A + G_d - G_c` is positive semidefinite.  `Gtz.dominates_doubleExchange_iff`: the triple
  `c + Tᶜ - d` dominates if and only if `A' + G_c - G_d` is positive semidefinite.  Each of the
  eighteen mixed triples of a bisection is one condition on one pair of atoms.
* **The inertia bound.**  `Gtz.eq_zero_of_gapForm_nonpos_of_caps`: if the two gap forms of a subset
  and of its complement are nonpositive at a vector, and the largest weight of the subset plus the
  largest weight of the complement is less than one, the vector is zero.
  `Gtz.eq_zero_of_gapForm_nonpos_both` removes the two caps for a design with three atoms or more.
  In the language of eigenvalues: the numbers of nonpositive eigenvalues of `A` and `A'` have a sum
  of at most the rank.  The proof is the Parseval identity at the vector.  It uses the weight sum
  one.  It is field-blind.
* **No two complementary triples are two-low.**  `Gtz.not_twoLow_compl_of_twoLow`: at a `(6,3)`
  design, if `A` has a positive determinant and `T` does not dominate, then `A'` does not have a
  positive determinant without domination.  The uniform form is in
  `Gtz/Reduction/UniformTwoLowBricks.lean`, from the mirror.  This form has no hypothesis on the
  weights.
* **The single exchanges fail.**  `Gtz.not_dominates_singleExchange_of_twoLow`: if `A` has a
  positive determinant and `T` does not dominate, no triple `T - c + d` dominates.
* **The statements.**  `Gtz.WeightedCaseOne`, `Gtz.WeightedCaseOneStrict`, and
  `Gtz.WeightedSomeDeterminantNonneg`.
* **The chain.**  `Gtz.gtzWeighted_six_three_of_weightedCaseOne_of_someDeterminantNonneg`: the two
  statements give `Gtz.GtzWeighted 6 3`.  `Gtz.gtzWeightedAll_three_of_weightedCaseOne_of_someDeterminantNonneg`:
  they give the weighted statement at rank three for each size.
* **The converse.**  `Gtz.weightedSomeDeterminantNonneg_of_gtzWeighted` and
  `Gtz.weightedCaseOneStrict_of_gtzWeighted`: the cell statement gives the determinant statement
  and the strict form of weighted Case I.

* **The exact row lemma.**  `Gtz.weighted_exists_pair_of_row`: in the eigen-chart of `A'`, a
  nonnegative row sum of the Schur determinants gives a double exchange with a nonnegative gap
  form.  It is the weighted form of the one-row lemma of Case I.

## The status of the two statements

`Gtz.WeightedCaseOne` and `Gtz.WeightedSomeDeterminantNonneg` are open.  The fork W2 report
`scratchpad/fakecrux/logs/fresh/forks/w2_report.txt` has the numerical record.
-/
import Mathlib
import Gtz.Reduction.UniformCaseOneBridge
import Gtz.Reduction.UniformCaseOneCore
import Gtz.Reduction.UniformShareTwo
import Gtz.Reduction.StressWalk
import Gtz.Ties.TieFreeNoGo

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The weighted pair form of the single exchange and of the double exchange -/

/-- **The pair form of an exchange.**  Let `a` be outside the subset `S` and let `b` be in `S`.
The triple `S - b + a` dominates if and only if the gap of `S` plus the atom matrix of `a` minus
the atom matrix of `b` is positive semidefinite.  The statement has no hypothesis on the
weights. -/
theorem dominates_insert_erase_iff (D : WeightedDesign 6 3) {S : Finset (Fin 6)} {a b : Fin 6}
    (ha : a ∉ S) (hb : b ∈ S) :
    Dominates D (insert a (S.erase b))
      ↔ (subsetSum D S - 1 + atomMatrix (D.atom a) - atomMatrix (D.atom b)).PosSemidef := by
  rw [Dominates, subsetSum_insert_erase D ha hb]
  refine Iff.of_eq (congrArg Matrix.PosSemidef ?_)
  abel

/-- **The single exchange.**  For `c` in the triple `T` and `d` outside `T`, the triple
`T - c + d` dominates if and only if `A + G_d - G_c` is positive semidefinite, with
`A = S_T - 1`. -/
theorem dominates_singleExchange_iff (D : WeightedDesign 6 3) {T : Finset (Fin 6)} {c d : Fin 6}
    (hc : c ∈ T) (hd : d ∉ T) :
    Dominates D (insert d (T.erase c))
      ↔ (subsetSum D T - 1 + atomMatrix (D.atom d) - atomMatrix (D.atom c)).PosSemidef :=
  dominates_insert_erase_iff D hd hc

/-- **The double exchange.**  For `c` in the triple `T` and `d` outside `T`, the triple
`c + Tᶜ - d` dominates if and only if `A' + G_c - G_d` is positive semidefinite, with
`A' = S_{Tᶜ} - 1`. -/
theorem dominates_doubleExchange_iff (D : WeightedDesign 6 3) {T : Finset (Fin 6)} {c d : Fin 6}
    (hc : c ∈ T) (hd : d ∉ T) :
    Dominates D (insert c (Tᶜ.erase d))
      ↔ (subsetSum D Tᶜ - 1 + atomMatrix (D.atom c) - atomMatrix (D.atom d)).PosSemidef :=
  dominates_insert_erase_iff D (fun hmem => (Finset.mem_compl.mp hmem) hc)
    (Finset.mem_compl.mpr hd)

/-- The gap form of an exchanged subset: the gap form of the subset, plus the squared reading of
the atom that goes in, minus the squared reading of the atom that goes out. -/
theorem gapForm_insert_erase {m k : ℕ} (D : WeightedDesign m k) {S : Finset (Fin m)}
    {a b : Fin m} (ha : a ∉ S) (hb : b ∈ S) (x : Fin k → ℝ) :
    x ⬝ᵥ ((subsetSum D (insert a (S.erase b)) - 1) *ᵥ x)
      = x ⬝ᵥ ((subsetSum D S - 1) *ᵥ x) + (D.atom a ⬝ᵥ x) ^ 2 - (D.atom b ⬝ᵥ x) ^ 2 := by
  have hnot : a ∉ S.erase b := fun hmem => ha (Finset.mem_of_mem_erase hmem)
  rw [dominationGap_form, dominationGap_form, Finset.sum_insert hnot,
    Finset.sum_erase_eq_sub hb]
  ring

/-! ## 2. The inertia bound -/

/-- **The inertia bound with two caps.**  Let `capIn` be a bound of the weights of the subset `C`
and let `capOut` be a bound of the weights of the complement, with `capIn + capOut < 1`.  If the
gap form of `C` and the gap form of the complement are nonpositive at the vector `x`, then `x` is
zero.  The proof is the Parseval identity at `x`:
`|x|² = Σ t_a (g_a · x)² ≤ capIn · xᵀ S_C x + capOut · xᵀ S_{Cᶜ} x ≤ (capIn + capOut) |x|²`.
The mechanism is in `Gtz.failureDirection_inside_mass` for rank three. -/
theorem eq_zero_of_gapForm_nonpos_of_caps {m k : ℕ} (D : WeightedDesign m k)
    (C : Finset (Fin m)) {capIn capOut : ℝ} (hcapIn : ∀ c ∈ C, D.weight c ≤ capIn)
    (hcapOut : ∀ d ∈ Cᶜ, D.weight d ≤ capOut) (hIn : 0 ≤ capIn) (hOut : 0 ≤ capOut)
    (hsum : capIn + capOut < 1) {x : Fin k → ℝ}
    (hC : x ⬝ᵥ ((subsetSum D C - 1) *ᵥ x) ≤ 0)
    (hCc : x ⬝ᵥ ((subsetSum D Cᶜ - 1) *ᵥ x) ≤ 0) : x = 0 := by
  by_contra hne
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hne
  rw [dominationGap_form] at hC hCc
  have hpars := parseval_weighted_sum_sq D x
  have hsplit := Finset.sum_add_sum_compl C (fun c => D.weight c * (D.atom c ⬝ᵥ x) ^ 2)
  have hinside : ∑ c ∈ C, D.weight c * (D.atom c ⬝ᵥ x) ^ 2
      ≤ capIn * ∑ c ∈ C, (D.atom c ⬝ᵥ x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hcapIn c hc) (sq_nonneg _)
  have houtside : ∑ d ∈ Cᶜ, D.weight d * (D.atom d ⬝ᵥ x) ^ 2
      ≤ capOut * ∑ d ∈ Cᶜ, (D.atom d ⬝ᵥ x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hcapOut d hd) (sq_nonneg _)
  have hinsideCap : capIn * ∑ c ∈ C, (D.atom c ⬝ᵥ x) ^ 2 ≤ capIn * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_left (by linarith) hIn
  have houtsideCap : capOut * ∑ d ∈ Cᶜ, (D.atom d ⬝ᵥ x) ^ 2 ≤ capOut * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_left (by linarith) hOut
  have hstrict : (capIn + capOut) * (x ⬝ᵥ x) < 1 * (x ⬝ᵥ x) :=
    mul_lt_mul_of_pos_right hsum hpos
  have hexpand : (capIn + capOut) * (x ⬝ᵥ x) = capIn * (x ⬝ᵥ x) + capOut * (x ⬝ᵥ x) := by ring
  rw [hexpand, one_mul] at hstrict
  linarith

/-- The weights of two different atoms of a design with three atoms or more have a sum of less
than one.  `Gtz.weight_add_weight_lt_one` is the same bound with the third atom as a hypothesis. -/
theorem weight_add_weight_lt_one_of_three_le {m k : ℕ} (D : WeightedDesign m k) (hm : 3 ≤ m) {a b : Fin m}
    (hab : a ≠ b) : D.weight a + D.weight b < 1 := by
  have hsplit := Finset.sum_add_sum_compl ({a, b} : Finset (Fin m)) D.weight
  rw [Finset.sum_pair hab, D.weight_sum_one] at hsplit
  have hcard : 0 < (({a, b} : Finset (Fin m))ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]
    omega
  have hrest : 0 < ∑ c ∈ ({a, b} : Finset (Fin m))ᶜ, D.weight c :=
    Finset.sum_pos (fun c _ => D.weight_pos c) (Finset.card_pos.mp hcard)
  linarith

/-- **THE INERTIA BOUND.**  Let a design have three atoms or more, and let the subset `C` and its
complement have one atom or more each.  If the gap form of `C` and the gap form of the complement
are nonpositive at the vector `x`, then `x` is zero.  So the nonpositive cones of the two gap
forms have only the zero vector in common, and the numbers of nonpositive eigenvalues of the two
gaps have a sum of at most the rank.  At a bisection of a `(6,3)` design: `n_-(T) + n_-(Tᶜ) ≤ 3`. -/
theorem eq_zero_of_gapForm_nonpos_both {m k : ℕ} (D : WeightedDesign m k) (hm : 3 ≤ m)
    {C : Finset (Fin m)} (hCne : C.Nonempty) (hCcne : Cᶜ.Nonempty) {x : Fin k → ℝ}
    (hC : x ⬝ᵥ ((subsetSum D C - 1) *ᵥ x) ≤ 0)
    (hCc : x ⬝ᵥ ((subsetSum D Cᶜ - 1) *ᵥ x) ≤ 0) : x = 0 := by
  obtain ⟨a, haC, hamax⟩ := Finset.exists_max_image C D.weight hCne
  obtain ⟨b, hbC, hbmax⟩ := Finset.exists_max_image Cᶜ D.weight hCcne
  have hab : a ≠ b := fun h => (Finset.mem_compl.mp hbC) (h ▸ haC)
  exact eq_zero_of_gapForm_nonpos_of_caps D C hamax hbmax (D.weight_pos a).le (D.weight_pos b).le
    (weight_add_weight_lt_one_of_three_le D hm hab) hC hCc

/-- A triple of `Fin 6` is not empty. -/
theorem nonempty_of_card_three {C : Finset (Fin 6)} (hC : C.card = 3) : C.Nonempty :=
  Finset.card_pos.mp (by omega)

/-- **The inertia bound at a bisection of a `(6,3)` design.**  If the gap forms of a triple and of
its complement are nonpositive at a vector, the vector is zero. -/
theorem eq_zero_of_gapForm_nonpos_bisection (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) {x : Fin 3 → ℝ} (hgap : x ⬝ᵥ ((subsetSum D T - 1) *ᵥ x) ≤ 0)
    (hgapCompl : x ⬝ᵥ ((subsetSum D Tᶜ - 1) *ᵥ x) ≤ 0) : x = 0 :=
  eq_zero_of_gapForm_nonpos_both D (by norm_num) (nonempty_of_card_three hT)
    (nonempty_of_card_three (card_compl_three hT)) hgap hgapCompl

/-- **NO TWO COMPLEMENTARY TRIPLES ARE TWO-LOW.**  At a `(6,3)` design with general weights, let
the gap of the triple `T` have a positive determinant, and let `T` not dominate.  Then the gap of
the complement does not have a positive determinant without domination.  Each of the two gaps is
negative on a plane, two planes of `ℝ³` have a common vector, and the inertia bound says that this
vector is zero. -/
theorem not_twoLow_compl_of_twoLow (D : WeightedDesign 6 3) {T : Finset (Fin 6)} (hT : T.card = 3)
    (hdet : 0 < (subsetSum D T - 1).det) (hnot : ¬ Dominates D T) :
    ¬ (0 < (subsetSum D Tᶜ - 1).det ∧ ¬ Dominates D Tᶜ) := by
  rintro ⟨hdetCompl, hnotCompl⟩
  obtain ⟨u, v, hplane⟩ := exists_negative_plane_of_det_pos_of_not_posSemidef
    (subsetSum_sub_one_isHermitian D T) hdet hnot
  obtain ⟨u', v', hplane'⟩ := exists_negative_plane_of_det_pos_of_not_posSemidef
    (subsetSum_sub_one_isHermitian D Tᶜ) hdetCompl hnotCompl
  obtain ⟨z, hz, hneg, hnegCompl⟩ := exists_common_negative_probe hplane hplane'
  exact hz (eq_zero_of_gapForm_nonpos_bisection D hT hneg.le hnegCompl.le)

/-- **The determinant of the complement of a two-low triple.**  If the gap of `T` has a positive
determinant, and `T` and its complement do not dominate, the determinant of the gap of the
complement is nonpositive.  The bisection has the type `(2, 1)`. -/
theorem det_compl_nonpos_of_twoLow (D : WeightedDesign 6 3) {T : Finset (Fin 6)} (hT : T.card = 3)
    (hdet : 0 < (subsetSum D T - 1).det) (hnot : ¬ Dominates D T) (hnotCompl : ¬ Dominates D Tᶜ) :
    (subsetSum D Tᶜ - 1).det ≤ 0 := by
  by_contra hpos
  exact not_twoLow_compl_of_twoLow D hT hdet hnot ⟨not_le.mp hpos, hnotCompl⟩

/-! ## 3. The single exchanges of a two-low triple fail -/

/-- **The single exchanges fail.**  Let the gap of the triple `T` have a positive determinant, and
let `T` not dominate.  Then no triple `T - c + d` dominates.  On the plane normal to the atom `d`
the gap form of `T` is the gap form of the exchange plus a square, and a symmetric `3 × 3` matrix
with a positive determinant that is nonnegative on a plane is positive semidefinite. -/
theorem not_dominates_singleExchange_of_twoLow (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    {c d : Fin 6} (hc : c ∈ T) (hd : d ∉ T) (hdet : 0 < (subsetSum D T - 1).det)
    (hnot : ¬ Dominates D T) : ¬ Dominates D (insert d (T.erase c)) := by
  intro hdom
  refine hnot (posSemidef_of_det_pos_of_nonneg_on_plane (subsetSum_sub_one_isHermitian D T) hdet
    (D.atom d) fun z hz => ?_)
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 z
  rw [star_trivial, gapForm_insert_erase D hd hc z] at hform
  have hzero : D.atom d ⬝ᵥ z = 0 := by
    rw [dotProduct_comm]
    exact hz
  rw [hzero] at hform
  nlinarith [sq_nonneg (D.atom c ⬝ᵥ z)]

/-! ## 4. The two statements and the chain -/

/-- **WEIGHTED CASE I.**  At each `(6,3)` design, let the gap `S_T - 1` of a triple `T` have a
nonnegative determinant, and let `T` and its complement not dominate.  Then some double exchange
`c + Tᶜ - d` dominates.  With a positive determinant the hypothesis says that the gap of `T` has two
negative eigenvalues.  The determinant zero is the closed boundary of that region.  OPEN. -/
def WeightedCaseOne : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T →
    ¬ Dominates D Tᶜ → 0 ≤ (subsetSum D T - 1).det →
      ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d))

/-- **Weighted Case I, the strict form.**  The same statement for a positive determinant: the gap
of `T` has two negative eigenvalues and one positive eigenvalue.  OPEN. -/
def WeightedCaseOneStrict : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T →
    ¬ Dominates D Tᶜ → 0 < (subsetSum D T - 1).det →
      ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d))

/-- **THE WEIGHTED DETERMINANT STATEMENT (W'').**  Each `(6,3)` design has a triple with a
nonnegative determinant of its gap `S_C - 1`.  The statement has no word about domination.  The
uniform form is `Gtz.UniformSomeDeterminantNonneg`.  OPEN. -/
def WeightedSomeDeterminantNonneg : Prop :=
  ∀ D : WeightedDesign 6 3, ∃ C : Finset (Fin 6), C.card = 3 ∧ 0 ≤ (subsetSum D C - 1).det

/-- Weighted Case I gives its strict form. -/
theorem weightedCaseOneStrict_of_weightedCaseOne (hI : WeightedCaseOne) : WeightedCaseOneStrict :=
  fun D T hT hdom hdomCompl hdet => hI D T hT hdom hdomCompl hdet.le

/-- **THE CHAIN.**  Weighted Case I and the weighted determinant statement give
`Gtz.GtzWeighted 6 3`.  Take a triple `C` with a nonnegative determinant.  If `C` or its complement
dominates, the proof is complete.  If not, weighted Case I gives a double exchange that
dominates. -/
theorem gtzWeighted_six_three_of_weightedCaseOne_of_someDeterminantNonneg
    (hI : WeightedCaseOne) (hW : WeightedSomeDeterminantNonneg) : GtzWeighted 6 3 := by
  intro D
  obtain ⟨C, hC, hdet⟩ := hW D
  by_cases hdom : Dominates D C
  · exact ⟨C, hC, hdom⟩
  by_cases hdomCompl : Dominates D Cᶜ
  · exact ⟨Cᶜ, card_compl_three hC, hdomCompl⟩
  obtain ⟨c, hc, d, hd, hdouble⟩ := hI D C hC hdom hdomCompl hdet
  have hnotMem : c ∉ Cᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  exact ⟨insert c (Cᶜ.erase d), card_insert_erase_eq_three (card_compl_three hC) hnotMem hd,
    hdouble⟩

/-- **THE CHAIN TO RANK THREE.**  Weighted Case I and the weighted determinant statement give the
weighted statement at rank three for each size, through `Gtz.rank_three_iff_six_three`. -/
theorem gtzWeightedAll_three_of_weightedCaseOne_of_someDeterminantNonneg
    (hI : WeightedCaseOne) (hW : WeightedSomeDeterminantNonneg) : GtzWeightedAll 3 :=
  rank_three_iff_six_three.mpr
    (gtzWeighted_six_three_of_weightedCaseOne_of_someDeterminantNonneg hI hW)

/-- **The determinant statement is a consequence of the cell statement.**  A triple that dominates
has a positive semidefinite gap, and the determinant of the gap is nonnegative. -/
theorem weightedSomeDeterminantNonneg_of_gtzWeighted (hcell : GtzWeighted 6 3) :
    WeightedSomeDeterminantNonneg := by
  intro D
  obtain ⟨C, hC, hdom⟩ := hcell D
  exact ⟨C, hC, det_subsetSum_sub_one_nonneg_of_dominates D hdom⟩

/-! ## 5. The converse for the strict form -/

/-- Two triples of `Fin 6` with two common labels differ by one exchange. -/
theorem exists_exchange_of_inter_card_two {S Q : Finset (Fin 6)} (hS : S.card = 3)
    (hQ : Q.card = 3) (hinter : (S ∩ Q).card = 2) :
    ∃ b ∈ S, ∃ a : Fin 6, a ∉ S ∧ Q = insert a (S.erase b) := by
  obtain ⟨a, b, c, x, hab, hac, hbc, hax, hbx, rfl, rfl⟩ :=
    exists_labels_of_inter_card_two hS hQ hinter
  have hcx : c ≠ x := by
    rintro rfl
    rw [Finset.inter_self, hS] at hinter
    norm_num at hinter
  refine ⟨c, by simp, x, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hax h.symm, fun h => hbx h.symm, fun h => hcx h.symm⟩
  · ext y
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro (h | h | h)
      · exact Or.inr ⟨h ▸ hac, Or.inl h⟩
      · exact Or.inr ⟨h ▸ hbc, Or.inr (Or.inl h)⟩
      · exact Or.inl h
    · rintro (h | ⟨hyc, h | h | h⟩)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h hyc

/-- **THE CELL STATEMENT GIVES THE STRICT FORM OF WEIGHTED CASE I.**  Let the gap of `T` have a
positive determinant, and let `T` and its complement not dominate.  A dominating triple `Q` is not
`T` and not the complement.  It does not have two labels in `T`, because the single exchanges of a
two-low triple fail.  So it has one label in `T`, and it is a double exchange. -/
theorem weightedCaseOneStrict_of_gtzWeighted (hcell : GtzWeighted 6 3) : WeightedCaseOneStrict := by
  intro D T hT hdom hdomCompl hdet
  obtain ⟨Q, hQ, hQdom⟩ := hcell D
  have hTc : Tᶜ.card = 3 := card_compl_three hT
  have hsplit : (Q ∩ T).card + (Q ∩ Tᶜ).card = 3 := by
    rw [← hQ, ← Finset.sdiff_eq_inter_compl, add_comm]
    exact Finset.card_sdiff_add_card_inter Q T
  have hle : (Q ∩ T).card ≤ 3 := by omega
  -- The number of labels of `Q` in `T` is `0`, `1`, `2`, or `3`.
  have hcases : (Q ∩ T).card = 0 ∨ (Q ∩ T).card = 1 ∨ (Q ∩ T).card = 2 ∨ (Q ∩ T).card = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- `Q` is the complement.
    have hsub : Q ⊆ Tᶜ := by
      intro y hy
      rw [Finset.mem_compl]
      intro hyT
      have hmem : y ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hy, hyT⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact absurd hmem (Finset.notMem_empty y)
    have heq : Q = Tᶜ := Finset.eq_of_subset_of_card_le hsub (by rw [hTc, hQ])
    exact absurd (heq ▸ hQdom) hdomCompl
  · -- `Q` is a double exchange.
    have hinter : (Tᶜ ∩ Q).card = 2 := by
      rw [Finset.inter_comm]
      omega
    obtain ⟨d, hd, c, hc, hQeq⟩ := exists_exchange_of_inter_card_two hTc hQ hinter
    have hcT : c ∈ T := by
      by_contra hnotT
      exact hc (Finset.mem_compl.mpr hnotT)
    exact ⟨c, hcT, d, hd, hQeq ▸ hQdom⟩
  · -- `Q` is a single exchange.
    have hinter : (T ∩ Q).card = 2 := by
      rw [Finset.inter_comm]
      exact h2
    obtain ⟨c, hc, d, hd, hQeq⟩ := exists_exchange_of_inter_card_two hT hQ hinter
    exact absurd (hQeq ▸ hQdom) (not_dominates_singleExchange_of_twoLow D hc hd hdet hdom)
  · -- `Q` is `T`.
    have hsub : Q ⊆ T := by
      intro y hy
      have heq : Q ∩ T = Q :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hQ])
      rw [← heq] at hy
      exact (Finset.mem_inter.mp hy).2
    have heq : Q = T := Finset.eq_of_subset_of_card_le hsub (by rw [hT, hQ])
    exact absurd (heq ▸ hQdom) hdom

/-- **THE EQUIVALENCE WITH THE STRICT FORM AND THE CELL STATEMENT.**  The cell statement
`Gtz.GtzWeighted 6 3` gives the determinant statement and the strict form of weighted Case I.
Weighted Case I and the determinant statement give the cell statement. -/
theorem weightedCaseOneStrict_and_someDeterminantNonneg_of_gtzWeighted (hcell : GtzWeighted 6 3) :
    WeightedCaseOneStrict ∧ WeightedSomeDeterminantNonneg :=
  ⟨weightedCaseOneStrict_of_gtzWeighted hcell, weightedSomeDeterminantNonneg_of_gtzWeighted hcell⟩

/-! ## 6. The exact row lemma in the eigen-chart of the complement gap

Let the gap `A' = S_{Tᶜ} - 1` have the eigenvalues `b₀ > 0`, `b₁ > 0`, `-a < 0`.  In an orthonormal
eigenbasis `A' = diag(b₀, b₁, -a)`.  An atom of `T` is a vector `p`.  The three atoms of `Tᶜ` are the
vectors `q_d i = s i · W d i` with an orthogonal matrix `W` and `s² = (1 + b₀, 1 + b₁, 1 - a)`,
because `S_{Tᶜ} = diag(1 + b₀, 1 + b₁, 1 - a)`.  The gap form of the double exchange is
`b₀ x₀² + b₁ x₁² - a x₂² + (p · x)² - (q_d · x)²`.  The weights of the design do not occur. -/

/-- **The row sum of the Schur determinants.**  The sum over the three atoms of the complement of
the determinant of the `2 × 2` Schur matrix of the pair is a quadratic function of the atom `p`
alone.  The proof uses the orthonormal columns of `W`.  It is a statement about one frame, and it
has no weight. -/
theorem weightedRow_sum_schurDet {b0 b1 a bet0 bet1 ia s0 s1 s2 : ℝ}
    (hbet0 : bet0 * b0 = 1) (hbet1 : bet1 * b1 = 1) (hia : ia * a = 1)
    (hs0 : s0 ^ 2 = 1 + b0) (hs1 : s1 ^ 2 = 1 + b1) (hs2 : s2 ^ 2 = 1 - a)
    {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : W * Wᵀ = 1) (p : Fin 3 → ℝ) :
    ∑ d : Fin 3, ((-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia))
          * (1 - ((s0 * W d 0) ^ 2 * bet0 + (s1 * W d 1) ^ 2 * bet1 - (s2 * W d 2) ^ 2 * ia))
        - (p 0 * (s0 * W d 0) * bet0 + p 1 * (s1 * W d 1) * bet1 - p 2 * (s2 * W d 2) * ia) ^ 2)
      = (-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia)) * (ia - bet0 - bet1)
        - (p 0 ^ 2 * bet0 ^ 2 * (1 + b0) + p 1 ^ 2 * bet1 ^ 2 * (1 + b1)
          + p 2 ^ 2 * ia ^ 2 * (1 - a)) := by
  have hWt := caseOne_transpose_mul_self hW
  have h00 := caseOne_col_unit hW 0
  have h11 := caseOne_col_unit hW 1
  have h22 := caseOne_col_unit hW 2
  have h01 : W 0 0 * W 0 1 + W 1 0 * W 1 1 + W 2 0 * W 2 1 = 0 := by
    have h := caseOne_col_dot hWt 0 1
    simpa using h
  have h02 : W 0 0 * W 0 2 + W 1 0 * W 1 2 + W 2 0 * W 2 2 = 0 := by
    have h := caseOne_col_dot hWt 0 2
    simpa using h
  have h12 : W 0 1 * W 0 2 + W 1 1 * W 1 2 + W 2 1 * W 2 2 = 0 := by
    have h := caseOne_col_dot hWt 1 2
    simpa using h
  rw [Fin.sum_univ_three]
  linear_combination
    (-(-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia)) * s0 ^ 2 * bet0
        - p 0 ^ 2 * s0 ^ 2 * bet0 ^ 2) * h00
    + (-(-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia)) * s1 ^ 2 * bet1
        - p 1 ^ 2 * s1 ^ 2 * bet1 ^ 2) * h11
    + ((-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia)) * s2 ^ 2 * ia
        - p 2 ^ 2 * s2 ^ 2 * ia ^ 2) * h22
    + (-2 * p 0 * p 1 * s0 * s1 * bet0 * bet1) * h01
    + (2 * p 0 * p 2 * s0 * s2 * bet0 * ia) * h02
    + (2 * p 1 * p 2 * s1 * s2 * bet1 * ia) * h12
    + (-(-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia)) * bet0 - p 0 ^ 2 * bet0 ^ 2) * hs0
    + (-(-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia)) * bet1 - p 1 ^ 2 * bet1 ^ 2) * hs1
    + ((-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia)) * ia - p 2 ^ 2 * ia ^ 2) * hs2
    + (-(-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia))) * hbet0
    + (-(-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia))) * hbet1
    + (-(-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia))) * hia

/-- **THE EXACT ROW LEMMA AT GENERAL WEIGHTS.**  Let `A' = diag(b₀, b₁, -a)` with positive `b₀`,
`b₁`, `a`.  Let the atom `p` have a positive first Schur entry `pᵀ Ψ p - 1`, with `Ψ = -A'⁻¹`, and
let the row sum of the Schur determinants be nonnegative.  Then for some atom `d` of the complement
the gap form of the double exchange is nonnegative.  This is the weighted form of the one-row
lemma of Case I (`Gtz.caseOne_exists_pair_of_row`).  It uses the exact determinant and not the
linear form of Lemma S.  It is field-blind and it does not use the weight sum. -/
theorem weighted_exists_pair_of_row {b0 b1 a bet0 bet1 ia s0 s1 s2 : ℝ}
    (hb0 : 0 < b0) (hb1 : 0 < b1) (ha : 0 < a)
    (hbet0 : bet0 * b0 = 1) (hbet1 : bet1 * b1 = 1) (hia : ia * a = 1)
    (hs0 : s0 ^ 2 = 1 + b0) (hs1 : s1 ^ 2 = 1 + b1) (hs2 : s2 ^ 2 = 1 - a)
    {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : W * Wᵀ = 1) {p : Fin 3 → ℝ}
    (hdiag : 0 < -1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia))
    (hrow : 0 ≤ (-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia)) * (ia - bet0 - bet1)
        - (p 0 ^ 2 * bet0 ^ 2 * (1 + b0) + p 1 ^ 2 * bet1 ^ 2 * (1 + b1)
          + p 2 ^ 2 * ia ^ 2 * (1 - a))) :
    ∃ d : Fin 3, ∀ x0 x1 x2 : ℝ,
      0 ≤ b0 * x0 ^ 2 + b1 * x1 ^ 2 - a * x2 ^ 2 + (p 0 * x0 + p 1 * x1 + p 2 * x2) ^ 2
        - (s0 * W d 0 * x0 + s1 * W d 1 * x1 + s2 * W d 2 * x2) ^ 2 := by
  have hbet0pos : 0 < bet0 := by
    by_contra hneg
    push Not at hneg
    have hle := mul_nonpos_of_nonpos_of_nonneg hneg hb0.le
    linarith
  have hbet1pos : 0 < bet1 := by
    by_contra hneg
    push Not at hneg
    have hle := mul_nonpos_of_nonpos_of_nonneg hneg hb1.le
    linarith
  have hp2 : p 2 ≠ 0 := by
    intro hzero
    rw [hzero] at hdiag
    have t0 : 0 ≤ p 0 ^ 2 * bet0 := mul_nonneg (sq_nonneg _) hbet0pos.le
    have t1 : 0 ≤ p 1 ^ 2 * bet1 := mul_nonneg (sq_nonneg _) hbet1pos.le
    have e : (0 : ℝ) ^ 2 * ia = 0 := by ring
    rw [e] at hdiag
    linarith
  have hsum := weightedRow_sum_schurDet hbet0 hbet1 hia hs0 hs1 hs2 hW p
  rw [← hsum] at hrow
  obtain ⟨d, -, hd⟩ : ∃ d ∈ (Finset.univ : Finset (Fin 3)),
      0 ≤ (-1 - (p 0 ^ 2 * bet0 + p 1 ^ 2 * bet1 - p 2 ^ 2 * ia))
          * (1 - ((s0 * W d 0) ^ 2 * bet0 + (s1 * W d 1) ^ 2 * bet1 - (s2 * W d 2) ^ 2 * ia))
        - (p 0 * (s0 * W d 0) * bet0 + p 1 * (s1 * W d 1) * bet1 - p 2 * (s2 * W d 2) * ia) ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hneg := Finset.sum_neg hnone Finset.univ_nonempty
    linarith
  refine ⟨d, fun x0 x1 x2 => ?_⟩
  have hsecond : 0 ≤ 1 - ((s0 * W d 0) ^ 2 * bet0 + (s1 * W d 1) ^ 2 * bet1
      - (s2 * W d 2) ^ 2 * ia) := by
    by_contra hneg
    push Not at hneg
    have hprod := mul_neg_of_pos_of_neg hdiag hneg
    have hsq := sq_nonneg (p 0 * (s0 * W d 0) * bet0 + p 1 * (s1 * W d 1) * bet1
      - p 2 * (s2 * W d 2) * ia)
    linarith
  exact caseOne_gapForm_nonneg' hb0 hb1 ha hbet0 hbet1 hia hp2 hdiag.le hsecond (by linarith)
    x0 x1 x2

end Gtz
