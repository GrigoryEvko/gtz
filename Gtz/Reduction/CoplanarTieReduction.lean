/-
# The coplanar-tie reduction

This module proves that the weighted conjecture at rank three follows from one real-only
statement about ties, and it isolates the part of that statement the proof uses.

## The statement

`Gtz.CoplanarTieAt m` (NTC at size `m`): at every tie of size `m` and rank three, every triple
that does not dominate has linearly dependent atoms, that is a zero bracket. Every dominating
triple has a nonzero bracket (`Gtz.atomBracket_ne_zero_of_dominates`), so under NTC a triple of a
tie dominates exactly when it is a basis (`Gtz.dominates_iff_tripleBracket_ne_zero_of_coplanarTieAt`).
The Stage I search found NTC true at all 10770 real `(6,3)` ties it reached. Over `C` it is false.

## Two unconditional structure laws at a tie of rank three

* `Gtz.exists_basis_triple_avoiding_of_isTie`: at a tie, for every atom `x`, the other atoms
  contain a basis triple. Otherwise a common normal of the other atoms exists
  (`Gtz.exists_common_normal_of_tripleBracket_eq_zero`), and the landed near-pencil theorem
  `Gtz.not_isTie_of_soleOffPlane` gives a STRICT dominator. No smaller size is necessary.
* `Gtz.exists_basis_triple_through_of_isTie`: at a tie, every atom lies in a basis triple, given
  the weighted conjecture one size down. Otherwise the Cramer law
  (`Gtz.eq_zero_of_tripleBracket_through_eq_zero`) makes the atom zero, and the landed light-atom
  theorem `Gtz.not_isTie_of_lightAtom` excludes a zero atom.

## The reduction

`Gtz.exists_isTie_pinned_or_avoiding_of_not_gtzWeighted` (the tie-normal form) says that a failure
of the conjecture gives a tie whose dominating triples all contain one atom (PINNED) or all avoid
one atom (AVOIDING). At a pinned tie the basis triple that avoids the pin does not dominate. At an
avoiding tie the basis triple through the avoided atom does not dominate. NTC forbids both. So:

* `Gtz.gtzWeighted_succ_three_of_coplanarTieAt`: `GtzWeighted m 3` and NTC at `m + 1` give
  `GtzWeighted (m + 1) 3`.
* `Gtz.gtzWeighted_six_three_of_coplanarTieAt`: NTC at six gives `GtzWeighted 6 3`.
* `Gtz.gtzWeightedAll_three_of_coplanarTieAt`: NTC at six and seven gives every size of rank
  three, through the landed `Gtz.rank_three_iff_the_two_residuals`, and
  `Gtz.gtzOriginal_rank_three_of_coplanarTieAt` gives the 1997 statement at rank three.

## The minimal hypothesis

The proof uses NTC only at pinned and avoiding ties. `Gtz.PinnedCoplanarAt` and
`Gtz.AvoidingCoplanarAt` state exactly that part, and each is EQUIVALENT to the absence of the
corresponding tie shape (`Gtz.pinnedCoplanarAt_iff_noPinnedTieAt`,
`Gtz.avoidingCoplanarAt_iff_noAvoidingTieAt`). The conjecture itself excludes the avoiding shape
(`Gtz.noAvoidingTieAt_of_gtzWeighted`). So, given no pinned tie, the conjecture is EQUIVALENT to
no avoiding tie (`Gtz.gtzWeighted_iff_noAvoidingTieAt_of_noPinnedTieAt`), and the only content of
the minimal hypothesis beyond the conjecture is "no pinned tie".

## The relation to the support law and the hinge

The landed support law `Gtz.SupportLawSixThree` is NTC restricted to PRIMITIVE ties
(`Gtz.supportLawSixThree_iff_primitiveCoplanarTie`). The support law is equivalent to the hinge
(`Gtz.supportLawSixThree_iff_hingeHoldsAtSize`: the landed forward half and a vacuous backward
half). NTC also gives the co-minor family (`Gtz.coMinorNonnegSixThree_of_coplanarTieAt`) and the
hinge (`Gtz.hingeHoldsAtSize_six_three_of_coplanarTieAt`). The route of this module does not pass
through the hinge or the captured-plane machinery.
-/
import Mathlib
import Gtz.Reduction.TieNormalForm
import Gtz.Design.NearPencilStrictDomination
import Gtz.Design.StratumEmptinessLedger
import Gtz.Reduction.Reductions
import Gtz.Wave.SupportLawSurface
import Gtz.Reduction.TieLocalTheorem

namespace Gtz

open Matrix Finset

/-! ## 1. Bracket algebra: a common normal, and the Cramer law through one vector -/

section BracketAlgebra

/-- A nonzero vector of `ℝ³` has a nonzero bracket normal against one of the first two standard
basis vectors. -/
theorem exists_bracketNormal_ne_zero {vec : Fin 3 → ℝ} (hne : vec ≠ 0) :
    ∃ probe : Fin 3 → ℝ, bracketNormal vec probe ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hne
  have hfirstOne := congrFun (hall ![1, 0, 0]) 1
  have hfirstTwo := congrFun (hall ![1, 0, 0]) 2
  have hsecondTwo := congrFun (hall ![0, 1, 0]) 2
  simp only [bracketNormal, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_zero, Pi.zero_apply] at hfirstOne hfirstTwo hsecondTwo
  funext coord
  fin_cases coord
  · simpa using hsecondTwo
  · simpa using hfirstTwo
  · simpa using hfirstOne

/-- **ONE NORMAL FOR A COPLANAR FAMILY.** When every triple of distinct members of a family of
vectors in `ℝ³` has a zero bracket, one nonzero vector is orthogonal to every member. No
primitivity is necessary: the proof takes a nonzero bracket normal of a pair when one exists, and
otherwise all members are pairwise parallel. -/
theorem exists_common_normal_of_tripleBracket_eq_zero {ι : Type*} [DecidableEq ι]
    (vec : ι → Fin 3 → ℝ) (family : Finset ι)
    (hbracket : ∀ a ∈ family, ∀ b ∈ family, ∀ c ∈ family, a ≠ b → a ≠ c → b ≠ c →
      tripleBracket (vec a) (vec b) (vec c) = 0) :
    ∃ normalVec : Fin 3 → ℝ, normalVec ≠ 0 ∧ ∀ c ∈ family, vec c ⬝ᵥ normalVec = 0 := by
  by_cases hpair : ∃ a ∈ family, ∃ b ∈ family, bracketNormal (vec a) (vec b) ≠ 0
  · obtain ⟨a, ha, b, hb, hnormalNe⟩ := hpair
    have hab : a ≠ b := by
      rintro rfl
      exact hnormalNe (bracketNormal_self _)
    refine ⟨bracketNormal (vec a) (vec b), hnormalNe, fun c hc => ?_⟩
    rw [dotProduct_comm]
    by_cases hca : c = a
    · subst hca
      exact bracketNormal_dotProduct_left _ _
    by_cases hcb : c = b
    · subst hcb
      exact bracketNormal_dotProduct_right _ _
    rw [← tripleBracket_eq_bracketNormal_dotProduct]
    exact hbracket a ha b hb c hc hab (Ne.symm hca) (Ne.symm hcb)
  · push Not at hpair
    by_cases hnonzero : ∃ a ∈ family, vec a ≠ 0
    · obtain ⟨a, ha, hane⟩ := hnonzero
      obtain ⟨probe, hprobe⟩ := exists_bracketNormal_ne_zero hane
      refine ⟨bracketNormal (vec a) probe, hprobe, fun c hc => ?_⟩
      rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct, tripleBracket_cycle,
        tripleBracket_eq_bracketNormal_dotProduct, hpair c hc a ha, zero_dotProduct]
    · push Not at hnonzero
      refine ⟨![1, 0, 0], fun hzero => ?_, fun c hc => by rw [hnonzero c hc, zero_dotProduct]⟩
      have hcoord := congrFun hzero 0
      simp at hcoord

/-- **THE CRAMER LAW THROUGH ONE VECTOR.** If a vector has a zero bracket against every pair of a
basis triple, it is the zero vector. -/
theorem eq_zero_of_tripleBracket_through_eq_zero {p u v w : Fin 3 → ℝ}
    (hbasis : tripleBracket u v w ≠ 0) (hvw : tripleBracket p v w = 0)
    (huw : tripleBracket p u w = 0) (huv : tripleBracket p u v = 0) : p = 0 := by
  have hcramer : tripleBracket u v w • p
      = tripleBracket p v w • u - tripleBracket p u w • v + tripleBracket p u v • w := by
    funext coord
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, tripleBracket_eq]
    fin_cases coord <;> simp <;> ring
  rw [hvw, huw, huv, zero_smul, zero_smul, zero_smul, sub_zero, add_zero] at hcramer
  exact (smul_eq_zero.mp hcramer).resolve_left hbasis

end BracketAlgebra

/-! ## 2. Two structure laws at a tie of rank three -/

section StructureLaws

variable {m : ℕ}

/-- **THE COMPLEMENT OF AN ATOM HOLDS A BASIS.** At a tie of rank three with at least two atoms,
the atoms other than any fixed atom `x` contain a basis triple. Otherwise they share a normal, the
design is a near pencil with pole `x`, and a near pencil has a strict dominator. -/
theorem exists_basis_triple_avoiding_of_isTie (hsize : 2 ≤ m) (D : WeightedDesign m 3)
    (htie : IsTie D) (x : Fin m) :
    ∃ a b c : Fin m, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      tripleBracket (D.atom a) (D.atom b) (D.atom c) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨normalVec, hnormalNe, horthogonal⟩ :=
    exists_common_normal_of_tripleBracket_eq_zero D.atom (Finset.univ.filter (· ≠ x))
      (fun a ha b hb c hc hab hac hbc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
        exact hnone a b c ha hb hc hab hac hbc)
  exact not_isTie_of_soleOffPlane hsize D x hnormalNe
    (fun label hlabel => horthogonal label (by simp [hlabel])) htie

/-- At a tie of rank three with at least two atoms, the atoms other than any fixed atom do not
share a normal. This is the near-pencil theorem read as a statement about ties. -/
theorem not_exists_common_normal_off_of_isTie (hsize : 2 ≤ m) (D : WeightedDesign m 3)
    (htie : IsTie D) (x : Fin m) :
    ¬ ∃ normalVec : Fin 3 → ℝ, normalVec ≠ 0 ∧ ∀ label, label ≠ x → D.atom label ⬝ᵥ normalVec = 0 :=
  fun ⟨_, hnormalNe, hplanar⟩ => not_isTie_of_soleOffPlane hsize D x hnormalNe hplanar htie

/-- **A TIE HAS NO ZERO ATOM**, given the weighted conjecture one size down. A zero atom has
leverage zero, which is below one. -/
theorem atom_ne_zero_of_isTie_of_smaller (hsize : 1 ≤ m) (hsmaller : GtzWeighted m 3)
    (D : WeightedDesign (m + 1) 3) (htie : IsTie D) (x : Fin (m + 1)) : D.atom x ≠ 0 := by
  intro hzero
  exact not_isTie_of_lightAtom D hsize hsmaller x (by simp [leverageOf, hzero]) htie

/-- **EVERY ATOM OF A TIE LIES IN A BASIS TRIPLE**, given the weighted conjecture one size down.
A basis triple avoids the atom by the complement law. If every triple through the atom had a zero
bracket, the Cramer law would make the atom zero. -/
theorem exists_basis_triple_through_of_isTie (hsize : 1 ≤ m) (hsmaller : GtzWeighted m 3)
    (D : WeightedDesign (m + 1) 3) (htie : IsTie D) (x : Fin (m + 1)) :
    ∃ a b : Fin (m + 1), a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      tripleBracket (D.atom x) (D.atom a) (D.atom b) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨a, b, c, hax, hbx, hcx, hab, hac, hbc, hbasis⟩ :=
    exists_basis_triple_avoiding_of_isTie (by omega) D htie x
  exact atom_ne_zero_of_isTie_of_smaller hsize hsmaller D htie x
    (eq_zero_of_tripleBracket_through_eq_zero hbasis (hnone b c hbx hcx hbc)
      (hnone a c hax hcx hac) (hnone a b hax hbx hab))

/-- The complement law at size six, with no hypothesis. -/
theorem exists_basis_triple_avoiding_of_isTie_six_three (D : WeightedDesign 6 3) (htie : IsTie D)
    (x : Fin 6) :
    ∃ a b c : Fin 6, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      tripleBracket (D.atom a) (D.atom b) (D.atom c) ≠ 0 :=
  exists_basis_triple_avoiding_of_isTie (by norm_num) D htie x

/-- The atom law at size six, with the landed `(5,3)` theorem as its input. -/
theorem exists_basis_triple_through_of_isTie_six_three (D : WeightedDesign 6 3) (htie : IsTie D)
    (x : Fin 6) :
    ∃ a b : Fin 6, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      tripleBracket (D.atom x) (D.atom a) (D.atom b) ≠ 0 :=
  exists_basis_triple_through_of_isTie (m := 5) (by norm_num)
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) D htie x

/-- A `(6,3)` tie has no zero atom. -/
theorem atom_ne_zero_of_isTie_six_three (D : WeightedDesign 6 3) (htie : IsTie D) (x : Fin 6) :
    D.atom x ≠ 0 :=
  atom_ne_zero_of_isTie_of_smaller (m := 5) (by norm_num)
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) D htie x

end StructureLaws

/-! ## 3. NTC, and the two tie shapes -/

section CoplanarTie

variable {m k : ℕ}

/-- **NTC AT SIZE `m`.** At every tie of rank three, every triple that does not dominate has a
zero bracket. Real-only: the complex single-tight ties of Stage I have at most six coplanar
triples. -/
def CoplanarTieAt (m : ℕ) : Prop :=
  ∀ D : WeightedDesign m 3, IsTie D → ∀ x y z : Fin m, x ≠ y → x ≠ z → y ≠ z →
    ¬ Dominates D ({x, y, z} : Finset (Fin m)) →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0

/-- NTC at the cell `(6,3)`. -/
def CoplanarTieSixThree : Prop := CoplanarTieAt 6

/-- **UNDER NTC A TRIPLE OF A TIE DOMINATES EXACTLY WHEN IT IS A BASIS.** -/
theorem dominates_iff_tripleBracket_ne_zero_of_coplanarTieAt (hntc : CoplanarTieAt m)
    (D : WeightedDesign m 3) (htie : IsTie D) {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    Dominates D ({x, y, z} : Finset (Fin m)) ↔ tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 :=
  ⟨fun hdom => atomBracket_ne_zero_of_dominates D x y z hdom,
    fun hbracket => by
      by_contra hnotDom
      exact hbracket (hntc D htie x y z hxy hxz hyz hnotDom)⟩

/-- A tie is PINNED at `x` when every dominating `k`-subset contains `x`. -/
def IsPinnedAt (D : WeightedDesign m k) (x : Fin m) : Prop :=
  ∀ C : Finset (Fin m), C.card = k → Dominates D C → x ∈ C

/-- A tie is AVOIDING at `x` when every dominating `k`-subset avoids `x`. -/
def IsAvoidingAt (D : WeightedDesign m k) (x : Fin m) : Prop :=
  ∀ C : Finset (Fin m), C.card = k → Dominates D C → x ∉ C

/-- No tie of size `m` and rank `k` is pinned. -/
def NoPinnedTieAt (m k : ℕ) : Prop :=
  ∀ D : WeightedDesign m k, IsTie D → ∀ x : Fin m, ¬ IsPinnedAt D x

/-- No tie of size `m` and rank `k` is avoiding. -/
def NoAvoidingTieAt (m k : ℕ) : Prop :=
  ∀ D : WeightedDesign m k, IsTie D → ∀ x : Fin m, ¬ IsAvoidingAt D x

/-- **THE TWO SHAPES DECIDE THE CONJECTURE.** With no pinned tie and no avoiding tie, the weighted
conjecture holds at `(m, k)`. This is the tie-normal form read through its two shapes. -/
theorem gtzWeighted_of_noPinnedTieAt_of_noAvoidingTieAt (hpinned : NoPinnedTieAt m k)
    (havoiding : NoAvoidingTieAt m k) : GtzWeighted m k := by
  by_contra hfail
  obtain ⟨D, htie, hshape⟩ := exists_isTie_pinned_or_avoiding_of_not_gtzWeighted hfail
  rcases hshape with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact hpinned D htie x hx
  · exact havoiding D htie x hx

/-- **THE CONJECTURE EXCLUDES THE AVOIDING SHAPE.** Under `GtzWeighted m k` every atom of a tie
lies in a dominating subset (the kernel covering law of the tie-normal form). -/
theorem noAvoidingTieAt_of_gtzWeighted (hgtz : GtzWeighted m k) : NoAvoidingTieAt m k := by
  intro D htie x havoid
  obtain ⟨B, hcard, hmem, hdom⟩ := exists_dominating_mem_of_gtzWeighted hgtz D htie x
  exact havoid B hcard hdom hmem

/-- **GIVEN NO PINNED TIE, THE CONJECTURE IS EXACTLY THE ABSENCE OF AVOIDING TIES.** So the whole
content of the pair of shapes beyond the conjecture is the absence of pinned ties. -/
theorem gtzWeighted_iff_noAvoidingTieAt_of_noPinnedTieAt (hpinned : NoPinnedTieAt m k) :
    GtzWeighted m k ↔ NoAvoidingTieAt m k :=
  ⟨noAvoidingTieAt_of_gtzWeighted, gtzWeighted_of_noPinnedTieAt_of_noAvoidingTieAt hpinned⟩

/-- **NTC EXCLUDES THE PINNED SHAPE.** The basis triple that avoids the pin does not dominate, so
NTC makes its bracket zero. -/
theorem not_isPinnedAt_of_coplanarTieAt (hsize : 2 ≤ m) (hntc : CoplanarTieAt m)
    (D : WeightedDesign m 3) (htie : IsTie D) (x : Fin m) : ¬ IsPinnedAt D x := by
  intro hpinned
  obtain ⟨a, b, c, hax, hbx, hcx, hab, hac, hbc, hbasis⟩ :=
    exists_basis_triple_avoiding_of_isTie hsize D htie x
  refine hbasis (hntc D htie a b c hab hac hbc fun hdom => ?_)
  have hmem := hpinned {a, b, c} (card_triple_eq_three hab hac hbc) hdom
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact hax h.symm
  · exact hbx h.symm
  · exact hcx h.symm

/-- **NTC EXCLUDES THE AVOIDING SHAPE**, given the weighted conjecture one size down. The basis
triple through the avoided atom does not dominate, so NTC makes its bracket zero. -/
theorem not_isAvoidingAt_of_coplanarTieAt (hsize : 1 ≤ m) (hsmaller : GtzWeighted m 3)
    (hntc : CoplanarTieAt (m + 1)) (D : WeightedDesign (m + 1) 3) (htie : IsTie D)
    (x : Fin (m + 1)) : ¬ IsAvoidingAt D x := by
  intro havoid
  obtain ⟨a, b, hax, hbx, hab, hbasis⟩ :=
    exists_basis_triple_through_of_isTie hsize hsmaller D htie x
  exact hbasis (hntc D htie x a b (Ne.symm hax) (Ne.symm hbx) hab fun hdom =>
    havoid {x, a, b} (card_triple_eq_three (Ne.symm hax) (Ne.symm hbx) hab) hdom
      (by simp))

/-- NTC gives no pinned tie. -/
theorem noPinnedTieAt_of_coplanarTieAt (hsize : 2 ≤ m) (hntc : CoplanarTieAt m) :
    NoPinnedTieAt m 3 :=
  fun D htie x => not_isPinnedAt_of_coplanarTieAt hsize hntc D htie x

/-- NTC gives no avoiding tie, given the weighted conjecture one size down. -/
theorem noAvoidingTieAt_of_coplanarTieAt (hsize : 1 ≤ m) (hsmaller : GtzWeighted m 3)
    (hntc : CoplanarTieAt (m + 1)) : NoAvoidingTieAt (m + 1) 3 :=
  fun D htie x => not_isAvoidingAt_of_coplanarTieAt hsize hsmaller hntc D htie x

end CoplanarTie

/-! ## 4. The reduction -/

section Reduction

variable {m : ℕ}

/-- **THE INDUCTION STEP AT RANK THREE.** The weighted conjecture at size `m` and NTC at size
`m + 1` give the weighted conjecture at size `m + 1`. -/
theorem gtzWeighted_succ_three_of_coplanarTieAt (hsize : 1 ≤ m) (hsmaller : GtzWeighted m 3)
    (hntc : CoplanarTieAt (m + 1)) : GtzWeighted (m + 1) 3 :=
  gtzWeighted_of_noPinnedTieAt_of_noAvoidingTieAt
    (noPinnedTieAt_of_coplanarTieAt (by omega) hntc)
    (noAvoidingTieAt_of_coplanarTieAt hsize hsmaller hntc)

/-- **NTC GIVES THE CELL.** -/
theorem gtzWeighted_six_three_of_coplanarTieAt (hntc : CoplanarTieSixThree) : GtzWeighted 6 3 :=
  gtzWeighted_succ_three_of_coplanarTieAt (m := 5) (by norm_num)
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) hntc

/-- **NTC AT SIX AND SEVEN GIVES EVERY SIZE OF RANK THREE**, through the landed reduction of rank
three to its two residual cells. -/
theorem gtzWeightedAll_three_of_coplanarTieAt (hsix : CoplanarTieAt 6) (hseven : CoplanarTieAt 7) :
    GtzWeightedAll 3 := by
  have hcell := gtzWeighted_six_three_of_coplanarTieAt hsix
  exact rank_three_iff_the_two_residuals.mpr
    ⟨hcell, gtzWeighted_succ_three_of_coplanarTieAt (m := 6) (by norm_num) hcell hseven⟩

/-- **THE 1997 STATEMENT AT RANK THREE FROM NTC AT SIX AND SEVEN.** -/
theorem gtzOriginal_rank_three_of_coplanarTieAt (hsix : CoplanarTieAt 6)
    (hseven : CoplanarTieAt 7) : ∀ n, 0 < n → GtzOriginal n 3 :=
  original_of_weighted 3 (gtzWeightedAll_three_of_coplanarTieAt hsix hseven)

end Reduction

/-! ## 5. The minimal hypothesis -/

section Minimal

variable {m : ℕ}

/-- The part of NTC the reduction uses at a pinned tie: every triple that avoids the pin is
dependent. -/
def PinnedCoplanarAt (m : ℕ) : Prop :=
  ∀ D : WeightedDesign m 3, IsTie D → ∀ x : Fin m, IsPinnedAt D x →
    ∀ a b c : Fin m, a ≠ x → b ≠ x → c ≠ x → a ≠ b → a ≠ c → b ≠ c →
      tripleBracket (D.atom a) (D.atom b) (D.atom c) = 0

/-- The part of NTC the reduction uses at an avoiding tie: every triple through the avoided atom
is dependent. -/
def AvoidingCoplanarAt (m : ℕ) : Prop :=
  ∀ D : WeightedDesign m 3, IsTie D → ∀ x : Fin m, IsAvoidingAt D x →
    ∀ a b : Fin m, a ≠ x → b ≠ x → a ≠ b →
      tripleBracket (D.atom x) (D.atom a) (D.atom b) = 0

/-- NTC contains its pinned part. -/
theorem pinnedCoplanarAt_of_coplanarTieAt (hntc : CoplanarTieAt m) : PinnedCoplanarAt m := by
  intro D htie x hpinned a b c hax hbx hcx hab hac hbc
  refine hntc D htie a b c hab hac hbc fun hdom => ?_
  have hmem := hpinned {a, b, c} (card_triple_eq_three hab hac hbc) hdom
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact hax h.symm
  · exact hbx h.symm
  · exact hcx h.symm

/-- NTC contains its avoiding part. -/
theorem avoidingCoplanarAt_of_coplanarTieAt (hntc : CoplanarTieAt m) : AvoidingCoplanarAt m := by
  intro D htie x havoid a b hax hbx hab
  exact hntc D htie x a b (Ne.symm hax) (Ne.symm hbx) hab fun hdom =>
    havoid {x, a, b} (card_triple_eq_three (Ne.symm hax) (Ne.symm hbx) hab) hdom (by simp)

/-- **THE PINNED PART IS THE ABSENCE OF PINNED TIES.** The forward half is the complement law.
The backward half is vacuous. -/
theorem pinnedCoplanarAt_iff_noPinnedTieAt (hsize : 2 ≤ m) :
    PinnedCoplanarAt m ↔ NoPinnedTieAt m 3 := by
  constructor
  · intro hpart D htie x hpinned
    obtain ⟨a, b, c, hax, hbx, hcx, hab, hac, hbc, hbasis⟩ :=
      exists_basis_triple_avoiding_of_isTie hsize D htie x
    exact hbasis (hpart D htie x hpinned a b c hax hbx hcx hab hac hbc)
  · intro hnone D htie x hpinned
    exact absurd hpinned (hnone D htie x)

/-- **THE AVOIDING PART IS THE ABSENCE OF AVOIDING TIES**, given the weighted conjecture one size
down. -/
theorem avoidingCoplanarAt_iff_noAvoidingTieAt (hsize : 1 ≤ m) (hsmaller : GtzWeighted m 3) :
    AvoidingCoplanarAt (m + 1) ↔ NoAvoidingTieAt (m + 1) 3 := by
  constructor
  · intro hpart D htie x havoid
    obtain ⟨a, b, hax, hbx, hab, hbasis⟩ :=
      exists_basis_triple_through_of_isTie hsize hsmaller D htie x
    exact hbasis (hpart D htie x havoid a b hax hbx hab)
  · intro hnone D htie x havoid
    exact absurd havoid (hnone D htie x)

/-- **THE MINIMAL HYPOTHESIS GIVES THE CELL.** -/
theorem gtzWeighted_six_three_of_pinnedCoplanar_of_avoidingCoplanar
    (hpinned : PinnedCoplanarAt 6) (havoiding : AvoidingCoplanarAt 6) : GtzWeighted 6 3 :=
  gtzWeighted_of_noPinnedTieAt_of_noAvoidingTieAt
    ((pinnedCoplanarAt_iff_noPinnedTieAt (by norm_num)).mp hpinned)
    ((avoidingCoplanarAt_iff_noAvoidingTieAt (m := 5) (by norm_num)
      (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num))).mp havoiding)

/-- **THE CONJECTURE GIVES THE AVOIDING PART OF NTC.** -/
theorem avoidingCoplanarAt_six_of_gtzWeighted (hgtz : GtzWeighted 6 3) : AvoidingCoplanarAt 6 :=
  (avoidingCoplanarAt_iff_noAvoidingTieAt (m := 5) (by norm_num)
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num))).mpr
    (noAvoidingTieAt_of_gtzWeighted hgtz)

/-- **THE CELL IS EXACTLY THE AVOIDING PART, GIVEN THE PINNED PART.** -/
theorem gtzWeighted_six_three_iff_avoidingCoplanar_of_pinnedCoplanar
    (hpinned : PinnedCoplanarAt 6) : GtzWeighted 6 3 ↔ AvoidingCoplanarAt 6 :=
  ⟨avoidingCoplanarAt_six_of_gtzWeighted,
    gtzWeighted_six_three_of_pinnedCoplanar_of_avoidingCoplanar hpinned⟩

end Minimal

/-! ## 6. The support law, the co-minor family and the hinge -/

section Relations

/-- NTC restricted to primitive ties. -/
def PrimitiveCoplanarTieSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → ∀ x y z : Fin 6, x ≠ y → x ≠ z →
    y ≠ z → ¬ Dominates D ({x, y, z} : Finset (Fin 6)) →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0

/-- **THE SUPPORT LAW IS NTC AT PRIMITIVE TIES.** -/
theorem supportLawSixThree_iff_primitiveCoplanarTie :
    SupportLawSixThree ↔ PrimitiveCoplanarTieSixThree := by
  constructor
  · intro hlaw D htie hprimitive x y z hxy hxz hyz hnotDom
    by_contra hbracket
    exact hnotDom (hlaw D htie hprimitive x y z hxy hxz hyz hbracket)
  · intro hprim D htie hprimitive x y z hxy hxz hyz hbracket
    by_contra hnotDom
    exact hbracket (hprim D htie hprimitive x y z hxy hxz hyz hnotDom)

/-- NTC gives the support law. -/
theorem supportLawSixThree_of_coplanarTieAt (hntc : CoplanarTieSixThree) : SupportLawSixThree :=
  supportLawSixThree_iff_primitiveCoplanarTie.mpr
    fun D htie _ x y z hxy hxz hyz hnotDom => hntc D htie x y z hxy hxz hyz hnotDom

/-- **THE SUPPORT LAW IS EQUIVALENT TO THE HINGE.** The forward half is landed. The backward half
holds because the hinge leaves no primitive tie. -/
theorem supportLawSixThree_iff_hingeHoldsAtSize :
    SupportLawSixThree ↔ HingeHoldsAtSize 6 3 := by
  constructor
  · exact hingeHoldsAtSize_six_three_of_supportLaw
  · intro hhinge D htie hprimitive
    exact absurd (hhinge D htie) ((isPrimitiveDesign_iff_not_hasParallelPair D).mp hprimitive)

/-- NTC gives the hinge. -/
theorem hingeHoldsAtSize_six_three_of_coplanarTieAt (hntc : CoplanarTieSixThree) :
    HingeHoldsAtSize 6 3 :=
  hingeHoldsAtSize_six_three_of_supportLaw (supportLawSixThree_of_coplanarTieAt hntc)

/-- NTC gives the co-minor family: an independent triple of a primitive tie dominates, so its gap
determinant is nonnegative. -/
theorem coMinorNonnegSixThree_of_coplanarTieAt (hntc : CoplanarTieSixThree) :
    CoMinorNonnegSixThree := by
  intro D htie _ x y z hxy hxz hyz hbracket
  have hdom : Dominates D ({x, y, z} : Finset (Fin 6)) :=
    (dominates_iff_tripleBracket_ne_zero_of_coplanarTieAt hntc D htie hxy hxz hyz).mpr hbracket
  exact hdom.det_nonneg

end Relations

/-! ## 7. Calibration: NTC holds exactly at the four uniform ties

At ties A, B, C, D every non-dominating triple is dependent for one of two elementary reasons:
it contains a parallel pair, or its three atoms share a zero coordinate (a complementary coplanar
triple). The dominating triples are the landed tight lists of `Gtz.Reduction.TieLocalTheorem`. -/

section Calibration

/-- NTC at one design: every non-dominating triple has a common orthogonal direction. -/
def CoplanarAtDesign {m : ℕ} (D : WeightedDesign m 3) : Prop :=
  ∀ C : Finset (Fin m), C.card = 3 → ¬ Dominates D C → HasCommonOrthogonal D C

/-- A common orthogonal direction of three vectors makes their bracket vanish. -/
theorem tripleBracket_eq_zero_of_common_orthogonal {u v w normalVec : Fin 3 → ℝ}
    (hne : normalVec ≠ 0) (hu : u ⬝ᵥ normalVec = 0) (hv : v ⬝ᵥ normalVec = 0)
    (hw : w ⬝ᵥ normalVec = 0) : tripleBracket u v w = 0 := by
  rw [tripleBracket]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨normalVec, hne, ?_⟩
  funext row
  fin_cases row
  · simpa [Matrix.mulVec] using hu
  · simpa [Matrix.mulVec] using hv
  · simpa [Matrix.mulVec] using hw

/-- **THE TWO FORMS OF NTC AGREE.** NTC at size `m` is NTC at every tie of size `m`, in the
common-orthogonal form. -/
theorem coplanarTieAt_iff_forall_coplanarAtDesign {m : ℕ} :
    CoplanarTieAt m ↔ ∀ D : WeightedDesign m 3, IsTie D → CoplanarAtDesign D := by
  constructor
  · intro hntc D htie C hcard hnotDom
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    exact hasCommonOrthogonal_of_atomBracket_eq_zero D x y z
      (hntc D htie x y z hxy hxz hyz hnotDom)
  · intro hdesign D htie x y z hxy hxz hyz hnotDom
    obtain ⟨normalVec, hne, horth⟩ :=
      hdesign D htie {x, y, z} (card_triple_eq_three hxy hxz hyz) hnotDom
    exact tripleBracket_eq_zero_of_common_orthogonal hne (horth x (by simp)) (horth y (by simp))
      (horth z (by simp))

/-- The calibration engine: a list of dominating triples and a list of dependent triples that
together exhaust the twenty triples give NTC at the design. -/
theorem coplanarAtDesign_of_lists {n : ℕ} (D : WeightedDesign 6 3)
    (tight : Fin n → Finset (Fin 6)) (hdom : ∀ i, Dominates D (tight i))
    (rest : Finset (Finset (Fin 6)))
    (hcover : ∀ C ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      (∃ i, tight i = C) ∨ C ∈ rest)
    (hrest : ∀ C ∈ rest, HasCommonOrthogonal D C) : CoplanarAtDesign D := by
  intro C hcard hnotDom
  rcases hcover C (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hcard⟩) with
    ⟨i, rfl⟩ | hmem
  · exact absurd (hdom i) hnotDom
  · exact hrest C hmem

/-- **NTC AT TIE C.** The ten non-dominating triples each hold two of the three parallel atoms
`1, 3, 5`. -/
theorem coplanarAtDesign_splitTieCDesign : CoplanarAtDesign splitTieCDesign := by
  refine coplanarAtDesign_of_lists splitTieCDesign tieCTight splitTieCDesign_dominates_tieCTight
    {{0, 1, 3}, {0, 1, 5}, {0, 3, 5}, {1, 2, 3}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5},
      {2, 3, 5}, {3, 4, 5}} (by decide) ?_
  intro C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hasCommonOrthogonal_of_atomBracket_eq_zero _ _ _ _
      (by simp [atomBracket, tripleBracket_eq, splitTieCAtom])

/-- **NTC AT TIE D.** The eight non-dominating triples lie in the plane of atoms `0, 1, 2, 3`
or hold one of the two parallel pairs `{0, 3}`, `{1, 2}`. -/
theorem coplanarAtDesign_splitTieDDesign : CoplanarAtDesign splitTieDDesign := by
  refine coplanarAtDesign_of_lists splitTieDDesign tieDTight splitTieDDesign_dominates_tieDTight
    {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 3, 4}, {0, 3, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}}
    (by decide) ?_
  intro C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hasCommonOrthogonal_of_atomBracket_eq_zero _ _ _ _
      (by simp [atomBracket, tripleBracket_eq, splitTieDAtom] <;> ring)

/-- **NTC AT TIE A.** Four non-dominating triples lie in the plane `z = 0`, two hold the
antiparallel pair `{1, 4}`, and `{2, 3, 5}` lies in the plane `y = 0`. -/
theorem coplanarAtDesign_splitTieADesign : CoplanarAtDesign splitTieADesign := by
  refine coplanarAtDesign_of_lists splitTieADesign tieATight splitTieADesign_dominates_tieATight
    {{0, 1, 3}, {0, 1, 4}, {0, 3, 4}, {1, 2, 4}, {1, 3, 4}, {1, 4, 5}, {2, 3, 5}}
    (by decide) ?_
  intro C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hasCommonOrthogonal_of_atomBracket_eq_zero _ _ _ _
      (by simp [atomBracket, tripleBracket_eq, splitTieAAtom] <;> ring)

/-- **NTC AT TIE B.** Four non-dominating triples hold the parallel pair `{0, 1}`, two lie in the
plane `z = 0` and two in the plane `y = 0`. -/
theorem coplanarAtDesign_uniformTieDesign : CoplanarAtDesign uniformTieDesign := by
  refine coplanarAtDesign_of_lists uniformTieDesign tieBTight uniformTieDesign_dominates_tieBTight
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 4}, {1, 2, 4}, {0, 3, 5}, {1, 3, 5}}
    (by decide) ?_
  intro C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hasCommonOrthogonal_of_atomBracket_eq_zero _ _ _ _
      (by simp [atomBracket, tripleBracket_eq, uniformTieParentAtom, uniformTieClassOf])

end Calibration

end Gtz
