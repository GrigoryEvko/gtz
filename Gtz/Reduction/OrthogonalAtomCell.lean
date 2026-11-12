/-
# An atom orthogonal to three other atoms, and a region near the twin facet

This module proves two partial theorems on the cell `(6,3)`.  It does not prove
`Gtz.GtzWeighted 6 3`.

## Theorem O3 (real-only, general weights)

`Gtz.exists_dominating_of_orthogonal_three`: a weighted `(6,3)` design with an atom `x` that is
orthogonal to three other atoms has a triple that dominates.
`Gtz.exists_dominating_of_orthogonal_card` is the form with a set of three labels or more.

The hand proof is section 3.A of the report of the agent PF1
(`scratchpad/fakecrux/logs/fresh/forks/pf1_report.txt`).  The Lean proof has three cases.

* The atom `x` is light (`|a_x|^2 ≤ 1`): `Gtz.dominating_of_light_atom` with the cell `(5,3)`.
* A fourth atom is orthogonal to `x`: the planar design at the pole `Gtz.polarPlanarDesignAt` and
  `Gtz.gtz_rank_two` (`Gtz.orthCell_exists_of_flatReadings`).  This is the case (a1) of the hand
  proof, and the case of five orthogonal atoms.
* Case (a2): a rotation to the frame `(e', n', e)` of the hand proof (`Gtz.orthCellFrame`,
  `Gtz.orthCellRotatedDesign`).  Step 2 is `Gtz.gtz_rank_two` at a `(4,2)` design with a merged
  atom (`Gtz.orthCell_core`).  Step 3 is `Gtz.not_isTie_of_fourNonParallel` with
  `Gtz.gtz_rank_two` at a second `(4,2)` design (`Gtz.orthCell_caseTwo`).

This module has two deviations from the hand proof.  The inputs are the same.  In step 3 the module
sets
`γ_w = c' - 1`.  The fourth atom of the design of step 3 is then the unit vector `(1, 0)`.  The
hand proof has a different `γ_w` and a vector `E` with `|E| ≤ 1`.  Case I uses the light-atom
theorem and not the bound (B1) of the hand proof.

THE FIELD.  O3 is real-only.  Its real steps are `Gtz.gtz_rank_two` and
`Gtz.not_isTie_of_fourNonParallel`, and the cell `(5,3)` (`Gtz.gtzWeighted_of_le_five`) in the
light case.  The agent PF1 has a complex `(6,3)` design with an atom orthogonal to three other
atoms and no triple that dominates
(`scratchpad/fakecrux/logs/fresh/pf1/pf1_complex_witness_supp2_free.txt`).
That witness is a numerical record at 256 bits.  It is not a Lean statement.

## Theorem T-N and Lemma T (field-blind, general weights)

`Gtz.exists_chartDominates_pole_pair` (Theorem T-N) and
`Gtz.exists_chartDominates_pole_pair_of_weight_eq_zero` (Lemma T) are statements on
`Gtz.ChartPoint 6 3`.  The hand proofs are sections 1.1 and 1.3 of the report of the agent FA2
(`scratchpad/fakecrux/logs/fresh/forks/fa2_report.txt`).

* The hypothesis `λ_2(K_T) ≤ 0` is `Gtz.ChartNoPositivePlane`: no plane of vectors with their
  support in `T` makes the form of the gap positive definite.  The minimax principle makes the
  two statements equivalent.  This equivalence is not in Lean.
* The proof uses the pole frame `Gtz.orthCell_exists_poleFrame` (a frame `U` with `U Uᵀ = P` and
  the row of `c` on the third axis), the two Schur steps at the pole (`Gtz.orthCell_step1`,
  `Gtz.orthCell_chartDominates_of_schur`), the transpose step `Gtz.orthCell_transpose_bound`
  and the cell `(3,2)` with a margin (`Gtz.orthCell_threeTwo_margin`, through
  `Gtz.ChartGtz 3 2`).
* Theorem T-N has `t_c ≥ 0`.  The hand proof has `t_c > 0`.  Lemma T is the case `t_c = 0`,
  with the margin `KQ[{u, v}] ≥ (min(t_a, t_b) / τ) diag(t_u, t_v)`.

THE FIELD.  T-N and Lemma T are field-blind.  The only cell is `(3,2)` (corank one).  The FA2
report has a numerical control for Hermitian charts.  This module proves the real statements
only.

## Prior art

* `Gtz.gtz_rank_two`, `Gtz.not_isTie_of_fourNonParallel`, `Gtz.dominating_of_light_atom`,
  `Gtz.gtzWeighted_of_le_five`, `Gtz.polarPlanarDesignAt`, `Gtz.dominates_polarPlanarDesignAt_iff`,
  `Gtz.householderFrame`, `Gtz.exists_orthonormalFrame_of_symmetric_idempotent`,
  `Gtz.chartGtz_iff_gtzWeighted`, `Gtz.exists_ne_zero_orthogonal_of_card_lt`,
  `Gtz.dotProduct_eq_sum_weight_mul_pair`.
* The twin of the facet theorem, with the hypotheses "two negative eigenvalues" and "the
  complement does not dominate": `Gtz.exists_chartDominates_doubleExchange_of_pole_mem`
  (`Gtz/Reduction/WeightedCaseOneFacet.lean`).  Lemma T has a weaker hypothesis on `K[T]`, no
  hypothesis on the complement, and a margin.
* `Gtz.dominates_of_orthogonalTriple` is a different statement (three atoms that are orthogonal in
  pairs).

## What is new

O3 and its form with a set, Theorem T-N, Lemma T, the definition `Gtz.ChartNoPositivePlane`, and
the helper lemmas `Gtz.orthCell_*`.

## The two open statements of the chain

Neither theorem is a step on the two open statements of the chain, `Gtz.WeightedCaseOneStrict`
and `Gtz.WeightedSomeDeterminantNonneg`.  O3 is a sub-case of the cell.  T-N is an explicit region
near the facet `t_c = 0` of weighted Case I.

The module makes no change to a declaration of the tree.
-/
import Mathlib
import Gtz.Wave.PolarPlanarDesign
import Gtz.Ties.RankTwoBand
import Gtz.Reduction.Deflation
import Gtz.Reduction.StressSignSplit
import Gtz.Wave.PairMinorBudget
import Gtz.Reduction.ChartPointFactorisation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. Domination as an inequality of squares -/

/-- The gap form of a subset is the sum of the squared readings minus the square length of the
probe. -/
theorem orthCell_gap_form (D : WeightedDesign m k) (C : Finset (Fin m)) (u : Fin k → ℝ) :
    u ⬝ᵥ ((subsetSum D C - 1) *ᵥ u) = (∑ c ∈ C, (D.atom c ⬝ᵥ u) ^ 2) - u ⬝ᵥ u := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, subsetSum, Matrix.sum_mulVec,
    dotProduct_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => atom_form_eq_sq (D.atom c) u

/-- A subset dominates if the sum of its squared readings is at least the square length of
each probe. -/
theorem orthCell_dominates_of_forall (D : WeightedDesign m k) (C : Finset (Fin m))
    (h : ∀ u : Fin k → ℝ, u ⬝ᵥ u ≤ ∑ c ∈ C, (D.atom c ⬝ᵥ u) ^ 2) : Dominates D C := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq (subsetSum_sub_one_transpose D C), fun u => ?_⟩
  rw [star_trivial, orthCell_gap_form]
  linarith [h u]

/-- A subset that dominates has a sum of squared readings at least the square length of each
probe. -/
theorem orthCell_forall_of_dominates (D : WeightedDesign m k) (C : Finset (Fin m))
    (h : Dominates D C) (u : Fin k → ℝ) : u ⬝ᵥ u ≤ ∑ c ∈ C, (D.atom c ⬝ᵥ u) ^ 2 := by
  have hval := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 u
  rw [star_trivial, orthCell_gap_form] at hval
  linarith

/-- A subset with a positive definite gap has a sum of squared readings above the square
length of each probe that is not zero. -/
theorem orthCell_forall_of_posDef (D : WeightedDesign m k) (C : Finset (Fin m))
    (h : (subsetSum D C - 1).PosDef) (u : Fin k → ℝ) (hu : u ≠ 0) :
    u ⬝ᵥ u < ∑ c ∈ C, (D.atom c ⬝ᵥ u) ^ 2 := by
  have hval := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hu
  rw [star_trivial, orthCell_gap_form] at hval
  linarith

/-! ## 2. Coordinates of rank two and of rank three -/

/-- This lemma writes the domination of a pair of a rank-two design in coordinates. -/
theorem orthCell_pair_le_of_dominates (E : WeightedDesign m 2) {a b : Fin m} (hab : a ≠ b)
    (h : Dominates E {a, b}) (z0 z1 : ℝ) :
    z0 ^ 2 + z1 ^ 2
      ≤ (E.atom a 0 * z0 + E.atom a 1 * z1) ^ 2 + (E.atom b 0 * z0 + E.atom b 1 * z1) ^ 2 := by
  have hval := orthCell_forall_of_dominates E {a, b} h ![z0, z1]
  rw [Finset.sum_pair hab] at hval
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hval
  nlinarith [hval]

/-- This lemma writes a positive definite gap of a pair of a rank-two design in coordinates. -/
theorem orthCell_pair_le_of_posDef (E : WeightedDesign m 2) {a b : Fin m} (hab : a ≠ b)
    (h : (subsetSum E {a, b} - 1).PosDef) (z0 z1 : ℝ) :
    z0 ^ 2 + z1 ^ 2
      ≤ (E.atom a 0 * z0 + E.atom a 1 * z1) ^ 2 + (E.atom b 0 * z0 + E.atom b 1 * z1) ^ 2 := by
  by_cases hzero : (![z0, z1] : Fin 2 → ℝ) = 0
  · have h0 : z0 = 0 := by simpa using congrFun hzero 0
    have h1 : z1 = 0 := by simpa using congrFun hzero 1
    subst h0 h1
    nlinarith
  · have hval := orthCell_forall_of_posDef E {a, b} h ![z0, z1] hzero
    rw [Finset.sum_pair hab] at hval
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hval
    nlinarith [hval]

/-- A triple of a rank-three design dominates if its coordinates obey the inequality of
squares at each probe. -/
theorem orthCell_dominates_triple_of_coords (E : WeightedDesign m 3) {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ z0 z1 z2 : ℝ, z0 ^ 2 + z1 ^ 2 + z2 ^ 2
      ≤ (E.atom a 0 * z0 + E.atom a 1 * z1 + E.atom a 2 * z2) ^ 2
        + (E.atom b 0 * z0 + E.atom b 1 * z1 + E.atom b 2 * z2) ^ 2
        + (E.atom c 0 * z0 + E.atom c 1 * z1 + E.atom c 2 * z2) ^ 2) :
    Dominates E {a, b, c} := by
  refine orthCell_dominates_of_forall E {a, b, c} fun u => ?_
  have hval := h (u 0) (u 1) (u 2)
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [hval]

/-- A triple of three distinct labels has three elements. -/
theorem orthCell_card_triple {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin m)).card = 3 :=
  Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩

/-- A pair of `Fin 4` is one of the six pairs. -/
theorem orthCell_pair_cases_four (P : Finset (Fin 4)) (hP : P.card = 2) :
    P = {0, 1} ∨ P = {0, 2} ∨ P = {0, 3} ∨ P = {1, 2} ∨ P = {1, 3} ∨ P = {2, 3} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- This lemma writes a sum over `Fin 6` as the sum over six labels that make a bijection. -/
theorem orthCell_sum_six (lab : Fin 6 → Fin 6) (hinj : Function.Injective lab)
    (φ : Fin 6 → ℝ) :
    ∑ c, φ c = φ (lab 0) + φ (lab 1) + φ (lab 2) + φ (lab 3) + φ (lab 4) + φ (lab 5) := by
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective lab (Finite.injective_iff_bijective.mp hinj)
  rw [← e.sum_comp φ, Fin.sum_univ_six]
  rfl

/-- This lemma gives one entry of the Parseval identity of a design. -/
theorem orthCell_parseval_entry (E : WeightedDesign m k) (r s : Fin k) :
    ∑ c, E.weight c * (E.atom c r * E.atom c s) = (1 : Matrix (Fin k) (Fin k) ℝ) r s := by
  have h := congrFun (congrFun E.isParseval r) s
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    smul_eq_mul] at h
  exact h

/-! ## 3. A planar design from its coordinates -/

/-- This definition makes a rank-two design from vectors of the plane and weights.  The three
hypotheses are the three entries of the Parseval identity. -/
noncomputable def orthCellPlanarDesign {n : ℕ} (v : Fin n → Fin 2 → ℝ) (w : Fin n → ℝ)
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (h00 : ∑ i, w i * (v i 0 * v i 0) = 1) (h01 : ∑ i, w i * (v i 0 * v i 1) = 0)
    (h11 : ∑ i, w i * (v i 1 * v i 1) = 1) : WeightedDesign n 2 where
  atom := v
  weight := w
  weight_pos := hpos
  weight_sum_one := hsum
  isParseval := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
      smul_eq_mul, Matrix.one_apply]
    have h10 : ∑ i, w i * (v i 1 * v i 0) = 0 := by
      rw [← h01]
      exact Finset.sum_congr rfl fun i _ => by ring
    fin_cases r <;> fin_cases s
    · simpa using h00
    · simpa using h01
    · simpa using h10
    · simpa using h11

/-- Two vectors of the plane with a determinant that is not zero are not parallel. -/
theorem orthCell_unitPairGram_ne_one (E : WeightedDesign m 2) (a b : Fin m)
    (hdet : E.atom a 0 * E.atom b 1 - E.atom a 1 * E.atom b 0 ≠ 0) :
    unitPairGram E a b ≠ 1 := by
  intro hone
  unfold unitPairGram at hone
  have hlag : leverageOf (E.atom a) * leverageOf (E.atom b) - (E.atom a ⬝ᵥ E.atom b) ^ 2
      = (E.atom a 0 * E.atom b 1 - E.atom a 1 * E.atom b 0) ^ 2 := by
    simp only [leverageOf, dotProduct, Fin.sum_univ_two]
    ring
  have hdetSq : 0 < (E.atom a 0 * E.atom b 1 - E.atom a 1 * E.atom b 0) ^ 2 := by positivity
  have hdenPos : 0 < leverageOf (E.atom a) * leverageOf (E.atom b) := by
    nlinarith [sq_nonneg (E.atom a ⬝ᵥ E.atom b)]
  rw [div_eq_one_iff_eq hdenPos.ne'] at hone
  nlinarith

/-- A pair with the unit vector `(1, 0)` has no positive definite gap. -/
theorem orthCell_not_posDef_pair_unit (E : WeightedDesign m 2) {a b : Fin m} (hab : a ≠ b)
    (hb0 : E.atom b 0 = 1) (hb1 : E.atom b 1 = 0) :
    ¬ (subsetSum E {a, b} - 1).PosDef := by
  intro hpd
  by_cases ha0 : E.atom a 0 = 0
  · have hval := orthCell_forall_of_posDef E {a, b} hpd ![1, 0]
      (by intro h; simpa using congrFun h 0)
    rw [Finset.sum_pair hab] at hval
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ha0, hb0, hb1] at hval
    linarith
  · have hval := orthCell_forall_of_posDef E {a, b} hpd ![E.atom a 1, -E.atom a 0]
      (by intro h; exact ha0 (by simpa using congrFun h 1))
    rw [Finset.sum_pair hab] at hval
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hb0, hb1] at hval
    nlinarith [sq_nonneg (E.atom a 0), sq_pos_of_ne_zero ha0]

/-! ## 4. A rotation of a design -/

/-- This definition turns each atom of a design by a matrix `F` with `F Fᵀ = 1`.  The weights
do not change. -/
noncomputable def orthCellRotatedDesign (D : WeightedDesign m k) (F : Matrix (Fin k) (Fin k) ℝ)
    (hF : F * Fᵀ = 1) : WeightedDesign m k where
  atom c := F *ᵥ D.atom c
  weight := D.weight
  weight_pos := D.weight_pos
  weight_sum_one := D.weight_sum_one
  isParseval := by
    calc ∑ c, D.weight c • atomMatrix (F *ᵥ D.atom c)
        = ∑ c, F * (D.weight c • atomMatrix (D.atom c)) * Fᵀ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [atomMatrix_conj, Matrix.mul_smul, Matrix.smul_mul]
      _ = F * (∑ c, D.weight c • atomMatrix (D.atom c)) * Fᵀ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := by rw [D.isParseval, Matrix.mul_one, hF]

/-- A subset that dominates the turned design dominates the design. -/
theorem orthCell_dominates_of_rotated (D : WeightedDesign m k) (F : Matrix (Fin k) (Fin k) ℝ)
    (hF : F * Fᵀ = 1) (C : Finset (Fin m))
    (h : Dominates (orthCellRotatedDesign D F hF) C) : Dominates D C := by
  have hFT : Fᵀ * F = 1 := mul_eq_one_comm.mp hF
  have hread : ∀ v u : Fin k → ℝ, (F *ᵥ v) ⬝ᵥ (F *ᵥ u) = v ⬝ᵥ u := by
    intro v u
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hFT,
      Matrix.vecMul_one]
  refine orthCell_dominates_of_forall D C fun u => ?_
  have hval := orthCell_forall_of_dominates _ C h (F *ᵥ u)
  rw [hread] at hval
  simpa only [orthCellRotatedDesign, hread] using hval

/-! ## 5. A long pole with flat readings -/

/-- **THE FLAT CASE.**  Let the pole `g = a_x` be long (`g . g > 1`).  Let each other atom obey
`(a_c . g) (a_c . p) = 0` at each vector `p` that is orthogonal to `g`.  Then a triple through
the pole dominates.  The proof uses the planar design at the pole `Gtz.polarPlanarDesignAt` and
`Gtz.gtz_rank_two`. -/
theorem orthCell_exists_of_flatReadings (D : WeightedDesign 6 3) (x : Fin 6)
    (hlong : 1 < D.atom x ⬝ᵥ D.atom x)
    (hflat : ∀ c, c ≠ x → ∀ p : Fin 3 → ℝ, p ⬝ᵥ D.atom x = 0 →
      (D.atom c ⬝ᵥ D.atom x) * (D.atom c ⬝ᵥ p) = 0) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C := by
  obtain ⟨P, hPcard, hPdom⟩ := gtz_rank_two 5 (polarPlanarDesignAt D hlong)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPcard
  have hcover := (dominates_polarPlanarDesignAt_iff D hlong hab).mp hPdom
  have htx := D.weight_pos x
  have hsameNot : ∀ e f : Fin 5,
      (∀ p : Fin 3 → ℝ, p ⬝ᵥ D.atom x = 0 → p ⬝ᵥ p ≤ (1 - D.weight x)
        * ((D.atom (x.succAbove e) ⬝ᵥ p) ^ 2 + (D.atom (x.succAbove f) ⬝ᵥ p) ^ 2)) →
      D.atom (x.succAbove e) ⬝ᵥ D.atom x = 0 := by
    intro e f hcov
    by_contra hne
    obtain ⟨p, hpne, hp⟩ := exists_ne_zero_orthogonal_of_card_lt
      ![D.atom x, D.atom (x.succAbove f)] Finset.univ (by simp)
    have hpg : D.atom x ⬝ᵥ p = 0 := by simpa using hp 0 (Finset.mem_univ _)
    have hpf : D.atom (x.succAbove f) ⬝ᵥ p = 0 := by simpa using hp 1 (Finset.mem_univ _)
    have hpe : D.atom (x.succAbove e) ⬝ᵥ p = 0 := by
      have hzero := hflat (x.succAbove e) (Fin.succAbove_ne x e) p
        (by rw [dotProduct_comm]; exact hpg)
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h hne
      · exact h
    have hval := hcov p (by rw [dotProduct_comm]; exact hpg)
    rw [hpe, hpf] at hval
    have hpos := selfDotProduct_pos hpne
    nlinarith
  have horthA := hsameNot a b hcover
  have horthB := hsameNot b a fun p hp => by
    have := hcover p hp
    linarith
  have hxa : x ≠ x.succAbove a := (Fin.succAbove_ne x a).symm
  have hxb : x ≠ x.succAbove b := (Fin.succAbove_ne x b).symm
  have hab' : x.succAbove a ≠ x.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
  refine ⟨{x, x.succAbove a, x.succAbove b}, orthCell_card_triple hxa hxb hab', ?_⟩
  refine orthCell_dominates_of_forall D _ fun y => ?_
  rw [Finset.sum_insert (by simp [hxa, hxb]), Finset.sum_pair hab']
  set g := D.atom x with hg
  set A := D.atom (x.succAbove a) with hA
  set B := D.atom (x.succAbove b) with hB
  have hGpos : 0 < g ⬝ᵥ g := by linarith
  set s := y ⬝ᵥ g with hs
  set p : Fin 3 → ℝ := y - (s / (g ⬝ᵥ g)) • g with hp
  have hpg : p ⬝ᵥ g = 0 := by
    rw [hp, sub_dotProduct, smul_dotProduct, smul_eq_mul, ← hs]
    field_simp
    ring
  have hAp : A ⬝ᵥ p = A ⬝ᵥ y := by
    rw [hp, dotProduct_sub, dotProduct_smul, smul_eq_mul, horthA, mul_zero, sub_zero]
  have hBp : B ⬝ᵥ p = B ⬝ᵥ y := by
    rw [hp, dotProduct_sub, dotProduct_smul, smul_eq_mul, horthB, mul_zero, sub_zero]
  have hpp : p ⬝ᵥ p = y ⬝ᵥ y - s ^ 2 / (g ⬝ᵥ g) := by
    rw [hp]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm g y, ← hs]
    field_simp
    ring
  have hval := hcover p hpg
  rw [hAp, hBp, hpp] at hval
  have hgy : g ⬝ᵥ y = s := by rw [hs, dotProduct_comm]
  rw [hgy]
  have hdiv : s ^ 2 / (g ⬝ᵥ g) ≤ s ^ 2 := div_le_self (sq_nonneg s) hlong.le
  nlinarith [sq_nonneg (A ⬝ᵥ y), sq_nonneg (B ⬝ᵥ y)]

/-- The flat readings hold if each atom, other than the pole and one label `i`, is orthogonal to
the pole.  The proof is the Parseval identity at the pair `(g, p)`. -/
theorem orthCell_flatReadings_of_others (D : WeightedDesign m 3) (x i : Fin m)
    (horth : ∀ c, c ≠ x → c ≠ i → D.atom c ⬝ᵥ D.atom x = 0) :
    ∀ c, c ≠ x → ∀ p : Fin 3 → ℝ, p ⬝ᵥ D.atom x = 0 →
      (D.atom c ⬝ᵥ D.atom x) * (D.atom c ⬝ᵥ p) = 0 := by
  intro c hcx p hp
  by_cases hci : c = i
  · subst hci
    have hgp : D.atom x ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hp
    have hsum := dotProduct_eq_sum_weight_mul_pair D (D.atom x) p
    rw [hgp, Finset.sum_eq_single c] at hsum
    · rcases mul_eq_zero.mp hsum.symm with h | h
      · exact absurd h (D.weight_pos c).ne'
      · exact h
    · intro b _ hbc
      by_cases hbx : b = x
      · subst hbx
        rw [hgp, mul_zero, mul_zero]
      · rw [horth b hbx hbc, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ c) h
  · rw [horth c hcx hci, zero_mul]

/-! ## 6. The frame of case (a2) -/

/-- The frame of case (a2).  The rows are `n × g`, `n` and `g`, each one scaled to the length
one when `n` and `g` are orthogonal and not zero. -/
noncomputable def orthCellFrame (g n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![((Real.sqrt (n ⬝ᵥ n))⁻¹ * (Real.sqrt (g ⬝ᵥ g))⁻¹) • (n ⨯₃ g),
    (Real.sqrt (n ⬝ᵥ n))⁻¹ • n, (Real.sqrt (g ⬝ᵥ g))⁻¹ • g]

/-- This lemma gives the first coordinate of a vector in the frame. -/
theorem orthCellFrame_mulVec_zero (g n v : Fin 3 → ℝ) :
    (orthCellFrame g n *ᵥ v) 0
      = (Real.sqrt (n ⬝ᵥ n))⁻¹ * (Real.sqrt (g ⬝ᵥ g))⁻¹ * ((n ⨯₃ g) ⬝ᵥ v) := by
  change (((Real.sqrt (n ⬝ᵥ n))⁻¹ * (Real.sqrt (g ⬝ᵥ g))⁻¹) • (n ⨯₃ g)) ⬝ᵥ v = _
  rw [smul_dotProduct, smul_eq_mul]

/-- This lemma gives the second coordinate of a vector in the frame. -/
theorem orthCellFrame_mulVec_one (g n v : Fin 3 → ℝ) :
    (orthCellFrame g n *ᵥ v) 1 = (Real.sqrt (n ⬝ᵥ n))⁻¹ * (n ⬝ᵥ v) := by
  change ((Real.sqrt (n ⬝ᵥ n))⁻¹ • n) ⬝ᵥ v = _
  rw [smul_dotProduct, smul_eq_mul]

/-- This lemma gives the third coordinate of a vector in the frame. -/
theorem orthCellFrame_mulVec_two (g n v : Fin 3 → ℝ) :
    (orthCellFrame g n *ᵥ v) 2 = (Real.sqrt (g ⬝ᵥ g))⁻¹ * (g ⬝ᵥ v) := by
  change ((Real.sqrt (g ⬝ᵥ g))⁻¹ • g) ⬝ᵥ v = _
  rw [smul_dotProduct, smul_eq_mul]

/-- The frame is orthonormal if `n` and `g` are orthogonal and not zero. -/
theorem orthCellFrame_mul_transpose {g n : Fin 3 → ℝ} (hG : 0 < g ⬝ᵥ g) (hN : 0 < n ⬝ᵥ n)
    (hng : n ⬝ᵥ g = 0) : orthCellFrame g n * (orthCellFrame g n)ᵀ = 1 := by
  have hcN : (Real.sqrt (n ⬝ᵥ n))⁻¹ * (Real.sqrt (n ⬝ᵥ n))⁻¹ * (n ⬝ᵥ n) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  have hcG : (Real.sqrt (g ⬝ᵥ g))⁻¹ * (Real.sqrt (g ⬝ᵥ g))⁻¹ * (g ⬝ᵥ g) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hG.le, inv_mul_cancel₀ hG.ne']
  have hgn : g ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact hng
  have hcross : (n ⨯₃ g) ⬝ᵥ (n ⨯₃ g) = (n ⬝ᵥ n) * (g ⬝ᵥ g) := by
    rw [cross_dot_cross, hng, hgn]
    ring
  have h0n : (n ⨯₃ g) ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact dot_self_cross n g
  have h0g : (n ⨯₃ g) ⬝ᵥ g = 0 := by rw [dotProduct_comm]; exact dot_cross_self n g
  have hn0 : n ⬝ᵥ (n ⨯₃ g) = 0 := dot_self_cross n g
  have hg0 : g ⬝ᵥ (n ⨯₃ g) = 0 := dot_cross_self n g
  have hentry : ∀ r s : Fin 3, (orthCellFrame g n * (orthCellFrame g n)ᵀ) r s
      = orthCellFrame g n r ⬝ᵥ orthCellFrame g n s := fun r s => rfl
  have hsd : ∀ (a b : ℝ) (u v : Fin 3 → ℝ), (a • u) ⬝ᵥ (b • v) = a * b * (u ⬝ᵥ v) := by
    intro a b u v
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hr0 : orthCellFrame g n 0
      = ((Real.sqrt (n ⬝ᵥ n))⁻¹ * (Real.sqrt (g ⬝ᵥ g))⁻¹) • (n ⨯₃ g) := rfl
  have hr1 : orthCellFrame g n 1 = (Real.sqrt (n ⬝ᵥ n))⁻¹ • n := rfl
  have hr2 : orthCellFrame g n 2 = (Real.sqrt (g ⬝ᵥ g))⁻¹ • g := rfl
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  ext r s
  rw [hentry]
  fin_cases r <;> fin_cases s
  · show orthCellFrame g n 0 ⬝ᵥ orthCellFrame g n 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
    rw [hr0, hsd, hcross, Matrix.one_apply_eq]
    linear_combination ((Real.sqrt (g ⬝ᵥ g))⁻¹ * (Real.sqrt (g ⬝ᵥ g))⁻¹ * (g ⬝ᵥ g)) * hcN + hcG
  · show orthCellFrame g n 0 ⬝ᵥ orthCellFrame g n 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1
    rw [hr0, hr1, hsd, h0n, mul_zero, Matrix.one_apply_ne h01]
  · show orthCellFrame g n 0 ⬝ᵥ orthCellFrame g n 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2
    rw [hr0, hr2, hsd, h0g, mul_zero, Matrix.one_apply_ne h02]
  · show orthCellFrame g n 1 ⬝ᵥ orthCellFrame g n 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0
    rw [hr0, hr1, hsd, hn0, mul_zero, Matrix.one_apply_ne h01.symm]
  · show orthCellFrame g n 1 ⬝ᵥ orthCellFrame g n 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1
    rw [hr1, hsd, Matrix.one_apply_eq]
    exact hcN
  · show orthCellFrame g n 1 ⬝ᵥ orthCellFrame g n 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2
    rw [hr1, hr2, hsd, hng, mul_zero, Matrix.one_apply_ne h12]
  · show orthCellFrame g n 2 ⬝ᵥ orthCellFrame g n 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 0
    rw [hr0, hr2, hsd, hg0, mul_zero, Matrix.one_apply_ne h02.symm]
  · show orthCellFrame g n 2 ⬝ᵥ orthCellFrame g n 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 1
    rw [hr1, hr2, hsd, hgn, mul_zero, Matrix.one_apply_ne h12.symm]
  · show orthCellFrame g n 2 ⬝ᵥ orthCellFrame g n 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2
    rw [hr2, hsd, Matrix.one_apply_eq]
    exact hcG

/-! ## 7. Case (a2) in the coordinates of the frame -/

/-- **CASE I.**  A pair of the orthogonal atoms dominates in the plane of the pole, and the pole
is long.  Then the triple of the pole and the pair dominates. -/
theorem orthCell_caseOne (E : WeightedDesign m 3) {x u v : Fin m} (hxu : x ≠ u) (hxv : x ≠ v)
    (huv : u ≠ v) (hx0 : E.atom x 0 = 0) (hx1 : E.atom x 1 = 0) (hL : 1 ≤ E.atom x 2 ^ 2)
    (hu2 : E.atom u 2 = 0) (hv2 : E.atom v 2 = 0)
    (hplanar : ∀ z0 z1 : ℝ, z0 ^ 2 + z1 ^ 2
      ≤ (E.atom u 0 * z0 + E.atom u 1 * z1) ^ 2 + (E.atom v 0 * z0 + E.atom v 1 * z1) ^ 2) :
    Dominates E {x, u, v} := by
  refine orthCell_dominates_triple_of_coords E hxu hxv huv fun z0 z1 z2 => ?_
  rw [hx0, hx1, hu2, hv2]
  have hpl := hplanar z0 z1
  have hz2 : z2 ^ 2 ≤ E.atom x 2 ^ 2 * z2 ^ 2 := by nlinarith [sq_nonneg z2]
  nlinarith [hpl, hz2]

/-- **THE LAST STEP OF CASE II.**  The atom `w` is in the plane of the first two coordinates,
and the atoms `u`, `v` are in the plane of the first and the third coordinates.  The planar
inequality of `w` with the merged atom `(q, 0)` and the planar inequality of `u`, `v` in the
scale `q` add to the inequality of the triple `{u, v, w}`. -/
theorem orthCell_dominates_of_step3 (E : WeightedDesign m 3) {u v w : Fin m}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu1 : E.atom u 1 = 0) (hv1 : E.atom v 1 = 0) (hw2 : E.atom w 2 = 0) (q : ℝ)
    (hplanar : ∀ z0 z1 : ℝ,
      z0 ^ 2 + z1 ^ 2 ≤ (E.atom w 0 * z0 + E.atom w 1 * z1) ^ 2 + (q * z0) ^ 2)
    (hstep : ∀ z0 z2 : ℝ, (q * z0) ^ 2 + z2 ^ 2
      ≤ (E.atom u 0 * z0 + E.atom u 2 * z2) ^ 2 + (E.atom v 0 * z0 + E.atom v 2 * z2) ^ 2) :
    Dominates E {u, v, w} := by
  refine orthCell_dominates_triple_of_coords E huv huw hvw fun z0 z1 z2 => ?_
  rw [hu1, hv1, hw2]
  have h2 := hplanar z0 z1
  have h3 := hstep z0 z2
  linarith [h2, h3]

/-- **CASE II (STEP 3 OF THE HAND PROOF).**  The planar inequality of one orthogonal atom `w`
with the merged atom `(q, 0)` holds.  Then a triple of the form `{i, j, w}` or `{x, i, w}` or
`{x, j, w}` dominates.  The proof makes a `(4,2)` design with the atoms `(r_i / q, k_i)`,
`(r_j / q, k_j)`, `(0, L)` and `(1, 0)`.  The four atoms are not parallel in pairs.
`Gtz.not_isTie_of_fourNonParallel` gives a pair with a positive definite gap.  The unit atom
`(1, 0)` is not in this pair. -/
theorem orthCell_caseTwo (E : WeightedDesign m 3) {x i j w : Fin m}
    (hxi : x ≠ i) (hxj : x ≠ j) (hij : i ≠ j) (hxw : x ≠ w) (hiw : i ≠ w) (hjw : j ≠ w)
    (hx0 : E.atom x 0 = 0) (hx1 : E.atom x 1 = 0) (hL : 1 ≤ E.atom x 2 ^ 2)
    (hi1 : E.atom i 1 = 0) (hj1 : E.atom j 1 = 0)
    (hki : E.atom i 2 ≠ 0) (hkj : E.atom j 2 ≠ 0) (hw2 : E.atom w 2 = 0)
    (rest : ℝ) (hrest : 0 < rest)
    (hsum : E.weight x + E.weight i + E.weight j + rest = 1)
    (hP02 : E.weight i * (E.atom i 0 * E.atom i 2) + E.weight j * (E.atom j 0 * E.atom j 2) = 0)
    (hP22 : E.weight x * (E.atom x 2 * E.atom x 2) + E.weight i * (E.atom i 2 * E.atom i 2)
      + E.weight j * (E.atom j 2 * E.atom j 2) = 1)
    (q : ℝ) (hq0 : 0 ≤ q)
    (hq2 : (E.weight x + E.weight i + E.weight j) * (q * q)
      = E.weight i * (E.atom i 0 * E.atom i 0) + E.weight j * (E.atom j 0 * E.atom j 0))
    (hplanar : ∀ z0 z1 : ℝ,
      z0 ^ 2 + z1 ^ 2 ≤ (E.atom w 0 * z0 + E.atom w 1 * z1) ^ 2 + (q * z0) ^ 2) :
    ∃ C : Finset (Fin m), C.card = 3 ∧ Dominates E C := by
  have htx := E.weight_pos x
  have hti := E.weight_pos i
  have htj := E.weight_pos j
  -- the merged atom is not zero
  have hqpos : 0 < q := by
    rcases hq0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hplanar (E.atom w 1) (-E.atom w 0)
      have h2 := hplanar 0 1
      rw [← h] at h1 h2
      nlinarith [sq_nonneg (E.atom w 0), sq_nonneg (E.atom w 1)]
  have hMpos : 0 < E.weight i * (E.atom i 0 * E.atom i 0)
      + E.weight j * (E.atom j 0 * E.atom j 0) := by
    rw [← hq2]
    positivity
  -- the planar parts of the two atoms `i`, `j` are not zero
  have hri : E.atom i 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero, zero_add] at hP02
    have hrj : E.atom j 0 = 0 := by
      rcases mul_eq_zero.mp hP02 with h | h
      · exact absurd h htj.ne'
      · rcases mul_eq_zero.mp h with h' | h'
        · exact h'
        · exact absurd h' hkj
    rw [h0, hrj] at hMpos
    simp at hMpos
  have hrj : E.atom j 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero, add_zero] at hP02
    have hri' : E.atom i 0 = 0 := by
      rcases mul_eq_zero.mp hP02 with h | h
      · exact absurd h hti.ne'
      · rcases mul_eq_zero.mp h with h' | h'
        · exact h'
        · exact absurd h' hki
    exact hri hri'
  have hdet : E.atom i 0 * E.atom j 2 - E.atom i 2 * E.atom j 0 ≠ 0 := by
    intro hdet
    have hkey : E.atom j 0 * (E.weight i * E.atom i 2 ^ 2 + E.weight j * E.atom j 2 ^ 2) = 0 := by
      linear_combination (E.atom j 2) * hP02 - (E.weight i * E.atom i 2) * hdet
    have hpos : 0 < E.weight i * E.atom i 2 ^ 2 + E.weight j * E.atom j 2 ^ 2 := by
      positivity
    rcases mul_eq_zero.mp hkey with h | h
    · exact hrj h
    · exact absurd h hpos.ne'
  have hLne : E.atom x 2 ≠ 0 := by
    intro h
    rw [h] at hL
    norm_num at hL
  -- the planar design of step 3
  let v3 : Fin 4 → Fin 2 → ℝ := ![![E.atom i 0 / q, E.atom i 2], ![E.atom j 0 / q, E.atom j 2],
    ![0, E.atom x 2], ![1, 0]]
  let w3 : Fin 4 → ℝ := ![E.weight i, E.weight j, E.weight x, rest]
  have hpos3 : ∀ p, 0 < w3 p := by
    intro p
    fin_cases p
    · exact hti
    · exact htj
    · exact htx
    · exact hrest
  have hsum3 : ∑ p, w3 p = 1 := by
    simp only [w3, Fin.sum_univ_four, Matrix.cons_val]
    linarith
  have h00 : ∑ p, w3 p * (v3 p 0 * v3 p 0) = 1 := by
    simp only [v3, w3, Fin.sum_univ_four, Matrix.cons_val]
    have hqne : q ≠ 0 := hqpos.ne'
    field_simp
    linear_combination (-1 : ℝ) * hq2 + (q * q) * hsum
  have h01 : ∑ p, w3 p * (v3 p 0 * v3 p 1) = 0 := by
    simp only [v3, w3, Fin.sum_univ_four, Matrix.cons_val]
    have hqne : q ≠ 0 := hqpos.ne'
    field_simp
    linear_combination hP02
  have h11 : ∑ p, w3 p * (v3 p 1 * v3 p 1) = 1 := by
    simp only [v3, w3, Fin.sum_univ_four, Matrix.cons_val]
    linear_combination hP22
  let D3 := orthCellPlanarDesign v3 w3 hpos3 hsum3 h00 h01 h11
  have hatom : ∀ p, D3.atom p = v3 p := fun p => rfl
  have hgram : ∀ p r : Fin 4,
      D3.atom p 0 * D3.atom r 1 - D3.atom p 1 * D3.atom r 0 ≠ 0 → unitPairGram D3 p r ≠ 1 :=
    fun p r h => orthCell_unitPairGram_ne_one D3 p r h
  have hqne : q ≠ 0 := hqpos.ne'
  have hnotie : ¬ IsTie D3 := by
    refine not_isTie_of_fourNonParallel D3 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (hgram 0 1 ?_) (hgram 0 2 ?_) (hgram 0 3 ?_)
      (hgram 1 2 ?_) (hgram 1 3 ?_) (hgram 2 3 ?_) <;>
      simp only [hatom, v3, Matrix.cons_val]
    · intro h
      apply hdet
      field_simp at h
      linear_combination h
    · intro h
      simp only [mul_zero, sub_zero, mul_eq_zero, div_eq_zero_iff] at h
      rcases h with (h' | h') | h'
      · exact hri h'
      · exact hqne h'
      · exact hLne h'
    · simpa using hki
    · intro h
      simp only [mul_zero, sub_zero, mul_eq_zero, div_eq_zero_iff] at h
      rcases h with (h' | h') | h'
      · exact hrj h'
      · exact hqne h'
      · exact hLne h'
    · simpa using hkj
    · simpa using hLne
  obtain ⟨C0, hC0c, hC0d⟩ := gtz_rank_two 4 D3
  have hstrict : ∃ P : Finset (Fin 4), P.card = 2 ∧ (subsetSum D3 P - 1).PosDef := by
    by_contra hno
    push Not at hno
    exact hnotie ⟨⟨C0, hC0c, hC0d⟩, fun P hP => hno P hP⟩
  obtain ⟨P, hPc, hPd⟩ := hstrict
  have hscale : ∀ r z0 : ℝ, r / q * (q * z0) = r * z0 := by
    intro r z0
    field_simp
  have hunit : ∀ p : Fin 4, p ≠ 3 → ¬ (subsetSum D3 {p, 3} - 1).PosDef := fun p hp =>
    orthCell_not_posDef_pair_unit D3 hp (by simp [hatom, v3]) (by simp [hatom, v3])
  rcases orthCell_pair_cases_four P hPc with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the pair of the two atoms `i`, `j`: the triple `{i, j, w}`
    refine ⟨{i, j, w}, orthCell_card_triple hij hiw hjw,
      orthCell_dominates_of_step3 E hij hiw hjw hi1 hj1 hw2 q hplanar fun z0 z2 => ?_⟩
    have h3 := orthCell_pair_le_of_posDef D3 (by decide) hPd (q * z0) z2
    simp only [hatom, v3, Matrix.cons_val] at h3
    rw [hscale, hscale] at h3
    exact h3
  · -- the pair of the atom `i` and the pole: the triple `{x, i, w}`
    refine ⟨{x, i, w}, orthCell_card_triple hxi hxw hiw,
      orthCell_dominates_of_step3 E hxi hxw hiw hx1 hi1 hw2 q hplanar fun z0 z2 => ?_⟩
    have h3 := orthCell_pair_le_of_posDef D3 (by decide) hPd (q * z0) z2
    simp only [hatom, v3, Matrix.cons_val] at h3
    rw [hscale] at h3
    rw [hx0]
    linarith [h3]
  · exact absurd hPd (hunit 0 (by decide))
  · -- the pair of the atom `j` and the pole: the triple `{x, j, w}`
    refine ⟨{x, j, w}, orthCell_card_triple hxj hxw hjw,
      orthCell_dominates_of_step3 E hxj hxw hjw hx1 hj1 hw2 q hplanar fun z0 z2 => ?_⟩
    have h3 := orthCell_pair_le_of_posDef D3 (by decide) hPd (q * z0) z2
    simp only [hatom, v3, Matrix.cons_val] at h3
    rw [hscale] at h3
    rw [hx0]
    linarith [h3]
  · exact absurd hPd (hunit 1 (by decide))
  · exact absurd hPd (hunit 2 (by decide))

/-- **CASE (a2) IN THE FRAME (STEP 2 OF THE HAND PROOF).**  The labels `x, i, j, a, b, c` are
the six labels.  The pole `x` is `(0, 0, L)` with `L^2 ≥ 1`.  The atoms `i`, `j` are in the plane
of the first and the third coordinates, with a third coordinate that is not zero.  The atoms
`a`, `b`, `c` are in the plane of the first two coordinates.  Then a triple dominates.

The proof makes the `(4,2)` design of step 2: the planar atoms of `a`, `b`, `c`, and the merged
atom `(q, 0)` with the weight `t_x + t_i + t_j`.  `Gtz.gtz_rank_two` gives a pair.  A pair of
`a`, `b`, `c` is case I (`Gtz.orthCell_caseOne`).  A pair with the merged atom is case II
(`Gtz.orthCell_caseTwo`). -/
theorem orthCell_core (E : WeightedDesign 6 3) (x i j a b c : Fin 6)
    (hinj : Function.Injective ![x, i, j, a, b, c])
    (hx0 : E.atom x 0 = 0) (hx1 : E.atom x 1 = 0) (hL : 1 ≤ E.atom x 2 ^ 2)
    (hi1 : E.atom i 1 = 0) (hj1 : E.atom j 1 = 0) (hki : E.atom i 2 ≠ 0) (hkj : E.atom j 2 ≠ 0)
    (ha2 : E.atom a 2 = 0) (hb2 : E.atom b 2 = 0) (hc2 : E.atom c 2 = 0) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates E C := by
  have hne : ∀ p r : Fin 6, p ≠ r → ![x, i, j, a, b, c] p ≠ ![x, i, j, a, b, c] r :=
    fun p r h => hinj.ne h
  have hxi : x ≠ i := by simpa using hne 0 1 (by decide)
  have hxj : x ≠ j := by simpa using hne 0 2 (by decide)
  have hxa : x ≠ a := by simpa using hne 0 3 (by decide)
  have hxb : x ≠ b := by simpa using hne 0 4 (by decide)
  have hxc : x ≠ c := by simpa using hne 0 5 (by decide)
  have hij : i ≠ j := by simpa using hne 1 2 (by decide)
  have hia : i ≠ a := by simpa using hne 1 3 (by decide)
  have hib : i ≠ b := by simpa using hne 1 4 (by decide)
  have hic : i ≠ c := by simpa using hne 1 5 (by decide)
  have hja : j ≠ a := by simpa using hne 2 3 (by decide)
  have hjb : j ≠ b := by simpa using hne 2 4 (by decide)
  have hjc : j ≠ c := by simpa using hne 2 5 (by decide)
  have hab : a ≠ b := by simpa using hne 3 4 (by decide)
  have hac : a ≠ c := by simpa using hne 3 5 (by decide)
  have hbc : b ≠ c := by simpa using hne 4 5 (by decide)
  have hsix := orthCell_sum_six _ hinj
  have hP : ∀ r s : Fin 3,
      E.weight x * (E.atom x r * E.atom x s) + E.weight i * (E.atom i r * E.atom i s)
        + E.weight j * (E.atom j r * E.atom j s) + E.weight a * (E.atom a r * E.atom a s)
        + E.weight b * (E.atom b r * E.atom b s) + E.weight c * (E.atom c r * E.atom c s)
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) r s := by
    intro r s
    have h := orthCell_parseval_entry E r s
    rw [hsix] at h
    simp only [Matrix.cons_val] at h
    exact h
  have hW : E.weight x + E.weight i + E.weight j + E.weight a + E.weight b + E.weight c = 1 := by
    have h := E.weight_sum_one
    rw [hsix] at h
    simp only [Matrix.cons_val] at h
    exact h
  have P00 : E.weight i * (E.atom i 0 * E.atom i 0) + E.weight j * (E.atom j 0 * E.atom j 0)
      + E.weight a * (E.atom a 0 * E.atom a 0) + E.weight b * (E.atom b 0 * E.atom b 0)
      + E.weight c * (E.atom c 0 * E.atom c 0) = 1 := by
    have h := hP 0 0
    rw [hx0, Matrix.one_apply_eq] at h
    linarith
  have P01 : E.weight a * (E.atom a 0 * E.atom a 1) + E.weight b * (E.atom b 0 * E.atom b 1)
      + E.weight c * (E.atom c 0 * E.atom c 1) = 0 := by
    have h := hP 0 1
    rw [hx0, hi1, hj1, Matrix.one_apply_ne (by decide)] at h
    linarith
  have P11 : E.weight a * (E.atom a 1 * E.atom a 1) + E.weight b * (E.atom b 1 * E.atom b 1)
      + E.weight c * (E.atom c 1 * E.atom c 1) = 1 := by
    have h := hP 1 1
    rw [hx1, hi1, hj1, Matrix.one_apply_eq] at h
    linarith
  have P02 : E.weight i * (E.atom i 0 * E.atom i 2) + E.weight j * (E.atom j 0 * E.atom j 2)
      = 0 := by
    have h := hP 0 2
    rw [hx0, ha2, hb2, hc2, Matrix.one_apply_ne (by decide)] at h
    linarith
  have P22 : E.weight x * (E.atom x 2 * E.atom x 2) + E.weight i * (E.atom i 2 * E.atom i 2)
      + E.weight j * (E.atom j 2 * E.atom j 2) = 1 := by
    have h := hP 2 2
    rw [ha2, hb2, hc2, Matrix.one_apply_eq] at h
    linarith
  have htx := E.weight_pos x
  have hti := E.weight_pos i
  have htj := E.weight_pos j
  have hta := E.weight_pos a
  have htb := E.weight_pos b
  have htc := E.weight_pos c
  have hW2pos : 0 < E.weight x + E.weight i + E.weight j := by linarith
  have hMnn : 0 ≤ E.weight i * (E.atom i 0 * E.atom i 0)
      + E.weight j * (E.atom j 0 * E.atom j 0) :=
    add_nonneg (mul_nonneg hti.le (mul_self_nonneg _)) (mul_nonneg htj.le (mul_self_nonneg _))
  obtain ⟨q, hq0, hq2⟩ : ∃ q : ℝ, 0 ≤ q ∧ (E.weight x + E.weight i + E.weight j) * (q * q)
      = E.weight i * (E.atom i 0 * E.atom i 0) + E.weight j * (E.atom j 0 * E.atom j 0) := by
    refine ⟨Real.sqrt ((E.weight i * (E.atom i 0 * E.atom i 0)
      + E.weight j * (E.atom j 0 * E.atom j 0)) / (E.weight x + E.weight i + E.weight j)),
      Real.sqrt_nonneg _, ?_⟩
    rw [Real.mul_self_sqrt (div_nonneg hMnn hW2pos.le)]
    field_simp
  -- the planar design of step 2
  let v2 : Fin 4 → Fin 2 → ℝ := ![![E.atom a 0, E.atom a 1], ![E.atom b 0, E.atom b 1],
    ![E.atom c 0, E.atom c 1], ![q, 0]]
  let w2 : Fin 4 → ℝ := ![E.weight a, E.weight b, E.weight c, E.weight x + E.weight i + E.weight j]
  have hpos2 : ∀ p, 0 < w2 p := by
    intro p
    fin_cases p
    · exact hta
    · exact htb
    · exact htc
    · exact hW2pos
  have hsum2 : ∑ p, w2 p = 1 := by
    simp only [w2, Fin.sum_univ_four, Matrix.cons_val]
    linarith
  have h00 : ∑ p, w2 p * (v2 p 0 * v2 p 0) = 1 := by
    simp only [v2, w2, Fin.sum_univ_four, Matrix.cons_val]
    linarith [P00, hq2]
  have h01 : ∑ p, w2 p * (v2 p 0 * v2 p 1) = 0 := by
    simp only [v2, w2, Fin.sum_univ_four, Matrix.cons_val]
    linarith [P01]
  have h11 : ∑ p, w2 p * (v2 p 1 * v2 p 1) = 1 := by
    simp only [v2, w2, Fin.sum_univ_four, Matrix.cons_val]
    linarith [P11]
  let D2 := orthCellPlanarDesign v2 w2 hpos2 hsum2 h00 h01 h11
  have hatom : ∀ p, D2.atom p = v2 p := fun p => rfl
  have hrest : 0 < E.weight a + E.weight b + E.weight c := by linarith
  have hsumR : E.weight x + E.weight i + E.weight j + (E.weight a + E.weight b + E.weight c)
      = 1 := by linarith
  have hcaseTwo : ∀ w : Fin 6, x ≠ w → i ≠ w → j ≠ w → E.atom w 2 = 0 →
      (∀ z0 z1 : ℝ, z0 ^ 2 + z1 ^ 2 ≤ (E.atom w 0 * z0 + E.atom w 1 * z1) ^ 2 + (q * z0) ^ 2) →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates E C :=
    fun w hxw hiw hjw hw2 hpl => orthCell_caseTwo E hxi hxj hij hxw hiw hjw hx0 hx1 hL hi1 hj1
      hki hkj hw2 _ hrest hsumR P02 P22 q hq0 hq2 hpl
  obtain ⟨P, hPc, hPd⟩ := gtz_rank_two 4 D2
  rcases orthCell_pair_cases_four P hPc with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨{x, a, b}, orthCell_card_triple hxa hxb hab,
      orthCell_caseOne E hxa hxb hab hx0 hx1 hL ha2 hb2 fun z0 z1 => ?_⟩
    have h := orthCell_pair_le_of_dominates D2 (by decide) hPd z0 z1
    simpa only [hatom, v2, Matrix.cons_val] using h
  · refine ⟨{x, a, c}, orthCell_card_triple hxa hxc hac,
      orthCell_caseOne E hxa hxc hac hx0 hx1 hL ha2 hc2 fun z0 z1 => ?_⟩
    have h := orthCell_pair_le_of_dominates D2 (by decide) hPd z0 z1
    simpa only [hatom, v2, Matrix.cons_val] using h
  · refine hcaseTwo a hxa hia hja ha2 fun z0 z1 => ?_
    have h := orthCell_pair_le_of_dominates D2 (by decide) hPd z0 z1
    simp only [hatom, v2, Matrix.cons_val] at h
    linarith [h]
  · refine ⟨{x, b, c}, orthCell_card_triple hxb hxc hbc,
      orthCell_caseOne E hxb hxc hbc hx0 hx1 hL hb2 hc2 fun z0 z1 => ?_⟩
    have h := orthCell_pair_le_of_dominates D2 (by decide) hPd z0 z1
    simpa only [hatom, v2, Matrix.cons_val] using h
  · refine hcaseTwo b hxb hib hjb hb2 fun z0 z1 => ?_
    have h := orthCell_pair_le_of_dominates D2 (by decide) hPd z0 z1
    simp only [hatom, v2, Matrix.cons_val] at h
    linarith [h]
  · refine hcaseTwo c hxc hic hjc hc2 fun z0 z1 => ?_
    have h := orthCell_pair_le_of_dominates D2 (by decide) hPd z0 z1
    simp only [hatom, v2, Matrix.cons_val] at h
    linarith [h]

/-! ## 8. The theorem -/

/-- **THEOREM O3.**  A weighted `(6,3)` design with an atom `x` that is orthogonal to three other
atoms `a`, `b`, `c` has a triple that dominates.

The proof has three cases.
* The atom `x` is light (`|a_x|^2 ≤ 1`): `Gtz.dominating_of_light_atom` with the cell `(5,3)`.
* A fourth atom is orthogonal to `x`: the flat case `Gtz.orthCell_exists_of_flatReadings`.
* In the other case (case (a2) of the hand proof): the frame `Gtz.orthCellFrame`, the rotation
  `Gtz.orthCellRotatedDesign` and `Gtz.orthCell_core`.

The theorem is real-only.  Its real steps are `Gtz.gtz_rank_two` and
`Gtz.not_isTie_of_fourNonParallel`.  The statement is false for Hermitian designs: the witness
file `scratchpad/fakecrux/logs/fresh/pf1/pf1_complex_witness_supp2_free.txt` of the agent PF1 has
a complex `(6,3)` design with an atom orthogonal to three other atoms and no triple that
dominates.  The witness is a numerical record, not a Lean statement. -/
theorem exists_dominating_of_orthogonal_three (D : WeightedDesign 6 3) (x a b c : Fin 6)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : D.atom x ⬝ᵥ D.atom a = 0) (hb : D.atom x ⬝ᵥ D.atom b = 0)
    (hc : D.atom x ⬝ᵥ D.atom c = 0) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C := by
  classical
  -- the light pole
  by_cases hlight : leverageOf (D.atom x) ≤ 1
  · exact dominating_of_light_atom (m := 5) D (by norm_num)
      (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) x hlight
  have hlong : 1 < D.atom x ⬝ᵥ D.atom x := by
    rw [dotProduct_self_eq_leverage]
    exact lt_of_not_ge hlight
  -- the two other labels
  have hcard4 : ({x, a, b, c} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxa, hxb, hxc]),
      Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hcompl : (({x, a, b, c} : Finset (Fin 6))ᶜ).card = 2 := by
    rw [Finset.card_compl, hcard4]
    rfl
  obtain ⟨i, j, hij, hIJ⟩ := Finset.card_eq_two.mp hcompl
  have hiMem : i ∈ (({x, a, b, c} : Finset (Fin 6))ᶜ) := by
    rw [hIJ]
    simp
  have hjMem : j ∈ (({x, a, b, c} : Finset (Fin 6))ᶜ) := by
    rw [hIJ]
    simp
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hiMem hjMem
  obtain ⟨hix, hia, hib, hic⟩ := hiMem
  obtain ⟨hjx, hja, hjb, hjc⟩ := hjMem
  have hinj : Function.Injective ![x, i, j, a, b, c] := by
    intro p r hpr
    fin_cases p <;> fin_cases r <;> simp only at hpr <;>
      first | rfl | exact absurd hpr ‹_› | exact absurd hpr.symm ‹_›
  have hcover : ∀ d : Fin 6, d = x ∨ d = i ∨ d = j ∨ d = a ∨ d = b ∨ d = c := by
    intro d
    obtain ⟨p, hp⟩ := (Finite.injective_iff_surjective.mp hinj) d
    fin_cases p <;> simp only at hp <;> subst hp <;> simp
  have haX : D.atom a ⬝ᵥ D.atom x = 0 := by rw [dotProduct_comm]; exact ha
  have hbX : D.atom b ⬝ᵥ D.atom x = 0 := by rw [dotProduct_comm]; exact hb
  have hcX : D.atom c ⬝ᵥ D.atom x = 0 := by rw [dotProduct_comm]; exact hc
  -- a fourth orthogonal label: the flat case
  by_cases hki : D.atom i ⬝ᵥ D.atom x = 0
  · refine orthCell_exists_of_flatReadings D x hlong (orthCell_flatReadings_of_others D x j ?_)
    intro d hdx hdj
    obtain h | h | h | h | h | h := hcover d
    · exact absurd h hdx
    · rw [h]; exact hki
    · exact absurd h hdj
    · rw [h]; exact haX
    · rw [h]; exact hbX
    · rw [h]; exact hcX
  by_cases hkj : D.atom j ⬝ᵥ D.atom x = 0
  · refine orthCell_exists_of_flatReadings D x hlong (orthCell_flatReadings_of_others D x i ?_)
    intro d hdx hdi
    obtain h | h | h | h | h | h := hcover d
    · exact absurd h hdx
    · exact absurd h hdi
    · rw [h]; exact hkj
    · rw [h]; exact haX
    · rw [h]; exact hbX
    · rw [h]; exact hcX
  -- case (a2): the normal `n` of the plane of `a_i`, `a_j`
  obtain ⟨n, hn, hnperp⟩ := exists_ne_zero_orthogonal_of_card_lt ![D.atom i, D.atom j]
    Finset.univ (by simp)
  have hni : D.atom i ⬝ᵥ n = 0 := by simpa using hnperp 0 (Finset.mem_univ _)
  have hnj : D.atom j ⬝ᵥ n = 0 := by simpa using hnperp 1 (Finset.mem_univ _)
  have hsix := orthCell_sum_six _ hinj
  have hgn := dotProduct_eq_sum_weight_mul_pair D (D.atom x) n
  have hgg := dotProduct_eq_sum_weight_mul_pair D (D.atom x) (D.atom x)
  rw [hsix] at hgn hgg
  simp only [Matrix.cons_val] at hgn hgg
  rw [hni, hnj, haX, hbX, hcX] at hgn
  rw [haX, hbX, hcX] at hgg
  have hGpos : 0 < D.atom x ⬝ᵥ D.atom x := by linarith
  have hki' : D.atom i ⬝ᵥ D.atom x ≠ 0 := hki
  have hkj' : D.atom j ⬝ᵥ D.atom x ≠ 0 := hkj
  have hki2 : 0 < D.weight i * ((D.atom i ⬝ᵥ D.atom x) * (D.atom i ⬝ᵥ D.atom x)) :=
    mul_pos (D.weight_pos i) (mul_self_pos.mpr hki')
  have hkj2 : 0 < D.weight j * ((D.atom j ⬝ᵥ D.atom x) * (D.atom j ⬝ᵥ D.atom x)) :=
    mul_pos (D.weight_pos j) (mul_self_pos.mpr hkj')
  have hslack : 0 < 1 - D.weight x * (D.atom x ⬝ᵥ D.atom x) := by
    have hprod : (D.atom x ⬝ᵥ D.atom x) * (1 - D.weight x * (D.atom x ⬝ᵥ D.atom x))
        = D.weight i * ((D.atom i ⬝ᵥ D.atom x) * (D.atom i ⬝ᵥ D.atom x))
          + D.weight j * ((D.atom j ⬝ᵥ D.atom x) * (D.atom j ⬝ᵥ D.atom x)) := by
      linarith [hgg]
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hGpos.le hneg
    linarith
  have hgn0 : D.atom x ⬝ᵥ n = 0 := by
    have hprod : (D.atom x ⬝ᵥ n) * (1 - D.weight x * (D.atom x ⬝ᵥ D.atom x)) = 0 := by
      linarith [hgn]
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · linarith
  have hng : n ⬝ᵥ D.atom x = 0 := by rw [dotProduct_comm]; exact hgn0
  have hN := selfDotProduct_pos hn
  -- the frame and the turned design
  have hF := orthCellFrame_mul_transpose hGpos hN hng
  set F := orthCellFrame (D.atom x) n with hFdef
  set E := orthCellRotatedDesign D F hF with hEdef
  have hE : ∀ d r, E.atom d r = (F *ᵥ D.atom d) r := fun d r => rfl
  have hsG : Real.sqrt (D.atom x ⬝ᵥ D.atom x) ≠ 0 := (Real.sqrt_pos.mpr hGpos).ne'
  have hx0 : E.atom x 0 = 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_zero, dotProduct_comm (n ⨯₃ D.atom x) (D.atom x),
      dot_cross_self, mul_zero]
  have hx1 : E.atom x 1 = 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_one, hng, mul_zero]
  have hL : 1 ≤ E.atom x 2 ^ 2 := by
    rw [hE, hFdef, orthCellFrame_mulVec_two, inv_mul_eq_div, div_pow, Real.sq_sqrt hGpos.le,
      sq, mul_div_assoc, div_self hGpos.ne', mul_one]
    exact hlong.le
  have hi1 : E.atom i 1 = 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_one, dotProduct_comm n (D.atom i), hni, mul_zero]
  have hj1 : E.atom j 1 = 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_one, dotProduct_comm n (D.atom j), hnj, mul_zero]
  have hki3 : E.atom i 2 ≠ 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_two, dotProduct_comm (D.atom x) (D.atom i)]
    exact mul_ne_zero (inv_ne_zero hsG) hki'
  have hkj3 : E.atom j 2 ≠ 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_two, dotProduct_comm (D.atom x) (D.atom j)]
    exact mul_ne_zero (inv_ne_zero hsG) hkj'
  have ha2 : E.atom a 2 = 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_two, ha, mul_zero]
  have hb2 : E.atom b 2 = 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_two, hb, mul_zero]
  have hc2 : E.atom c 2 = 0 := by
    rw [hE, hFdef, orthCellFrame_mulVec_two, hc, mul_zero]
  obtain ⟨C, hCc, hCd⟩ :=
    orthCell_core E x i j a b c hinj hx0 hx1 hL hi1 hj1 hki3 hkj3 ha2 hb2 hc2
  exact ⟨C, hCc, orthCell_dominates_of_rotated D F hF C hCd⟩

/-- **THEOREM O3, THE FORM WITH A SET.**  A weighted `(6,3)` design with an atom `x` that is
orthogonal to each atom of a set `S` of three labels or more (`x ∉ S`) has a triple that
dominates. -/
theorem exists_dominating_of_orthogonal_card (D : WeightedDesign 6 3) (x : Fin 6)
    (S : Finset (Fin 6)) (hxS : x ∉ S) (hcard : 3 ≤ S.card)
    (horth : ∀ c ∈ S, D.atom x ⬝ᵥ D.atom c = 0) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Finset.two_lt_card (s := S)).mp (by omega)
  have hxa : x ≠ a := fun h => hxS (by rw [h]; exact ha)
  have hxb : x ≠ b := fun h => hxS (by rw [h]; exact hb)
  have hxc : x ≠ c := fun h => hxS (by rw [h]; exact hc)
  exact exists_dominating_of_orthogonal_three D x a b c hxa hxb hxc hab hac hbc
    (horth a ha) (horth b hb) (horth c hc)

/-! ## 9. The chart in a frame of rank three -/

/-- The form of the chart gap in a frame `U` with `U Uᵀ = P`: the square length of `Uᵀ y`
minus the weighted squares of `y`. -/
theorem orthCell_chartForm {size : ℕ} (point : ChartPoint size 3)
    (U : Matrix (Fin size) (Fin 3) ℝ) (hUP : U * Uᵀ = point.chart) (y : Fin size → ℝ) :
    y ⬝ᵥ (chartPointGap point *ᵥ y)
      = ∑ k, (∑ i, y i * U i k) ^ 2 - ∑ i, point.weight i * y i ^ 2 := by
  have hcol : ∀ k, (Uᵀ *ᵥ y) k = ∑ i, y i * U i k := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdiag : y ⬝ᵥ (Matrix.diagonal point.weight *ᵥ y) = ∑ i, point.weight i * y i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [chartPointGap, Matrix.sub_mulVec, dotProduct_sub, ← hUP, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdiag]
  congr 1
  simp only [dotProduct, hcol, sq]

/-- This lemma writes the sum of a function that is zero off three labels as three terms. -/
theorem orthCell_sum_of_support_triple {size : ℕ} {c u v : Fin size} (hcu : c ≠ u) (hcv : c ≠ v)
    (huv : u ≠ v) (f : Fin size → ℝ) (hf : ∀ i, i ∉ ({c, u, v} : Finset (Fin size)) → f i = 0) :
    ∑ i, f i = f c + f u + f v := by
  rw [← Finset.sum_subset (Finset.subset_univ {c, u, v}) (fun i _ hi => hf i hi),
    Finset.sum_insert (by simp [hcu, hcv]), Finset.sum_pair huv, add_assoc]

/-- **THE POLE FRAME.**  A chart point of rank three with `P_cc > 0` has a frame `U` with
`Uᵀ U = 1`, `U Uᵀ = P`, and the row of `c` on the third axis. -/
theorem orthCell_exists_poleFrame {size : ℕ} (point : ChartPoint size 3) (c : Fin size)
    (hσ : 0 < point.chart c c) :
    ∃ U : Matrix (Fin size) (Fin 3) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = point.chart ∧ U c 0 = 0
      ∧ U c 1 = 0 := by
  obtain ⟨W, hWW, hWP⟩ := exists_orthonormalFrame_of_symmetric_idempotent (rank := 3)
    point.chart point.isSymmetric point.isIdempotent point.hasTraceRank
  have hrow : W c ⬝ᵥ W c = point.chart c c := by
    rw [← hWP]
    rfl
  have hWc : W c ≠ 0 := by
    intro h
    rw [h, dotProduct_zero] at hrow
    linarith
  set e : Fin 3 → ℝ := (Real.sqrt (W c ⬝ᵥ W c))⁻¹ • W c with he
  have heu : e ⬝ᵥ e = 1 := unit_of_ne_zero (W c) hWc
  have hsqrt : Real.sqrt (W c ⬝ᵥ W c) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  have hWce : W c = Real.sqrt (W c ⬝ᵥ W c) • e := by
    rw [he, smul_smul, mul_inv_cancel₀ hsqrt, one_smul]
  let fr : Fin 2 → Fin 3 → ℝ := householderFrame (rank := 3) (by norm_num) e
  have hfr : ∀ i j : Fin 2, fr i ⬝ᵥ fr j = if i = j then 1 else 0 :=
    householderFrame_orthonormal (rank := 3) (by norm_num) e
  have hfre : ∀ i : Fin 2, fr i ⬝ᵥ e = 0 :=
    householderFrame_dotProduct_normal (rank := 3) (by norm_num) heu
  have hfr00 : fr 0 ⬝ᵥ fr 0 = 1 := by simpa using hfr 0 0
  have hfr01 : fr 0 ⬝ᵥ fr 1 = 0 := by simpa using hfr 0 1
  have hfr10 : fr 1 ⬝ᵥ fr 0 = 0 := by simpa using hfr 1 0
  have hfr11 : fr 1 ⬝ᵥ fr 1 = 1 := by simpa using hfr 1 1
  have hef0 : e ⬝ᵥ fr 0 = 0 := by rw [dotProduct_comm]; exact hfre 0
  have hef1 : e ⬝ᵥ fr 1 = 0 := by rw [dotProduct_comm]; exact hfre 1
  let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![fr 0, fr 1, e]
  have hentry : ∀ r s : Fin 3, (F * Fᵀ) r s = F r ⬝ᵥ F s := fun r s => rfl
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hF : F * Fᵀ = 1 := by
    ext r s
    rw [hentry]
    fin_cases r <;> fin_cases s
    · show fr 0 ⬝ᵥ fr 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
      rw [hfr00, Matrix.one_apply_eq]
    · show fr 0 ⬝ᵥ fr 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1
      rw [hfr01, Matrix.one_apply_ne h01]
    · show fr 0 ⬝ᵥ e = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2
      rw [hfre 0, Matrix.one_apply_ne h02]
    · show fr 1 ⬝ᵥ fr 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0
      rw [hfr10, Matrix.one_apply_ne h01.symm]
    · show fr 1 ⬝ᵥ fr 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1
      rw [hfr11, Matrix.one_apply_eq]
    · show fr 1 ⬝ᵥ e = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2
      rw [hfre 1, Matrix.one_apply_ne h12]
    · show e ⬝ᵥ fr 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 0
      rw [hef0, Matrix.one_apply_ne h02.symm]
    · show e ⬝ᵥ fr 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 1
      rw [hef1, Matrix.one_apply_ne h12.symm]
    · show e ⬝ᵥ e = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2
      rw [heu, Matrix.one_apply_eq]
  have hFT : Fᵀ * F = 1 := mul_eq_one_comm.mp hF
  refine ⟨W * Fᵀ, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᵀ, hWW, Matrix.one_mul, hF]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Fᵀ, hFT, Matrix.one_mul, hWP]
  · show W c ⬝ᵥ fr 0 = 0
    rw [hWce, smul_dotProduct, hef0, smul_zero]
  · show W c ⬝ᵥ fr 1 = 0
    rw [hWce, smul_dotProduct, hef1, smul_zero]

/-- A triple dominates the chart point if the coordinates of its rows in a frame obey the
inequality of squares. -/
theorem orthCell_chartDominates_triple {size : ℕ} (point : ChartPoint size 3)
    (U : Matrix (Fin size) (Fin 3) ℝ) (hUP : U * Uᵀ = point.chart) {c u v : Fin size}
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v)
    (h : ∀ yc yu yv : ℝ,
      point.weight c * yc ^ 2 + point.weight u * yu ^ 2 + point.weight v * yv ^ 2
        ≤ (yc * U c 0 + yu * U u 0 + yv * U v 0) ^ 2 + (yc * U c 1 + yu * U u 1 + yv * U v 1) ^ 2
          + (yc * U c 2 + yu * U u 2 + yv * U v 2) ^ 2) :
    ChartDominates point {c, u, v} := by
  intro y hy
  rw [orthCell_chartForm point U hUP, Fin.sum_univ_three]
  have hcol : ∀ k : Fin 3, ∑ i, y i * U i k = y c * U c k + y u * U u k + y v * U v k :=
    fun k => orthCell_sum_of_support_triple hcu hcv huv _ fun i hi => by rw [hy i hi, zero_mul]
  have hwt : ∑ i, point.weight i * y i ^ 2
      = point.weight c * y c ^ 2 + point.weight u * y u ^ 2 + point.weight v * y v ^ 2 :=
    orthCell_sum_of_support_triple hcu hcv huv _ fun i hi => by rw [hy i hi]; ring
  rw [hcol 0, hcol 1, hcol 2, hwt]
  have := h (y c) (y u) (y v)
  linarith

/-! ## 10. The plane hypothesis and the two Schur steps at the pole -/

/-- **NO POSITIVE PLANE.**  The gap of the chart point has no plane of vectors with their support
in `T` on which its form is positive definite.  By the minimax principle, this is the statement
that the block `K[T]` has one positive eigenvalue or less.  This module does not prove that
equivalence.  The definition has no eigenvalue. -/
def ChartNoPositivePlane {size rank : ℕ} (point : ChartPoint size rank) (T : Finset (Fin size)) :
    Prop :=
  ∀ first second : Fin size → ℝ, (∀ label, label ∉ T → first label = 0) →
    (∀ label, label ∉ T → second label = 0) →
    ∃ alpha beta : ℝ, (alpha ≠ 0 ∨ beta ≠ 0)
      ∧ (alpha • first + beta • second)
          ⬝ᵥ (chartPointGap point *ᵥ (alpha • first + beta • second)) ≤ 0

/-- **STEP 1 OF THEOREM T-N (THE SCHUR STEP AT THE ENTRY `K_cc`).**  The block of `T = {c, a, b}`
has no positive plane, and `P_cc > t_c`.  Then the planar part of each combination of the rows
`a`, `b` is at most `t_a z_a^2 + t_b z_b^2 + κ (z_a h_a + z_b h_b)^2`, with
`κ = t_c / (P_cc - t_c)`.  Field-blind. -/
theorem orthCell_step1 {size : ℕ} (point : ChartPoint size 3) (U : Matrix (Fin size) (Fin 3) ℝ)
    (hUP : U * Uᵀ = point.chart) {c a b : Fin size} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hc0 : U c 0 = 0) (hc1 : U c 1 = 0) (hσ : point.weight c < U c 2 ^ 2)
    (hplane : ChartNoPositivePlane point {c, a, b}) (za zb : ℝ) :
    (za * U a 0 + zb * U b 0) ^ 2 + (za * U a 1 + zb * U b 1) ^ 2
      ≤ point.weight a * za ^ 2 + point.weight b * zb ^ 2
        + point.weight c / (U c 2 ^ 2 - point.weight c) * (za * U a 2 + zb * U b 2) ^ 2 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = U c 2 ^ 2 - point.weight c := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; linarith
  rw [← hA] at hlt
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = point.weight c / A := ⟨_, rfl⟩
  rw [← hκ] at hlt
  have hκA : κ * A = point.weight c := by
    rw [hκ]
    field_simp
  obtain ⟨Rv, hRv⟩ : ∃ Rv : ℝ, Rv = (za * U a 0 + zb * U b 0) ^ 2 + (za * U a 1 + zb * U b 1) ^ 2
      - (point.weight a * za ^ 2 + point.weight b * zb ^ 2)
      - κ * (za * U a 2 + zb * U b 2) ^ 2 := ⟨_, rfl⟩
  have hRpos : 0 < Rv := by rw [hRv]; linarith
  let first : Fin size → ℝ := fun i => if i = c then 1 else 0
  let second : Fin size → ℝ := fun i => if i = a then za else if i = b then zb else 0
  have hfirst : ∀ i, i ∉ ({c, a, b} : Finset (Fin size)) → first i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [first, hi.1]
  have hsecond : ∀ i, i ∉ ({c, a, b} : Finset (Fin size)) → second i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [second, hi.2.1, hi.2.2]
  obtain ⟨α, β, hne, hle⟩ := hplane first second hfirst hsecond
  set p : Fin size → ℝ := α • first + β • second with hp
  have hpc : p c = α := by simp [hp, first, second, hca, hcb]
  have hpa : p a = β * za := by simp [hp, first, second, hca.symm]
  have hpb : p b = β * zb := by simp [hp, first, second, hcb.symm, hab.symm]
  have hpsupp : ∀ i, i ∉ ({c, a, b} : Finset (Fin size)) → p i = 0 := by
    intro i hi
    simp [hp, hfirst i hi, hsecond i hi]
  rw [orthCell_chartForm point U hUP, Fin.sum_univ_three] at hle
  have hcol : ∀ k : Fin 3, ∑ i, p i * U i k = p c * U c k + p a * U a k + p b * U b k :=
    fun k => orthCell_sum_of_support_triple hca hcb hab _ fun i hi => by rw [hpsupp i hi, zero_mul]
  have hwt : ∑ i, point.weight i * p i ^ 2
      = point.weight c * p c ^ 2 + point.weight a * p a ^ 2 + point.weight b * p b ^ 2 :=
    orthCell_sum_of_support_triple hca hcb hab _ fun i hi => by rw [hpsupp i hi]; ring
  rw [hcol 0, hcol 1, hcol 2, hwt, hpc, hpa, hpb, hc0, hc1] at hle
  -- the value of the form, multiplied by `A`, is `(A α + β s H)^2 + β^2 A Rv`
  have hkey : A * ((α * 0 + β * za * U a 0 + β * zb * U b 0) ^ 2
      + (α * 0 + β * za * U a 1 + β * zb * U b 1) ^ 2
      + (α * U c 2 + β * za * U a 2 + β * zb * U b 2) ^ 2
      - (point.weight c * α ^ 2 + point.weight a * (β * za) ^ 2 + point.weight b * (β * zb) ^ 2))
      = (A * α + β * U c 2 * (za * U a 2 + zb * U b 2)) ^ 2 + β ^ 2 * (A * Rv) := by
    rw [hRv]
    linear_combination (β ^ 2 * (za * U a 2 + zb * U b 2) ^ 2 - α ^ 2 * A) * hA
      + β ^ 2 * (za * U a 2 + zb * U b 2) ^ 2 * hκA
  have hval : 0 < (A * α + β * U c 2 * (za * U a 2 + zb * U b 2)) ^ 2 + β ^ 2 * (A * Rv) := by
    by_cases hβ0 : β = 0
    · have hα : α ≠ 0 := hne.resolve_right (fun h => h hβ0)
      rw [hβ0]
      have hsimp : (A * α + 0 * U c 2 * (za * U a 2 + zb * U b 2)) ^ 2 + 0 ^ 2 * (A * Rv)
          = (A * α) ^ 2 := by ring
      rw [hsimp]
      positivity
    · have : 0 < β ^ 2 * (A * Rv) := by positivity
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) this
  rw [← hkey] at hval
  have := mul_nonpos_of_nonneg_of_nonpos hApos.le hle
  linarith

/-- **THE SCHUR STEP AT THE POLE.**  Let `P_cc > t_c`.  If each combination of the rows
`u`, `v` has a planar part at least `t_u z_u^2 + t_v z_v^2 + κ (z_u h_u + z_v h_v)^2`, with
`κ = t_c / (P_cc - t_c)`, then the triple `{c, u, v}` dominates.  Field-blind. -/
theorem orthCell_chartDominates_of_schur {size : ℕ} (point : ChartPoint size 3)
    (U : Matrix (Fin size) (Fin 3) ℝ) (hUP : U * Uᵀ = point.chart) {c u v : Fin size}
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) (hc0 : U c 0 = 0) (hc1 : U c 1 = 0)
    (hσ : point.weight c < U c 2 ^ 2)
    (hR : ∀ zu zv : ℝ, point.weight u * zu ^ 2 + point.weight v * zv ^ 2
        + point.weight c / (U c 2 ^ 2 - point.weight c) * (zu * U u 2 + zv * U v 2) ^ 2
      ≤ (zu * U u 0 + zv * U v 0) ^ 2 + (zu * U u 1 + zv * U v 1) ^ 2) :
    ChartDominates point {c, u, v} := by
  refine orthCell_chartDominates_triple point U hUP hcu hcv huv fun yc yu yv => ?_
  rw [hc0, hc1]
  set A := U c 2 ^ 2 - point.weight c with hA
  have hApos : 0 < A := by rw [hA]; linarith
  set H := yu * U u 2 + yv * U v 2 with hH
  have hRuv := hR yu yv
  rw [← hH] at hRuv
  -- `t_c y_c^2 ≤ (y_c s + H)^2 + κ H^2`, multiplied by `A`
  have hκ : A * (point.weight c / A * H ^ 2) = point.weight c * H ^ 2 := by
    field_simp
  have hmain : A * (point.weight c * yc ^ 2)
      ≤ A * ((yc * U c 2 + H) ^ 2 + point.weight c / A * H ^ 2) := by
    rw [mul_add, hκ]
    nlinarith [sq_nonneg (A * yc + U c 2 * H)]
  have hmain' := le_of_mul_le_mul_left hmain hApos
  have hexp : (yc * U c 2 + yu * U u 2 + yv * U v 2) = yc * U c 2 + H := by rw [hH]; ring
  rw [hexp]
  nlinarith [hmain', hRuv]

/-! ## 11. The cell `(3,2)` with a margin -/

/-- A pair of `Fin 3` is one of the three pairs. -/
theorem orthCell_pair_cases_three (P : Finset (Fin 3)) (hP : P.card = 2) :
    P = {0, 1} ∨ P = {0, 2} ∨ P = {1, 2} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- This lemma is the Cauchy–Schwarz inequality in the plane. -/
theorem orthCell_cauchy_two (p0 p1 w0 w1 : ℝ) :
    (p0 * w0 + p1 * w1) ^ 2 ≤ (p0 ^ 2 + p1 ^ 2) * (w0 ^ 2 + w1 ^ 2) := by
  nlinarith [sq_nonneg (p0 * w1 - p1 * w0)]

/-- **THE TRANSPOSE STEP.**  If each combination `z_a v_a + z_b v_b` of two planar vectors has a
square length of at most `lam (z_a^2 + z_b^2)`, then `(v_a . w)^2 + (v_b . w)^2 ≤ lam |w|^2` at
each planar vector `w`.  The two matrices `V Vᵀ` and `Vᵀ V` have the same largest eigenvalue. -/
theorem orthCell_transpose_bound (xa ya xb yb lam : ℝ)
    (h : ∀ za zb : ℝ, (za * xa + zb * xb) ^ 2 + (za * ya + zb * yb) ^ 2 ≤ lam * (za ^ 2 + zb ^ 2))
    (w0 w1 : ℝ) :
    (xa * w0 + ya * w1) ^ 2 + (xb * w0 + yb * w1) ^ 2 ≤ lam * (w0 ^ 2 + w1 ^ 2) := by
  have hlam : 0 ≤ lam := by
    have h10 := h 1 0
    nlinarith [sq_nonneg xa, sq_nonneg ya]
  obtain ⟨za, hza⟩ : ∃ z : ℝ, z = xa * w0 + ya * w1 := ⟨_, rfl⟩
  obtain ⟨zb, hzb⟩ : ∃ z : ℝ, z = xb * w0 + yb * w1 := ⟨_, rfl⟩
  rw [← hza, ← hzb]
  have hQ : za ^ 2 + zb ^ 2 = (za * xa + zb * xb) * w0 + (za * ya + zb * yb) * w1 := by
    linear_combination za * hza + zb * hzb
  have hcs := orthCell_cauchy_two (za * xa + zb * xb) (za * ya + zb * yb) w0 w1
  have hb := h za zb
  have hQ0 : 0 ≤ za ^ 2 + zb ^ 2 := by positivity
  have hW0 : 0 ≤ w0 ^ 2 + w1 ^ 2 := by positivity
  have hQ2 : (za ^ 2 + zb ^ 2) * (za ^ 2 + zb ^ 2)
      ≤ (za ^ 2 + zb ^ 2) * (lam * (w0 ^ 2 + w1 ^ 2)) := by
    have hstep : ((za * xa + zb * xb) ^ 2 + (za * ya + zb * yb) ^ 2) * (w0 ^ 2 + w1 ^ 2)
        ≤ lam * (za ^ 2 + zb ^ 2) * (w0 ^ 2 + w1 ^ 2) :=
      mul_le_mul_of_nonneg_right hb hW0
    nlinarith [hQ, hcs, hstep]
  rcases hQ0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left hQ2 hpos
  · rw [← hzero]
    positivity

/-- This lemma is the Cauchy–Schwarz inequality for two vectors of `Fin 2 → ℝ`. -/
theorem orthCell_cauchy_fin_two (s u : Fin 2 → ℝ) : (s ⬝ᵥ u) ^ 2 ≤ (s ⬝ᵥ s) * (u ⬝ᵥ u) := by
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (s 0 * u 1 - s 1 * u 0)]

/-- **THE INVERSE BOUND.**  If `S` is symmetric with `S ≥ μ` (`μ > 0`), then `μ vᵀ S⁻¹ v ≤ |v|^2`. -/
theorem orthCell_inv_form_le (S : Matrix (Fin 2) (Fin 2) ℝ) (hsymm : Sᵀ = S) (μ : ℝ)
    (hμ : 0 < μ) (hS : ∀ s : Fin 2 → ℝ, μ * (s ⬝ᵥ s) ≤ s ⬝ᵥ (S *ᵥ s)) (hunit : S * S⁻¹ = 1)
    (v : Fin 2 → ℝ) : μ * (v ⬝ᵥ (S⁻¹ *ᵥ v)) ≤ v ⬝ᵥ v := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 2 → ℝ, s = S⁻¹ *ᵥ v := ⟨_, rfl⟩
  have hv : v = S *ᵥ s := by rw [hs, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
  rw [← hs]
  have hsym : v ⬝ᵥ s = s ⬝ᵥ (S *ᵥ s) := by
    rw [hv, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
      dotProduct_comm]
  rw [hsym]
  have hq := hS s
  have hcs := orthCell_cauchy_fin_two s (S *ᵥ s)
  have hss : 0 ≤ s ⬝ᵥ s := by
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
  have hq0 : 0 ≤ s ⬝ᵥ (S *ᵥ s) := le_trans (mul_nonneg hμ.le hss) hq
  have hvv : v ⬝ᵥ v = (S *ᵥ s) ⬝ᵥ (S *ᵥ s) := by rw [hv]
  rw [hvv]
  rcases hq0.lt_or_eq with hpos | hzero
  · have h1 : μ * (s ⬝ᵥ (S *ᵥ s)) * (s ⬝ᵥ (S *ᵥ s))
        ≤ (s ⬝ᵥ (S *ᵥ s)) * ((S *ᵥ s) ⬝ᵥ (S *ᵥ s)) := by
      have hss' : 0 ≤ (S *ᵥ s) ⬝ᵥ (S *ᵥ s) := by
        simp only [dotProduct, Fin.sum_univ_two]
        nlinarith [sq_nonneg ((S *ᵥ s) 0), sq_nonneg ((S *ᵥ s) 1)]
      nlinarith [mul_le_mul_of_nonneg_right hq hss']
    nlinarith [h1, hpos]
  · rw [← hzero, mul_zero]
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg ((S *ᵥ s) 0), sq_nonneg ((S *ᵥ s) 1)]

/-- **THE CELL `(3,2)` WITH A MARGIN.**  Three planar vectors `(x_d, y_d)` with
`Σ_d (x_d s_0 + y_d s_1)^2 ≥ μ |s|^2` (`μ > 0`) and weights `w_d ≥ 0` with a positive sum `τ`
have a pair `{p, q}` with `|z_p v_p + z_q v_q|^2 ≥ (μ/τ)(w_p z_p^2 + w_q z_q^2)`.

The proof makes the chart point `V S⁻¹ Vᵀ` of the size three and the rank two, with the weights
`w_d / τ`, and uses `Gtz.ChartGtz 3 2`.  The step is the cell `(3,2)`, field-blind. -/
theorem orthCell_threeTwo_margin (x y w : Fin 3 → ℝ) (hw : ∀ d, 0 ≤ w d)
    (hτ : 0 < w 0 + w 1 + w 2) (μ : ℝ) (hμ : 0 < μ)
    (hS : ∀ s0 s1 : ℝ, μ * (s0 ^ 2 + s1 ^ 2)
      ≤ (x 0 * s0 + y 0 * s1) ^ 2 + (x 1 * s0 + y 1 * s1) ^ 2 + (x 2 * s0 + y 2 * s1) ^ 2) :
    ∃ p q : Fin 3, p ≠ q ∧ ∀ zp zq : ℝ,
      μ / (w 0 + w 1 + w 2) * (w p * zp ^ 2 + w q * zq ^ 2)
        ≤ (zp * x p + zq * x q) ^ 2 + (zp * y p + zq * y q) ^ 2 := by
  classical
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun d k => ![x d, y d] k
  have hV0 : ∀ d, V d 0 = x d := fun d => rfl
  have hV1 : ∀ d, V d 1 = y d := fun d => rfl
  let S : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * V
  have hSsymm : Sᵀ = S := by
    show (Vᵀ * V)ᵀ = Vᵀ * V
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hVs : ∀ (s : Fin 2 → ℝ) (d : Fin 3), (V *ᵥ s) d = x d * s 0 + y d * s 1 := by
    intro s d
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hV0, hV1]
  have hSform : ∀ s : Fin 2 → ℝ, s ⬝ᵥ (S *ᵥ s)
      = (x 0 * s 0 + y 0 * s 1) ^ 2 + (x 1 * s 0 + y 1 * s 1) ^ 2
        + (x 2 * s 0 + y 2 * s 1) ^ 2 := by
    intro s
    show s ⬝ᵥ ((Vᵀ * V) *ᵥ s) = _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Fin.sum_univ_three, hVs]
    ring
  have hSbound : ∀ s : Fin 2 → ℝ, μ * (s ⬝ᵥ s) ≤ s ⬝ᵥ (S *ᵥ s) := by
    intro s
    rw [hSform]
    have := hS (s 0) (s 1)
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [this]
  have hSPD : S.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_transpose_eq hSsymm, ?_⟩
    intro s hs
    rw [star_trivial]
    have hpos : 0 < s ⬝ᵥ s := selfDotProduct_pos hs
    nlinarith [hSbound s]
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hSPD.det_pos.ne'
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hinvsymm : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSsymm]
  set τ := w 0 + w 1 + w 2 with hτdef
  let pt : ChartPoint 3 2 :=
    { chart := V * S⁻¹ * Vᵀ
      weight := fun d => w d / τ
      isSymmetric := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinvsymm,
          Matrix.mul_assoc]
      isIdempotent := by
        calc V * S⁻¹ * Vᵀ * (V * S⁻¹ * Vᵀ) = V * (S⁻¹ * (Vᵀ * V) * S⁻¹) * Vᵀ := by
              simp only [Matrix.mul_assoc]
          _ = V * S⁻¹ * Vᵀ := by
              rw [show Vᵀ * V = S from rfl, hSinvS, Matrix.one_mul]
      hasTraceRank := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show Vᵀ * V = S from rfl, hSSinv,
          Matrix.trace_one]
        simp
      weight_nonneg := fun d => div_nonneg (hw d) hτ.le
      weight_sum_one := by
        rw [Fin.sum_univ_three, ← add_div, ← add_div, div_eq_one_iff_eq hτ.ne'] }
  have hchartGtz : ChartGtz 3 2 :=
    (chartGtz_iff_gtzWeighted 3 2).mpr (gtzWeighted_of_le_five 3 2 (by norm_num) (by norm_num))
  obtain ⟨sel, hsel, hdom⟩ := hchartGtz pt
  -- the key bound on the selected pair
  have hkey : ∀ z : Fin 3 → ℝ, (∀ i, i ∉ sel → z i = 0) →
      μ * ((w 0 * z 0 ^ 2 + w 1 * z 1 ^ 2 + w 2 * z 2 ^ 2) / τ)
        ≤ (x 0 * z 0 + x 1 * z 1 + x 2 * z 2) ^ 2 + (y 0 * z 0 + y 1 * z 1 + y 2 * z 2) ^ 2 := by
    intro z hz
    have hval := hdom z hz
    have hgap : z ⬝ᵥ (chartPointGap pt *ᵥ z)
        = (Vᵀ *ᵥ z) ⬝ᵥ (S⁻¹ *ᵥ (Vᵀ *ᵥ z)) - (w 0 * z 0 ^ 2 + w 1 * z 1 ^ 2 + w 2 * z 2 ^ 2) / τ := by
      rw [chartPointGap, Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      · show z ⬝ᵥ ((V * S⁻¹ * Vᵀ) *ᵥ z) = _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      · simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, pt]
        ring
    rw [hgap] at hval
    have hinv := orthCell_inv_form_le S hSsymm μ hμ hSbound hSSinv (Vᵀ *ᵥ z)
    have hVTz : (Vᵀ *ᵥ z) ⬝ᵥ (Vᵀ *ᵥ z)
        = (x 0 * z 0 + x 1 * z 1 + x 2 * z 2) ^ 2 + (y 0 * z 0 + y 1 * z 1 + y 2 * z 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.sum_univ_three, hV0, hV1]
      ring
    rw [hVTz] at hinv
    nlinarith [hinv, hval, hμ]
  rcases orthCell_pair_cases_three sel hsel with rfl | rfl | rfl
  · refine ⟨0, 1, by decide, fun zp zq => ?_⟩
    have h := hkey ![zp, zq, 0] (by intro i hi; fin_cases i <;> simp at hi ⊢)
    simp only [Matrix.cons_val] at h
    have e1 : μ / τ * (w 0 * zp ^ 2 + w 1 * zq ^ 2)
        = μ * ((w 0 * zp ^ 2 + w 1 * zq ^ 2 + w 2 * 0 ^ 2) / τ) := by ring
    have e2 : (zp * x 0 + zq * x 1) ^ 2 + (zp * y 0 + zq * y 1) ^ 2
        = (x 0 * zp + x 1 * zq + x 2 * 0) ^ 2 + (y 0 * zp + y 1 * zq + y 2 * 0) ^ 2 := by ring
    rw [e1, e2]
    exact h
  · refine ⟨0, 2, by decide, fun zp zq => ?_⟩
    have h := hkey ![zp, 0, zq] (by intro i hi; fin_cases i <;> simp at hi ⊢)
    simp only [Matrix.cons_val] at h
    have e1 : μ / τ * (w 0 * zp ^ 2 + w 2 * zq ^ 2)
        = μ * ((w 0 * zp ^ 2 + w 1 * 0 ^ 2 + w 2 * zq ^ 2) / τ) := by ring
    have e2 : (zp * x 0 + zq * x 2) ^ 2 + (zp * y 0 + zq * y 2) ^ 2
        = (x 0 * zp + x 1 * 0 + x 2 * zq) ^ 2 + (y 0 * zp + y 1 * 0 + y 2 * zq) ^ 2 := by ring
    rw [e1, e2]
    exact h
  · refine ⟨1, 2, by decide, fun zp zq => ?_⟩
    have h := hkey ![0, zp, zq] (by intro i hi; fin_cases i <;> simp at hi ⊢)
    simp only [Matrix.cons_val] at h
    have e1 : μ / τ * (w 1 * zp ^ 2 + w 2 * zq ^ 2)
        = μ * ((w 0 * 0 ^ 2 + w 1 * zp ^ 2 + w 2 * zq ^ 2) / τ) := by ring
    have e2 : (zp * x 1 + zq * x 2) ^ 2 + (zp * y 1 + zq * y 2) ^ 2
        = (x 0 * 0 + x 1 * zp + x 2 * zq) ^ 2 + (y 0 * 0 + y 1 * zp + y 2 * zq) ^ 2 := by ring
    rw [e1, e2]
    exact h

/-! ## 12. The pair margin in the pole frame -/

/-- **STEPS 2 TO 5 OF THEOREM T-N.**  In the pole frame (`Uᵀ U = 1`, the row of `c` on the third
axis), the planar parts of the rows `a`, `b` obey the bound `lam` (`lam < 1`).  Then a pair
`{u, v}` of `D = {d_1, d_2, d_3}` has the planar margin `(1 - lam) / τ` in the scale of the
weights.  Field-blind. -/
theorem orthCell_poleFrame_pairMargin (point : ChartPoint 6 3) (U : Matrix (Fin 6) (Fin 3) ℝ)
    (hUU : Uᵀ * U = 1) (c a b d1 d2 d3 : Fin 6)
    (hinj : Function.Injective ![c, a, b, d1, d2, d3]) (hc0 : U c 0 = 0) (hc1 : U c 1 = 0)
    (lam : ℝ) (hlam : lam < 1)
    (hab : ∀ za zb : ℝ, (za * U a 0 + zb * U b 0) ^ 2 + (za * U a 1 + zb * U b 1) ^ 2
      ≤ lam * (za ^ 2 + zb ^ 2))
    (hτ : 0 < point.weight d1 + point.weight d2 + point.weight d3) :
    ∃ u v : Fin 6, u ≠ v ∧ (u = d1 ∨ u = d2 ∨ u = d3) ∧ (v = d1 ∨ v = d2 ∨ v = d3) ∧
      ∀ zu zv : ℝ, (1 - lam) / (point.weight d1 + point.weight d2 + point.weight d3)
          * (point.weight u * zu ^ 2 + point.weight v * zv ^ 2)
        ≤ (zu * U u 0 + zv * U v 0) ^ 2 + (zu * U u 1 + zv * U v 1) ^ 2 := by
  have hne : ∀ p r : Fin 6, p ≠ r → ![c, a, b, d1, d2, d3] p ≠ ![c, a, b, d1, d2, d3] r :=
    fun p r h => hinj.ne h
  have hd12 : d1 ≠ d2 := by simpa using hne 3 4 (by decide)
  have hd13 : d1 ≠ d3 := by simpa using hne 3 5 (by decide)
  have hd23 : d2 ≠ d3 := by simpa using hne 4 5 (by decide)
  have hsix := orthCell_sum_six _ hinj
  have hE : ∀ j k : Fin 3, U c j * U c k + U a j * U a k + U b j * U b k + U d1 j * U d1 k
      + U d2 j * U d2 k + U d3 j * U d3 k = (1 : Matrix (Fin 3) (Fin 3) ℝ) j k := by
    intro j k
    have h := congrFun (congrFun hUU j) k
    rw [Matrix.mul_apply, hsix] at h
    simp only [Matrix.transpose_apply, Matrix.cons_val] at h
    exact h
  have E00 := hE 0 0
  have E01 := hE 0 1
  have E11 := hE 1 1
  rw [hc0, Matrix.one_apply_eq] at E00
  rw [hc0, Matrix.one_apply_ne (by decide)] at E01
  rw [hc1, Matrix.one_apply_eq] at E11
  have hT := orthCell_transpose_bound (U a 0) (U a 1) (U b 0) (U b 1) lam hab
  have hS : ∀ s0 s1 : ℝ, (1 - lam) * (s0 ^ 2 + s1 ^ 2)
      ≤ (U d1 0 * s0 + U d1 1 * s1) ^ 2 + (U d2 0 * s0 + U d2 1 * s1) ^ 2
        + (U d3 0 * s0 + U d3 1 * s1) ^ 2 := by
    intro s0 s1
    have hsum : (U a 0 * s0 + U a 1 * s1) ^ 2 + (U b 0 * s0 + U b 1 * s1) ^ 2
        + (U d1 0 * s0 + U d1 1 * s1) ^ 2 + (U d2 0 * s0 + U d2 1 * s1) ^ 2
        + (U d3 0 * s0 + U d3 1 * s1) ^ 2 = s0 ^ 2 + s1 ^ 2 := by
      linear_combination s0 ^ 2 * E00 + 2 * s0 * s1 * E01 + s1 ^ 2 * E11
    have := hT s0 s1
    linarith
  obtain ⟨p, q, hpq, hmargin⟩ := orthCell_threeTwo_margin ![U d1 0, U d2 0, U d3 0]
    ![U d1 1, U d2 1, U d3 1] ![point.weight d1, point.weight d2, point.weight d3]
    (fun d => by fin_cases d <;> exact point.weight_nonneg _) (by simpa using hτ) (1 - lam)
    (by linarith) (by simpa using hS)
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact ⟨d1, d2, hd12, Or.inl rfl, Or.inr (Or.inl rfl), by simpa using hmargin⟩
  · exact ⟨d1, d3, hd13, Or.inl rfl, Or.inr (Or.inr rfl), by simpa using hmargin⟩
  · exact ⟨d2, d1, hd12.symm, Or.inr (Or.inl rfl), Or.inl rfl, by simpa using hmargin⟩
  · exact absurd rfl hpq
  · exact ⟨d2, d3, hd23, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simpa using hmargin⟩
  · exact ⟨d3, d1, hd13.symm, Or.inr (Or.inr rfl), Or.inl rfl, by simpa using hmargin⟩
  · exact ⟨d3, d2, hd23.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simpa using hmargin⟩
  · exact absurd rfl hpq

/-- **STEPS 1 TO 5 OF THEOREM T-N.**  In the pole frame, the block of `T = {c, a, b}` has no
positive plane, `P_cc > t_c`, and `κ (h_a^2 + h_b^2) < τ + t_c + min(t_a, t_b)`, with
`κ = t_c / (P_cc - t_c)`.  Then a pair `{u, v}` of `D` has the planar margin
`(1 - lam) / τ` with `lam = max(t_a, t_b) + κ (h_a^2 + h_b^2)`.  Field-blind. -/
theorem orthCell_poleCell_margin (point : ChartPoint 6 3) (U : Matrix (Fin 6) (Fin 3) ℝ)
    (hUU : Uᵀ * U = 1) (hUP : U * Uᵀ = point.chart) (c a b d1 d2 d3 : Fin 6)
    (hinj : Function.Injective ![c, a, b, d1, d2, d3]) (hc0 : U c 0 = 0) (hc1 : U c 1 = 0)
    (hσ : point.weight c < U c 2 ^ 2) (hplane : ChartNoPositivePlane point {c, a, b})
    (hτ : 0 < point.weight d1 + point.weight d2 + point.weight d3)
    (hgap : point.weight c / (U c 2 ^ 2 - point.weight c) * (U a 2 ^ 2 + U b 2 ^ 2)
      < point.weight d1 + point.weight d2 + point.weight d3 + point.weight c
        + min (point.weight a) (point.weight b)) :
    ∃ u v : Fin 6, u ≠ v ∧ (u = d1 ∨ u = d2 ∨ u = d3) ∧ (v = d1 ∨ v = d2 ∨ v = d3) ∧
      ∀ zu zv : ℝ, (1 - (max (point.weight a) (point.weight b)
            + point.weight c / (U c 2 ^ 2 - point.weight c) * (U a 2 ^ 2 + U b 2 ^ 2)))
          / (point.weight d1 + point.weight d2 + point.weight d3)
          * (point.weight u * zu ^ 2 + point.weight v * zv ^ 2)
        ≤ (zu * U u 0 + zv * U v 0) ^ 2 + (zu * U u 1 + zv * U v 1) ^ 2 := by
  have hne : ∀ p r : Fin 6, p ≠ r → ![c, a, b, d1, d2, d3] p ≠ ![c, a, b, d1, d2, d3] r :=
    fun p r h => hinj.ne h
  have hca : c ≠ a := by simpa using hne 0 1 (by decide)
  have hcb : c ≠ b := by simpa using hne 0 2 (by decide)
  have hab : a ≠ b := by simpa using hne 1 2 (by decide)
  have hsix := orthCell_sum_six _ hinj
  have hW : point.weight c + point.weight a + point.weight b + point.weight d1 + point.weight d2
      + point.weight d3 = 1 := by
    have h := point.weight_sum_one
    rw [hsix] at h
    simp only [Matrix.cons_val] at h
    exact h
  have htc := point.weight_nonneg c
  have hApos : 0 < U c 2 ^ 2 - point.weight c := by linarith
  have hκ : 0 ≤ point.weight c / (U c 2 ^ 2 - point.weight c) := div_nonneg htc hApos.le
  set κ := point.weight c / (U c 2 ^ 2 - point.weight c) with hκdef
  have hbound : ∀ za zb : ℝ, (za * U a 0 + zb * U b 0) ^ 2 + (za * U a 1 + zb * U b 1) ^ 2
      ≤ (max (point.weight a) (point.weight b) + κ * (U a 2 ^ 2 + U b 2 ^ 2))
        * (za ^ 2 + zb ^ 2) := by
    intro za zb
    have h1 := orthCell_step1 point U hUP hca hcb hab hc0 hc1 hσ hplane za zb
    have hcs : (za * U a 2 + zb * U b 2) ^ 2 ≤ (U a 2 ^ 2 + U b 2 ^ 2) * (za ^ 2 + zb ^ 2) := by
      have := orthCell_cauchy_two (U a 2) (U b 2) za zb
      linarith [this, show (za * U a 2 + zb * U b 2) ^ 2 = (U a 2 * za + U b 2 * zb) ^ 2 by ring]
    have hma : point.weight a * za ^ 2 ≤ max (point.weight a) (point.weight b) * za ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg za)
    have hmb : point.weight b * zb ^ 2 ≤ max (point.weight a) (point.weight b) * zb ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg zb)
    have hκcs := mul_le_mul_of_nonneg_left hcs hκ
    nlinarith [h1, hma, hmb, hκcs]
  have hmaxmin := min_add_max (point.weight a) (point.weight b)
  have hlam : max (point.weight a) (point.weight b) + κ * (U a 2 ^ 2 + U b 2 ^ 2) < 1 := by
    linarith
  exact orthCell_poleFrame_pairMargin point U hUU c a b d1 d2 d3 hinj hc0 hc1 _ hlam hbound hτ

/-! ## 13. Theorem T-N and Lemma T -/

/-- **THE LAST INEQUALITY OF THEOREM T-N**, in real numbers.  The quantities are the weight sum
`τ` of `D`, `B = t_c + min(t_a, t_b)`, `κ = t_c / (σ - t_c)`, `Hab = h_a^2 + h_b^2`,
`Huv = h_u^2 + h_v^2`, the least weight `mD` of `D`, `Z = z_u^2 + z_v^2`,
`T2 = t_u z_u^2 + t_v z_v^2` and `C = (z_u h_u + z_v h_v)^2`. -/
theorem orthCell_tn_final (τ B κ Hab Huv σ mD Z T2 C : ℝ) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hκ : 0 ≤ κ) (hHab : 0 ≤ Hab) (hZ : 0 ≤ Z) (hlo : mD * Z ≤ T2) (hhi : T2 ≤ τ * Z)
    (hC : C ≤ Huv * Z) (hθ : τ * (κ * (1 - σ)) ≤ B * mD) (hsum : Hab + Huv ≤ 1 - σ) :
    T2 + κ * C ≤ (τ + B - κ * Hab) / τ * T2 := by
  have h1 : B * (mD * Z) ≤ B * T2 := mul_le_mul_of_nonneg_left hlo hB
  have h2 : κ * Hab * T2 ≤ κ * Hab * (τ * Z) := mul_le_mul_of_nonneg_left hhi (mul_nonneg hκ hHab)
  have h3 : τ * (κ * C) ≤ τ * (κ * (Huv * Z)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hκ) hτ.le
  have h4 : τ * (κ * (1 - σ)) * Z ≤ B * mD * Z := mul_le_mul_of_nonneg_right hθ hZ
  have h5 : τ * (κ * ((Hab + Huv) * Z)) ≤ τ * (κ * ((1 - σ) * Z)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsum hZ) hκ) hτ.le
  have hgoal : τ * (T2 + κ * C) ≤ (τ + B - κ * Hab) * T2 := by
    linarith [h1, h2, h3, h4, h5]
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
  linarith [hgoal]

/-- **THEOREM T-N (the agent FA2, section 1.3).**  The labels `c, a, b, d_1, d_2, d_3` are the six
labels, `T = {c, a, b}` and `D = {d_1, d_2, d_3}`.  Let `σ = P_cc > t_c`, let the block `K[T]` have
no positive plane (one positive eigenvalue or less), let the weight sum `τ` of `D` be positive,
and let

  `θ = t_c (1 - σ) / (σ - t_c) ≤ (t_c + min(t_a, t_b)) min(t_d) / τ`.

Then a triple `{c, u, v}` with two labels `u ≠ v` of `D` dominates the chart point.

The theorem is field-blind: its only cell is `(3,2)`, through `Gtz.ChartGtz 3 2`.  The hand
proof has `t_c > 0`.  This statement has `t_c ≥ 0` (the chart domain), and at `t_c = 0` the
condition on `θ` is true. -/
theorem exists_chartDominates_pole_pair (point : ChartPoint 6 3) (c a b d1 d2 d3 : Fin 6)
    (hinj : Function.Injective ![c, a, b, d1, d2, d3])
    (hσ : point.weight c < point.chart c c)
    (hplane : ChartNoPositivePlane point {c, a, b})
    (hτ : 0 < point.weight d1 + point.weight d2 + point.weight d3)
    (hθ : point.weight c * (1 - point.chart c c) / (point.chart c c - point.weight c)
      ≤ (point.weight c + min (point.weight a) (point.weight b))
          * min (point.weight d1) (min (point.weight d2) (point.weight d3))
          / (point.weight d1 + point.weight d2 + point.weight d3)) :
    ∃ u v : Fin 6, u ≠ v ∧ (u = d1 ∨ u = d2 ∨ u = d3) ∧ (v = d1 ∨ v = d2 ∨ v = d3) ∧
      ChartDominates point {c, u, v} := by
  have hne : ∀ p r : Fin 6, p ≠ r → ![c, a, b, d1, d2, d3] p ≠ ![c, a, b, d1, d2, d3] r :=
    fun p r h => hinj.ne h
  have hca : c ≠ a := by simpa using hne 0 1 (by decide)
  have hcb : c ≠ b := by simpa using hne 0 2 (by decide)
  have hcd1 : c ≠ d1 := by simpa using hne 0 3 (by decide)
  have hcd2 : c ≠ d2 := by simpa using hne 0 4 (by decide)
  have hcd3 : c ≠ d3 := by simpa using hne 0 5 (by decide)
  have htc := point.weight_nonneg c
  obtain ⟨U, hUU, hUP, hc0, hc1⟩ := orthCell_exists_poleFrame point c (by linarith)
  have hsix := orthCell_sum_six _ hinj
  -- the diagonal entry of the pole and the Parseval entry of the third axis
  have hPcc : point.chart c c = U c 2 ^ 2 := by
    rw [← hUP, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, hc0, hc1]
    ring
  have E22 : U c 2 ^ 2 + U a 2 ^ 2 + U b 2 ^ 2 + U d1 2 ^ 2 + U d2 2 ^ 2 + U d3 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hUU 2) 2
    rw [Matrix.mul_apply, hsix, Matrix.one_apply_eq] at h
    simp only [Matrix.transpose_apply, Matrix.cons_val] at h
    linarith
  have hW : point.weight c + point.weight a + point.weight b + point.weight d1 + point.weight d2
      + point.weight d3 = 1 := by
    have h := point.weight_sum_one
    rw [hsix] at h
    simp only [Matrix.cons_val] at h
    exact h
  rw [hPcc] at hσ hθ
  set τ := point.weight d1 + point.weight d2 + point.weight d3 with hτdef
  set mD := min (point.weight d1) (min (point.weight d2) (point.weight d3)) with hmD
  set mab := min (point.weight a) (point.weight b) with hmab
  have hApos : 0 < U c 2 ^ 2 - point.weight c := by linarith
  set κ := point.weight c / (U c 2 ^ 2 - point.weight c) with hκdef
  have hκ : 0 ≤ κ := div_nonneg htc hApos.le
  have hθκ : κ * (1 - U c 2 ^ 2) ≤ (point.weight c + mab) * mD / τ := by
    have : κ * (1 - U c 2 ^ 2) = point.weight c * (1 - U c 2 ^ 2) / (U c 2 ^ 2 - point.weight c) := by
      rw [hκdef]
      ring
    rw [this]
    exact hθ
  have hmD0 : 0 ≤ mD := le_min (point.weight_nonneg _)
    (le_min (point.weight_nonneg _) (point.weight_nonneg _))
  have hmab0 : 0 ≤ mab := le_min (point.weight_nonneg _) (point.weight_nonneg _)
  have hmDτ : mD ≤ τ := by
    have : mD ≤ point.weight d1 := min_le_left _ _
    linarith [point.weight_nonneg d2, point.weight_nonneg d3]
  have hBτ : (point.weight c + mab) * mD / τ ≤ point.weight c + mab := by
    rw [div_le_iff₀ hτ]
    exact mul_le_mul_of_nonneg_left hmDτ (by linarith)
  have hab2 : U a 2 ^ 2 + U b 2 ^ 2 ≤ 1 - U c 2 ^ 2 := by
    nlinarith [sq_nonneg (U d1 2), sq_nonneg (U d2 2), sq_nonneg (U d3 2)]
  have hgap : κ * (U a 2 ^ 2 + U b 2 ^ 2) < τ + point.weight c + mab := by
    have := mul_le_mul_of_nonneg_left hab2 hκ
    linarith
  obtain ⟨u, v, huv, hu, hv, hmargin⟩ := orthCell_poleCell_margin point U hUU hUP c a b d1 d2 d3
    hinj hc0 hc1 hσ hplane hτ hgap
  have hcu : c ≠ u := by rcases hu with rfl | rfl | rfl <;> assumption
  have hcv : c ≠ v := by rcases hv with rfl | rfl | rfl <;> assumption
  refine ⟨u, v, huv, hu, hv, orthCell_chartDominates_of_schur point U hUP hcu hcv huv hc0 hc1 hσ
    fun zu zv => ?_⟩
  -- the bounds on the weights and on the third coordinates of `u`, `v`
  have hmDu : mD ≤ point.weight u := by
    rcases hu with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hmDv : mD ≤ point.weight v := by
    rcases hv with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hD0 := point.weight_nonneg d1
  have hD1 := point.weight_nonneg d2
  have hD2 := point.weight_nonneg d3
  have huτ : point.weight u ≤ τ := by rcases hu with rfl | rfl | rfl <;> linarith
  have hvτ : point.weight v ≤ τ := by rcases hv with rfl | rfl | rfl <;> linarith
  have huv2 : U u 2 ^ 2 + U v 2 ^ 2 ≤ U d1 2 ^ 2 + U d2 2 ^ 2 + U d3 2 ^ 2 := by
    have q1 := sq_nonneg (U d1 2)
    have q2 := sq_nonneg (U d2 2)
    have q3 := sq_nonneg (U d3 2)
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huv
      | linarith
  set Z := zu ^ 2 + zv ^ 2 with hZ
  set T2 := point.weight u * zu ^ 2 + point.weight v * zv ^ 2 with hT2
  have hZ0 : 0 ≤ Z := by positivity
  have hT2lo : mD * Z ≤ T2 := by
    rw [hZ, hT2]
    nlinarith [mul_le_mul_of_nonneg_right hmDu (sq_nonneg zu),
      mul_le_mul_of_nonneg_right hmDv (sq_nonneg zv)]
  have hT2hi : T2 ≤ τ * Z := by
    rw [hZ, hT2]
    nlinarith [mul_le_mul_of_nonneg_right huτ (sq_nonneg zu),
      mul_le_mul_of_nonneg_right hvτ (sq_nonneg zv)]
  have hcs : (zu * U u 2 + zv * U v 2) ^ 2 ≤ (U u 2 ^ 2 + U v 2 ^ 2) * Z := by
    have := orthCell_cauchy_two (U u 2) (U v 2) zu zv
    rw [hZ]
    linarith [this, show (zu * U u 2 + zv * U v 2) ^ 2 = (U u 2 * zu + U v 2 * zv) ^ 2 by ring]
  have hmarg := hmargin zu zv
  rw [← hT2] at hmarg
  have hmaxmin := min_add_max (point.weight a) (point.weight b)
  -- the margin is `T2 + (B/τ) T2 - (κ Hab / τ) T2` with `B = t_c + mab`
  have hone : 1 - (max (point.weight a) (point.weight b) + κ * (U a 2 ^ 2 + U b 2 ^ 2))
      = τ + (point.weight c + mab) - κ * (U a 2 ^ 2 + U b 2 ^ 2) := by
    rw [hmab]
    linarith
  rw [hone] at hmarg
  have hB0 : 0 ≤ point.weight c + mab := by linarith
  have h4 : τ * (κ * (1 - U c 2 ^ 2)) ≤ (point.weight c + mab) * mD := by
    have := mul_le_mul_of_nonneg_left hθκ hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at this
  have hfin := orthCell_tn_final τ (point.weight c + mab) κ (U a 2 ^ 2 + U b 2 ^ 2)
    (U u 2 ^ 2 + U v 2 ^ 2) (U c 2 ^ 2) mD Z T2 ((zu * U u 2 + zv * U v 2) ^ 2) hτ hB0 hκ
    (by positivity) hZ0 hT2lo hT2hi hcs h4 (by linarith [huv2, E22])
  linarith [hfin, hmarg]

/-- **LEMMA T (the agent FA2, section 1.1).**  The labels `c, a, b, d_1, d_2, d_3` are the six
labels, `T = {c, a, b}` and `D = {d_1, d_2, d_3}`.  Let the weight of the pole `c` be zero, let
`σ = P_cc > 0`, let the block `K[T]` have no positive plane, and let the weight sum `τ` of `D` be
positive.  Then a pair `{u, v}` of `D` has the margin

  `KQ[{u, v}] ≥ (min(t_a, t_b) / τ) diag(t_u, t_v)`,

with `KQ = P - P e_c e_cᵀ P / P_cc - diagonal t` (the gap of the Schur complement at the pole).
The triple `{c, u, v}` dominates.  The lemma has no hypothesis on `D`.  It is field-blind: its
only cell is `(3,2)`. -/
theorem exists_chartDominates_pole_pair_of_weight_eq_zero (point : ChartPoint 6 3)
    (c a b d1 d2 d3 : Fin 6) (hinj : Function.Injective ![c, a, b, d1, d2, d3])
    (htc : point.weight c = 0) (hσ : 0 < point.chart c c)
    (hplane : ChartNoPositivePlane point {c, a, b})
    (hτ : 0 < point.weight d1 + point.weight d2 + point.weight d3) :
    ∃ u v : Fin 6, u ≠ v ∧ (u = d1 ∨ u = d2 ∨ u = d3) ∧ (v = d1 ∨ v = d2 ∨ v = d3) ∧
      ChartDominates point {c, u, v} ∧
      ∀ zu zv : ℝ, min (point.weight a) (point.weight b)
          / (point.weight d1 + point.weight d2 + point.weight d3)
          * (point.weight u * zu ^ 2 + point.weight v * zv ^ 2)
        ≤ zu ^ 2 * point.chart u u + 2 * zu * zv * point.chart u v + zv ^ 2 * point.chart v v
          - (zu * point.chart u c + zv * point.chart v c) ^ 2 / point.chart c c
          - (point.weight u * zu ^ 2 + point.weight v * zv ^ 2) := by
  have hne : ∀ p r : Fin 6, p ≠ r → ![c, a, b, d1, d2, d3] p ≠ ![c, a, b, d1, d2, d3] r :=
    fun p r h => hinj.ne h
  have hcd1 : c ≠ d1 := by simpa using hne 0 3 (by decide)
  have hcd2 : c ≠ d2 := by simpa using hne 0 4 (by decide)
  have hcd3 : c ≠ d3 := by simpa using hne 0 5 (by decide)
  obtain ⟨U, hUU, hUP, hc0, hc1⟩ := orthCell_exists_poleFrame point c hσ
  have hP : ∀ i j, point.chart i j = U i 0 * U j 0 + U i 1 * U j 1 + U i 2 * U j 2 := by
    intro i j
    rw [← hUP, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
  have hPcc : point.chart c c = U c 2 ^ 2 := by
    rw [hP, hc0, hc1]
    ring
  have hsix := orthCell_sum_six _ hinj
  have hW : point.weight c + point.weight a + point.weight b + point.weight d1 + point.weight d2
      + point.weight d3 = 1 := by
    have h := point.weight_sum_one
    rw [hsix] at h
    simp only [Matrix.cons_val] at h
    exact h
  have hσ' : point.weight c < U c 2 ^ 2 := by rw [htc, ← hPcc]; exact hσ
  have hs : U c 2 ≠ 0 := by
    intro h
    rw [hPcc, h] at hσ
    norm_num at hσ
  have hmab0 : 0 ≤ min (point.weight a) (point.weight b) :=
    le_min (point.weight_nonneg _) (point.weight_nonneg _)
  have hκ0 : point.weight c / (U c 2 ^ 2 - point.weight c) = 0 := by rw [htc, zero_div]
  have hgap : point.weight c / (U c 2 ^ 2 - point.weight c) * (U a 2 ^ 2 + U b 2 ^ 2)
      < point.weight d1 + point.weight d2 + point.weight d3 + point.weight c
        + min (point.weight a) (point.weight b) := by
    rw [hκ0, zero_mul, htc]
    linarith
  obtain ⟨u, v, huv, hu, hv, hmargin⟩ := orthCell_poleCell_margin point U hUU hUP c a b d1 d2 d3
    hinj hc0 hc1 hσ' hplane hτ hgap
  have hcu : c ≠ u := by rcases hu with rfl | rfl | rfl <;> assumption
  have hcv : c ≠ v := by rcases hv with rfl | rfl | rfl <;> assumption
  have hmaxmin := min_add_max (point.weight a) (point.weight b)
  -- the margin in the planar coordinates
  have hplanar : ∀ zu zv : ℝ, min (point.weight a) (point.weight b)
        / (point.weight d1 + point.weight d2 + point.weight d3)
        * (point.weight u * zu ^ 2 + point.weight v * zv ^ 2)
      ≤ (zu * U u 0 + zv * U v 0) ^ 2 + (zu * U u 1 + zv * U v 1) ^ 2
        - (point.weight u * zu ^ 2 + point.weight v * zv ^ 2) := by
    intro zu zv
    have hm := hmargin zu zv
    rw [hκ0, zero_mul, add_zero] at hm
    have hone : 1 - max (point.weight a) (point.weight b)
        = (point.weight d1 + point.weight d2 + point.weight d3)
          + min (point.weight a) (point.weight b) := by linarith
    rw [hone, add_div, div_self hτ.ne', add_mul, one_mul] at hm
    linarith
  refine ⟨u, v, huv, hu, hv, ?_, fun zu zv => ?_⟩
  · refine orthCell_chartDominates_of_schur point U hUP hcu hcv huv hc0 hc1 hσ' fun zu zv => ?_
    rw [hκ0, zero_mul, add_zero]
    have h1 := hplanar zu zv
    have h2 : 0 ≤ min (point.weight a) (point.weight b)
        / (point.weight d1 + point.weight d2 + point.weight d3)
        * (point.weight u * zu ^ 2 + point.weight v * zv ^ 2) := by
      have := point.weight_nonneg u
      have := point.weight_nonneg v
      positivity
    linarith
  · have h1 := hplanar zu zv
    have hexp : zu ^ 2 * point.chart u u + 2 * zu * zv * point.chart u v
        + zv ^ 2 * point.chart v v
        - (zu * point.chart u c + zv * point.chart v c) ^ 2 / point.chart c c
        = (zu * U u 0 + zv * U v 0) ^ 2 + (zu * U u 1 + zv * U v 1) ^ 2 := by
      rw [hP u u, hP u v, hP v v, hP u c, hP v c, hPcc, hc0, hc1]
      field_simp
      ring
    rw [hexp]
    exact h1

end Gtz
