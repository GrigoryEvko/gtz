/-
# The columns of the candidate grid, and the rank-one envelope of V

At the uniform weight `1/6` a `(6,3)` design is a rank-three projector `P` on `ℝ^6`, the gap of
a triple `C` is `K[C] = P[C] - (1/6) 1`, and `D_C = det K[C]`.  Fix a triple `C1`.  The nine
CANDIDATES, the triples that meet `C1` in exactly one atom, form a `3 x 3` GRID: one atom of
`C1` against one pair of `C1ᶜ`.  `Gtz/Reduction/CandidateGridIdentities.lean` reads that grid
one ROW at a time, along the atom of `C1`.  This module reads it one COLUMN at a time, along
the pair of `C1ᶜ`, and then solves the grid completely on the locus where `P[C1]` has rank one.

## The column identity

`Gtz.sum_compl_det_gapBlock` of `Gtz/Reduction/UniformTwoLowBricks.lean` says that the four
completions of a pair `{a,b}` total

    `Σ_{x ∉ {a,b}} det K[{a,b,x}] = (2/3) det K[{a,b}] - (5/36) tr K[{a,b}]`,

a function of the `2 x 2` gap block of the pair alone.  Call that number the PAIR COMPLETION
TERM `Gtz.pairCompletionTerm`.  Split off one completion `c` and the remaining three are a
COLUMN of the grid:

    `Σ_{x ∉ {a,b,c}} det K[{a,b,x}] = pairCompletionTerm a b - det K[{a,b,c}]`
    (`Gtz.candidateColumn_eq`).

The identity has two readings, and this module states it once.  With `{a,b}` a pair of `C1ᶜ`
and `c` the third atom of `C1ᶜ`, the sum is a column of the candidate grid and the subtracted
determinant is `D_{C1ᶜ}`.  With `{a,b}` a pair of `C1` and `c` the third atom of `C1`, the sum
is a row of the two-in family and the subtracted determinant is `D_{C1}`.

## What the columns give

* `Gtz.twoOneSum_eq_columnTotal`.  The three columns total the candidate cubic, a second proof
  of `Gtz.twoOneSum_compl_eq_cubic` that goes through the four-completion law and not through
  the block relation of the projector.
* `Gtz.exists_ne_of_column_pos` and `Gtz.exists_ne_of_pairCompletionTerm_gt`.  A single
  positive column gives a triple away from `C1` with a positive determinant, which is the
  conclusion of `Gtz.UniformSecondDeterminantPositive` (V).  The criterion is
  `D_{C1ᶜ} < pairCompletionTerm p q` at ONE pair of `C1ᶜ`, and since `D_{C1ᶜ} < 0` in the
  region of V (`Gtz.uniformTripleDet_compl_neg_of_det_pos_of_not_dominates`) a single
  nonnegative pair term already closes V.
* The criterion is strictly finer than the cubic: the three columns total the cubic, so a
  positive cubic gives a positive column, and the exact rational design of the SD5 record that
  makes the cubic NEGATIVE inside the strip `5/6 < μ_3 ≤ 73/78` has two of its three pair terms
  POSITIVE.  Where the total dies, the column lives.
* MEASURED, AND A LIMIT.  The criterion is sufficient and NOT necessary.  An adversary on the
  largest of the three columns, with the argmax enforced, reaches a chart at
  `μ = (0.0345, 0.0349, 0.8337)` where every column is `-0.006039` and yet V holds with a
  candidate of `+0.011616`.  So the columns do not close the strip either.
* `Gtz.column_le_of_argmax` and `Gtz.pairCompletionTerm_le_of_argmax` are the price of the
  argmax hypothesis of V: a column is at most three times `D_{C1}`.

## The rank-one envelope

The adversary of the SD5 record puts the extremal of V at `μ_1 = μ_2 = 0`, where `P[C1]` has
rank one and the three chart rows of `C1` lie on one line.  Section 5 writes that locus in a
normal form and solves it.  With `α` the three lengths along the line, `n` a unit vector on the
complement and `m = Σ α_i²`, the chart is

    `K[C1]_{ij} = α_i α_j - (1/6) δ_{ij}`,  `K[C1,C1ᶜ]_{ir} = c α_i n_r`,
    `K[C1ᶜ]_{rs} = (5/6) δ_{rs} - m n_r n_s`,   `c² = 1 - m`,  `Σ n_r² = 1`.

`Gtz.envelope_candidate_det` computes every candidate determinant of that chart in closed form:

    `D_{i,u} = (5/6) α_i² (n_u² - 1/6) + (5/36) m (1 - n_u²) - 25/216`,

where `u` is the atom of `C1ᶜ` that the pair OMITS.  Every frame dependence has collapsed into
the two probability vectors `t_i = α_i²` and `x_u = n_u²`.  Subtracting the envelope level
`L(m) = (5/36)(m - 5/6)` leaves

    `D_{i,u} - L(m) = (5/36) (6 t_i x_u - t_i - m x_u)`  (`Gtz.envelope_candidate_sub_level`),

and `Gtz.simplex_pair_nonneg` says that the largest `t` and the largest `x` make that
nonnegative.  So `Gtz.exists_candidate_ge_envelope_level` proves the margin law of V on the
whole envelope, with equality exactly at the uniform point `t_i = m/3`, `x_u = 1/3`, which is
the collinear family of `Gtz/Reduction/CollinearTieFamily.lean`
(`Gtz.envelope_candidate_eq_level_of_uniform`).

## Where the open set of V is, and what a proof of it must consume

`Gtz.envelope_candidate_total` computes the candidate cubic on the whole envelope and finds
`(5/4)(μ_3 - 5/6)`, which is POSITIVE on the strip.  So `Gtz.exists_ne_of_candidate_cubic_pos`
already closes V on the extremal locus of the margin, and the open set of V lies strictly OFF
the envelope, where the cubic turns negative.

`Gtz.rankOne_cross_dyad` shows that the normal form of the envelope is not an extra hypothesis:
the rank of `P[C1]` alone forces the cross block to be a dyad.  That is the precise sense in
which a proof on the extremal locus consumes the rank.

MEASURED, AND IT FIXES THE SHAPE OF ANY PROOF.  The complex analogue of V is FALSE.  Four
Hermitian rank-three charts on `C^6` satisfy every hypothesis of
`Gtz.UniformSecondDeterminantPositive` and fail its conclusion, the deepest with
`spec P[C1] = (0.13078678, 0.13331051, 0.84536504)`, `D_{C1} = +8.12e-4` and every other
determinant at most `-5.54e-3`.  No triple dominates at any of them, and U and W are both
vacuous there, so V is the Prop of the uniform chain that carries the realness.  Every identity
of this module and of its two sibling modules holds at those charts to machine precision,
because every one is a polynomial identity in the entries of a Hermitian idempotent.  AS A
RESULT no combination of these identities can prove V, and a proof must consume realness.
-/
import Mathlib
import Gtz.Reduction.UniformTwoLowBricks
import Gtz.Reduction.CandidateGridIdentities
import Gtz.Wave.QuantitativeMarginBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1.  The pair completion term -/

/-- **THE PAIR COMPLETION TERM** of a pair of labels,

    `(2/3) det K[{a,b}] - (5/36) tr K[{a,b}]`,

the value of the four-completion sum `Gtz.sum_compl_det_gapBlock`.  It reads the `2 x 2` gap
block of the pair alone and nothing else of the design. -/
noncomputable def pairCompletionTerm (D : WeightedDesign 6 3) (a b : Fin 6) : ℝ :=
  2 / 3 * (uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b)
    - 5 / 36 * (uniformGap D a a + uniformGap D b b)

/-- The four completions of a pair total the pair completion term. -/
theorem sum_compl_det_gapBlock_eq_pairCompletionTerm (D : WeightedDesign 6 3) {a b : Fin 6}
    (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det = pairCompletionTerm D a b :=
  sum_compl_det_gapBlock D hab

/-- The pair completion term does not read the order of the pair. -/
theorem pairCompletionTerm_comm (D : WeightedDesign 6 3) (a b : Fin 6) :
    pairCompletionTerm D a b = pairCompletionTerm D b a := by
  have h := uniformGap_apply_symm D a b
  simp only [pairCompletionTerm, h]
  ring

/-- The `2 x 2` gap block of a pair of labels. -/
noncomputable def gapPairBlock (D : WeightedDesign 6 3) (a b : Fin 6) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (uniformGap D).submatrix ![a, b] ![a, b]

/-- The pair completion term in block form, `(2/3) det - (5/36) tr` of the `2 x 2` gap block. -/
theorem pairCompletionTerm_eq_det_sub_trace (D : WeightedDesign 6 3) (a b : Fin 6) :
    pairCompletionTerm D a b
      = 2 / 3 * (gapPairBlock D a b).det - 5 / 36 * (gapPairBlock D a b).trace := by
  have h := uniformGap_apply_symm D b a
  simp only [pairCompletionTerm, gapPairBlock, Matrix.det_fin_two, Matrix.trace_fin_two,
    Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h]

/-! ## 2.  The column of the candidate grid -/

/-- Three labels make the same set whichever of the three sits in the last slot. -/
theorem triple_finset_swap_last (a b c : Fin 6) :
    ({a, b, c} : Finset (Fin 6)) = ({a, c, b} : Finset (Fin 6)) := by
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- A cyclic shift of three labels makes the same set. -/
theorem triple_finset_cycle (a b c : Fin 6) :
    ({a, b, c} : Finset (Fin 6)) = ({b, c, a} : Finset (Fin 6)) := by
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- A third label added to a pair makes the triple. -/
theorem insert_pair_eq_triple (a b c : Fin 6) :
    insert c ({a, b} : Finset (Fin 6)) = ({a, b, c} : Finset (Fin 6)) := by
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The complement of a triple is the complement of its pair with the third label removed. -/
theorem compl_triple_eq_erase_compl_pair (a b c : Fin 6) :
    ({a, b, c} : Finset (Fin 6))ᶜ = (({a, b} : Finset (Fin 6))ᶜ).erase c := by
  rw [← insert_pair_eq_triple a b c, Finset.compl_insert]

/-- A label outside a pair lies in the complement of the pair. -/
theorem mem_compl_pair {a b c : Fin 6} (hac : a ≠ c) (hbc : b ≠ c) :
    c ∈ ({a, b} : Finset (Fin 6))ᶜ := by
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨Ne.symm hac, Ne.symm hbc⟩

/-- **THE COLUMN IDENTITY.**  The three completions of a pair `{a,b}` that avoid a fixed third
label `c` total

    `pairCompletionTerm a b - det K[{a,b,c}]`.

The identity has two readings of one statement.  With `{a,b}` a pair of `C1ᶜ` and `c` the third
atom of `C1ᶜ`, the left side is a COLUMN of the candidate grid and the subtracted determinant is
`D_{C1ᶜ}`.  With `{a,b}` a pair of `C1` and `c` the third atom of `C1`, the left side is a row
of the nine triples that meet `C1` in two atoms and the subtracted determinant is `D_{C1}`. -/
theorem candidateColumn_eq (D : WeightedDesign 6 3) {a b c : Fin 6} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ x ∈ ({a, b, c} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det
      = pairCompletionTerm D a b - (gapBlock D ![a, b, c]).det := by
  have hmem := mem_compl_pair hac hbc
  have hsplit : (∑ x ∈ (({a, b} : Finset (Fin 6))ᶜ).erase c, (gapBlock D ![a, b, x]).det)
      + (gapBlock D ![a, b, c]).det
      = ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det :=
    Finset.sum_erase_add _ _ hmem
  rw [compl_triple_eq_erase_compl_pair,
    ← sum_compl_det_gapBlock_eq_pairCompletionTerm D hab]
  linarith [hsplit]

/-- A sum over three distinct labels is the sum of its three values. -/
theorem sum_triple_finset {x0 x1 x2 : Fin 6} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (f : Fin 6 → ℝ) :
    ∑ x ∈ ({x0, x1, x2} : Finset (Fin 6)), f x = f x0 + f x1 + f x2 := by
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  ring

/-- The column identity with the three completions named. -/
theorem candidateColumn_eq_three (D : WeightedDesign 6 3) {a b c x0 x1 x2 : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (henum : ({a, b, c} : Finset (Fin 6))ᶜ = ({x0, x1, x2} : Finset (Fin 6))) :
    (gapBlock D ![a, b, x0]).det + (gapBlock D ![a, b, x1]).det + (gapBlock D ![a, b, x2]).det
      = pairCompletionTerm D a b - (gapBlock D ![a, b, c]).det := by
  rw [← sum_triple_finset h01 h02 h12 (fun x => (gapBlock D ![a, b, x]).det), ← henum]
  exact candidateColumn_eq D hab hac hbc

/-! ## 3.  The three columns total the candidate cubic -/

/-- **THE PAIR REFINEMENT OF THE CANDIDATE CUBIC.**  The nine candidate determinants total the
three pair completion terms of `C1ᶜ` minus three times `D_{C1ᶜ}`.  With
`Gtz.twoOneSum_compl_eq_cubic` this is a second and independent proof of the candidate cubic:
this one goes through the four-completion law of a pair, and the landed one goes through the
block relation `K1 K1 + B Bᵀ = (2/3) K1 + (5/36) 1` of the projector. -/
theorem twoOneSum_eq_columnTotal (D : WeightedDesign 6 3) {p q r x0 x1 x2 : Fin 6}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (henum : ({p, q, r} : Finset (Fin 6))ᶜ = ({x0, x1, x2} : Finset (Fin 6))) :
    twoOneSum D ![p, q, r] ![x0, x1, x2]
      = (pairCompletionTerm D p q + pairCompletionTerm D p r + pairCompletionTerm D q r)
        - 3 * (gapBlock D ![p, q, r]).det := by
  have hset2 : ({p, r, q} : Finset (Fin 6))ᶜ = ({x0, x1, x2} : Finset (Fin 6)) := by
    rw [← triple_finset_swap_last p q r]; exact henum
  have hset3 : ({q, r, p} : Finset (Fin 6))ᶜ = ({x0, x1, x2} : Finset (Fin 6)) := by
    rw [← triple_finset_cycle p q r]; exact henum
  have e1 := candidateColumn_eq_three D hpq hpr hqr h01 h02 h12 henum
  have e2 := candidateColumn_eq_three D hpr hpq (Ne.symm hqr) h01 h02 h12 hset2
  have e3 := candidateColumn_eq_three D hqr (Ne.symm hpq) (Ne.symm hpr) h01 h02 h12 hset3
  have d2 : (gapBlock D ![p, r, q]).det = (gapBlock D ![p, q, r]).det :=
    (det_gapBlock_swap_one_two D p q r).symm
  have d3 : (gapBlock D ![q, r, p]).det = (gapBlock D ![p, q, r]).det :=
    (det_gapBlock_cycle D p q r).symm
  simp only [twoOneSum, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [d2] at e2
  rw [d3] at e3
  linarith [e1, e2, e3]

/-! ## 4.  The column reading of V -/

/-- **THE COLUMN READING OF V.**  A positive column gives one of its three candidates a positive
determinant. -/
theorem exists_pos_candidate_of_column_pos (D : WeightedDesign 6 3) {a b c x0 x1 x2 : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (henum : ({a, b, c} : Finset (Fin 6))ᶜ = ({x0, x1, x2} : Finset (Fin 6)))
    (hcol : (gapBlock D ![a, b, c]).det < pairCompletionTerm D a b) :
    0 < (gapBlock D ![a, b, x0]).det ∨ 0 < (gapBlock D ![a, b, x1]).det
      ∨ 0 < (gapBlock D ![a, b, x2]).det := by
  have hsum := candidateColumn_eq_three D hab hac hbc h01 h02 h12 henum
  by_contra hcon
  push Not at hcon
  obtain ⟨g0, g1, g2⟩ := hcon
  linarith [hsum, g0, g1, g2]

/-- **THE ARGMAX CEILING ON A COLUMN.**  When the three candidates of a column are each at most
a bound, which is what the argmax hypothesis of V gives with the bound `D_{C1}`, the column is
at most three times that bound. -/
theorem column_le_of_argmax (D : WeightedDesign 6 3) {a b c x0 x1 x2 : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (henum : ({a, b, c} : Finset (Fin 6))ᶜ = ({x0, x1, x2} : Finset (Fin 6))) (bound : ℝ)
    (g0 : (gapBlock D ![a, b, x0]).det ≤ bound) (g1 : (gapBlock D ![a, b, x1]).det ≤ bound)
    (g2 : (gapBlock D ![a, b, x2]).det ≤ bound) :
    pairCompletionTerm D a b - (gapBlock D ![a, b, c]).det ≤ 3 * bound := by
  have hsum := candidateColumn_eq_three D hab hac hbc h01 h02 h12 henum
  linarith [hsum, g0, g1, g2]

/-- **THE ARGMAX CEILING ON A PAIR TERM.**  The same ceiling read on the pair term alone.  At a
pair of `C1ᶜ` the subtracted determinant is `D_{C1ᶜ}`, which is negative in the region of V, so
the pair term is then STRICTLY below three times `D_{C1}`. -/
theorem pairCompletionTerm_le_of_argmax (D : WeightedDesign 6 3) {a b c x0 x1 x2 : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (henum : ({a, b, c} : Finset (Fin 6))ᶜ = ({x0, x1, x2} : Finset (Fin 6))) (bound : ℝ)
    (g0 : (gapBlock D ![a, b, x0]).det ≤ bound) (g1 : (gapBlock D ![a, b, x1]).det ≤ bound)
    (g2 : (gapBlock D ![a, b, x2]).det ≤ bound) :
    pairCompletionTerm D a b ≤ 3 * bound + (gapBlock D ![a, b, c]).det := by
  have h := column_le_of_argmax D hab hac hbc h01 h02 h12 henum bound g0 g1 g2
  linarith [h]

/-! ## 5.  The column criterion inside the shipped triple machinery -/

/-- A sum over a triple, read along its order embedding. -/
theorem sum_over_triple_eq_sum_fin (f : Fin 6 → ℝ) {S : Finset (Fin 6)} (hS : S.card = 3) :
    ∑ z ∈ S, f z = ∑ i : Fin 3, f (S.orderEmbOfFin hS i) := by
  conv_lhs => rw [← image_orderEmbOfFin_eq hS]
  rw [Finset.sum_image (fun a _ b _ h => (S.orderEmbOfFin hS).injective h)]

/-- Three distinct slots of the complement enumerate the complement. -/
theorem compl_enum_image_eq (S : Finset (Fin 6)) (hS : S.card = 3) {x y z : Fin 3}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Finset.image ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
      Sᶜ.orderEmbOfFin (card_compl_three hS) y,
      Sᶜ.orderEmbOfFin (card_compl_three hS) z] Finset.univ = Sᶜ := by
  have hinj : Function.Injective ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
      Sᶜ.orderEmbOfFin (card_compl_three hS) y,
      Sᶜ.orderEmbOfFin (card_compl_three hS) z] := by
    refine injective_vecCons_three ?_ ?_ ?_
    · exact fun h => hxy ((Sᶜ.orderEmbOfFin (card_compl_three hS)).injective h)
    · exact fun h => hxz ((Sᶜ.orderEmbOfFin (card_compl_three hS)).injective h)
    · exact fun h => hyz ((Sᶜ.orderEmbOfFin (card_compl_three hS)).injective h)
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨k, rfl⟩ := hw
    fin_cases k <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      exact Finset.orderEmbOfFin_mem _ _ _
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      card_compl_three hS]

/-- The determinant of the complement along three distinct slots of its enumeration. -/
theorem det_gapBlock_compl_enum (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3)
    {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
      Sᶜ.orderEmbOfFin (card_compl_three hS) y,
      Sᶜ.orderEmbOfFin (card_compl_three hS) z]).det = uniformTripleDet D Sᶜ := by
  have hinj : Function.Injective ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
      Sᶜ.orderEmbOfFin (card_compl_three hS) y,
      Sᶜ.orderEmbOfFin (card_compl_three hS) z] := by
    refine injective_vecCons_three ?_ ?_ ?_
    · exact fun h => hxy ((Sᶜ.orderEmbOfFin (card_compl_three hS)).injective h)
    · exact fun h => hxz ((Sᶜ.orderEmbOfFin (card_compl_three hS)).injective h)
    · exact fun h => hyz ((Sᶜ.orderEmbOfFin (card_compl_three hS)).injective h)
  rw [← uniformTripleDet_image_eq_det_gapBlock D hinj, compl_enum_image_eq S hS hxy hxz hyz]

/-- **A POSITIVE COLUMN GIVES V.**  If the three candidates through one pair of `C1ᶜ` have a
positive total, some triple other than `C1` has a positive determinant. -/
theorem exists_ne_of_column_pos (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3)
    {x y : Fin 3} (hxy : x ≠ y)
    (hcol : 0 < ∑ i : Fin 3, (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
        Sᶜ.orderEmbOfFin (card_compl_three hS) y, S.orderEmbOfFin hS i]).det) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ 0 < uniformTripleDet D T := by
  have hzero : ∑ _i : Fin 3, (0 : ℝ)
      < ∑ i : Fin 3, (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
        Sᶜ.orderEmbOfFin (card_compl_three hS) y, S.orderEmbOfFin hS i]).det := by
    simpa using hcol
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hzero
  refine ⟨_, mem_uniformTriples.mpr ?_, candidate_image_ne hS x y i, ?_⟩
  · rw [Finset.card_image_of_injective _ (candidate_injective hS i hxy), Finset.card_univ,
      Fintype.card_fin]
  · rw [uniformTripleDet_image_eq_det_gapBlock D (candidate_injective hS i hxy)]
    exact hi

/-- The column of the grid at a pair of `C1ᶜ`, read along the order embeddings. -/
theorem column_sum_eq_pairCompletionTerm_sub (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ i : Fin 3, (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
        Sᶜ.orderEmbOfFin (card_compl_three hS) y, S.orderEmbOfFin hS i]).det
      = pairCompletionTerm D (Sᶜ.orderEmbOfFin (card_compl_three hS) x)
          (Sᶜ.orderEmbOfFin (card_compl_three hS) y) - uniformTripleDet D Sᶜ := by
  set P := Sᶜ.orderEmbOfFin (card_compl_three hS) with hP
  have hne : ∀ {u v : Fin 3}, u ≠ v → P u ≠ P v := fun huv h => huv (P.injective h)
  have hout : ∀ i : Fin 3, P x ≠ S.orderEmbOfFin hS i := by
    intro i h
    have hx := Finset.orderEmbOfFin_mem Sᶜ (card_compl_three hS) x
    rw [hP] at h
    rw [h] at hx
    exact (Finset.mem_compl.mp hx) (Finset.orderEmbOfFin_mem S hS i)
  have hout' : ∀ i : Fin 3, P y ≠ S.orderEmbOfFin hS i := by
    intro i h
    have hy := Finset.orderEmbOfFin_mem Sᶜ (card_compl_three hS) y
    rw [hP] at h
    rw [h] at hy
    exact (Finset.mem_compl.mp hy) (Finset.orderEmbOfFin_mem S hS i)
  have hcompl : ({P x, P y, P z} : Finset (Fin 6))ᶜ = S := by
    have himg := compl_enum_image_eq S hS hxy hxz hyz
    rw [image_vecCons_three_eq] at himg
    rw [hP, himg, compl_compl]
  have hsum : ∑ i : Fin 3, (gapBlock D ![P x, P y, S.orderEmbOfFin hS i]).det
      = ∑ w ∈ ({P x, P y, P z} : Finset (Fin 6))ᶜ, (gapBlock D ![P x, P y, w]).det := by
    rw [hcompl, sum_over_triple_eq_sum_fin (fun w => (gapBlock D ![P x, P y, w]).det) hS]
  rw [hsum, candidateColumn_eq D (hne hxy) (hne hxz) (hne hyz),
    det_gapBlock_compl_enum D hS hxy hxz hyz]

/-- **THE COLUMN CRITERION FOR V.**  If ONE pair of `C1ᶜ` has a pair completion term above the
determinant of `C1ᶜ`, then some triple other than `C1` has a positive determinant.  In the
region of V the determinant of `C1ᶜ` is negative
(`Gtz.uniformTripleDet_compl_neg_of_det_pos_of_not_dominates`), so a single NONNEGATIVE pair
term already closes V there.  The criterion is finer than the candidate cubic, because the
three columns total the cubic (`Gtz.twoOneSum_eq_columnTotal`) and a positive total forces a
positive column. -/
theorem exists_ne_of_pairCompletionTerm_gt (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hgt : uniformTripleDet D Sᶜ
      < pairCompletionTerm D (Sᶜ.orderEmbOfFin (card_compl_three hS) x)
          (Sᶜ.orderEmbOfFin (card_compl_three hS) y)) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ 0 < uniformTripleDet D T := by
  refine exists_ne_of_column_pos D hS hxy ?_
  rw [column_sum_eq_pairCompletionTerm_sub D hS hxy hxz hyz]
  linarith [hgt]

/-! ## 6.  The two-simplex lemma -/

/-- One of three numbers is at least their average. -/
theorem exists_third_of_sum_three (f : Fin 3 → ℝ) :
    ∃ i : Fin 3, (f 0 + f 1 + f 2) / 3 ≤ f i := by
  by_contra hcon
  push Not at hcon
  linarith [hcon 0, hcon 1, hcon 2]

/-- **THE TWO-SIMPLEX LEMMA.**  If `t` is at least a third of `m` and `x` is at least a third of
one, then `6 t x ≥ t + m x`.  The identity behind it is

    `6 t x - t - m x = (t - m/3)(6 x - 1) + m (x - 1/3)`,

and both products are nonnegative.  This is the whole content of the margin law on the rank-one
envelope of V: the atom of `C1` with the largest share and the atom of `C1ᶜ` with the largest
share make one candidate that clears the envelope level. -/
theorem simplex_pair_nonneg {t x m : ℝ} (hm : 0 ≤ m) (ht : m / 3 ≤ t) (hx : 1 / 3 ≤ x) :
    0 ≤ 6 * t * x - t - m * x := by
  have h1 : 0 ≤ (t - m / 3) * (6 * x - 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ m * (x - 1 / 3) := mul_nonneg hm (by linarith)
  have key : 6 * t * x - t - m * x = (t - m / 3) * (6 * x - 1) + m * (x - 1 / 3) := by ring
  rw [key]
  linarith [h1, h2]

/-- The two-simplex lemma is an equality exactly at the two uniform points. -/
theorem simplex_pair_eq_iff {t x m : ℝ} (hm : 0 < m) (ht : m / 3 ≤ t) (hx : 1 / 3 ≤ x) :
    6 * t * x - t - m * x = 0 ↔ t = m / 3 ∧ x = 1 / 3 := by
  constructor
  · intro h
    have h1 : 0 ≤ (t - m / 3) * (6 * x - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ m * (x - 1 / 3) := mul_nonneg hm.le (by linarith)
    have key : 6 * t * x - t - m * x = (t - m / 3) * (6 * x - 1) + m * (x - 1 / 3) := by ring
    have hx3 : x = 1 / 3 := by nlinarith [h1, h2, key, h]
    refine ⟨?_, hx3⟩
    rw [hx3] at h
    nlinarith [h]
  · rintro ⟨rfl, rfl⟩
    ring

/-- Three distinct slots of `Fin 3` exhaust it. -/
theorem sum_three_perm (f : Fin 3 → ℝ) {r s u : Fin 3} (hrs : r ≠ s) (hru : r ≠ u)
    (hsu : s ≠ u) : f r + f s + f u = f 0 + f 1 + f 2 := by
  fin_cases r <;> fin_cases s <;> fin_cases u <;> simp_all <;> ring

/-! ## 7.  The rank-one envelope of V -/

/-- **THE ENVELOPE CANDIDATE DETERMINANT.**  On the locus where `P[C1]` has rank one the whole
candidate grid is a function of the two share vectors alone.  With `α_i` the lengths of the
three chart rows of `C1` along their common line, `n` a unit vector on the complement,
`m = Σ α_i²` and `c² = 1 - m`, the candidate that takes the atom `i` of `C1` and the pair of
`C1ᶜ` that OMITS the atom `u` has

    `D = (5/6) α_i² (n_u² - 1/6) + (5/36) m (1 - n_u²) - 25/216`.

Every dependence on the frame has collapsed into `α_i²` and `n_u²`.  The proof is one `ring`
identity modulo `c² = 1 - m` and `n_r² + n_s² + n_u² = 1`. -/
theorem envelope_candidate_det (D : WeightedDesign 6 3) (lab1 lab2 : Fin 3 → Fin 6)
    (a n : Fin 3 → ℝ) (c m : ℝ)
    (hdiag1 : ∀ i, uniformGap D (lab1 i) (lab1 i) = a i ^ 2 - 1 / 6)
    (hcross : ∀ i r, uniformGap D (lab1 i) (lab2 r) = c * a i * n r)
    (hdiag2 : ∀ r, uniformGap D (lab2 r) (lab2 r) = 5 / 6 - m * n r ^ 2)
    (hoff2 : ∀ r s, r ≠ s → uniformGap D (lab2 r) (lab2 s) = -(m * n r * n s))
    (hc : c ^ 2 = 1 - m) (i r s u : Fin 3) (hrs : r ≠ s)
    (hn3 : n r ^ 2 + n s ^ 2 + n u ^ 2 = 1) :
    (gapBlock D ![lab1 i, lab2 r, lab2 s]).det
      = 5 / 6 * a i ^ 2 * (n u ^ 2 - 1 / 6) + 5 / 36 * m * (1 - n u ^ 2) - 25 / 216 := by
  have e10 : uniformGap D (lab2 r) (lab1 i) = c * a i * n r := by
    rw [uniformGap_apply_symm D (lab2 r) (lab1 i)]; exact hcross i r
  have e20 : uniformGap D (lab2 s) (lab1 i) = c * a i * n s := by
    rw [uniformGap_apply_symm D (lab2 s) (lab1 i)]; exact hcross i s
  have e21 : uniformGap D (lab2 s) (lab2 r) = -(m * n s * n r) := hoff2 s r (Ne.symm hrs)
  simp only [gapBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hdiag1 i, hcross i r, hcross i s, hdiag2 r, hdiag2 s, hoff2 r s hrs, e10, e20, e21]
  linear_combination (-(5 / 6) * a i ^ 2 * (1 - n u ^ 2)) * hc
    + (-((5 / 6) * m * (a i ^ 2 - 1 / 6) + (5 / 6) * c ^ 2 * a i ^ 2)) * hn3

/-- **THE ENVELOPE CANDIDATE ABOVE THE LEVEL.**  Subtracting the envelope level
`L(m) = (5/36)(m - 5/6)` from a candidate leaves `(5/36)(6 t x - t - m x)` with `t = α_i²` and
`x = n_u²`.  So the margin law on the envelope IS the two-simplex lemma. -/
theorem envelope_candidate_sub_level (D : WeightedDesign 6 3) (lab1 lab2 : Fin 3 → Fin 6)
    (a n : Fin 3 → ℝ) (c m : ℝ)
    (hdiag1 : ∀ i, uniformGap D (lab1 i) (lab1 i) = a i ^ 2 - 1 / 6)
    (hcross : ∀ i r, uniformGap D (lab1 i) (lab2 r) = c * a i * n r)
    (hdiag2 : ∀ r, uniformGap D (lab2 r) (lab2 r) = 5 / 6 - m * n r ^ 2)
    (hoff2 : ∀ r s, r ≠ s → uniformGap D (lab2 r) (lab2 s) = -(m * n r * n s))
    (hc : c ^ 2 = 1 - m) (i r s u : Fin 3) (hrs : r ≠ s)
    (hn3 : n r ^ 2 + n s ^ 2 + n u ^ 2 = 1) :
    (gapBlock D ![lab1 i, lab2 r, lab2 s]).det - 5 / 36 * (m - 5 / 6)
      = 5 / 36 * (6 * a i ^ 2 * n u ^ 2 - a i ^ 2 - m * n u ^ 2) := by
  rw [envelope_candidate_det D lab1 lab2 a n c m hdiag1 hcross hdiag2 hoff2 hc i r s u hrs hn3]
  ring

/-- **THE MARGIN LAW ON THE ENVELOPE.**  At every rank-one chart of `C1` some candidate clears
the envelope level `(5/36)(μ_3 - 5/6)`.  The witness is the atom of `C1` with the largest share
together with the pair of `C1ᶜ` that omits the atom of largest share.  This is the exact
extremal locus of `Gtz.UniformSecondDeterminantPositive` and the bound is SHARP there. -/
theorem exists_candidate_ge_envelope_level (D : WeightedDesign 6 3) (lab1 lab2 : Fin 3 → Fin 6)
    (a n : Fin 3 → ℝ) (c m : ℝ)
    (hdiag1 : ∀ i, uniformGap D (lab1 i) (lab1 i) = a i ^ 2 - 1 / 6)
    (hcross : ∀ i r, uniformGap D (lab1 i) (lab2 r) = c * a i * n r)
    (hdiag2 : ∀ r, uniformGap D (lab2 r) (lab2 r) = 5 / 6 - m * n r ^ 2)
    (hoff2 : ∀ r s, r ≠ s → uniformGap D (lab2 r) (lab2 s) = -(m * n r * n s))
    (hc : c ^ 2 = 1 - m) (hm : 0 ≤ m)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) (hsumn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∃ i u : Fin 3, ∀ r s : Fin 3, r ≠ s → r ≠ u → s ≠ u →
      5 / 36 * (m - 5 / 6) ≤ (gapBlock D ![lab1 i, lab2 r, lab2 s]).det := by
  obtain ⟨i, hi⟩ := exists_third_of_sum_three (fun k => a k ^ 2)
  obtain ⟨u, hu⟩ := exists_third_of_sum_three (fun k => n k ^ 2)
  refine ⟨i, u, fun r s hrs hru hsu => ?_⟩
  have hn3 : n r ^ 2 + n s ^ 2 + n u ^ 2 = 1 := by
    rw [sum_three_perm (fun k => n k ^ 2) hrs hru hsu]; exact hsumn
  have hti : m / 3 ≤ a i ^ 2 := by
    have hthis := hi
    rw [hsuma] at hthis
    exact hthis
  have hxu : 1 / 3 ≤ n u ^ 2 := by
    have hthis := hu
    rw [hsumn] at hthis
    linarith [hthis]
  have hkey := simplex_pair_nonneg hm hti hxu
  have hsub := envelope_candidate_sub_level D lab1 lab2 a n c m hdiag1 hcross hdiag2 hoff2 hc
    i r s u hrs hn3
  nlinarith [hsub, hkey]

/-- **THE EQUALITY CASE.**  At the uniform shares `α_i² = m/3` and `n_u² = 1/3` every one of the
nine candidates equals the envelope level exactly.  That point is the collinear family of
`Gtz/Reduction/CollinearTieFamily.lean`, whose nine candidates are `(30 σ - 25)/216` in the gap
units of that file, and `(5/36)(σ - 5/6)` is the same number. -/
theorem envelope_candidate_eq_level_of_uniform (D : WeightedDesign 6 3)
    (lab1 lab2 : Fin 3 → Fin 6) (a n : Fin 3 → ℝ) (c m : ℝ)
    (hdiag1 : ∀ i, uniformGap D (lab1 i) (lab1 i) = a i ^ 2 - 1 / 6)
    (hcross : ∀ i r, uniformGap D (lab1 i) (lab2 r) = c * a i * n r)
    (hdiag2 : ∀ r, uniformGap D (lab2 r) (lab2 r) = 5 / 6 - m * n r ^ 2)
    (hoff2 : ∀ r s, r ≠ s → uniformGap D (lab2 r) (lab2 s) = -(m * n r * n s))
    (hc : c ^ 2 = 1 - m) (huniforma : ∀ i, a i ^ 2 = m / 3) (huniformn : ∀ r, n r ^ 2 = 1 / 3)
    (i r s : Fin 3) (hrs : r ≠ s) :
    (gapBlock D ![lab1 i, lab2 r, lab2 s]).det = 5 / 36 * (m - 5 / 6) := by
  have hn3 : n r ^ 2 + n s ^ 2 + n r ^ 2 = 1 := by
    rw [huniformn r, huniformn s]; ring
  have hsub := envelope_candidate_sub_level D lab1 lab2 a n c m hdiag1 hcross hdiag2 hoff2 hc
    i r s r hrs hn3
  rw [huniforma i, huniformn r] at hsub
  linarith [hsub]

/-- **THE CANDIDATE CUBIC ON THE ENVELOPE.**  The nine candidates of a rank-one chart of `C1`
total `(5/4)(m - 5/6)`, so their AVERAGE is the envelope level exactly, at every frame.

This is the structural fact that moves the open problem.  The landed
`Gtz.exists_ne_of_candidate_cubic_pos` closes V wherever the candidate cubic is positive, and on
the whole rank-one envelope the cubic is `(5/4)(μ_3 - 5/6)`, which is POSITIVE on the strip
`5/6 < μ_3 ≤ 73/78`.  So the extremal of the margin is NOT the obstruction to V: the cubic
already covers it, and the open set of V lies strictly off the envelope. -/
theorem envelope_candidate_total (D : WeightedDesign 6 3) (lab1 lab2 : Fin 3 → Fin 6)
    (a n : Fin 3 → ℝ) (c m : ℝ)
    (hdiag1 : ∀ i, uniformGap D (lab1 i) (lab1 i) = a i ^ 2 - 1 / 6)
    (hcross : ∀ i r, uniformGap D (lab1 i) (lab2 r) = c * a i * n r)
    (hdiag2 : ∀ r, uniformGap D (lab2 r) (lab2 r) = 5 / 6 - m * n r ^ 2)
    (hoff2 : ∀ r s, r ≠ s → uniformGap D (lab2 r) (lab2 s) = -(m * n r * n s))
    (hc : c ^ 2 = 1 - m)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) (hsumn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∑ i : Fin 3, ((gapBlock D ![lab1 i, lab2 1, lab2 2]).det
        + (gapBlock D ![lab1 i, lab2 0, lab2 2]).det
        + (gapBlock D ![lab1 i, lab2 0, lab2 1]).det)
      = 5 / 4 * (m - 5 / 6) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hA : n 1 ^ 2 + n 2 ^ 2 + n 0 ^ 2 = 1 := by linarith [hsumn]
  have hB : n 0 ^ 2 + n 2 ^ 2 + n 1 ^ 2 = 1 := by linarith [hsumn]
  have hC : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := hsumn
  have key : ∀ i : Fin 3, (gapBlock D ![lab1 i, lab2 1, lab2 2]).det
      + (gapBlock D ![lab1 i, lab2 0, lab2 2]).det
      + (gapBlock D ![lab1 i, lab2 0, lab2 1]).det
      = 5 / 6 * a i ^ 2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 - 1 / 2)
        + 5 / 36 * m * (3 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) - 75 / 216 := by
    intro i
    rw [envelope_candidate_det D lab1 lab2 a n c m hdiag1 hcross hdiag2 hoff2 hc i 1 2 0 h12 hA,
      envelope_candidate_det D lab1 lab2 a n c m hdiag1 hcross hdiag2 hoff2 hc i 0 2 1 h02 hB,
      envelope_candidate_det D lab1 lab2 a n c m hdiag1 hcross hdiag2 hoff2 hc i 0 1 2 h01 hC]
    ring
  rw [Fin.sum_univ_three, key 0, key 1, key 2, hsumn]
  linarith [hsuma]

/-- **THE COMPLEMENT DETERMINANT ON THE ENVELOPE.**  The gap block of `C1ᶜ` is
`(5/6) 1 - m n nᵀ` with `n` a unit vector, so its determinant is `(25/36)(5/6 - m)`, negative
exactly when `m > 5/6`, which is the failure of `C1ᶜ` to dominate. -/
theorem envelope_det_compl (D : WeightedDesign 6 3) (lab2 : Fin 3 → Fin 6) (n : Fin 3 → ℝ)
    (m : ℝ)
    (hdiag2 : ∀ r, uniformGap D (lab2 r) (lab2 r) = 5 / 6 - m * n r ^ 2)
    (hoff2 : ∀ r s, r ≠ s → uniformGap D (lab2 r) (lab2 s) = -(m * n r * n s))
    (hsumn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    (gapBlock D ![lab2 0, lab2 1, lab2 2]).det = 25 / 36 * (5 / 6 - m) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [gapBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hdiag2 0, hdiag2 1, hdiag2 2, hoff2 0 1 h01, hoff2 0 2 h02, hoff2 1 2 h12,
    hoff2 1 0 (Ne.symm h01), hoff2 2 0 (Ne.symm h02), hoff2 2 1 (Ne.symm h12)]
  linear_combination (-(25 / 36) * m) * hsumn

/-- **THE TOP DETERMINANT ON THE ENVELOPE.**  With the three chart rows of `C1` on one line the
gap block of `C1` is the rank-one dyad `α αᵀ` shifted by `-1/6`, so its determinant is
`(6 m - 1)/216`.  It is positive exactly when `m > 1/6`, and it is the value `D_{C1}` that the
argmax hypothesis of V compares against. -/
theorem envelope_det_top (D : WeightedDesign 6 3) (lab1 : Fin 3 → Fin 6) (a : Fin 3 → ℝ) (m : ℝ)
    (hdiag1 : ∀ i, uniformGap D (lab1 i) (lab1 i) = a i ^ 2 - 1 / 6)
    (hoff1 : ∀ i j, i ≠ j → uniformGap D (lab1 i) (lab1 j) = a i * a j)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) :
    (gapBlock D ![lab1 0, lab1 1, lab1 2]).det = (6 * m - 1) / 216 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [gapBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hdiag1 0, hdiag1 1, hdiag1 2, hoff1 0 1 h01, hoff1 0 2 h02, hoff1 1 2 h12,
    hoff1 1 0 (Ne.symm h01), hoff1 2 0 (Ne.symm h02), hoff1 2 1 (Ne.symm h12)]
  linear_combination (1 / 36 : ℝ) * hsuma

/-! ## 8.  The pair terms of a triple, and V on the envelope -/

/-- **THE THREE PAIR TERMS OF A TRIPLE.**  They total `(2/3) e_2 - (5/18) tr` of the gap block
of the triple.  With `Gtz.twoOneSum_eq_columnTotal` and the landed `Gtz.twoOneSum_eq_cubic` this
closes the square: the nine candidates total the three pair terms minus three times the
complement determinant, and the three pair terms are the two remaining invariants. -/
theorem pairCompletionTerm_total (D : WeightedDesign 6 3) (p q r : Fin 6) :
    pairCompletionTerm D p q + pairCompletionTerm D p r + pairCompletionTerm D q r
      = 2 / 3 * secondInvariantOfThree (gapBlock D ![p, q, r])
        - 5 / 18 * (gapBlock D ![p, q, r]).trace := by
  have hqp := uniformGap_apply_symm D q p
  have hrp := uniformGap_apply_symm D r p
  have hrq := uniformGap_apply_symm D r q
  simp only [pairCompletionTerm, secondInvariantOfThree, gapBlock, Matrix.trace_fin_three,
    Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hqp, hrp, hrq]
  ring

/-- A positive candidate determinant, read off the enumeration that puts the atom of `S` last,
gives a triple away from `S` with a positive determinant. -/
private theorem envelope_witness (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3)
    {r s : Fin 3} (hrs : r ≠ s) (i : Fin 3)
    (hpos : 0 < (gapBlock D ![S.orderEmbOfFin hS i,
      Sᶜ.orderEmbOfFin (card_compl_three hS) r,
      Sᶜ.orderEmbOfFin (card_compl_three hS) s]).det) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ 0 < uniformTripleDet D T := by
  rw [det_gapBlock_cycle D (S.orderEmbOfFin hS i) (Sᶜ.orderEmbOfFin (card_compl_three hS) r)
    (Sᶜ.orderEmbOfFin (card_compl_three hS) s)] at hpos
  refine ⟨_, mem_uniformTriples.mpr ?_, candidate_image_ne hS r s i, ?_⟩
  · rw [Finset.card_image_of_injective _ (candidate_injective hS i hrs), Finset.card_univ,
      Fintype.card_fin]
  · rw [uniformTripleDet_image_eq_det_gapBlock D (candidate_injective hS i hrs)]
    exact hpos

/-- **V ON THE RANK-ONE ENVELOPE, UNCONDITIONALLY.**  At a uniform design whose block `P[C1]`
has rank one, with `m = tr P[C1]` above `5/6`, some triple other than `C1` has a positive
determinant.  No argmax hypothesis is used.

The hypothesis `5/6 < m` is exactly the failure of `C1ᶜ` to dominate, which is one of the
hypotheses of `Gtz.UniformSecondDeterminantPositive`.  The rank-one locus is the measured
extremal of V: the adversary of the SD5 record drives the largest determinant away from `C1`
down to `(5/36)(μ_3 - 5/6)` and that floor is attained only here.  So this theorem closes V on
its own extremal locus, with the sharp constant. -/
theorem envelope_exists_ne_of_level_gt (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) (a n : Fin 3 → ℝ) (c m : ℝ)
    (hdiag1 : ∀ i, uniformGap D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS i) = a i ^ 2 - 1 / 6)
    (hcross : ∀ i r, uniformGap D (S.orderEmbOfFin hS i)
      (Sᶜ.orderEmbOfFin (card_compl_three hS) r) = c * a i * n r)
    (hdiag2 : ∀ r, uniformGap D (Sᶜ.orderEmbOfFin (card_compl_three hS) r)
      (Sᶜ.orderEmbOfFin (card_compl_three hS) r) = 5 / 6 - m * n r ^ 2)
    (hoff2 : ∀ r s, r ≠ s → uniformGap D (Sᶜ.orderEmbOfFin (card_compl_three hS) r)
      (Sᶜ.orderEmbOfFin (card_compl_three hS) s) = -(m * n r * n s))
    (hc : c ^ 2 = 1 - m) (hgt : 5 / 6 < m)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) (hsumn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ 0 < uniformTripleDet D T := by
  have hm : (0 : ℝ) ≤ m := by linarith
  obtain ⟨i, u, hiu⟩ := exists_candidate_ge_envelope_level D (S.orderEmbOfFin hS)
    (Sᶜ.orderEmbOfFin (card_compl_three hS)) a n c m hdiag1 hcross hdiag2 hoff2 hc hm hsuma hsumn
  have hL : (0 : ℝ) < 5 / 36 * (m - 5 / 6) := by linarith
  fin_cases u
  · exact envelope_witness D hS (show (1 : Fin 3) ≠ 2 by decide) i
      (by linarith [hiu 1 2 (by decide) (by decide) (by decide)])
  · exact envelope_witness D hS (show (0 : Fin 3) ≠ 2 by decide) i
      (by linarith [hiu 0 2 (by decide) (by decide) (by decide)])
  · exact envelope_witness D hS (show (0 : Fin 3) ≠ 1 by decide) i
      (by linarith [hiu 0 1 (by decide) (by decide) (by decide)])

/-! ## 9.  The rank-one chart of `C1` forces the cross block to be a dyad -/

/-- Three squares that total zero are each zero. -/
theorem sq_add_sq_add_sq_eq_zero {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : x ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg y, sq_nonneg z]) (sq_nonneg x)
  have hy : y ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg x, sq_nonneg z]) (sq_nonneg y)
  have hz : z ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg x, sq_nonneg y]) (sq_nonneg z)
  exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩

/-- A positive total of three squares has a nonzero entry. -/
theorem exists_ne_zero_of_sum_sq_pos {a : Fin 3 → ℝ} {m : ℝ} (hm : 0 < m)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) : ∃ i : Fin 3, a i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h3 : m = 0 := by rw [← hsuma, hcon 0, hcon 1, hcon 2]; norm_num
  linarith [hm, h3]

/-- **THE CROSS GRAM OF A RANK-ONE CHART.**  If the chart of `C1` is the dyad `a aᵀ`, the Gram
matrix of the three cross rows is `(1 - m) a aᵀ` with `m = Σ a_i²`.  The proof is one entry of
`P P = P` split along the two triples. -/
theorem rankOne_cross_gram (D : WeightedDesign 6 3) (lab1 lab2 : Fin 3 → Fin 6) (a : Fin 3 → ℝ)
    (m : ℝ)
    (hsplit : ∀ f : Fin 6 → ℝ, ∑ y, f y = ∑ i : Fin 3, f (lab1 i) + ∑ r : Fin 3, f (lab2 r))
    (hrank1 : ∀ i j, projectionOfDesign D (lab1 i) (lab1 j) = a i * a j)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) (i j : Fin 3) :
    projectionOfDesign D (lab1 i) (lab2 0) * projectionOfDesign D (lab1 j) (lab2 0)
      + projectionOfDesign D (lab1 i) (lab2 1) * projectionOfDesign D (lab1 j) (lab2 1)
      + projectionOfDesign D (lab1 i) (lab2 2) * projectionOfDesign D (lab1 j) (lab2 2)
      = (1 - m) * (a i * a j) := by
  have hmul := congrFun (congrFun (projectionOfDesign_mul_self D) (lab1 i)) (lab1 j)
  rw [Matrix.mul_apply, hsplit] at hmul
  have hsym : ∀ r : Fin 3, projectionOfDesign D (lab2 r) (lab1 j)
      = projectionOfDesign D (lab1 j) (lab2 r) :=
    fun r => projectionOfDesign_symm D (lab1 j) (lab2 r)
  simp only [hsym, hrank1, Fin.sum_univ_three] at hmul
  linear_combination hmul - (a i * a j) * hsuma

/-- **THE RANK-ONE NORMAL FORM OF THE CROSS BLOCK.**  If the chart of `C1` is the dyad `a aᵀ`
and `m = Σ a_i²` is positive, then the cross block is the dyad `a γᵀ` for a vector `γ` on `C1ᶜ`
with `Σ γ_r² = 1 - m`.  So the whole cross structure of the envelope of V is forced by the rank
of `P[C1]` alone, and the normal form of section 7 is not an extra hypothesis but a consequence.

This is the precise sense in which a proof of V on its extremal locus CONSUMES THE RANK of
`K[C1]`: the rank-one condition is what collapses the nine cross entries onto six numbers. -/
theorem rankOne_cross_dyad (D : WeightedDesign 6 3) (lab1 lab2 : Fin 3 → Fin 6) (a : Fin 3 → ℝ)
    (m : ℝ) (hmpos : 0 < m)
    (hsplit : ∀ f : Fin 6 → ℝ, ∑ y, f y = ∑ i : Fin 3, f (lab1 i) + ∑ r : Fin 3, f (lab2 r))
    (hrank1 : ∀ i j, projectionOfDesign D (lab1 i) (lab1 j) = a i * a j)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) :
    ∃ g : Fin 3 → ℝ, (∀ i r, projectionOfDesign D (lab1 i) (lab2 r) = a i * g r)
      ∧ g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 = 1 - m := by
  obtain ⟨i0, hi0⟩ := exists_ne_zero_of_sum_sq_pos hmpos hsuma
  refine ⟨fun r => projectionOfDesign D (lab1 i0) (lab2 r) / a i0, fun i r => ?_, ?_⟩
  · have e1 := rankOne_cross_gram D lab1 lab2 a m hsplit hrank1 hsuma i i
    have e2 := rankOne_cross_gram D lab1 lab2 a m hsplit hrank1 hsuma i i0
    have e3 := rankOne_cross_gram D lab1 lab2 a m hsplit hrank1 hsuma i0 i0
    have hzero : (a i0 * projectionOfDesign D (lab1 i) (lab2 0)
          - a i * projectionOfDesign D (lab1 i0) (lab2 0)) ^ 2
        + (a i0 * projectionOfDesign D (lab1 i) (lab2 1)
          - a i * projectionOfDesign D (lab1 i0) (lab2 1)) ^ 2
        + (a i0 * projectionOfDesign D (lab1 i) (lab2 2)
          - a i * projectionOfDesign D (lab1 i0) (lab2 2)) ^ 2 = 0 := by
      linear_combination (a i0) ^ 2 * e1 - 2 * (a i0) * (a i) * e2 + (a i) ^ 2 * e3
    obtain ⟨h0, h1, h2⟩ := sq_add_sq_add_sq_eq_zero hzero
    have hr : a i0 * projectionOfDesign D (lab1 i) (lab2 r)
        - a i * projectionOfDesign D (lab1 i0) (lab2 r) = 0 := by
      fin_cases r
      · exact h0
      · exact h1
      · exact h2
    field_simp
    linarith [hr]
  · have e3 := rankOne_cross_gram D lab1 lab2 a m hsplit hrank1 hsuma i0 i0
    have hsq : (a i0) ^ 2 ≠ 0 := pow_ne_zero 2 hi0
    have hexp : (projectionOfDesign D (lab1 i0) (lab2 0) / a i0) ^ 2
        + (projectionOfDesign D (lab1 i0) (lab2 1) / a i0) ^ 2
        + (projectionOfDesign D (lab1 i0) (lab2 2) / a i0) ^ 2
        = (projectionOfDesign D (lab1 i0) (lab2 0)
              * projectionOfDesign D (lab1 i0) (lab2 0)
            + projectionOfDesign D (lab1 i0) (lab2 1)
              * projectionOfDesign D (lab1 i0) (lab2 1)
            + projectionOfDesign D (lab1 i0) (lab2 2)
              * projectionOfDesign D (lab1 i0) (lab2 2)) / (a i0) ^ 2 := by
      field_simp
      try ring
    rw [hexp, e3, div_eq_iff hsq]
    ring

end Gtz
