import Gtz.Reduction.UniformTopTwoChain

/-!
# The rows of the candidate grid of a uniform `(6,3)` design

At a uniform `(6,3)` design fix a triple `C1`.  The twenty triples split into four families:
`C1`, its complement `C1ᶜ`, the nine triples meeting `C1` in two atoms, and the nine
CANDIDATES, the triples meeting `C1` in exactly one atom.  The nine candidates form a
`3 x 3` GRID: a candidate is one atom of `C1` together with one pair of `C1ᶜ`.  The landed
`Gtz.twoOneSum_compl_eq_cubic` gives the TOTAL of that grid as a cubic in the invariants of
`K[C1]`, so the total is blind to the frame.  This file reads the grid one ROW at a time.

## The row identity

`Gtz.det_triple_sum_over_pairs`.  For every label `x` and every three labels `p, q, r`, with
`N = K[{p,q,r}]` the gap block of the three and `w = (K_xp, K_xq, K_xr)` the cross row,

    `Σ_{pairs of {p,q,r}} det K[{x} ∪ pair] = K_xx e_2(N) - wᵀ (tr(N) 1 - N) w`.

The three determinants on the left are one ROW of the grid when `{p,q,r}` is `C1ᶜ` and `x` runs
through `C1`.  The identity is a RING IDENTITY in the entries of the gap: it uses the symmetry
of `K` and nothing else, no idempotence, no trace, no weight and no distinctness of the labels.
`Gtz.coTraceRowForm_eq_quadForm` writes the subtracted term as the quadratic form of the
co-trace matrix `tr(N) 1 - N` at the cross row, and
`Gtz.row_le_of_coTrace_quadForm_nonneg` turns that into the bound `row ≤ K_xx e_2(N)` whenever
the co-trace form is nonnegative at the cross row.

The COLUMN identity, the four-completion sum of a pair, is the sibling
`Gtz.sum_compl_det_gapBlock` of `Gtz/Reduction/UniformTwoLowBricks.lean`, and this file does
not restate it.  The two identities are the two ways to read the same nine numbers.

## What the rows give

`Gtz.twoOneSum_eq_rowTotal` adds the three rows and recovers the nine candidate determinants,
so with `Gtz.twoOneSum_compl_eq_cubic` the three row values total the landed cubic
(`Gtz.rowTotal_eq_cubic`).  Each row alone reads the frame, and only the total is spectral.

`Gtz.exists_pos_candidate_of_row_pos` is the row reading of V
(`Gtz.UniformSecondDeterminantPositive`): a positive row delivers a positive determinant away
from `C1` at once.  `Gtz.row_bound_of_argmax` is the price of the argmax hypothesis: when `C1`
is an argmax of the determinant, every row is at most three times `D_{C1}`.

## Why the file exists

Fork SG3 measured the candidate cubic on the strip `5/6 < μ_3(C1) ≤ 73/78` that
`Gtz.uniformSecondDeterminant_of_large_eigenvalue` leaves open.  An exact rational design sits
in the strip with every hypothesis of V and a STRICTLY NEGATIVE cubic, so
`Gtz.exists_ne_of_candidate_cubic_pos` cannot close V there and the TOTAL of the grid is the
wrong object.  The rows are the next finest reading, and they are what this file lands.
-/

namespace Gtz

open Matrix

/-! ## 1.  The determinant of a gap block under a permutation of its three labels

A principal submatrix along a permuted enumeration is a conjugate of the original by a
permutation matrix, so its determinant does not move.  These five lemmas are the explicit
`3 x 3` instances, proved by expansion so that no permutation-matrix machinery is needed. -/

/-- Swapping the first two labels of a gap block leaves its determinant unchanged. -/
theorem det_gapBlock_swap_zero_one (D : WeightedDesign 6 3) (a b c : Fin 6) :
    (gapBlock D ![a, b, c]).det = (gapBlock D ![b, a, c]).det := by
  have hab := uniformGap_apply_symm D a b
  have hac := uniformGap_apply_symm D a c
  have hbc := uniformGap_apply_symm D b c
  simp only [gapBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hab, hac, hbc]
  ring

/-- Swapping the last two labels of a gap block leaves its determinant unchanged. -/
theorem det_gapBlock_swap_one_two (D : WeightedDesign 6 3) (a b c : Fin 6) :
    (gapBlock D ![a, b, c]).det = (gapBlock D ![a, c, b]).det := by
  have hab := uniformGap_apply_symm D a b
  have hac := uniformGap_apply_symm D a c
  have hbc := uniformGap_apply_symm D b c
  simp only [gapBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hab, hac, hbc]
  ring

/-- A cyclic shift of the three labels leaves the determinant unchanged. -/
theorem det_gapBlock_cycle (D : WeightedDesign 6 3) (a b c : Fin 6) :
    (gapBlock D ![a, b, c]).det = (gapBlock D ![b, c, a]).det := by
  have hab := uniformGap_apply_symm D a b
  have hac := uniformGap_apply_symm D a c
  have hbc := uniformGap_apply_symm D b c
  simp only [gapBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hab, hac, hbc]
  ring

/-- A gap block with the first label repeated in the last slot is singular. -/
theorem det_gapBlock_repeat_zero_two (D : WeightedDesign 6 3) (a b : Fin 6) :
    (gapBlock D ![a, b, a]).det = 0 := by
  have hab := uniformGap_apply_symm D a b
  simp only [gapBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hab]
  ring

/-- A gap block with the second label repeated in the last slot is singular. -/
theorem det_gapBlock_repeat_one_two (D : WeightedDesign 6 3) (a b : Fin 6) :
    (gapBlock D ![a, b, b]).det = 0 := by
  have hab := uniformGap_apply_symm D a b
  simp only [gapBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hab]
  ring

/-! ## 2.  The cross row of a label against a triple -/

/-- The cross row of a label `x` against three labels, as a vector of three gap entries. -/
noncomputable def crossRow (D : WeightedDesign 6 3) (x p q r : Fin 6) : Fin 3 → ℝ :=
  ![uniformGap D x p, uniformGap D x q, uniformGap D x r]

/-- The squared length of the cross row. -/
noncomputable def crossRowNormSq (D : WeightedDesign 6 3) (x p q r : Fin 6) : ℝ :=
  uniformGap D x p ^ 2 + uniformGap D x q ^ 2 + uniformGap D x r ^ 2

/-- The quadratic form `wᵀ N w` of the gap block of the three labels at the cross row. -/
noncomputable def crossRowForm (D : WeightedDesign 6 3) (x p q r : Fin 6) : ℝ :=
  uniformGap D x p ^ 2 * uniformGap D p p + uniformGap D x q ^ 2 * uniformGap D q q
    + uniformGap D x r ^ 2 * uniformGap D r r
    + 2 * (uniformGap D x p * uniformGap D x q * uniformGap D p q
        + uniformGap D x p * uniformGap D x r * uniformGap D p r
        + uniformGap D x q * uniformGap D x r * uniformGap D q r)

/-- **THE CO-TRACE ROW FORM**, the quantity the row identity subtracts:

    `wᵀ (tr(N) 1 - N) w = (tr N) |w|² - wᵀ N w`. -/
noncomputable def coTraceRowForm (D : WeightedDesign 6 3) (x p q r : Fin 6) : ℝ :=
  (gapBlock D ![p, q, r]).trace * crossRowNormSq D x p q r - crossRowForm D x p q r

/-- The co-trace row form IS the quadratic form of the co-trace matrix `tr(N) 1 - N` at the
cross row.  With this reading the subtracted term of the row identity is nonnegative exactly
when the co-trace matrix is nonnegative along the cross row. -/
theorem coTraceRowForm_eq_quadForm (D : WeightedDesign 6 3) (x p q r : Fin 6) :
    coTraceRowForm D x p q r
      = crossRow D x p q r ⬝ᵥ
          ((((gapBlock D ![p, q, r]).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ))
            - gapBlock D ![p, q, r]) *ᵥ crossRow D x p q r) := by
  have hqp := uniformGap_apply_symm D q p
  have hrp := uniformGap_apply_symm D r p
  have hrq := uniformGap_apply_symm D r q
  simp only [coTraceRowForm, crossRowForm, crossRowNormSq, crossRow, gapBlock,
    Matrix.trace_fin_three, dotProduct, Matrix.mulVec, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul, hqp, hrp, hrq]
  norm_num [Fin.ext_iff]
  try ring

/-! ## 3.  The row identity -/

/-- **THE ROW IDENTITY.**  The three triples built from a label `x` and a pair of `{p,q,r}`
have determinants that sum to

    `K_xx e_2(N) - wᵀ (tr(N) 1 - N) w`,

with `N = K[{p,q,r}]` the gap block of the three labels and `w` the cross row of `x` against
them.  Only the symmetry of the gap is used, so this is a ring identity in the entries: it
holds at every weight, at every rank-three projector, and with no distinctness hypothesis on
the four labels. -/
theorem det_triple_sum_over_pairs (D : WeightedDesign 6 3) (x p q r : Fin 6) :
    (gapBlock D ![x, p, q]).det + (gapBlock D ![x, p, r]).det + (gapBlock D ![x, q, r]).det
      = uniformGap D x x * secondInvariantOfThree (gapBlock D ![p, q, r])
        - coTraceRowForm D x p q r := by
  have hpx := uniformGap_apply_symm D p x
  have hqx := uniformGap_apply_symm D q x
  have hrx := uniformGap_apply_symm D r x
  have hqp := uniformGap_apply_symm D q p
  have hrp := uniformGap_apply_symm D r p
  have hrq := uniformGap_apply_symm D r q
  simp only [gapBlock, coTraceRowForm, crossRowForm, crossRowNormSq, Matrix.det_fin_three,
    Matrix.trace_fin_three, secondInvariantOfThree, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hpx, hqx, hrx,
    hqp, hrp, hrq]
  ring

/-- **THE ROW CEILING.**  When the co-trace matrix is nonnegative along the cross row, the row
of the grid at `x` is at most `K_xx e_2(N)`.  In the region of V the co-trace matrix of
`K[C1ᶜ]` is positive definite, because its eigenvalues are the pair sums of the spectrum of
`K[C1ᶜ]` and every such pair sum is positive there, so the ceiling binds at every row and the
whole weight of V rests on the single product `K_xx e_2(K[C1ᶜ])`. -/
theorem row_le_of_coTrace_quadForm_nonneg (D : WeightedDesign 6 3) (x p q r : Fin 6)
    (hpsd : 0 ≤ crossRow D x p q r ⬝ᵥ
      ((((gapBlock D ![p, q, r]).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        - gapBlock D ![p, q, r]) *ᵥ crossRow D x p q r)) :
    (gapBlock D ![x, p, q]).det + (gapBlock D ![x, p, r]).det + (gapBlock D ![x, q, r]).det
      ≤ uniformGap D x x * secondInvariantOfThree (gapBlock D ![p, q, r]) := by
  have hid := det_triple_sum_over_pairs D x p q r
  rw [coTraceRowForm_eq_quadForm D x p q r] at hid
  linarith [hid, hpsd]

/-! ## 4.  The three rows total the candidate cubic -/

/-- The six labels of a permutation exhaust a sum over the label set. -/
theorem sum_perm_six (σ : Equiv.Perm (Fin 6)) (f : Fin 6 → ℝ) :
    ∑ x : Fin 6, f x = f (σ 0) + f (σ 1) + f (σ 2) + f (σ 3) + f (σ 4) + f (σ 5) := by
  rw [← Equiv.sum_comp σ f, Fin.sum_univ_six]

/-- **THE THREE ROWS ARE THE NINE CANDIDATES.**  With `C1 = {σ0, σ1, σ2}` and
`C1ᶜ = {σ3, σ4, σ5}`, the two-one sum of the complement against `C1` is the total of the three
rows of the grid. -/
theorem twoOneSum_eq_rowTotal (D : WeightedDesign 6 3) (σ : Equiv.Perm (Fin 6)) :
    twoOneSum D ![σ 3, σ 4, σ 5] ![σ 0, σ 1, σ 2]
      = (uniformGap D (σ 0) (σ 0) * secondInvariantOfThree (gapBlock D ![σ 3, σ 4, σ 5])
          - coTraceRowForm D (σ 0) (σ 3) (σ 4) (σ 5))
        + (uniformGap D (σ 1) (σ 1) * secondInvariantOfThree (gapBlock D ![σ 3, σ 4, σ 5])
          - coTraceRowForm D (σ 1) (σ 3) (σ 4) (σ 5))
        + (uniformGap D (σ 2) (σ 2) * secondInvariantOfThree (gapBlock D ![σ 3, σ 4, σ 5])
          - coTraceRowForm D (σ 2) (σ 3) (σ 4) (σ 5)) := by
  have hrow : ∀ y : Fin 6,
      (gapBlock D ![σ 3, σ 4, y]).det + (gapBlock D ![σ 3, σ 5, y]).det
          + (gapBlock D ![σ 4, σ 5, y]).det
        = uniformGap D y y * secondInvariantOfThree (gapBlock D ![σ 3, σ 4, σ 5])
          - coTraceRowForm D y (σ 3) (σ 4) (σ 5) := by
    intro y
    have h := det_triple_sum_over_pairs D y (σ 3) (σ 4) (σ 5)
    rw [det_gapBlock_cycle D y (σ 3) (σ 4), det_gapBlock_cycle D y (σ 3) (σ 5),
      det_gapBlock_cycle D y (σ 4) (σ 5)] at h
    exact h
  simp only [twoOneSum, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith [hrow (σ 0), hrow (σ 1), hrow (σ 2)]

/-- **THE ROW TOTAL IS THE LANDED CUBIC.**  Adding the three rows and using the landed
`Gtz.twoOneSum_compl_eq_cubic` at the complement, the three row values total

    `3 det K[C1] - (4/3) e_2(K[C1]) + (13/18) tr K[C1] - 5/9`,

a function of the invariants of `K[C1]` alone.  So each row reads the frame and only the total
is spectral. -/
theorem rowTotal_eq_cubic (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3)
    (σ : Equiv.Perm (Fin 6))
    (hpick : ![σ 3, σ 4, σ 5] = Sᶜ.orderEmbOfFin (card_compl_three hS))
    (hpickc : ![σ 0, σ 1, σ 2] = S.orderEmbOfFin hS) :
    (uniformGap D (σ 0) (σ 0) * secondInvariantOfThree (gapBlock D ![σ 3, σ 4, σ 5])
        - coTraceRowForm D (σ 0) (σ 3) (σ 4) (σ 5))
      + (uniformGap D (σ 1) (σ 1) * secondInvariantOfThree (gapBlock D ![σ 3, σ 4, σ 5])
        - coTraceRowForm D (σ 1) (σ 3) (σ 4) (σ 5))
      + (uniformGap D (σ 2) (σ 2) * secondInvariantOfThree (gapBlock D ![σ 3, σ 4, σ 5])
        - coTraceRowForm D (σ 2) (σ 3) (σ 4) (σ 5))
      = 3 * (gapBlock D (S.orderEmbOfFin hS)).det
        - 4 / 3 * secondInvariantOfThree (gapBlock D (S.orderEmbOfFin hS))
        + 13 / 18 * (gapBlock D (S.orderEmbOfFin hS)).trace - 5 / 9 := by
  rw [← twoOneSum_eq_rowTotal D σ, hpick, hpickc, twoOneSum_compl_eq_cubic D hS]

/-! ## 5.  What a row buys, and what the argmax costs it -/

/-- **THE ROW READING OF V.**  If the row of the grid at an atom `x` of `C1` is positive, then
one of the three candidates through that atom has a positive determinant.  V asks for a
positive determinant away from `C1`, and a single positive row delivers one. -/
theorem exists_pos_candidate_of_row_pos (D : WeightedDesign 6 3) (x p q r : Fin 6)
    (hrow : 0 < uniformGap D x x * secondInvariantOfThree (gapBlock D ![p, q, r])
      - coTraceRowForm D x p q r) :
    0 < (gapBlock D ![x, p, q]).det ∨ 0 < (gapBlock D ![x, p, r]).det
      ∨ 0 < (gapBlock D ![x, q, r]).det := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  have hid := det_triple_sum_over_pairs D x p q r
  linarith [hid, h0, h1, h2]

/-- **THE ARGMAX CEILING ON A ROW.**  When the three candidates through an atom `x` all have
determinant at most `D_{C1}`, which is what the argmax hypothesis of V gives, the row value at
`x` is at most three times `D_{C1}`.  So the argmax hypothesis is a ceiling on the row, and V
asks for a floor on the largest row. -/
theorem row_bound_of_argmax (D : WeightedDesign 6 3) (x p q r : Fin 6) (bound : ℝ)
    (h0 : (gapBlock D ![x, p, q]).det ≤ bound)
    (h1 : (gapBlock D ![x, p, r]).det ≤ bound)
    (h2 : (gapBlock D ![x, q, r]).det ≤ bound) :
    uniformGap D x x * secondInvariantOfThree (gapBlock D ![p, q, r]) - coTraceRowForm D x p q r
      ≤ 3 * bound := by
  have hid := det_triple_sum_over_pairs D x p q r
  linarith [hid, h0, h1, h2]

/-- **A POSITIVE ROW EXISTS WHEN THE ROW TOTAL IS POSITIVE.**  Three numbers with a positive
sum contain a positive one.  With `Gtz.twoOneSum_eq_rowTotal` this says that a positive
candidate cubic forces a positive row, and with `Gtz.exists_pos_candidate_of_row_pos` a
positive candidate: the row route to the landed
`Gtz.exists_ne_of_candidate_cubic_pos`. -/
theorem exists_row_pos_of_total_pos {r0 r1 r2 : ℝ} (htot : 0 < r0 + r1 + r2) :
    0 < r0 ∨ 0 < r1 ∨ 0 < r2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  linarith [h0, h1, h2]

end Gtz
