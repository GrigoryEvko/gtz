/-
# The two-low bricks of U, and the spectral band that confines its extremal

At the uniform weight `1/6` a `(6,3)` design is a rank-three projector `P` on `ℝ^6` and the gap
of a triple `C` is the block `K[C] = P[C] - (1/6) 1`.  Call `C` **two-low** when its gap
determinant is positive and it does not dominate.  By `Gtz.det_pos_and_not_posSemidef_iff` that
is exactly "two negative eigenvalues and one positive eigenvalue", and the open Prop
`Gtz.UniformTopOneUniqueTwoNegative` (U) of `Gtz/Reduction/UniformTopTwoChain.lean` says that at
a TOP1 failure the argmax is the only two-low triple.

This module lands the bricks of U that need no conjecture, and pins the spectral band.

## The bricks

* **The cap.**  A two-low triple has `D ≤ 5/216`.  The eigenvalues of every gap block lie in
  `[-1/6, 5/6]`, so a two-low block has determinant at most `(1/6)(1/6)(5/6)`.  The bound is
  SHARP: equality forces the spectrum `(-1/6, -1/6, 5/6)`, that is `P[C]` of rank one and trace
  one, three mutually parallel atoms whose shares sum to one.
* **The four-completion sum.**  For every pair `{a, b}` of every uniform design,

      `∑_{x ∉ {a,b}} det K[{a,b,x}] = (2/3) det K[{a,b}] - (5/36) tr K[{a,b}]`.

  The sum of the four completions of a pair is a function of the pair's own `2 x 2` gap block
  ALONE.  The proof is two lines of the projector: the trace `tr K = 2` fixes the diagonal sum
  of the four completions, and the square law `K K = (2/3) K + (5/36) 1` fixes the three
  quadratic sums.  No eigenvalue and no spectral theorem appears.
* **The wall block form.**  At a parallel pair the gap block of every completion carries the
  eigenvalue `-1/6` on the explicit kernel vector of the pair, and its determinant collapses to

      `det K[{a,b,x}] = -(1/6) [ (s_a + s_b - 1/6)(s_x - 1/6) - (P_ax² + P_bx²) ]`,

  which is `-(1/6) det R_x` with `R_x` the `2 x 2` block of the MERGED five-atom chart at the
  level `1/6`.  Every wall question about U is a `2 x 2` determinant sign.
* **The wall sum and the `7/27` law.**  On the wall the four-completion sum becomes
  `∑_x det K[{a,b,x}] = 7/108 - σ/4` with `σ = s_a + s_b`.  So if ALL FOUR completions of a
  parallel pair are two-low then `σ < 7/27`.  A sharp necessary condition with no search
  inside it.
* **No two disjoint triples are both two-low.**  One line from the landed mirror.

## The band

Fork measurements confine the extremal of U to a narrow spectral band above the landed floor.
`Gtz.exists_eigenvalue_ge_of_det_pos_of_det_compl_le` gives `μ_3(C1) ≥ 21/26 = 0.807692` at a
TOP1 failure whose determinant beats its complement.  The measured second-eigenvalue margin
floor rises linearly with `μ_3`: `0.0270` at `μ_3 = 0.8136`, `0.0587` at `0.83`, `0.1140` at
`0.86`, and `0.17` to `0.33` on the collinear tie family.  So the extremal of U sits in
`μ_3(C1) ∈ [21/26, about 0.83]`, a strip of width `0.023` above the landed floor, exactly
parallel to the strip of width `4/39` that the V fork left.

`Gtz.UniformTopOneUniqueTwoNegativeAboveBand` and
`Gtz.UniformTopOneUniqueTwoNegativeOnStrip` split U at `μ_3 = 83/100`, and
`Gtz.uniformTopOneUniqueTwoNegative_of_band_of_strip` shows that the two give U.

## What is NOT true, with its witness

The clean sufficient condition "if at least two triples are two-low then some dominator has
`D > 5/216`" is FALSE: an adversary reaches `max_{dominators} D = 0.0072326` inside the
two-low region, well below `5/216 = 0.023148`.  The module states the cap and never that
condition.

"At most one two-low triple" is FALSE without the TOP1-failure hypothesis.  The rows
`(1/2,0,0)`, `(-1/2,0,0)`, `(1/2,e,0)`, `(-1/2,e,0)`, `(0,√(1-2e²),0)`, `(0,0,1)` with
`e = √(1/60)` carry FOUR two-low triples while the argmax `{0,4,5}` dominates, with gap block
`diag(1/12, 4/5, 5/6)` and determinant `1/18`.  So the hypothesis of a TOP1 failure is
load-bearing, and every statement here that mentions the two-low count carries it.

The binding case of U is SHARE TWO and not share one: at the measured minimiser the argmax and
the attaining triple share two atoms.  `Gtz.not_dominates_of_inter_card_two` (L1) concludes
NON-DOMINATION, which a two-low triple satisfies too, so L1 does not touch that case.
-/
import Mathlib
import Gtz.Reduction.UniformTopTwoChain

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The two-low predicate -/

/-- A triple is **two-low** when its gap determinant is positive and it does not dominate.  By
`Gtz.det_pos_and_not_posSemidef_iff` that is exactly two negative eigenvalues and one positive
eigenvalue of `K[C]`. -/
def IsTwoLow (D : WeightedDesign 6 3) (C : Finset (Fin 6)) : Prop :=
  0 < uniformTripleDet D C ∧ ¬ Dominates D C

theorem IsTwoLow.det_pos {D : WeightedDesign 6 3} {C : Finset (Fin 6)} (h : IsTwoLow D C) :
    0 < uniformTripleDet D C := h.1

theorem IsTwoLow.not_dominates {D : WeightedDesign 6 3} {C : Finset (Fin 6)}
    (h : IsTwoLow D C) : ¬ Dominates D C := h.2

/-- **The shape of a two-low triple.**  Its gap block has two negative eigenvalues and one
positive eigenvalue. -/
theorem IsTwoLow.eigenvalue_shape {D : WeightedDesign 6 3} (huniform : ∀ c, D.weight c = 1 / 6)
    {C : Finset (Fin 6)} (hC : C.card = 3) (h : IsTwoLow D C) :
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l
      ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i < 0
      ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues j < 0
      ∧ 0 < (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues l :=
  (uniformTripleDet_pos_iff_of_not_dominates D huniform hC h.2).mp h.1

/-! ## 2. The cap `D ≤ 5/216`, and its equality case -/

/-- The real core of the cap: a product of two numbers in `[-1/6, 0)` and one in `(0, 5/6]` is
at most `5/216`. -/
theorem prod_le_five_div_216 {a b c : ℝ} (ha0 : -(1 / 6) ≤ a) (ha : a < 0)
    (hb0 : -(1 / 6) ≤ b) (hb : b < 0) (_hc : 0 < c) (hc0 : c ≤ 5 / 6) :
    a * b * c ≤ 5 / 216 := by
  have hab : a * b ≤ 1 / 36 := by nlinarith
  have habpos : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  nlinarith

/-- The real core of the equality case: the bound `5/216` is attained only at the corner
`a = b = -1/6`, `c = 5/6`. -/
theorem eq_corner_of_prod_eq_five_div_216 {a b c : ℝ} (ha0 : -(1 / 6) ≤ a) (ha : a < 0)
    (hb0 : -(1 / 6) ≤ b) (hb : b < 0) (hc : 0 < c) (hc0 : c ≤ 5 / 6)
    (heq : a * b * c = 5 / 216) :
    a = -(1 / 6) ∧ b = -(1 / 6) ∧ c = 5 / 6 := by
  have habpos : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have hlt : -(1 / 6) < a := lt_of_le_of_ne ha0 (Ne.symm hne)
    nlinarith
  · by_contra hne
    have hlt : -(1 / 6) < b := lt_of_le_of_ne hb0 (Ne.symm hne)
    nlinarith
  · by_contra hne
    have hlt : c < 5 / 6 := lt_of_le_of_ne hc0 hne
    nlinarith

/-- **THE TWO-LOW CAP.**  A two-low triple has gap determinant at most `5/216`.

The eigenvalues of every gap block lie in `[-1/6, 5/6]`, because the projection block is
positive semidefinite and a contraction.  A two-low block has two of them negative and one
positive, so its determinant is at most `(1/6)(1/6)(5/6) = 5/216`.  The bound is SHARP and an
adversary attains `0.023148148148148247`. -/
theorem uniformTripleDet_le_five_div_216 (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (h : IsTwoLow D C) : uniformTripleDet D C ≤ 5 / 216 := by
  set pick : Fin 3 → Fin 6 := ⇑(C.orderEmbOfFin hC) with hpick
  have hinj : Function.Injective pick := (C.orderEmbOfFin hC).injective
  obtain ⟨i, j, l, hij, hil, hjl, hi, hj, hl⟩ := h.eigenvalue_shape huniform hC
  have hlow := neg_sixth_le_eigenvalues_gapBlock D hinj
  have hhigh := eigenvalues_gapBlock_le_fiveSixths D hinj
  have hcore := prod_le_five_div_216 (hlow i) hi (hlow j) hj hl (hhigh l)
  rw [uniformTripleDet_eq_det_gapBlock D hC, det_gapBlock_eq_prod]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq,
      not_true_eq_false] at hij hil hjl hcore ⊢ <;>
    linarith [hcore]

/-- **THE EQUALITY CASE OF THE CAP.**  A two-low triple with determinant exactly `5/216` has
gap spectrum `(-1/6, -1/6, 5/6)`, so its projection block `P[C]` has spectrum `(0, 0, 1)`: rank
one and trace one.  In design terms the three atoms are mutually parallel and their shares sum
to one. -/
theorem eigenvalues_corner_of_uniformTripleDet_eq_five_div_216 (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (h : IsTwoLow D C) (heq : uniformTripleDet D C = 5 / 216) :
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l
      ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i = -(1 / 6)
      ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues j = -(1 / 6)
      ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues l = 5 / 6 := by
  set pick : Fin 3 → Fin 6 := ⇑(C.orderEmbOfFin hC) with hpick
  have hinj : Function.Injective pick := (C.orderEmbOfFin hC).injective
  obtain ⟨i, j, l, hij, hil, hjl, hi, hj, hl⟩ := h.eigenvalue_shape huniform hC
  have hlow := neg_sixth_le_eigenvalues_gapBlock D hinj
  have hhigh := eigenvalues_gapBlock_le_fiveSixths D hinj
  rw [uniformTripleDet_eq_det_gapBlock D hC, det_gapBlock_eq_prod] at heq
  have hprod : (gapBlock_isHermitian D pick).eigenvalues i
      * (gapBlock_isHermitian D pick).eigenvalues j
      * (gapBlock_isHermitian D pick).eigenvalues l = 5 / 216 := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq,
        not_true_eq_false] at hij hil hjl heq ⊢ <;>
      linarith [heq]
  obtain ⟨h1, h2, h3⟩ :=
    eq_corner_of_prod_eq_five_div_216 (hlow i) hi (hlow j) hj hl (hhigh l) hprod
  exact ⟨i, j, l, hij, hil, hjl, h1, h2, h3⟩

/-! ## 3. The four-completion sum -/

/-- The diagonal entry of the uniform gap. -/
theorem uniformGap_diag (D : WeightedDesign 6 3) (i : Fin 6) :
    uniformGap D i i = projectionOfDesign D i i - 1 / 6 := by
  simp [uniformGap, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq]

/-- The off-diagonal entry of the uniform gap. -/
theorem uniformGap_offDiag (D : WeightedDesign 6 3) {i j : Fin 6} (hij : i ≠ j) :
    uniformGap D i j = projectionOfDesign D i j := by
  simp [uniformGap, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]

/-- **The square law in entries.**  `∑_c K_ic K_cj = (2/3) K_ij + (5/36) δ_ij`, the entry form
of `Gtz.uniformGap_mul_self`. -/
theorem sum_uniformGap_mul_uniformGap (D : WeightedDesign 6 3) (i j : Fin 6) :
    ∑ c : Fin 6, uniformGap D i c * uniformGap D c j
      = 2 / 3 * uniformGap D i j + 5 / 36 * (if i = j then 1 else 0) := by
  have h := congrFun (congrFun (uniformGap_mul_self D) i) j
  rw [Matrix.mul_apply] at h
  rw [h]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]

/-- The trace of the uniform gap in entry form. -/
theorem sum_uniformGap_diag (D : WeightedDesign 6 3) :
    ∑ c : Fin 6, uniformGap D c c = 2 := by
  have h := trace_uniformGap D
  simpa [Matrix.trace, Matrix.diag] using h

/-- Splitting a sum over the six labels into a pair and its complement.

DUPLICATE, recorded and not merged: `Gtz.sum_eq_pair_add_compl`
(`Gtz/Wave/CaptureLinePairKill.lean:71`) is this statement word for word.  Reuse would pull
three Wave cones into a Reduction module for two lines, so the statement stands here under its
own name and the tree debt is recorded. -/
theorem uniformSumSplitPair {a b : Fin 6} (hab : a ≠ b) (f : Fin 6 → ℝ) :
    ∑ c : Fin 6, f c = f a + f b + ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, f x := by
  rw [← Finset.sum_add_sum_compl ({a, b} : Finset (Fin 6)) f, Finset.sum_pair hab]

/-- The complement sum of the diagonal over the four completions of a pair. -/
theorem sum_compl_uniformGap_diag (D : WeightedDesign 6 3) {a b : Fin 6} (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformGap D x x
      = 2 - uniformGap D a a - uniformGap D b b := by
  have h := uniformSumSplitPair hab (fun c => uniformGap D c c)
  rw [sum_uniformGap_diag] at h
  linarith

/-- The complement sum of a diagonal quadratic entry product over the four completions. -/
theorem sum_compl_uniformGap_mul_self (D : WeightedDesign 6 3) {a b : Fin 6} (hab : a ≠ b)
    (i : Fin 6) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformGap D i x * uniformGap D x i
      = 2 / 3 * uniformGap D i i + 5 / 36
        - uniformGap D i a * uniformGap D a i - uniformGap D i b * uniformGap D b i := by
  have h := uniformSumSplitPair hab (fun c => uniformGap D i c * uniformGap D c i)
  rw [sum_uniformGap_mul_uniformGap D i i] at h
  simp only [if_true] at h
  linarith

/-- The complement sum of an off-diagonal quadratic entry product over the four completions. -/
theorem sum_compl_uniformGap_mul_ne (D : WeightedDesign 6 3) {a b : Fin 6} (hab : a ≠ b)
    {i j : Fin 6} (hij : i ≠ j) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformGap D i x * uniformGap D x j
      = 2 / 3 * uniformGap D i j
        - uniformGap D i a * uniformGap D a j - uniformGap D i b * uniformGap D b j := by
  have h := uniformSumSplitPair hab (fun c => uniformGap D i c * uniformGap D c j)
  rw [sum_uniformGap_mul_uniformGap D i j] at h
  simp only [if_neg hij] at h
  linarith

/-- The gap determinant of a triple, expanded in the six entries of the pair and the
completion.  This is `Matrix.det_fin_three` on `K[{a,b,x}]` in the enumeration `![a,b,x]`. -/
theorem det_gapBlock_vecCons_expand (D : WeightedDesign 6 3) (a b x : Fin 6) :
    (gapBlock D ![a, b, x]).det
      = uniformGap D x x
          * (uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b)
        - (uniformGap D a a * (uniformGap D b x * uniformGap D b x)
            + uniformGap D b b * (uniformGap D a x * uniformGap D a x)
            - 2 * uniformGap D a b * (uniformGap D a x * uniformGap D b x)) := by
  rw [Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  have hba := uniformGap_apply_symm D b a
  have hxa := uniformGap_apply_symm D x a
  have hxb := uniformGap_apply_symm D x b
  rw [hba, hxa, hxb]
  ring

/-- **THE FOUR-COMPLETION SUM.**  For every pair of labels of every uniform design, the four
gap determinants of the triples through that pair add to a function of the pair's own `2 x 2`
gap block alone:

    `∑_{x ∉ {a,b}} det K[{a,b,x}] = (2/3) det K[{a,b}] - (5/36) tr K[{a,b}]`.

The proof uses the trace `tr K = 2` once and the square law `K K = (2/3) K + (5/36) 1` three
times, on the two diagonal quadratic sums and on the off-diagonal one.  No eigenvalue and no
spectral theorem enters, and the identity holds at every rank-three projector. -/
theorem sum_compl_det_gapBlock (D : WeightedDesign 6 3) {a b : Fin 6} (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det
      = 2 / 3 * (uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b)
        - 5 / 36 * (uniformGap D a a + uniformGap D b b) := by
  have hsymm : ∀ i j : Fin 6, uniformGap D i j = uniformGap D j i := uniformGap_apply_symm D
  -- the summand as a linear form in the four completion quantities
  have hexpand : ∀ x : Fin 6, (gapBlock D ![a, b, x]).det
      = (uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b)
          * uniformGap D x x
        - uniformGap D a a * (uniformGap D b x * uniformGap D x b)
        - uniformGap D b b * (uniformGap D a x * uniformGap D x a)
        + 2 * uniformGap D a b * (uniformGap D a x * uniformGap D x b) := by
    intro x
    rw [det_gapBlock_vecCons_expand D a b x, ← hsymm b x, ← hsymm a x]
    ring
  have hlin : ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det
      = (uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b)
          * (∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformGap D x x)
        - uniformGap D a a
            * (∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformGap D b x * uniformGap D x b)
        - uniformGap D b b
            * (∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformGap D a x * uniformGap D x a)
        + 2 * uniformGap D a b
            * (∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformGap D a x * uniformGap D x b) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hexpand x]
  rw [hlin, sum_compl_uniformGap_diag D hab, sum_compl_uniformGap_mul_self D hab b,
    sum_compl_uniformGap_mul_self D hab a, sum_compl_uniformGap_mul_ne D hab hab]
  rw [hsymm b a]
  ring

/-! ## 4. The wall block form -/

/-- The chart entry as a dot product of the scaled frame rows. -/
theorem projectionOfDesign_eq_dotProduct (D : WeightedDesign 6 3) (i j : Fin 6) :
    projectionOfDesign D i j = scaledAtomRows D i ⬝ᵥ scaledAtomRows D j := by
  simp [projectionOfDesign, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]

/-- **THE WALL RELATION.**  A vanishing combination of the two scaled frame rows of a pair
propagates to every chart entry of the pair. -/
theorem chart_relation_of_row_relation (D : WeightedDesign 6 3) {a b : Fin 6} {α β : ℝ}
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0) (c : Fin 6) :
    α * projectionOfDesign D a c + β * projectionOfDesign D b c = 0 := by
  rw [projectionOfDesign_eq_dotProduct, projectionOfDesign_eq_dotProduct]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun coord _ => ?_
  linear_combination (scaledAtomRows D c coord) * hrel coord

/-- **THE WALL EIGENVECTOR.**  At a parallel pair the gap block of EVERY completion carries the
eigenvalue `-1/6` on the kernel vector of the pair, for every length ratio.  This is the source
of the wall block form: on the wall one eigenvalue of every completion triple is pinned at the
floor `-1/6`, and only the two eigenvalues of the merged `2 x 2` block are free. -/
theorem gapBlock_mulVec_wall (D : WeightedDesign 6 3) {a b x : Fin 6} {α β : ℝ}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0) :
    (gapBlock D ![a, b, x]) *ᵥ ![α, β, 0] = (-(1 / 6) : ℝ) • ![α, β, 0] := by
  have hsym : ∀ i j : Fin 6, projectionOfDesign D i j = projectionOfDesign D j i := by
    intro i j
    have h := congrFun (congrFun (projectionOfDesign_transpose D) j) i
    rwa [Matrix.transpose_apply] at h
  have hra := chart_relation_of_row_relation D hrel a
  have hrb := chart_relation_of_row_relation D hrel b
  have hrx := chart_relation_of_row_relation D hrel x
  rw [hsym b a] at hra
  funext slot
  fin_cases slot <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gapBlock, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue]
  · rw [uniformGap_diag, uniformGap_offDiag D hab, uniformGap_offDiag D hax]
    linarith [hra]
  · rw [uniformGap_offDiag D (Ne.symm hab), uniformGap_diag, uniformGap_offDiag D hbx,
      hsym b a]
    linarith [hrb]
  · rw [uniformGap_offDiag D (Ne.symm hax), uniformGap_offDiag D (Ne.symm hbx),
      uniformGap_diag, hsym x a, hsym x b]
    linarith [hrx]

/-- The algebraic core of the wall determinant: with the Cauchy-Schwarz equality `r² = p q` and
the two row relations `u q = r v` and `v p = r u`, the cross bracket vanishes. -/
theorem wall_cross_bracket_eq_zero {p q r u v : ℝ} (hwall : r * r = p * q)
    (hrow1 : u * q = r * v) (hrow2 : v * p = r * u) :
    p * (v * v) + q * (u * u) - 2 * r * (u * v) = 0 := by
  rcases eq_or_ne p 0 with hp | hp
  · rcases eq_or_ne q 0 with hq | hq
    · have hr : r = 0 := by
        have : r * r = 0 := by rw [hwall, hp, zero_mul]
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [sq]; exact this)
      rw [hp, hq, hr]; ring
    · have hkey : q * (p * (v * v) + q * (u * u) - 2 * r * (u * v)) = (r * v - q * u) ^ 2 := by
        linear_combination (-(v * v)) * hwall
      rw [show r * v - q * u = 0 by linarith [hrow1]] at hkey
      have : q * (p * (v * v) + q * (u * u) - 2 * r * (u * v)) = 0 := by
        rw [hkey]; ring
      exact (mul_eq_zero.mp this).resolve_left hq
  · have hkey : p * (p * (v * v) + q * (u * u) - 2 * r * (u * v)) = (p * v - r * u) ^ 2 := by
      linear_combination (-(u * u)) * hwall
    rw [show p * v - r * u = 0 by linarith [hrow2]] at hkey
    have : p * (p * (v * v) + q * (u * u) - 2 * r * (u * v)) = 0 := by
      rw [hkey]; ring
    exact (mul_eq_zero.mp this).resolve_left hp

/-- **THE WALL BLOCK FORM.**  At a parallel pair `{a,b}` the gap determinant of every
completion collapses to a `2 x 2` determinant of the MERGED chart at the level `1/6`:

    `det K[{a,b,x}] = -(1/6) [ (s_a + s_b - 1/6)(s_x - 1/6) - (P_ax² + P_bx²) ]`.

The bracket is `det R_x` with `R_x` the `2 x 2` block of the merged five-atom chart minus
`(1/6) 1`, because the merged pairing squares as `P_mx² = P_ax² + P_bx²`.  So on the wall every
question about the determinant order is the sign of a `2 x 2` determinant.  The hypotheses are
the Cauchy-Schwarz equality of the pair and the two row relations, which hold at every parallel
pair of every length ratio. -/
theorem det_gapBlock_wall (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x) :
    (gapBlock D ![a, b, x]).det
      = -(1 / 6) * ((projectionOfDesign D a a + projectionOfDesign D b b - 1 / 6)
            * (projectionOfDesign D x x - 1 / 6)
          - (projectionOfDesign D a x * projectionOfDesign D a x
              + projectionOfDesign D b x * projectionOfDesign D b x)) := by
  have hbracket := wall_cross_bracket_eq_zero hwall hrow1 hrow2
  rw [det_gapBlock_vecCons_expand D a b x, uniformGap_diag, uniformGap_diag, uniformGap_diag,
    uniformGap_offDiag D hab, uniformGap_offDiag D hax, uniformGap_offDiag D hbx]
  linear_combination (-(projectionOfDesign D x x - 1 / 6)) * hwall - hbracket

/-! ## 5. The wall sum and the `7/27` law -/

/-- **THE WALL SUM.**  At a parallel pair the four-completion sum collapses to a linear
function of the merged share `σ = s_a + s_b`:

    `∑_{x ∉ {a,b}} det K[{a,b,x}] = 7/108 - σ/4`.

In the merged `2 x 2` reading `det R_x = -6 det K[{a,b,x}]` this is `∑_x det R_x = (3/2)σ - 7/18`. -/
theorem sum_compl_det_gapBlock_wall (D : WeightedDesign 6 3) {a b : Fin 6} (hab : a ≠ b)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det
      = 7 / 108 - (projectionOfDesign D a a + projectionOfDesign D b b) / 4 := by
  rw [sum_compl_det_gapBlock D hab, uniformGap_diag, uniformGap_diag,
    uniformGap_offDiag D hab]
  linear_combination (-(2 : ℝ) / 3) * hwall

/-- **THE `7/27` LAW.**  If ALL FOUR completions of a parallel pair are two-low, the merged
share of the pair is below `7/27`.

A two-low triple has a POSITIVE gap determinant, so four two-low completions force the wall sum
`7/108 - σ/4` to be positive, that is `σ < 7/27 = 0.259259...`.  This is a sharp necessary
condition with no search inside it, and it is exactly the obstruction that the brief's
four-negative counterexample respects: that design has `σ = 1/10 < 7/27`. -/
theorem merged_share_lt_seven_div_27_of_forall_twoLow (D : WeightedDesign 6 3)
    {a b : Fin 6} (hab : a ≠ b)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hlow : ∀ x ∈ ({a, b} : Finset (Fin 6))ᶜ, 0 < (gapBlock D ![a, b, x]).det) :
    projectionOfDesign D a a + projectionOfDesign D b b < 7 / 27 := by
  have hsum := sum_compl_det_gapBlock_wall D hab hwall
  have hpos : 0 < ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det := by
    refine Finset.sum_pos hlow ?_
    refine Finset.card_pos.mp ?_
    have hcard : ({a, b} : Finset (Fin 6))ᶜ.card = 4 := by
      rw [Finset.card_compl, Finset.card_pair hab]
      simp
    omega
  rw [hsum] at hpos
  linarith

/-! ## 6. No two disjoint triples are both two-low -/

/-- **NO TWO DISJOINT TRIPLES ARE BOTH TWO-LOW.**  Two distinct triples of six labels meet in
zero, one or two atoms, and the disjoint case is closed outright: a triple and its complement
are never both two-low.

The proof is one line from the landed mirror.  If `C` is two-low, its gap block has two
negative eigenvalues, and if `C^c` also fails to dominate, then `K[C]` has an eigenvalue above
`2/3`, so `det K[C^c] = (2/3 - λ_0)(2/3 - λ_1)(2/3 - λ_2)` has two positive factors and one
negative factor.  So `det K[C^c] < 0`, against the two-low hypothesis on `C^c`.

CONSEQUENCE.  Every pair of two-low triples shares ONE or TWO atoms, and the binding case is
SHARE TWO: at the measured extremal of U the argmax and the attaining triple share two atoms.
`Gtz.not_dominates_of_inter_card_two` (L1) concludes NON-domination only, which a two-low triple
satisfies too, so L1 does not close the share-two case. -/
theorem not_isTwoLow_compl_of_isTwoLow (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (h : IsTwoLow D C) : ¬ IsTwoLow D Cᶜ := by
  rintro ⟨hdetc, hnotc⟩
  have hneg := uniformTripleDet_compl_neg_of_det_pos_of_not_dominates D huniform hC h.1 h.2 hnotc
  linarith

/-- **The disjoint form.**  Two disjoint triples of six labels are complementary, so they are
never both two-low. -/
theorem not_isTwoLow_of_disjoint_of_isTwoLow (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C T : Finset (Fin 6)} (hC : C.card = 3)
    (hT : T.card = 3) (hdisj : Disjoint C T) (h : IsTwoLow D C) : ¬ IsTwoLow D T := by
  have hTc : T = Cᶜ := by
    have hsub : T ⊆ Cᶜ := by
      intro y hy
      rw [Finset.mem_compl]
      exact fun hyC => (Finset.disjoint_left.mp hdisj) hyC hy
    have hcard : Cᶜ.card = 3 := card_compl_three hC
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hT])
  rw [hTc]
  exact not_isTwoLow_compl_of_isTwoLow D huniform hC h

/-- Every pair of distinct two-low triples meets in one or two atoms. -/
theorem inter_card_mem_of_isTwoLow_of_isTwoLow (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C T : Finset (Fin 6)} (hC : C.card = 3)
    (hT : T.card = 3) (hne : C ≠ T) (hCl : IsTwoLow D C) (hTl : IsTwoLow D T) :
    (C ∩ T).card = 1 ∨ (C ∩ T).card = 2 := by
  have hle : (C ∩ T).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) hC.le
  have hne3 : (C ∩ T).card ≠ 3 := by
    intro h3
    have hsub : C ∩ T ⊆ C := Finset.inter_subset_left
    have heqC : C ∩ T = C := Finset.eq_of_subset_of_card_le hsub (by rw [h3, hC])
    have hsubT : C ∩ T ⊆ T := Finset.inter_subset_right
    have heqT : C ∩ T = T := Finset.eq_of_subset_of_card_le hsubT (by rw [h3, hT])
    exact hne (heqC.symm.trans heqT)
  have hne0 : (C ∩ T).card ≠ 0 := by
    intro h0
    have hdisj : Disjoint C T := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    exact not_isTwoLow_of_disjoint_of_isTwoLow D huniform hC hT hdisj hCl hTl
  omega

/-! ## 7. The spectral band -/

/-- **U ABOVE THE BAND.**  The restriction of `Gtz.UniformTopOneUniqueTwoNegative` to the
designs whose argmax gap block carries an eigenvalue at least `199/300`, that is
`μ_3(P[C1]) ≥ 83/100`.

MEASURED, NOT PROVED, AND FREE BY A WIDE MARGIN.  The second-eigenvalue margin floor of the U
extremal rises linearly with `μ_3`: `0.0270` at `μ_3 = 0.81359`, `0.0587` at `0.83`, `0.1140`
at `0.86`, fitting `0.0270 + 1.88 (μ_3 - 0.81359)` to three digits.  On the collinear tie
family of `Gtz/Reduction/CollinearTieFamily.lean` the margin runs `0.17` to `0.33`, a factor of
ten above the extremal.  So above the band U is not tight anywhere on record. -/
def UniformTopOneUniqueTwoNegativeAboveBand : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∀ C1 : Finset (Fin 6), ∀ hC1 : C1.card = 3,
      (∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1) →
        ¬ Dominates D C1 →
          (∃ i : Fin 3,
            (199 / 300 : ℝ) ≤ (gapBlock_isHermitian D (C1.orderEmbOfFin hC1)).eigenvalues i) →
            ∀ T ∈ uniformTriples, T ≠ C1 → 0 < uniformTripleDet D T → Dominates D T

/-- **U ON THE STRIP.**  The complementary restriction: every eigenvalue of the argmax gap block
is below `199/300`, that is `μ_3(P[C1]) < 83/100`.

THIS IS THE WHOLE REMAINING DIFFICULTY OF U, AND IT IS NARROW.  The landed MU3 floor
`Gtz.exists_eigenvalue_ge_of_det_pos_of_det_compl_le` gives `μ_3 ≥ 21/26 = 0.807692` at a TOP1
failure whose determinant beats its complement, so the strip has width `0.023` in `μ_3`.  The
measured extremal of U sits inside it, at `μ_3 = 0.8136`, with U-gap infimum `0.002334` on the
parallel wall at an antiparallel pair of equal shares `0.212115` with TWO two-low completions.

The strip is exactly parallel to the strip of width `4/39` that
`Gtz.uniformSecondDeterminant_of_large_eigenvalue` left for V.  Both open pieces of the uniform
chain are now spectral-band statements anchored at the landed floor `21/26`. -/
def UniformTopOneUniqueTwoNegativeOnStrip : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∀ C1 : Finset (Fin 6), ∀ hC1 : C1.card = 3,
      (∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1) →
        ¬ Dominates D C1 →
          (∀ i : Fin 3,
            (gapBlock_isHermitian D (C1.orderEmbOfFin hC1)).eigenvalues i < 199 / 300) →
            ∀ T ∈ uniformTriples, T ≠ C1 → 0 < uniformTripleDet D T → Dominates D T

/-- **THE BAND SPLIT.**  U above the band and U on the strip together give U.  The split is at
`μ_3(P[C1]) = 83/100`, and the landed MU3 floor confines the strip to `μ_3 ∈ [21/26, 83/100]`,
of width `0.023`. -/
theorem uniformTopOneUniqueTwoNegative_of_band_of_strip
    (hband : UniformTopOneUniqueTwoNegativeAboveBand)
    (hstrip : UniformTopOneUniqueTwoNegativeOnStrip) :
    UniformTopOneUniqueTwoNegative := by
  intro D huniform C1 hC1mem hmax hnot T hT hne hdet
  have hC1 : C1.card = 3 := mem_uniformTriples.mp hC1mem
  by_cases hbig : ∃ i : Fin 3,
      (199 / 300 : ℝ) ≤ (gapBlock_isHermitian D (C1.orderEmbOfFin hC1)).eigenvalues i
  · exact hband D huniform C1 hC1 hmax hnot hbig T hT hne hdet
  · refine hstrip D huniform C1 hC1 hmax hnot ?_ T hT hne hdet
    intro i
    by_contra hge
    exact hbig ⟨i, not_lt.mp hge⟩

/-- **THE STRIP IS WHERE MU3 PUTS IT.**  At a TOP1 failure with a positive determinant whose
complement determinant does not exceed it, the landed floor gives an eigenvalue at least
`25/39`, that is `μ_3 ≥ 21/26`.  So on the strip every eigenvalue of the argmax gap block lies
in `[-1/6, 199/300)` and the largest one lies in `[25/39, 199/300)`, an interval of width
`199/300 - 25/39 = 87/3900 = 0.0223`.

This is the exact statement of the band confinement: a proof of U above `μ_3 = 83/100` leaves
an interval of width `0.0223` in the gap units, `0.023` in the projection units. -/
theorem strip_width (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {C1 : Finset (Fin 6)} (hC1 : C1.card = 3) (hdet : 0 < uniformTripleDet D C1)
    (hnot : ¬ Dominates D C1)
    (hcompare : uniformTripleDet D C1ᶜ ≤ uniformTripleDet D C1)
    (hstrip : ∀ i : Fin 3,
      (gapBlock_isHermitian D (C1.orderEmbOfFin hC1)).eigenvalues i < 199 / 300) :
    ∃ i : Fin 3, (25 / 39 : ℝ) ≤ (gapBlock_isHermitian D (C1.orderEmbOfFin hC1)).eigenvalues i
      ∧ (gapBlock_isHermitian D (C1.orderEmbOfFin hC1)).eigenvalues i < 199 / 300 := by
  obtain ⟨i, hi⟩ :=
    exists_eigenvalue_ge_of_det_pos_of_det_compl_le D huniform hC1 hdet hnot hcompare
  exact ⟨i, hi, hstrip i⟩

/-! ## 8. The parallel pair: every wall hypothesis from the row relation alone -/

/-- **THE THREE WALL HYPOTHESES FROM ONE RELATION.**  A nontrivial vanishing combination of the
two scaled frame rows of a pair -- that is, a parallel pair of any length ratio -- gives the
Cauchy-Schwarz equality of the pair and the two row relations that the wall block form needs.

The proof is two by two linear algebra: the coefficient vector `(α, β)` lies in the kernel of
the `2 x 2` chart block of the pair, so that block is singular, and the same kernel vector
carries the chart column of every completion. -/
theorem wall_hypotheses_of_row_relation (D : WeightedDesign 6 3) {a b : Fin 6} {α β : ℝ}
    (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0) :
    projectionOfDesign D a b * projectionOfDesign D a b
        = projectionOfDesign D a a * projectionOfDesign D b b
      ∧ ∀ x : Fin 6, projectionOfDesign D a x * projectionOfDesign D b b
          = projectionOfDesign D a b * projectionOfDesign D b x
      ∧ projectionOfDesign D b x * projectionOfDesign D a a
          = projectionOfDesign D a b * projectionOfDesign D a x := by
  have hsym : ∀ i j : Fin 6, projectionOfDesign D i j = projectionOfDesign D j i := by
    intro i j
    have h := congrFun (congrFun (projectionOfDesign_transpose D) j) i
    rwa [Matrix.transpose_apply] at h
  have hra := chart_relation_of_row_relation D hrel a
  have hrb := chart_relation_of_row_relation D hrel b
  rw [hsym b a] at hra
  set p := projectionOfDesign D a a with hp
  set q := projectionOfDesign D b b with hq
  set r := projectionOfDesign D a b with hr
  -- the pair block is singular
  have hdet : p * q - r * r = 0 := by
    rcases hne with hα | hβ
    · have h : α * (p * q - r * r) = 0 := by linear_combination q * hra - r * hrb
      exact (mul_eq_zero.mp h).resolve_left hα
    · have h : β * (p * q - r * r) = 0 := by linear_combination p * hrb - r * hra
      exact (mul_eq_zero.mp h).resolve_left hβ
  refine ⟨by linarith [hdet], fun x => ?_⟩
  have hrx := chart_relation_of_row_relation D hrel x
  set u := projectionOfDesign D a x with hu
  set v := projectionOfDesign D b x with hv
  constructor
  · rcases hne with hα | hβ
    · have h : α * (u * q - r * v) = 0 := by linear_combination q * hrx - v * hrb
      have := (mul_eq_zero.mp h).resolve_left hα
      linarith
    · have h : β * (u * q - r * v) = 0 := by linear_combination (-r) * hrx + u * hrb
      have := (mul_eq_zero.mp h).resolve_left hβ
      linarith
  · rcases hne with hα | hβ
    · have h : α * (v * p - r * u) = 0 := by linear_combination (-r) * hrx + v * hra
      have := (mul_eq_zero.mp h).resolve_left hα
      linarith
    · have h : β * (v * p - r * u) = 0 := by linear_combination p * hrx - u * hra
      have := (mul_eq_zero.mp h).resolve_left hβ
      linarith

/-- **A PARALLEL PAIR NEVER DOMINATES, IN CHART FORM.**  At a parallel pair the gap block of
every completion carries the eigenvalue `-1/6` on the kernel vector of the pair, so its
quadratic form is strictly negative there and the block is not positive semidefinite.

This is `Gtz.not_dominates_of_parallel` read in the uniform chart, and it makes the wall bricks
self-contained: on the wall the domination half of `Gtz.IsTwoLow` is automatic and only the
determinant sign is left. -/
theorem not_posSemidef_gapBlock_wall (D : WeightedDesign 6 3) {a b x : Fin 6} {α β : ℝ}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0) :
    ¬ (gapBlock D ![a, b, x]).PosSemidef := by
  intro hpsd
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (![α, β, 0] : Fin 3 → ℝ)
  rw [star_trivial, gapBlock_mulVec_wall D hab hax hbx hrel] at hquad
  have hval : (![α, β, 0] : Fin 3 → ℝ) ⬝ᵥ ((-(1 / 6) : ℝ) • ![α, β, 0])
      = -(1 / 6) * (α ^ 2 + β ^ 2) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    ring
  rw [hval] at hquad
  have hpos : 0 < α ^ 2 + β ^ 2 := by
    rcases hne with hα | hβ
    · have : 0 < α ^ 2 := by positivity
      nlinarith [sq_nonneg β]
    · have : 0 < β ^ 2 := by positivity
      nlinarith [sq_nonneg α]
  nlinarith [hquad, hpos]

/-- **THE TWO-LOW CRITERION ON THE WALL.**  At a parallel pair a completion is two-low exactly
when the `2 x 2` determinant of the merged chart at the level `1/6` is negative:

    `{a,b,x}` is two-low  ⟺  `(s_a + s_b - 1/6)(s_x - 1/6) - (P_ax² + P_bx²) < 0`.

Domination is automatic on the wall, so the whole content is the sign of one `2 x 2`
determinant.  Every wall question about U reduces to the signs of the four numbers this
criterion produces, one per completion. -/
theorem isTwoLow_wall_iff (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {a b x : Fin 6} {α β : ℝ} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0) :
    IsTwoLow D {a, b, x}
      ↔ (projectionOfDesign D a a + projectionOfDesign D b b - 1 / 6)
            * (projectionOfDesign D x x - 1 / 6)
          - (projectionOfDesign D a x * projectionOfDesign D a x
              + projectionOfDesign D b x * projectionOfDesign D b x) < 0 := by
  obtain ⟨hwall, hrows⟩ := wall_hypotheses_of_row_relation D hne hrel
  have hdet := det_gapBlock_wall D hab hax hbx hwall (hrows x).1 (hrows x).2
  have hnotdom : ¬ Dominates D {a, b, x} := by
    rw [dominates_triple_iff_posSemidef_gapBlock_vecCons D huniform hab hax hbx]
    exact not_posSemidef_gapBlock_wall D hab hax hbx hne hrel
  constructor
  · rintro ⟨hpos, -⟩
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hax hbx, hdet] at hpos
    linarith
  · intro hneg
    refine ⟨?_, hnotdom⟩
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hax hbx, hdet]
    linarith

/-- **THE CAP IN THE WALL READING.**  A two-low wall completion has merged `2 x 2` determinant
at least `-5/36`, because its gap determinant is at most `5/216` and the wall block form is
`det K = -(1/6) det R_x`.  Together with the wall sum `∑_x det R_x = (3/2)σ - 7/18` this is the
whole finite arithmetic of U on the wall. -/
theorem wall_two_by_two_det_ge (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {a b x : Fin 6} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x)
    (hlow : IsTwoLow D {a, b, x}) :
    -(5 / 36) ≤ (projectionOfDesign D a a + projectionOfDesign D b b - 1 / 6)
        * (projectionOfDesign D x x - 1 / 6)
      - (projectionOfDesign D a x * projectionOfDesign D a x
          + projectionOfDesign D b x * projectionOfDesign D b x) := by
  have hcard : ({a, b, x} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, x, hab, hax, hbx, rfl⟩
  have hcap := uniformTripleDet_le_five_div_216 D huniform hcard hlow
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hax hbx,
    det_gapBlock_wall D hab hax hbx hwall hrow1 hrow2] at hcap
  linarith

/-- **THE GENERAL FOUR-COMPLETION LAW.**  If all four completions of ANY pair are two-low, the
pair's own `2 x 2` gap block obeys `(2/3) det K[{a,b}] > (5/36) tr K[{a,b}]`.

This is the four-completion sum read against the positivity of four two-low determinants.  At a
parallel pair it specialises to `σ < 7/27`, and off the wall it is the same statement with the
pair determinant in place of the merged share. -/
theorem pair_gap_inequality_of_forall_twoLow (D : WeightedDesign 6 3) {a b : Fin 6}
    (hab : a ≠ b)
    (hlow : ∀ x ∈ ({a, b} : Finset (Fin 6))ᶜ, 0 < (gapBlock D ![a, b, x]).det) :
    5 / 36 * (uniformGap D a a + uniformGap D b b)
      < 2 / 3 * (uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b) := by
  have hsum := sum_compl_det_gapBlock D hab
  have hpos : 0 < ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det := by
    refine Finset.sum_pos hlow ?_
    refine Finset.card_pos.mp ?_
    have hcard : ({a, b} : Finset (Fin 6))ᶜ.card = 4 := by
      rw [Finset.card_compl, Finset.card_pair hab]
      simp
    omega
  rw [hsum] at hpos
  linarith

/-! ## 9. The wall dichotomy: the beating triple never contains the parallel pair -/

/-- **THE WALL DICHOTOMY.**  At a parallel pair every completion is either two-low or has a
nonpositive gap determinant.  Domination is impossible on the wall, so a positive determinant
IS two-lowness there and nothing else can happen. -/
theorem isTwoLow_or_uniformTripleDet_nonpos_wall (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {a b x : Fin 6} {α β : ℝ}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0) :
    IsTwoLow D {a, b, x} ∨ uniformTripleDet D {a, b, x} ≤ 0 := by
  have hnotdom : ¬ Dominates D {a, b, x} := by
    rw [dominates_triple_iff_posSemidef_gapBlock_vecCons D huniform hab hax hbx]
    exact not_posSemidef_gapBlock_wall D hab hax hbx hne hrel
  rcases le_or_gt (uniformTripleDet D {a, b, x}) 0 with hle | hpos
  · exact Or.inr hle
  · exact Or.inl ⟨hpos, hnotdom⟩

/-- **THE BEATING TRIPLE NEVER CONTAINS THE PARALLEL PAIR.**  U in comparison form asks for a
triple OUTSIDE the two-low set whose determinant beats every two-low determinant.  On the wall
that triple never contains the parallel pair: a triple through the pair with a determinant above
a positive one is itself two-low by the dichotomy, so it is inside the set and not outside it.

So U on the wall only ever needs a beating triple among the SIXTEEN triples that omit at least
one atom of the pair.  MEASURED: over 499945 wall designs carrying at least two two-low triples,
the beating triple contains the parallel pair at ZERO of them, and it shares exactly one atom
with the best two-low triple at `95.729` percent and zero atoms at `4.271` percent, the
zero-overlap case being the complement every time. -/
theorem not_isTwoLow_and_det_lt_of_mem_wall (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {a b x : Fin 6} {α β : ℝ}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0)
    {S : Finset (Fin 6)} (hS : IsTwoLow D S)
    (hbeats : uniformTripleDet D S < uniformTripleDet D {a, b, x}) :
    IsTwoLow D {a, b, x} := by
  rcases isTwoLow_or_uniformTripleDet_nonpos_wall D huniform hab hax hbx hne hrel with h | h
  · exact h
  · exact absurd hbeats (by linarith [hS.1])

end Gtz
