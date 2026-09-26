/-
# The share-one cross law of U

Fork sj5 of Stage J.  Let `{a, b, c}` and `{a, d, e}` be two-low triples of a uniform `(6,3)`
design, and let `f` be the sixth atom.  The four cross triples `{x, y, f}`, `x ∈ {b, c}`,
`y ∈ {d, e}`, have a determinant sum above four times the sum of the two two-low determinants:

  `D_{bdf} + D_{bef} + D_{cdf} + D_{cef} > 4 (D_{abc} + D_{ade})`.

So one cross triple beats each two-low triple, and `Gtz.UniformShareOneCrossFamily` holds with no
order hypothesis.

## The proof

The chart gaps `H_C = S_C - 1` and `H_T = S_T - 1` carry the eigenvalues `e₁, e₂ < 0 < e₃` and
`e₁', e₂' < 0 < e₃'`, all at least `-1`.  Five facts close the law.

1. THE IDENTITY.  The four cross triples and the two complements `{b, c, f}`, `{d, e, f}` are the
   six triples through `f` that miss `a`.  The four-completion sums of the pairs `{f, y}` give
   `Σ_cross D + D_{bcf} + D_{def} = -(2/3)(s_a s_f - P_af²) + (5/12) s_f + (1/4) s_a - 5/18`.
2. THE MIRROR.  `216 D_{Cᶜ} = det(4 - H_C)` and `216 D_C = det H_C`.
3. THE TRACE.  `tr H_C + tr H_T = 12 + 6 s_a - 6 s_f`.
4. THE COUPLING.  `S_C + S_T = 6 + a_a a_aᵀ - a_f a_fᵀ` is at least `6` on the plane `a_f^⊥`.
   The low plane of `H_T` meets that plane, so `e₃ + max(e₁', e₂') ≥ 4`, and likewise for `T`.
5. THE TWO SHARES.  `s_f > 2/3` is `Gtz.share_gt_two_thirds_of_shareOne`.  `s_a < 1/3` is the
   same law on the Naimark dual, where the complements `{d, e, f}` and `{b, c, f}` are two-low
   and share the atom `f`.

With `x = s_f - 2/3 > 0` and `y = 1/3 - s_a > 0` the facts give the exact form

  `216 (Σ_cross D - 4 D_C - 4 D_T) = 144 x y + 144 P_af² + g(e) + g(e')`,
  `g(e) = 28 - 7 Σ e - Π (4 - e) - 4 Π e`,

and the real bound `g(e) ≥ 6 (e₃ - 4) + 2 max(e₁, e₂)` on the box.  The coupling turns the sum
of the two bounds into `-4 (max(e₁, e₂) + max(e₁', e₂')) > 0`.

## The share-two law, reduced and left open

Sections 6 to 8 treat the second family law of U, where `{a, b, c}` and `{a, b, d}` are two-low.
A Givens rotation of the rows `a`, `b` is a new uniform design.  It keeps the two two-low
triples, the two complements `{c, e, f}`, `{d, e, f}` and the four triples inside `{c, d, e, f}`,
and it moves `D_{aef}`, `D_{bef}` along one traceless binary form with a fixed sum.  The same holds
for the rows `e`, `f` and the pair `D_{cde}`, `D_{cdf}`.  So the six-family law is EQUIVALENT to a
law on four Givens-invariant quantities (`Gtz.uniformShareTwoSixFamily_iff_pairSumLaw`).  Two
four-triple identities then write the two pair means in the data of ONE pair block each
(`Gtz.UniformShareTwoPairLaw`, `Gtz.uniformShareTwoPairSumLaw_iff_pairLaw`).  That law is open,
with the least excess `g* = 0.0023053164…` at a self-dual extremal.
-/
import Mathlib
import Gtz.Reduction.UniformShareTwo
import Gtz.Reduction.ExchangeInvariant
import Gtz.Wave.UniformShellSqueeze
import Gtz.Quantitative.ExpectedCharPolynomial
import Gtz.Wave.NaimarkDualExistence
import Gtz.Wave.GaleInvolution
import Gtz.Wave.DenseHeavyFiveStructure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The real core -/

/-- **THE BLOCK BOUND.**  Two numbers `e₁, e₂` in `[-1, 0)` and a third `e₃ ≥ 4` satisfy

  `28 - 7 (e₁ + e₂ + e₃) - (4 - e₁)(4 - e₂)(4 - e₃) - 4 e₁ e₂ e₃ ≥ 6 (e₃ - 4) + 2 max(e₁, e₂)`.

With `t = e₃ - 4` the left side is `-7 (e₁ + e₂) - 16 e₁ e₂ + t (9 - 4 (e₁ + e₂) - 3 e₁ e₂)`.
The coefficient of `t` is at least `6`, and `-7 e₁ - 9 e₂ - 16 e₁ e₂ = 7 (-e₁)(1 + e₂) + 9 (-e₂)(1 + e₁)`
is nonnegative.  The bound is sharp at `e₁ = e₂ = -1`, `e₃ = 4`. -/
theorem shareOne_block_bound {e₁ e₂ e₃ : ℝ} (h₁ : -1 ≤ e₁) (h₁' : e₁ < 0) (h₂ : -1 ≤ e₂)
    (h₂' : e₂ < 0) (h₃ : 4 ≤ e₃) :
    6 * (e₃ - 4) + 2 * max e₁ e₂
      ≤ 28 - 7 * (e₁ + e₂ + e₃) - (4 - e₁) * (4 - e₂) * (4 - e₃) - 4 * (e₁ * e₂ * e₃) := by
  have ht : 0 ≤ e₃ - 4 := by linarith
  have hprod : e₁ * e₂ ≤ 1 := by nlinarith
  have hcoeff : 0 ≤ 3 - 4 * (e₁ + e₂) - 3 * (e₁ * e₂) := by nlinarith
  have hslope := mul_nonneg ht hcoeff
  have hcross₁ := mul_nonneg (by linarith : (0 : ℝ) ≤ -e₁) (by linarith : (0 : ℝ) ≤ 1 + e₂)
  have hcross₂ := mul_nonneg (by linarith : (0 : ℝ) ≤ -e₂) (by linarith : (0 : ℝ) ≤ 1 + e₁)
  have hexpand : 28 - 7 * (e₁ + e₂ + e₃) - (4 - e₁) * (4 - e₂) * (4 - e₃) - 4 * (e₁ * e₂ * e₃)
      = -7 * (e₁ + e₂) - 16 * (e₁ * e₂)
        + (e₃ - 4) * (9 - 4 * (e₁ + e₂) - 3 * (e₁ * e₂)) := by ring
  rw [hexpand]
  rcases le_total e₁ e₂ with hle | hle
  · rw [max_eq_right hle]
    nlinarith
  · rw [max_eq_left hle]
    nlinarith

/-! ## 2. The dual share law: the shared atom is light -/

/-- At the uniform weight the projection form of a Naimark dual is the complementary
projector `1 - P`.  This is the master identity `t (a_c · a_d + ã_c · ã_d) = δ_cd`. -/
private theorem projectionOfDesign_naimarkDual_of_uniform (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (N : NaimarkDual D 3) :
    projectionOfDesign N.dual = 1 - projectionOfDesign D := by
  ext c d
  have hid := naimark_gram_identity N c d
  have hsq : Real.sqrt (1 / 6 : ℝ) * Real.sqrt (1 / 6) = 1 / 6 :=
    Real.mul_self_sqrt (by norm_num)
  rw [Matrix.sub_apply, projectionOfDesign_apply, projectionOfDesign_apply, Matrix.one_apply,
    NaimarkDual.dual_weight, NaimarkDual.dual_weight, NaimarkDual.dual_atom,
    NaimarkDual.dual_atom, huniform c, huniform d, hsq]
  rw [huniform d] at hid
  split_ifs at hid ⊢ <;> linarith

/-- The gap block of the uniform Naimark dual is the reflected gap block `(2/3) 1 - K[pick]`. -/
private theorem gapBlock_naimarkDual_of_uniform (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (N : NaimarkDual D 3) {pick : Fin 3 → Fin 6}
    (hinj : Function.Injective pick) :
    gapBlock N.dual pick = (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - gapBlock D pick := by
  ext i j
  simp only [gapBlock, uniformGap, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, hinj.eq_iff, projectionOfDesign_naimarkDual_of_uniform D huniform N,
    smul_eq_mul]
  split_ifs <;> ring

/-- **THE DUAL TWO-LOW LAW.**  The complement of a two-low triple is two-low in the uniform
Naimark dual.  The dual block of `Cᶜ` is `(2/3) 1 - K[Cᶜ]`, whose determinant is `D_C` by the
determinant mirror and whose semidefiniteness is the domination of `C` by the Loewner mirror. -/
theorem isTwoLow_naimarkDual_compl (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    (N : NaimarkDual D 3) {C : Finset (Fin 6)} (hC : C.card = 3) (hlow : IsTwoLow D C) :
    IsTwoLow N.dual Cᶜ := by
  have hCc := card_compl_three hC
  have huniform' : ∀ c, N.dual.weight c = 1 / 6 := fun c => huniform c
  have hblock := gapBlock_naimarkDual_of_uniform D huniform N (Cᶜ.orderEmbOfFin hCc).injective
  refine ⟨?_, ?_⟩
  · rw [uniformTripleDet_eq_det_gapBlock N.dual hCc, hblock]
    have hmirror := uniformTripleDet_compl_eq_det_twoThirds_sub_gapBlock D hCc
    rw [compl_compl] at hmirror
    rw [← hmirror]
    exact hlow.det_pos
  · rw [dominates_iff_posSemidef_gapBlock N.dual huniform' hCc, hblock,
      ← dominates_compl_iff_posSemidef_twoThirds_sub_gapBlock D huniform hCc, compl_compl]
    exact hlow.not_dominates

/-- **THE DUAL SHARE LAW.**  When two two-low triples of a uniform `(6,3)` design share exactly
one atom `a`, that atom has share below `1/3`.

The Naimark dual carries the complementary projector.  Its two complements `Cᶜ`, `Tᶜ` are
two-low, they share exactly the atom `f`, and they both miss `a`.  The share law
`Gtz.share_gt_two_thirds_of_shareOne` on the dual gives `1 - s_a > 2/3`.  In the hand proof this
is the relation-space probe: `(1 - P) W_C` and `(1 - P) W_T` meet in the three-dimensional
relation space.  The bound is sharp: the extremal of the cross law sits at `s_a = 1/3`. -/
theorem share_lt_one_third_of_shareOne (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C T : Finset (Fin 6)} (hC : C.card = 3)
    (hT : T.card = 3) (hlowC : IsTwoLow D C) (hlowT : IsTwoLow D T) {a f : Fin 6}
    (hinter : C ∩ T = {a}) (hout : (C ∪ T)ᶜ = {f}) :
    projectionOfDesign D a a < 1 / 3 := by
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 3) := exists_naimarkDual D (by norm_num)
  have huniform' : ∀ c, N.dual.weight c = 1 / 6 := fun c => huniform c
  have hinter' : Cᶜ ∩ Tᶜ = {f} := by rw [← Finset.compl_union, hout]
  have hout' : (Cᶜ ∪ Tᶜ)ᶜ = {a} := by rw [← Finset.compl_inter, compl_compl, hinter]
  have hdual := share_gt_two_thirds_of_shareOne N.dual huniform' (card_compl_three hC)
    (card_compl_three hT) (isTwoLow_naimarkDual_compl D huniform N hC hlowC)
    (isTwoLow_naimarkDual_compl D huniform N hT hlowT) hinter' hout'
  rw [projectionOfDesign_naimarkDual_of_uniform D huniform N, Matrix.sub_apply,
    Matrix.one_apply_eq] at hdual
  linarith

/-! ## 3. The chart spectrum of a two-low triple, and the coupling -/

/-- Three distinct indices of `Fin 3` exhaust it. -/
private theorem eq_or_eq_or_eq_of_distinct {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (k : Fin 3) : k = i ∨ k = j ∨ k = l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases k <;> simp_all

/-- Three distinct indices of `Fin 3` read every product and every sum. -/
private theorem prod_sum_fin_three_of_distinct {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (g : Fin 3 → ℝ) :
    ∏ k, g k = g i * g j * g l ∧ ∑ k, g k = g i + g j + g l := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_or_eq_or_eq_of_distinct hij hil hjl k
  have hi : i ∉ ({j, l} : Finset (Fin 3)) := by simp [hij, hil]
  have hj : j ∉ ({l} : Finset (Fin 3)) := by simp [hjl]
  rw [huniv, Finset.prod_insert hi, Finset.prod_insert hj, Finset.prod_singleton,
    Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_singleton]
  constructor <;> ring

/-- The chart quadratic form of an atom gap is the selected squared readings minus the length. -/
private theorem quad_subsetSum_sub_one (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (z : Fin 3 → ℝ) :
    z ⬝ᵥ ((subsetSum D C - 1) *ᵥ z) = ∑ c ∈ C, (D.atom c ⬝ᵥ z) ^ 2 - z ⬝ᵥ z := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, subsetSum, Matrix.sum_mulVec,
    dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hrow : atomMatrix (D.atom c) *ᵥ z = (D.atom c ⬝ᵥ z) • D.atom c := by
    funext i
    simp only [atomMatrix, Matrix.mulVec, Matrix.vecMulVec, dotProduct, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrow, dotProduct_smul, smul_eq_mul, dotProduct_comm z (D.atom c)]
  ring

/-- A symmetric form is bounded by its largest eigenvalue: `zᵀ H z ≤ top · |z|²`. -/
private theorem dotProduct_mulVec_le_of_eigenvalues_le {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsHermitian) {top : ℝ} (hle : ∀ k, hH.eigenvalues k ≤ top) (z : Fin 3 → ℝ) :
    z ⬝ᵥ (H *ᵥ z) ≤ top * (z ⬝ᵥ z) := by
  have hsymm : Hᵀ = H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH.eq
  have hpsd := posSemidef_smul_one_sub_of_eigenvalues_le hsymm hle
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 z
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hq
  linarith

/-- **THE CHART SPECTRUM OF A TWO-LOW TRIPLE.**  The chart gap `H_C = S_C - 1` of a two-low
triple of a uniform `(6,3)` design has two eigenvalues in `[-1, 0)` and one positive eigenvalue
that bounds its quadratic form.  The three eigenvalues carry the triple determinant, the
complementary determinant and the trace:

  `216 D_C = e_i e_j e_l`,  `216 D_{Cᶜ} = (4 - e_i)(4 - e_j)(4 - e_l)`,
  `e_i + e_j + e_l = Σ_{c ∈ C} |a_c|² - 3`. -/
theorem chart_spectrum_of_isTwoLow (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {C : Finset (Fin 6)} (hC : C.card = 3) (hlow : IsTwoLow D C) :
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l
      ∧ -1 ≤ (subsetSum_sub_one_isHermitian D C).eigenvalues i
      ∧ (subsetSum_sub_one_isHermitian D C).eigenvalues i < 0
      ∧ -1 ≤ (subsetSum_sub_one_isHermitian D C).eigenvalues j
      ∧ (subsetSum_sub_one_isHermitian D C).eigenvalues j < 0
      ∧ 0 < (subsetSum_sub_one_isHermitian D C).eigenvalues l
      ∧ (∀ z : Fin 3 → ℝ, z ⬝ᵥ ((subsetSum D C - 1) *ᵥ z)
          ≤ (subsetSum_sub_one_isHermitian D C).eigenvalues l * (z ⬝ᵥ z))
      ∧ 216 * uniformTripleDet D C
          = (subsetSum_sub_one_isHermitian D C).eigenvalues i
            * (subsetSum_sub_one_isHermitian D C).eigenvalues j
            * (subsetSum_sub_one_isHermitian D C).eigenvalues l
      ∧ 216 * uniformTripleDet D Cᶜ
          = (4 - (subsetSum_sub_one_isHermitian D C).eigenvalues i)
            * (4 - (subsetSum_sub_one_isHermitian D C).eigenvalues j)
            * (4 - (subsetSum_sub_one_isHermitian D C).eigenvalues l)
      ∧ (subsetSum_sub_one_isHermitian D C).eigenvalues i
          + (subsetSum_sub_one_isHermitian D C).eigenvalues j
          + (subsetSum_sub_one_isHermitian D C).eigenvalues l
          = ∑ c ∈ C, leverageOf (D.atom c) - 3 := by
  set hH := subsetSum_sub_one_isHermitian D C with hHdef
  have hdet : 0 < (subsetSum D C - 1).det := by
    rw [← uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform hC]
    have := hlow.det_pos
    positivity
  obtain ⟨i, j, l, hij, hil, hjl, hi, hj, hl⟩ :=
    (det_pos_and_not_posSemidef_iff hH).mp ⟨hdet, hlow.not_dominates⟩
  obtain ⟨hprod, hsum⟩ := prod_sum_fin_three_of_distinct hij hil hjl hH.eigenvalues
  obtain ⟨hprod4, -⟩ :=
    prod_sum_fin_three_of_distinct hij hil hjl fun k => 4 - hH.eigenvalues k
  have hfloor : ∀ k, -1 ≤ hH.eigenvalues k := by
    intro k
    have hshift :
        (subsetSum D C - 1 - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
      have hsame : subsetSum D C - 1 - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          = subsetSum D C := by
        rw [neg_one_smul, sub_neg_eq_add, sub_add_cancel]
      rw [hsame]
      exact posSemidef_subsetSum D C
    exact eigenvalue_ge_of_posSemidef_sub_smul_one hH (-1) hshift k
  have htop : ∀ k, hH.eigenvalues k ≤ hH.eigenvalues l := by
    intro k
    rcases eq_or_eq_or_eq_of_distinct hij hil hjl k with rfl | rfl | rfl
    · linarith
    · linarith
    · exact le_rfl
  refine ⟨i, j, l, hij, hil, hjl, hfloor i, hi, hfloor j, hj, hl,
    dotProduct_mulVec_le_of_eigenvalues_le hH htop, ?_, ?_, ?_⟩
  · rw [uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform hC,
      det_eq_prod_eigenvalues_three hH, ← hprod, Fin.prod_univ_three]
  · have hCc := card_compl_three hC
    have hmirror := subsetSum_add_subsetSum_compl_of_uniformWeight D huniform C
    have hshape :
        subsetSum D Cᶜ - 1 = Matrix.scalar (Fin 3) (4 : ℝ) - (subsetSum D C - 1) := by
      rw [← smul_one_eq_scalar, eq_sub_of_add_eq' hmirror]
      norm_num
      module
    rw [uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform hCc, hshape,
      det_scalar_sub_eq_prod_eigenvalues hH 4]
    exact hprod4
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [Matrix.trace_sub, trace_subsetSum, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [← hsum]
    push_cast at htr
    linarith

/-- **THE COUPLING LEMMA.**  Let `H_C`, `H_T` be symmetric `3 x 3` forms with
`zᵀ H_C z + zᵀ H_T z ≥ 4 |z|²` on the plane `x^⊥`.  Then the top of `H_C` and the larger of any
two eigenvalues of `H_T` add to at least `4`.  The two eigenvectors span a plane that meets
`x^⊥` in a nonzero probe `z`, where `zᵀ H_T z ≤ max · |z|²` and `zᵀ H_C z ≤ top · |z|²`. -/
theorem four_le_top_add_max_of_plane_bound {HC HT : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : HT.IsHermitian) {top : ℝ} (htop : ∀ z : Fin 3 → ℝ, z ⬝ᵥ (HC *ᵥ z) ≤ top * (z ⬝ᵥ z))
    (x : Fin 3 → ℝ)
    (hplane : ∀ z : Fin 3 → ℝ, z ⬝ᵥ x = 0 → 4 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (HC *ᵥ z) + z ⬝ᵥ (HT *ᵥ z))
    {i j : Fin 3} (hij : i ≠ j) :
    4 ≤ top + max (hT.eigenvalues i) (hT.eigenvalues j) := by
  obtain ⟨α, β, hcoeff, horth⟩ := exists_eigen_combination_orthogonal hT i j x
  have hform := dotProduct_mulVec_eigen_combination hT hij α β
  have hnorm : (α • (⇑(hT.eigenvectorBasis i) : Fin 3 → ℝ) + β • ⇑(hT.eigenvectorBasis j))
      ⬝ᵥ (α • (⇑(hT.eigenvectorBasis i) : Fin 3 → ℝ) + β • ⇑(hT.eigenvectorBasis j))
      = α ^ 2 + β ^ 2 := by
    have hii := eigenvectorBasis_dotProduct_self hT i
    have hjj := eigenvectorBasis_dotProduct_self hT j
    have hij' := eigenvectorBasis_dotProduct_ne hT hij
    have hji := eigenvectorBasis_dotProduct_ne hT (Ne.symm hij)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hii, hjj, hij',
      hji, smul_eq_mul]
    ring
  have hpos : 0 < α ^ 2 + β ^ 2 := by
    rcases hcoeff with hα | hβ
    · have : 0 < α ^ 2 := by positivity
      nlinarith [sq_nonneg β]
    · have : 0 < β ^ 2 := by positivity
      nlinarith [sq_nonneg α]
  have hmaxi := le_max_left (hT.eigenvalues i) (hT.eigenvalues j)
  have hmaxj := le_max_right (hT.eigenvalues i) (hT.eigenvalues j)
  have hlow := mul_le_mul_of_nonneg_right hmaxi (sq_nonneg α)
  have hlow' := mul_le_mul_of_nonneg_right hmaxj (sq_nonneg β)
  have h1 := hplane _ horth
  have h2 := htop (α • (⇑(hT.eigenvectorBasis i) : Fin 3 → ℝ) + β • ⇑(hT.eigenvectorBasis j))
  rw [hnorm] at h1 h2
  rw [hform] at h1
  by_contra hlt
  push Not at hlt
  nlinarith [mul_lt_mul_of_pos_right hlt hpos]

/-- **THE SHARE-ONE PLANE BOUND.**  When `C ∩ T = {a}` and `(C ∪ T)ᶜ = {f}`, the two chart gaps
add to at least `4 |z|²` on the plane `a_f^⊥`: there `S_C + S_T = 6 + a_a a_aᵀ - a_f a_fᵀ`. -/
theorem shareOne_chart_plane_bound (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {C T : Finset (Fin 6)} {a f : Fin 6} (hinter : C ∩ T = {a}) (hout : (C ∪ T)ᶜ = {f})
    (z : Fin 3 → ℝ) (hz : z ⬝ᵥ D.atom f = 0) :
    4 * (z ⬝ᵥ z)
      ≤ z ⬝ᵥ ((subsetSum D C - 1) *ᵥ z) + z ⬝ᵥ ((subsetSum D T - 1) *ᵥ z) := by
  rw [quad_subsetSum_sub_one, quad_subsetSum_sub_one]
  have hunion := Finset.sum_union_inter (s₁ := C) (s₂ := T) (f := fun x => (D.atom x ⬝ᵥ z) ^ 2)
  have hsplit := Finset.sum_add_sum_compl (C ∪ T) (fun x => (D.atom x ⬝ᵥ z) ^ 2)
  rw [hout, Finset.sum_singleton, sum_sq_reading_eq_six_of_uniform D huniform z] at hsplit
  rw [hinter, Finset.sum_singleton] at hunion
  have hf : D.atom f ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hz
  rw [hf] at hsplit
  nlinarith [sq_nonneg (D.atom a ⬝ᵥ z)]

/-! ## 4. The six triples through `f` that miss `a` -/

/-- Six distinct labels exhaust `Fin 6`. -/
private theorem univ_eq_of_nodup_six {a b c d e f : Fin 6} (hnodup : [a, b, c, d, e, f].Nodup) :
    [a, b, c, d, e, f].toFinset = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup hnodup]
  rfl

/-- A sum over `Fin 6`, read along six distinct labels. -/
private theorem sum_fin_six_of_nodup {a b c d e f : Fin 6} (hnodup : [a, b, c, d, e, f].Nodup)
    (g : Fin 6 → ℝ) : ∑ x, g x = g a + g b + g c + g d + g e + g f := by
  rw [← univ_eq_of_nodup_six hnodup, List.sum_toFinset _ hnodup]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Every label is one of six distinct labels. -/
private theorem eq_of_nodup_six {a b c d e f : Fin 6} (hnodup : [a, b, c, d, e, f].Nodup)
    (x : Fin 6) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f := by
  have hx : x ∈ [a, b, c, d, e, f].toFinset := by
    rw [univ_eq_of_nodup_six hnodup]
    exact Finset.mem_univ x
  simpa using hx

/-- The gap determinant of three labels is symmetric in the last two. -/
private theorem det_gapBlock_swap_last (D : WeightedDesign 6 3) (x y z : Fin 6) :
    (gapBlock D ![x, y, z]).det = (gapBlock D ![x, z, y]).det := by
  rw [det_gapBlock_vecCons_expand, det_gapBlock_vecCons_expand, uniformGap_apply_symm D z y]
  ring

/-- The gap determinant of three labels is symmetric in the first two. -/
private theorem det_gapBlock_swap_first (D : WeightedDesign 6 3) (x y z : Fin 6) :
    (gapBlock D ![x, y, z]).det = (gapBlock D ![y, x, z]).det := by
  rw [det_gapBlock_vecCons_expand, det_gapBlock_vecCons_expand, uniformGap_apply_symm D y x]
  ring

/-- A repeated label kills the gap determinant: first and last. -/
private theorem det_gapBlock_repeat_first (D : WeightedDesign 6 3) (x y : Fin 6) :
    (gapBlock D ![x, y, x]).det = 0 := by
  rw [det_gapBlock_vecCons_expand, uniformGap_apply_symm D y x]
  ring

/-- A repeated label kills the gap determinant: second and last. -/
private theorem det_gapBlock_repeat_last (D : WeightedDesign 6 3) (x y : Fin 6) :
    (gapBlock D ![x, y, y]).det = 0 := by
  rw [det_gapBlock_vecCons_expand]
  ring

/-- **THE PAIR LAW, READ ALONG SIX LABELS.**  The four-completion sum of the pair `{f, y}` is the
full sum over the six labels, because the two repeated triples vanish. -/
private theorem pair_law_six (D : WeightedDesign 6 3) {a b c d e f : Fin 6}
    (hnodup : [a, b, c, d, e, f].Nodup) {y : Fin 6} (hfy : f ≠ y) :
    (gapBlock D ![f, y, a]).det + (gapBlock D ![f, y, b]).det + (gapBlock D ![f, y, c]).det
        + (gapBlock D ![f, y, d]).det + (gapBlock D ![f, y, e]).det
        + (gapBlock D ![f, y, f]).det
      = 2 / 3 * (uniformGap D f f * uniformGap D y y - uniformGap D f y * uniformGap D f y)
        - 5 / 36 * (uniformGap D f f + uniformGap D y y) := by
  rw [← sum_compl_det_gapBlock D hfy,
    ← sum_fin_six_of_nodup hnodup fun x => (gapBlock D ![f, y, x]).det]
  have hsplit := Finset.sum_add_sum_compl ({f, y} : Finset (Fin 6))
    fun x => (gapBlock D ![f, y, x]).det
  rw [Finset.sum_pair hfy, det_gapBlock_repeat_first, det_gapBlock_repeat_last, add_zero,
    zero_add] at hsplit
  exact hsplit.symm

/-- **THE SIX-TRIPLE IDENTITY.**  For six distinct labels of a uniform `(6,3)` design, the six
triples through `f` that miss `a` carry the determinant sum

  `D_{bdf} + D_{bef} + D_{cdf} + D_{cef} + D_{bcf} + D_{def}
    = -(2/3)(s_a s_f - P_af²) + (5/12) s_f + (1/4) s_a - 5/18`.

The pair laws of `{f, b}`, `{f, c}`, `{f, d}`, `{f, e}` count each of the six triples twice and
each triple `{f, a, y}` once.  The pair law of `{f, a}` removes the second count.  The trace
`tr K = 2` and the square law `(K K)_ff = (2/3) K_ff + 5/36` close the sum. -/
theorem sum_six_triples_through_miss (D : WeightedDesign 6 3) {a b c d e f : Fin 6}
    (hnodup : [a, b, c, d, e, f].Nodup) :
    uniformTripleDet D {b, d, f} + uniformTripleDet D {b, e, f} + uniformTripleDet D {c, d, f}
        + uniformTripleDet D {c, e, f} + uniformTripleDet D {b, c, f} + uniformTripleDet D {d, e, f}
      = -(2 / 3) * (projectionOfDesign D a a * projectionOfDesign D f f
            - projectionOfDesign D a f ^ 2)
        + 5 / 12 * projectionOfDesign D f f + 1 / 4 * projectionOfDesign D a a - 5 / 18 := by
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hnd
  obtain ⟨⟨hab, hac, had, hae, haf, -⟩, ⟨hbc, hbd, hbe, hbf, -⟩, ⟨hcd, hce, hcf, -⟩,
    ⟨hde, hdf, -⟩, ⟨hef, -⟩, -, -⟩ := hnd
  -- the six determinants as gap determinants led by `f`
  have hbdf : uniformTripleDet D {b, d, f} = (gapBlock D ![f, b, d]).det := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hbd hbf hdf, det_gapBlock_swap_last,
      det_gapBlock_swap_first]
  have hbef : uniformTripleDet D {b, e, f} = (gapBlock D ![f, b, e]).det := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hbe hbf hef, det_gapBlock_swap_last,
      det_gapBlock_swap_first]
  have hcdf : uniformTripleDet D {c, d, f} = (gapBlock D ![f, c, d]).det := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hcd hcf hdf, det_gapBlock_swap_last,
      det_gapBlock_swap_first]
  have hcef : uniformTripleDet D {c, e, f} = (gapBlock D ![f, c, e]).det := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hce hcf hef, det_gapBlock_swap_last,
      det_gapBlock_swap_first]
  have hbcf : uniformTripleDet D {b, c, f} = (gapBlock D ![f, b, c]).det := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hbc hbf hcf, det_gapBlock_swap_last,
      det_gapBlock_swap_first]
  have hdef : uniformTripleDet D {d, e, f} = (gapBlock D ![f, d, e]).det := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hde hdf hef, det_gapBlock_swap_last,
      det_gapBlock_swap_first]
  rw [hbdf, hbef, hcdf, hcef, hbcf, hdef]
  -- the five pair laws through `f`
  have hPa := pair_law_six D hnodup (Ne.symm haf)
  have hPb := pair_law_six D hnodup (Ne.symm hbf)
  have hPc := pair_law_six D hnodup (Ne.symm hcf)
  have hPd := pair_law_six D hnodup (Ne.symm hdf)
  have hPe := pair_law_six D hnodup (Ne.symm hef)
  simp only [det_gapBlock_repeat_first, det_gapBlock_repeat_last, add_zero, zero_add]
    at hPa hPb hPc hPd hPe
  rw [det_gapBlock_swap_last D f b a] at hPb
  rw [det_gapBlock_swap_last D f c a, det_gapBlock_swap_last D f c b] at hPc
  rw [det_gapBlock_swap_last D f d a, det_gapBlock_swap_last D f d b,
    det_gapBlock_swap_last D f d c] at hPd
  rw [det_gapBlock_swap_last D f e a, det_gapBlock_swap_last D f e b,
    det_gapBlock_swap_last D f e c, det_gapBlock_swap_last D f e d] at hPe
  -- the trace and the square law along the six labels
  have htrace := sum_uniformGap_diag D
  rw [sum_fin_six_of_nodup hnodup] at htrace
  have hsquare := sum_uniformGap_mul_uniformGap D f f
  rw [sum_fin_six_of_nodup hnodup, uniformGap_apply_symm D a f,
    uniformGap_apply_symm D b f, uniformGap_apply_symm D c f, uniformGap_apply_symm D d f,
    uniformGap_apply_symm D e f] at hsquare
  simp only [↓reduceIte, mul_one] at hsquare
  have hKfa : uniformGap D f a = projectionOfDesign D a f := by
    rw [uniformGap_apply_symm, uniformGap_offDiag D haf]
  rw [uniformGap_diag D a] at htrace hPa
  rw [uniformGap_diag D f] at htrace hsquare hPa hPb hPc hPd hPe
  rw [hKfa] at hsquare hPa
  linear_combination (1 / 2 : ℝ) * (hPb + hPc + hPd + hPe - hPa)
    + ((projectionOfDesign D f f - 1 / 6) / 3 - 5 / 72) * htrace - (1 / 3 : ℝ) * hsquare

/-! ## 5. The share-one cross law -/

/-- **THE SHARE-ONE CROSS LAW, SUM FORM.**  Let `{a, b, c}` and `{a, d, e}` be two-low triples
of a uniform `(6,3)` design and `f` the sixth atom.  The four cross determinants add to more than
four times the two two-low determinants:

  `4 (D_{abc} + D_{ade}) < D_{bdf} + D_{bef} + D_{cdf} + D_{cef}`.

The exact form is `216 (Σ_cross - 4 D_C - 4 D_T) = 144 x y + 144 P_af² + g(e) + g(e')` with
`x = s_f - 2/3 > 0`, `y = 1/3 - s_a > 0`.  The block bound and the coupling give
`g(e) + g(e') ≥ -4 (max(e_i, e_j) + max(e_i', e_j')) > 0`.  The measured floor of the left gap is
`1/12`, at the limit `D_C = D_T = 0`, `s_a = 1/3`, `s_f = 2/3`, `P_af = 0`. -/
theorem sum_shareOneCross_gt_four_mul (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {a b c d e f : Fin 6}
    (hnodup : [a, b, c, d, e, f].Nodup) (hlowC : IsTwoLow D {a, b, c})
    (hlowT : IsTwoLow D {a, d, e}) :
    4 * (uniformTripleDet D {a, b, c} + uniformTripleDet D {a, d, e})
      < uniformTripleDet D {b, d, f} + uniformTripleDet D {b, e, f}
        + uniformTripleDet D {c, d, f} + uniformTripleDet D {c, e, f} := by
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hnd
  obtain ⟨⟨hab, hac, had, hae, haf, -⟩, ⟨hbc, hbd, hbe, hbf, -⟩, ⟨hcd, hce, hcf, -⟩,
    ⟨hde, hdf, -⟩, ⟨hef, -⟩, -, -⟩ := hnd
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hda := Ne.symm had
  have hea := Ne.symm hae
  have hfa := Ne.symm haf
  have hcb := Ne.symm hbc
  have hdb := Ne.symm hbd
  have heb := Ne.symm hbe
  have hfb := Ne.symm hbf
  have hdc := Ne.symm hcd
  have hec := Ne.symm hce
  have hfc := Ne.symm hcf
  have hed := Ne.symm hde
  have hfd := Ne.symm hdf
  have hfe := Ne.symm hef
  -- the Finset shape of the configuration
  have hC : ({a, b, c} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hT : ({a, d, e} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, d, e, had, hae, hde, rfl⟩
  have hinter : ({a, b, c} : Finset (Fin 6)) ∩ {a, d, e} = {a} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [*]
  have hout : (({a, b, c} : Finset (Fin 6)) ∪ {a, d, e})ᶜ = {f} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [*]
  have hCc : ({a, b, c} : Finset (Fin 6))ᶜ = {d, e, f} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [*]
  have hTc : ({a, d, e} : Finset (Fin 6))ᶜ = {b, c, f} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [*]
  have hinter' : ({a, d, e} : Finset (Fin 6)) ∩ {a, b, c} = {a} := by
    rw [Finset.inter_comm, hinter]
  have hout' : (({a, d, e} : Finset (Fin 6)) ∪ {a, b, c})ᶜ = {f} := by
    rw [Finset.union_comm, hout]
  -- the two share laws
  have hx := share_gt_two_thirds_of_shareOne D huniform hC hT hlowC hlowT hinter hout
  have hy := share_lt_one_third_of_shareOne D huniform hC hT hlowC hlowT hinter hout
  -- the two chart spectra
  obtain ⟨i, j, l, hij, -, -, hi₀, hi, hj₀, hj, -, htopC, hprodC, hcompC, htrC⟩ :=
    chart_spectrum_of_isTwoLow D huniform hC hlowC
  obtain ⟨i', j', l', hij', -, -, hi₀', hi', hj₀', hj', -, htopT, hprodT, hcompT, htrT⟩ :=
    chart_spectrum_of_isTwoLow D huniform hT hlowT
  rw [hCc] at hcompC
  rw [hTc] at hcompT
  -- the coupling, both ways
  have hWC := four_le_top_add_max_of_plane_bound (subsetSum_sub_one_isHermitian D {a, d, e})
    htopC (D.atom f) (fun z hz => shareOne_chart_plane_bound D huniform hinter hout z hz) hij'
  have hWT := four_le_top_add_max_of_plane_bound (subsetSum_sub_one_isHermitian D {a, b, c})
    htopT (D.atom f) (fun z hz => shareOne_chart_plane_bound D huniform hinter' hout' z hz) hij
  set eC := (subsetSum_sub_one_isHermitian D {a, b, c}).eigenvalues with heC
  set eT := (subsetSum_sub_one_isHermitian D {a, d, e}).eigenvalues with heT
  have hmC : max (eC i) (eC j) < 0 := max_lt hi hj
  have hmT : max (eT i') (eT j') < 0 := max_lt hi' hj'
  -- the two block bounds
  have hbC := shareOne_block_bound hi₀ hi hj₀ hj (by linarith : 4 ≤ eC l)
  have hbT := shareOne_block_bound hi₀' hi' hj₀' hj' (by linarith : 4 ≤ eT l')
  -- the six-triple identity and the traces in shares
  have hid := sum_six_triples_through_miss D hnodup
  have hlev : ∀ x, leverageOf (D.atom x) = 6 * projectionOfDesign D x x := by
    intro x
    rw [projectionOfDesign_diagonal, huniform x]
    ring
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, hlev, hlev, hlev] at htrC
  rw [Finset.sum_insert (by simp [had, hae]), Finset.sum_insert (by simp [hde]),
    Finset.sum_singleton, hlev, hlev, hlev] at htrT
  have hshares := sum_uniformGap_diag D
  rw [sum_fin_six_of_nodup hnodup, uniformGap_diag, uniformGap_diag, uniformGap_diag,
    uniformGap_diag, uniformGap_diag, uniformGap_diag] at hshares
  have hxy : 0 < (projectionOfDesign D f f - 2 / 3) * (1 / 3 - projectionOfDesign D a a) :=
    mul_pos (by linarith) (by linarith)
  have hsq := sq_nonneg (projectionOfDesign D a f)
  have hkey : 216 * (uniformTripleDet D {b, d, f} + uniformTripleDet D {b, e, f}
        + uniformTripleDet D {c, d, f} + uniformTripleDet D {c, e, f}
        - 4 * (uniformTripleDet D {a, b, c} + uniformTripleDet D {a, d, e}))
      = 144 * ((projectionOfDesign D f f - 2 / 3) * (1 / 3 - projectionOfDesign D a a))
        + 144 * projectionOfDesign D a f ^ 2
        + (28 - 7 * (eC i + eC j + eC l) - (4 - eC i) * (4 - eC j) * (4 - eC l)
            - 4 * (eC i * eC j * eC l))
        + (28 - 7 * (eT i' + eT j' + eT l') - (4 - eT i') * (4 - eT j') * (4 - eT l')
            - 4 * (eT i' * eT j' * eT l')) := by
    linear_combination 216 * hid - hcompC - hcompT - 4 * hprodC - 4 * hprodT + 7 * htrC
      + 7 * htrT + 42 * hshares
  nlinarith [hkey, hbC, hbT, hWC, hWT, hmC, hmT, hxy, hsq]

/-- **THE CROSS-FAMILY LAW HOLDS.**  `Gtz.UniformShareOneCrossFamily` is a theorem, with no use
of its order hypothesis: the mean of the four cross determinants exceeds `D_{abc} + D_{ade}`. -/
theorem uniformShareOneCrossFamily_holds : UniformShareOneCrossFamily := by
  intro D huniform a b c d e f hnodup hlowC hlowT _hle
  have hsum := sum_shareOneCross_gt_four_mul D huniform hnodup hlowC hlowT
  have hTpos := hlowT.det_pos
  by_contra hnone
  push Not at hnone
  have h1 := hnone {b, d, f} (by simp [shareOneCrossFamily])
  have h2 := hnone {b, e, f} (by simp [shareOneCrossFamily])
  have h3 := hnone {c, d, f} (by simp [shareOneCrossFamily])
  have h4 := hnone {c, e, f} (by simp [shareOneCrossFamily])
  linarith

/-- **U FROM THE SIX-FAMILY LAW ALONE.**  With the cross-family law proved, the uniqueness of the
two-negative triple at a TOP1 failure reduces to the share-two six-family law. -/
theorem uniformTopOneUniqueTwoNegative_of_sixFamily (hsix : UniformShareTwoSixFamily) :
    UniformTopOneUniqueTwoNegative :=
  uniformTopOneUniqueTwoNegative_of_familyLaws hsix uniformShareOneCrossFamily_holds

/-! ## 6. The Givens rotation of a pair of atoms

A rotation of the two rows `x`, `y` of the scaled frame by an angle keeps the frame orthonormal.
At the uniform weight it is a new uniform design.  It keeps the atom sum of every set that holds
both atoms or neither, so it keeps their determinants and their two-low status.  It moves the two
triples `{u, v, x}`, `{u, v, y}` along one quadratic form and keeps their sum. -/

/-- A rotation of two vectors keeps the sum of their atom matrices. -/
private theorem atomMatrix_rotate_add (u v : Fin 3 → ℝ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    atomMatrix (c • u + s • v) + atomMatrix ((-s) • u + c • v)
      = atomMatrix u + atomMatrix v := by
  ext i j
  simp only [atomMatrix, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (u i * u j + v i * v j) * hcs

/-- A quadratic form on a rotated pair: the difference and the sum. -/
private theorem quad_rotate (N : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) (c s : ℝ) :
    (c • u + s • v) ⬝ᵥ (N *ᵥ (c • u + s • v))
        - ((-s) • u + c • v) ⬝ᵥ (N *ᵥ ((-s) • u + c • v))
      = (c ^ 2 - s ^ 2) * (u ⬝ᵥ (N *ᵥ u) - v ⬝ᵥ (N *ᵥ v))
        + 2 * c * s * (u ⬝ᵥ (N *ᵥ v) + v ⬝ᵥ (N *ᵥ u))
      ∧ (c • u + s • v) ⬝ᵥ (N *ᵥ (c • u + s • v))
        + ((-s) • u + c • v) ⬝ᵥ (N *ᵥ ((-s) • u + c • v))
      = (c ^ 2 + s ^ 2) * (u ⬝ᵥ (N *ᵥ u) + v ⬝ᵥ (N *ᵥ v)) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  constructor <;> ring

/-- Every traceless binary quadratic form has a unit isotropic vector. -/
private theorem exists_rotation_equalizing (X Y : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ (c ^ 2 - s ^ 2) * X + 2 * c * s * Y = 0 := by
  by_cases hX : X = 0
  · exact ⟨1, 0, by norm_num, by rw [hX]; ring⟩
  · have hX2 : 0 < X ^ 2 := by positivity
    set r := Real.sqrt (X ^ 2 + Y ^ 2) with hrdef
    have hr : r ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
    have hpos : 0 < (Y + r) ^ 2 + X ^ 2 := by positivity
    set n := Real.sqrt ((Y + r) ^ 2 + X ^ 2) with hndef
    have hn : n ^ 2 = (Y + r) ^ 2 + X ^ 2 := Real.sq_sqrt hpos.le
    have hn0 : n ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨(Y + r) / n, -X / n, ?_, ?_⟩
    · rw [div_pow, neg_div, neg_sq, div_pow, ← add_div, ← hn]
      exact div_self (pow_ne_zero 2 hn0)
    · have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn0
      field_simp
      linear_combination X * hr

/-- Two sums over a set that holds `x` and `y` agree when the summands agree off the pair and
their pair sums agree. -/
private theorem sum_eq_of_pair_sum_eq {M : Type*} [AddCommMonoid M] {R : Finset (Fin 6)}
    {x y : Fin 6} (hxy : x ≠ y) (hx : x ∈ R) (hy : y ∈ R) (g h : Fin 6 → M)
    (hpair : g x + g y = h x + h y) (hrest : ∀ i, i ≠ x → i ≠ y → g i = h i) :
    ∑ i ∈ R, g i = ∑ i ∈ R, h i := by
  have hy' : y ∈ R.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  rw [← Finset.add_sum_erase R g hx, ← Finset.add_sum_erase (R.erase x) g hy',
    ← Finset.add_sum_erase R h hx, ← Finset.add_sum_erase (R.erase x) h hy', ← add_assoc,
    ← add_assoc, hpair]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_erase] at hi
  exact hrest i hi.2.1 hi.1

/-- The atoms of a design after the Givens rotation of the pair `x`, `y` by `(c, s)`. -/
noncomputable def pairRotatedAtom (D : WeightedDesign 6 3) (x y : Fin 6) (c s : ℝ) (i : Fin 6) :
    Fin 3 → ℝ :=
  if i = x then c • D.atom x + s • D.atom y
  else if i = y then (-s) • D.atom x + c • D.atom y else D.atom i

private theorem pairRotatedAtom_first (D : WeightedDesign 6 3) (x y : Fin 6) (c s : ℝ) :
    pairRotatedAtom D x y c s x = c • D.atom x + s • D.atom y := by
  simp [pairRotatedAtom]

private theorem pairRotatedAtom_second (D : WeightedDesign 6 3) {x y : Fin 6} (hxy : x ≠ y)
    (c s : ℝ) : pairRotatedAtom D x y c s y = (-s) • D.atom x + c • D.atom y := by
  simp [pairRotatedAtom, Ne.symm hxy]

private theorem pairRotatedAtom_other (D : WeightedDesign 6 3) {x y i : Fin 6} (hix : i ≠ x)
    (hiy : i ≠ y) (c s : ℝ) : pairRotatedAtom D x y c s i = D.atom i := by
  simp [pairRotatedAtom, hix, hiy]

/-- **THE GIVENS DESIGN.**  The rotation of the two atoms `x`, `y` of a uniform `(6,3)` design by
a unit vector `(c, s)` is a uniform `(6,3)` design.  Parseval survives because the two rotated
atom matrices add to the two original ones. -/
noncomputable def pairRotatedDesign (D : WeightedDesign 6 3)
    (huniform : ∀ i, D.weight i = 1 / 6) {x y : Fin 6} (hxy : x ≠ y) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) : WeightedDesign 6 3 where
  atom := pairRotatedAtom D x y c s
  weight := D.weight
  weight_pos := D.weight_pos
  weight_sum_one := D.weight_sum_one
  isParseval := by
    have hsum := sum_eq_of_pair_sum_eq hxy (Finset.mem_univ x) (Finset.mem_univ y)
      (fun i => atomMatrix (pairRotatedAtom D x y c s i)) (fun i => atomMatrix (D.atom i))
      (by
        simp only [pairRotatedAtom_first, pairRotatedAtom_second D hxy]
        exact atomMatrix_rotate_add _ _ hcs)
      (fun i hix hiy => by simp only [pairRotatedAtom_other D hix hiy])
    have hP := D.isParseval
    simp only [huniform] at hP ⊢
    rw [← Finset.smul_sum] at hP ⊢
    rw [hsum]
    exact hP

/-- The Givens design keeps the atom sum of every set that holds both rotated atoms. -/
theorem subsetSum_pairRotatedDesign_of_mem (D : WeightedDesign 6 3)
    (huniform : ∀ i, D.weight i = 1 / 6) {x y : Fin 6} (hxy : x ≠ y) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) {R : Finset (Fin 6)} (hx : x ∈ R) (hy : y ∈ R) :
    subsetSum (pairRotatedDesign D huniform hxy hcs) R = subsetSum D R :=
  sum_eq_of_pair_sum_eq hxy hx hy (fun i => atomMatrix (pairRotatedAtom D x y c s i))
    (fun i => atomMatrix (D.atom i))
    (by
      simp only [pairRotatedAtom_first, pairRotatedAtom_second D hxy]
      exact atomMatrix_rotate_add _ _ hcs)
    (fun i hix hiy => by simp only [pairRotatedAtom_other D hix hiy])

/-- The Givens design keeps the atom sum of every set that holds neither rotated atom. -/
theorem subsetSum_pairRotatedDesign_of_not_mem (D : WeightedDesign 6 3)
    (huniform : ∀ i, D.weight i = 1 / 6) {x y : Fin 6} (hxy : x ≠ y) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) {R : Finset (Fin 6)} (hx : x ∉ R) (hy : y ∉ R) :
    subsetSum (pairRotatedDesign D huniform hxy hcs) R = subsetSum D R :=
  Finset.sum_congr rfl fun i hi => by
    show atomMatrix (pairRotatedAtom D x y c s i) = atomMatrix (D.atom i)
    rw [pairRotatedAtom_other D (ne_of_mem_of_not_mem hi hx) (ne_of_mem_of_not_mem hi hy)]

/-- Two uniform designs with the same atom sum on a triple have the same triple determinant. -/
private theorem uniformTripleDet_eq_of_subsetSum_eq {D D' : WeightedDesign 6 3}
    (huniform : ∀ i, D.weight i = 1 / 6) (huniform' : ∀ i, D'.weight i = 1 / 6)
    {R : Finset (Fin 6)} (hR : R.card = 3) (hsum : subsetSum D' R = subsetSum D R) :
    uniformTripleDet D' R = uniformTripleDet D R := by
  have h' := uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D' huniform' hR
  have h := uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform hR
  rw [hsum] at h'
  linarith

/-- Two uniform designs with the same atom sum on a triple agree on its two-low status. -/
private theorem isTwoLow_iff_of_subsetSum_eq {D D' : WeightedDesign 6 3}
    (huniform : ∀ i, D.weight i = 1 / 6) (huniform' : ∀ i, D'.weight i = 1 / 6)
    {R : Finset (Fin 6)} (hR : R.card = 3) (hsum : subsetSum D' R = subsetSum D R) :
    IsTwoLow D' R ↔ IsTwoLow D R := by
  unfold IsTwoLow Dominates
  rw [uniformTripleDet_eq_of_subsetSum_eq huniform huniform' hR hsum, hsum]

/-- The triple `{u, v, w}` through two fixed atoms, as a rank-one update of one fixed form. -/
private theorem mul_216_uniformTripleDet_triple (D : WeightedDesign 6 3)
    (huniform : ∀ i, D.weight i = 1 / 6) {u v w : Fin 6} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) :
    216 * uniformTripleDet D {u, v, w}
      = (atomMatrix (D.atom u) + atomMatrix (D.atom v) - 1).det
        + D.atom w ⬝ᵥ ((atomMatrix (D.atom u) + atomMatrix (D.atom v) - 1).adjugate *ᵥ D.atom w) := by
  rw [uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform
      (Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩), subsetSum,
    Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
    Finset.sum_singleton, ← det_add_atomMatrix_fin_three]
  congr 1
  abel

/-- **THE EQUALIZING ROTATION.**  For four distinct labels `x`, `y`, `u`, `v` of a uniform `(6,3)`
design some Givens rotation of `x`, `y` makes the two triples `{u, v, x}`, `{u, v, y}` equal and
keeps their sum.  With `Q` the adjugate form of `S_{uv} - 1` the two determinants move as
`216 (D_x - D_y) = (c² - s²)(Q(a_x) - Q(a_y)) + 2cs · 2 B(a_x, a_y)`, a traceless binary form
in `(c, s)`, which has a unit zero. -/
theorem exists_pairRotation_equalizing (D : WeightedDesign 6 3)
    (huniform : ∀ i, D.weight i = 1 / 6) {x y u v : Fin 6} (hxy : x ≠ y) (hux : u ≠ x)
    (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v) :
    ∃ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1),
      uniformTripleDet (pairRotatedDesign D huniform hxy hcs) {u, v, x}
          = uniformTripleDet (pairRotatedDesign D huniform hxy hcs) {u, v, y}
        ∧ uniformTripleDet (pairRotatedDesign D huniform hxy hcs) {u, v, x}
            + uniformTripleDet (pairRotatedDesign D huniform hxy hcs) {u, v, y}
          = uniformTripleDet D {u, v, x} + uniformTripleDet D {u, v, y} := by
  set M := atomMatrix (D.atom u) + atomMatrix (D.atom v) - 1 with hM
  set N := M.adjugate with hN
  obtain ⟨c, s, hcs, hzero⟩ := exists_rotation_equalizing
    (D.atom x ⬝ᵥ (N *ᵥ D.atom x) - D.atom y ⬝ᵥ (N *ᵥ D.atom y))
    (D.atom x ⬝ᵥ (N *ᵥ D.atom y) + D.atom y ⬝ᵥ (N *ᵥ D.atom x))
  refine ⟨c, s, hcs, ?_⟩
  have huniform' : ∀ i, (pairRotatedDesign D huniform hxy hcs).weight i = 1 / 6 := huniform
  have hatom_u : (pairRotatedDesign D huniform hxy hcs).atom u = D.atom u :=
    pairRotatedAtom_other D hux huy c s
  have hatom_v : (pairRotatedDesign D huniform hxy hcs).atom v = D.atom v :=
    pairRotatedAtom_other D hvx hvy c s
  have hatom_x : (pairRotatedDesign D huniform hxy hcs).atom x = c • D.atom x + s • D.atom y :=
    pairRotatedAtom_first D x y c s
  have hatom_y : (pairRotatedDesign D huniform hxy hcs).atom y
      = (-s) • D.atom x + c • D.atom y := pairRotatedAtom_second D hxy c s
  have hDx' := mul_216_uniformTripleDet_triple (pairRotatedDesign D huniform hxy hcs) huniform'
    huv hux hvx
  have hDy' := mul_216_uniformTripleDet_triple (pairRotatedDesign D huniform hxy hcs) huniform'
    huv huy hvy
  have hDx := mul_216_uniformTripleDet_triple D huniform huv hux hvx
  have hDy := mul_216_uniformTripleDet_triple D huniform huv huy hvy
  rw [hatom_u, hatom_v, hatom_x] at hDx'
  rw [hatom_u, hatom_v, hatom_y] at hDy'
  rw [← hM, ← hN] at hDx' hDy' hDx hDy
  obtain ⟨hdiff, hsum⟩ := quad_rotate N (D.atom x) (D.atom y) c s
  constructor
  · have : 216 * uniformTripleDet (pairRotatedDesign D huniform hxy hcs) {u, v, x}
        = 216 * uniformTripleDet (pairRotatedDesign D huniform hxy hcs) {u, v, y} := by
      rw [hDx', hDy']
      linear_combination hdiff + hzero
    linarith
  · rw [hcs, one_mul] at hsum
    linarith

/-! ## 7. The share-two law as a pair-sum law -/

/-- **THE PAIR-SUM LAW, the share-two case of U in Givens-invariant form.**  When `{a, b, c}` and
`{a, b, d}` are two-low and the first has the larger determinant, one of four Givens-invariant
quantities beats it: the complement `D_{def}` of the leader, the complement `D_{cef}` of the
second triple, the mean of the two triples `{a, e, f}`, `{b, e, f}`, or the mean of the two
triples `{c, d, e}`, `{c, d, f}`.

Each mean is invariant under the Givens rotation of its free pair, and the rotation reaches equal
values, so this law is EQUIVALENT to `Gtz.UniformShareTwoSixFamily`
(`Gtz.uniformShareTwoSixFamily_iff_pairSumLaw`).

OPEN.  Its least excess is the U-gap `g* = 0.0023053164283110681…`, the least root of
`324113819904 g⁴ - 31131122688 g³ + 1094219604 g² - 14734620 g + 28525` (log
`si3_ugap_kkt.log`, log `sj5_two_reduced.log`).  At the extremal all four quantities tie at
`0.013691`, `D_{abc} = 0.011386`, `D_{abd} = 0`, the pair `{a, b}` is parallel and the pair
`{e, f}` carries the eigenvalue one, so `a, b, c, d` span a plane.  The KKT weights are `0.210` on
`D_{def}`, `0.230` on `D_{cef}` and `0.280` on each pair mean, with the multiplier `0.838` on
`D_{abd} ≥ 0`.  No fixed mean of the four closes the law: the uniform mean fails by `0.0185`, the KKT mean by `0.0137`,
and on the cell where both complements lose the mean of the two pair means fails by `0.00067`. -/
def UniformShareTwoPairSumLaw : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ i, D.weight i = 1 / 6) →
    ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup →
      IsTwoLow D {a, b, c} → IsTwoLow D {a, b, d} →
        uniformTripleDet D {a, b, d} ≤ uniformTripleDet D {a, b, c} →
          uniformTripleDet D {a, b, c} < uniformTripleDet D {d, e, f}
            ∨ uniformTripleDet D {a, b, c} < uniformTripleDet D {c, e, f}
            ∨ 2 * uniformTripleDet D {a, b, c}
                < uniformTripleDet D {a, e, f} + uniformTripleDet D {b, e, f}
            ∨ 2 * uniformTripleDet D {a, b, c}
                < uniformTripleDet D {c, d, e} + uniformTripleDet D {c, d, f}

/-- The pair-sum law gives the six-family law: a mean above the leader has a member above it. -/
theorem uniformShareTwoSixFamily_of_pairSumLaw (h : UniformShareTwoPairSumLaw) :
    UniformShareTwoSixFamily := by
  intro D huniform a b c d e f hnodup hlowC hlowT hle
  rcases h D huniform a b c d e f hnodup hlowC hlowT hle with h1 | h2 | h3 | h4
  · exact ⟨{d, e, f}, by simp [shareTwoSixFamily], h1⟩
  · exact ⟨{c, e, f}, by simp [shareTwoSixFamily], h2⟩
  · by_cases hA : uniformTripleDet D {a, b, c} < uniformTripleDet D {a, e, f}
    · exact ⟨{a, e, f}, by simp [shareTwoSixFamily], hA⟩
    · exact ⟨{b, e, f}, by simp [shareTwoSixFamily], by push Not at hA; linarith⟩
  · by_cases hB : uniformTripleDet D {a, b, c} < uniformTripleDet D {c, d, e}
    · exact ⟨{c, d, e}, by simp [shareTwoSixFamily], hB⟩
    · exact ⟨{c, d, f}, by simp [shareTwoSixFamily], by push Not at hB; linarith⟩

/-- **THE SIX-FAMILY LAW GIVES THE PAIR-SUM LAW.**  Rotate `a`, `b` until `D_{aef} = D_{bef}`, then
rotate `e`, `f` until `D_{cde} = D_{cdf}`.  Each rotation keeps the two two-low triples, the two
complements and the other pair mean.  The six-family law at the rotated design then names a
member above the leader, and each member is one of the four Givens-invariant quantities. -/
theorem pairSumLaw_of_uniformShareTwoSixFamily (h : UniformShareTwoSixFamily) :
    UniformShareTwoPairSumLaw := by
  intro D huniform a b c d e f hnodup hlowC hlowT hle
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hnd
  obtain ⟨⟨hab, hac, had, hae, haf, -⟩, ⟨hbc, hbd, hbe, hbf, -⟩, ⟨hcd, hce, hcf, -⟩,
    ⟨hde, hdf, -⟩, ⟨hef, -⟩, -, -⟩ := hnd
  have card3 : ∀ {x y z : Fin 6}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (Fin 6)).card = 3 :=
    fun hxy hxz hyz => Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩
  -- the first rotation: the pair `a`, `b` against the partner `e`, `f`
  obtain ⟨c₁, s₁, hcs₁, heq₁, hsum₁⟩ := exists_pairRotation_equalizing D huniform hab
    (Ne.symm hae) (Ne.symm hbe) (Ne.symm haf) (Ne.symm hbf) hef
  set D₁ := pairRotatedDesign D huniform hab hcs₁ with hD₁
  have huniform₁ : ∀ i, D₁.weight i = 1 / 6 := huniform
  -- the second rotation: the pair `e`, `f` against the partner `c`, `d`
  obtain ⟨c₂, s₂, hcs₂, heq₂, hsum₂⟩ := exists_pairRotation_equalizing D₁ huniform₁ hef
    hce hcf hde hdf hcd
  set D₂ := pairRotatedDesign D₁ huniform₁ hef hcs₂ with hD₂
  have huniform₂ : ∀ i, D₂.weight i = 1 / 6 := huniform
  -- invariance of a triple that holds both or neither atom of each rotated pair
  have hinv : ∀ {R : Finset (Fin 6)}, R.card = 3 → (a ∈ R ↔ b ∈ R) → (e ∈ R ↔ f ∈ R) →
      subsetSum D₂ R = subsetSum D R := by
    intro R _ hab' hef'
    have h₁ : subsetSum D₁ R = subsetSum D R := by
      by_cases ha : a ∈ R
      · exact subsetSum_pairRotatedDesign_of_mem D huniform hab hcs₁ ha (hab'.mp ha)
      · exact subsetSum_pairRotatedDesign_of_not_mem D huniform hab hcs₁ ha
          (fun hb => ha (hab'.mpr hb))
    have h₂ : subsetSum D₂ R = subsetSum D₁ R := by
      by_cases he : e ∈ R
      · exact subsetSum_pairRotatedDesign_of_mem D₁ huniform₁ hef hcs₂ he (hef'.mp he)
      · exact subsetSum_pairRotatedDesign_of_not_mem D₁ huniform₁ hef hcs₂ he
          (fun hf => he (hef'.mpr hf))
    rw [h₂, h₁]
  have hC₂ := hinv (card3 hab hac hbc) (by simp)
    (by simp [Ne.symm hae, Ne.symm hbe, Ne.symm hce, Ne.symm haf, Ne.symm hbf, Ne.symm hcf])
  have hT₂ := hinv (card3 hab had hbd) (by simp)
    (by simp [Ne.symm hae, Ne.symm hbe, Ne.symm hde, Ne.symm haf, Ne.symm hbf, Ne.symm hdf])
  have hdef₂ := hinv (card3 hde hdf hef) (by simp [had, hae, haf, hbd, hbe, hbf]) (by simp)
  have hcef₂ := hinv (card3 hce hcf hef) (by simp [hac, hae, haf, hbc, hbe, hbf]) (by simp)
  have hlowC₂ : IsTwoLow D₂ {a, b, c} :=
    (isTwoLow_iff_of_subsetSum_eq huniform huniform₂ (card3 hab hac hbc) hC₂).mpr hlowC
  have hlowT₂ : IsTwoLow D₂ {a, b, d} :=
    (isTwoLow_iff_of_subsetSum_eq huniform huniform₂ (card3 hab had hbd) hT₂).mpr hlowT
  have hDC := uniformTripleDet_eq_of_subsetSum_eq huniform huniform₂ (card3 hab hac hbc) hC₂
  have hDT := uniformTripleDet_eq_of_subsetSum_eq huniform huniform₂ (card3 hab had hbd) hT₂
  have hDdef := uniformTripleDet_eq_of_subsetSum_eq huniform huniform₂ (card3 hde hdf hef) hdef₂
  have hDcef := uniformTripleDet_eq_of_subsetSum_eq huniform huniform₂ (card3 hce hcf hef) hcef₂
  -- the pair `{a, e, f}`, `{b, e, f}`: the second rotation keeps both
  have haef : uniformTripleDet D₂ {e, f, a} = uniformTripleDet D₁ {e, f, a} :=
    uniformTripleDet_eq_of_subsetSum_eq huniform₁ huniform₂ (card3 hef (Ne.symm hae) (Ne.symm haf))
      (subsetSum_pairRotatedDesign_of_mem D₁ huniform₁ hef hcs₂ (by simp) (by simp))
  have hbef : uniformTripleDet D₂ {e, f, b} = uniformTripleDet D₁ {e, f, b} :=
    uniformTripleDet_eq_of_subsetSum_eq huniform₁ huniform₂ (card3 hef (Ne.symm hbe) (Ne.symm hbf))
      (subsetSum_pairRotatedDesign_of_mem D₁ huniform₁ hef hcs₂ (by simp) (by simp))
  -- the pair `{c, d, e}`, `{c, d, f}`: the first rotation keeps both
  have hcde : uniformTripleDet D₁ {c, d, e} = uniformTripleDet D {c, d, e} :=
    uniformTripleDet_eq_of_subsetSum_eq huniform huniform₁ (card3 hcd hce hde)
      (subsetSum_pairRotatedDesign_of_not_mem D huniform hab hcs₁ (by simp [hac, had, hae])
        (by simp [hbc, hbd, hbe]))
  have hcdf : uniformTripleDet D₁ {c, d, f} = uniformTripleDet D {c, d, f} :=
    uniformTripleDet_eq_of_subsetSum_eq huniform huniform₁ (card3 hcd hcf hdf)
      (subsetSum_pairRotatedDesign_of_not_mem D huniform hab hcs₁ (by simp [hac, had, haf])
        (by simp [hbc, hbd, hbf]))
  have hle₂ : uniformTripleDet D₂ {a, b, d} ≤ uniformTripleDet D₂ {a, b, c} := by
    rw [hDC, hDT]; exact hle
  obtain ⟨R, hR, hlt⟩ := h D₂ huniform₂ a b c d e f hnodup hlowC₂ hlowT₂ hle₂
  rw [hDC] at hlt
  simp only [shareTwoSixFamily, Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `{a, e, f}`
    right; right; left
    rw [triple_insert_rotate a e f, triple_insert_rotate b e f]
    rw [triple_insert_rotate a e f, haef] at hlt
    linarith
  · -- `{b, e, f}`
    right; right; left
    rw [triple_insert_rotate a e f, triple_insert_rotate b e f]
    rw [triple_insert_rotate b e f, hbef] at hlt
    linarith
  · -- `{c, e, f}`
    right; left
    rw [hDcef] at hlt
    exact hlt
  · -- `{d, e, f}`
    left
    rw [hDdef] at hlt
    exact hlt
  · -- `{c, d, e}`
    right; right; right
    linarith
  · -- `{c, d, f}`
    right; right; right
    linarith

/-- **THE EQUIVALENCE.**  The six-family law of U is the pair-sum law. -/
theorem uniformShareTwoSixFamily_iff_pairSumLaw :
    UniformShareTwoSixFamily ↔ UniformShareTwoPairSumLaw :=
  ⟨pairSumLaw_of_uniformShareTwoSixFamily, uniformShareTwoSixFamily_of_pairSumLaw⟩

/-- **U FROM THE PAIR-SUM LAW.**  With the cross-family law proved, U is the pair-sum law. -/
theorem uniformTopOneUniqueTwoNegative_of_pairSumLaw (h : UniformShareTwoPairSumLaw) :
    UniformTopOneUniqueTwoNegative :=
  uniformTopOneUniqueTwoNegative_of_sixFamily (uniformShareTwoSixFamily_of_pairSumLaw h)

/-! ## 8. The pair law: the residual in pair data -/

/-- The uniform Naimark dual reads every triple determinant of the complement. -/
theorem uniformTripleDet_naimarkDual (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (N : NaimarkDual D 3) {R : Finset (Fin 6)}
    (hR : R.card = 3) : uniformTripleDet N.dual R = uniformTripleDet D Rᶜ := by
  rw [uniformTripleDet_eq_det_gapBlock N.dual hR,
    gapBlock_naimarkDual_of_uniform D huniform N (R.orderEmbOfFin hR).injective,
    uniformTripleDet_compl_eq_det_twoThirds_sub_gapBlock D hR]

/-- **THE FOUR TRIPLES THROUGH A PAIR.**  For six distinct labels, the four triples through
`{e, f}` carry the determinant sum

  `D_{aef} + D_{bef} + D_{cef} + D_{def}
    = (2/3)((s_e - 1/6)(s_f - 1/6) - P_ef²) - (5/36)(s_e + s_f - 1/3)`.

This is the landed four-completion sum `Gtz.sum_compl_det_gapBlock`, read along the labels. -/
theorem sum_four_triples_through_pair (D : WeightedDesign 6 3) {a b c d e f : Fin 6}
    (hnodup : [a, b, c, d, e, f].Nodup) :
    uniformTripleDet D {a, e, f} + uniformTripleDet D {b, e, f} + uniformTripleDet D {c, e, f}
        + uniformTripleDet D {d, e, f}
      = 2 / 3 * ((projectionOfDesign D e e - 1 / 6) * (projectionOfDesign D f f - 1 / 6)
            - projectionOfDesign D e f ^ 2)
        - 5 / 36 * (projectionOfDesign D e e + projectionOfDesign D f f - 1 / 3) := by
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hnd
  obtain ⟨⟨hab, hac, had, hae, haf, -⟩, ⟨hbc, hbd, hbe, hbf, -⟩, ⟨hcd, hce, hcf, -⟩,
    ⟨hde, hdf, -⟩, ⟨hef, -⟩, -, -⟩ := hnd
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hda := Ne.symm had
  have hea := Ne.symm hae
  have hfa := Ne.symm haf
  have hcb := Ne.symm hbc
  have hdb := Ne.symm hbd
  have heb := Ne.symm hbe
  have hfb := Ne.symm hbf
  have hdc := Ne.symm hcd
  have hec := Ne.symm hce
  have hfc := Ne.symm hcf
  have hed := Ne.symm hde
  have hfd := Ne.symm hdf
  have hfe := Ne.symm hef
  have hlaw := sum_compl_det_gapBlock D hef
  have hcompl : ({e, f} : Finset (Fin 6))ᶜ = {a, b, c, d} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  rw [hcompl, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton] at hlaw
  rw [triple_insert_rotate a e f, triple_insert_rotate b e f, triple_insert_rotate c e f, triple_insert_rotate d e f,
    uniformTripleDet_triple_eq_det_gapBlock_vecCons D hef hea hfa,
    uniformTripleDet_triple_eq_det_gapBlock_vecCons D hef heb hfb,
    uniformTripleDet_triple_eq_det_gapBlock_vecCons D hef hec hfc,
    uniformTripleDet_triple_eq_det_gapBlock_vecCons D hef hed hfd]
  rw [uniformGap_diag, uniformGap_diag, uniformGap_offDiag D hef] at hlaw
  linear_combination hlaw

/-- **THE FOUR TRIPLES OFF A PAIR.**  For six distinct labels of a uniform design, the four
triples inside `{c, d, e, f}` carry the determinant sum

  `D_{cde} + D_{cdf} + D_{cef} + D_{def}
    = (2/3)((5/6 - s_a)(5/6 - s_b) - P_ab²) - (5/36)(5/3 - s_a - s_b)`.

This is the law of the four triples through `{a, b}` in the uniform Naimark dual, whose
projector is `1 - P` and whose triple determinants are those of the complements. -/
theorem sum_four_triples_off_pair (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {a b c d e f : Fin 6} (hnodup : [a, b, c, d, e, f].Nodup) :
    uniformTripleDet D {c, d, e} + uniformTripleDet D {c, d, f} + uniformTripleDet D {c, e, f}
        + uniformTripleDet D {d, e, f}
      = 2 / 3 * ((5 / 6 - projectionOfDesign D a a) * (5 / 6 - projectionOfDesign D b b)
            - projectionOfDesign D a b ^ 2)
        - 5 / 36 * (5 / 3 - projectionOfDesign D a a - projectionOfDesign D b b) := by
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 3) := exists_naimarkDual D (by norm_num)
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hnd
  obtain ⟨⟨hab, hac, had, hae, haf, -⟩, ⟨hbc, hbd, hbe, hbf, -⟩, ⟨hcd, hce, hcf, -⟩,
    ⟨hde, hdf, -⟩, ⟨hef, -⟩, -, -⟩ := hnd
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hda := Ne.symm had
  have hea := Ne.symm hae
  have hfa := Ne.symm haf
  have hcb := Ne.symm hbc
  have hdb := Ne.symm hbd
  have heb := Ne.symm hbe
  have hfb := Ne.symm hbf
  have hdc := Ne.symm hcd
  have hec := Ne.symm hce
  have hfc := Ne.symm hcf
  have hed := Ne.symm hde
  have hfd := Ne.symm hdf
  have hfe := Ne.symm hef
  have hnodup' : [c, d, e, f, a, b].Nodup := by
    simp [List.nodup_cons, hcd, hce, hcf, hca, hcb, hde, hdf, hda, hdb, hef, hea, heb, hfa, hfb,
      hab]
  have hlaw := sum_four_triples_through_pair N.dual hnodup'
  have card3 : ∀ {x y z : Fin 6}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (Fin 6)).card = 3 :=
    fun hxy hxz hyz => Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩
  have hc₁ : ({c, a, b} : Finset (Fin 6))ᶜ = {d, e, f} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  have hc₂ : ({d, a, b} : Finset (Fin 6))ᶜ = {c, e, f} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  have hc₃ : ({e, a, b} : Finset (Fin 6))ᶜ = {c, d, f} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  have hc₄ : ({f, a, b} : Finset (Fin 6))ᶜ = {c, d, e} := by
    ext x
    rcases eq_of_nodup_six hnodup x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  rw [uniformTripleDet_naimarkDual D huniform N (card3 hca hcb hab), hc₁,
    uniformTripleDet_naimarkDual D huniform N (card3 hda hdb hab), hc₂,
    uniformTripleDet_naimarkDual D huniform N (card3 hea heb hab), hc₃,
    uniformTripleDet_naimarkDual D huniform N (card3 hfa hfb hab), hc₄,
    projectionOfDesign_naimarkDual_of_uniform D huniform N] at hlaw
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne hab] at hlaw
  linear_combination hlaw

/-- **THE PAIR LAW, the share-two case of U in pair data.**  When `{a, b, c}` and `{a, b, d}` are
two-low and the first has the larger determinant, then with `Δ = D_{cef} + D_{def}` one of four
comparisons holds:

  `D_{abc} < D_{def}`,  `D_{abc} < D_{cef}`,
  `2 D_{abc} + Δ < (2/3)((s_e - 1/6)(s_f - 1/6) - P_ef²) - (5/36)(s_e + s_f - 1/3)`,
  `2 D_{abc} + Δ < (2/3)((5/6 - s_a)(5/6 - s_b) - P_ab²) - (5/36)(5/3 - s_a - s_b)`.

The last two right sides are functions of ONE pair block each: the pair `{e, f}` that misses both
two-low triples and the pair `{a, b}` that they share.  By `Gtz.sum_four_triples_through_pair`
and `Gtz.sum_four_triples_off_pair` this law is the pair-sum law, so it is equivalent to
`Gtz.UniformShareTwoSixFamily` (`Gtz.uniformShareTwoPairSumLaw_iff_pairLaw`).

OPEN, with the extremal and the margin of `Gtz.UniformShareTwoPairSumLaw`: least excess
`g* = 0.0023053164283110681…`, the least root of
`324113819904 g⁴ - 31131122688 g³ + 1094219604 g² - 14734620 g + 28525`. -/
def UniformShareTwoPairLaw : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ i, D.weight i = 1 / 6) →
    ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup →
      IsTwoLow D {a, b, c} → IsTwoLow D {a, b, d} →
        uniformTripleDet D {a, b, d} ≤ uniformTripleDet D {a, b, c} →
          uniformTripleDet D {a, b, c} < uniformTripleDet D {d, e, f}
            ∨ uniformTripleDet D {a, b, c} < uniformTripleDet D {c, e, f}
            ∨ 2 * uniformTripleDet D {a, b, c} + uniformTripleDet D {c, e, f}
                + uniformTripleDet D {d, e, f}
              < 2 / 3 * ((projectionOfDesign D e e - 1 / 6) * (projectionOfDesign D f f - 1 / 6)
                  - projectionOfDesign D e f ^ 2)
                - 5 / 36 * (projectionOfDesign D e e + projectionOfDesign D f f - 1 / 3)
            ∨ 2 * uniformTripleDet D {a, b, c} + uniformTripleDet D {c, e, f}
                + uniformTripleDet D {d, e, f}
              < 2 / 3 * ((5 / 6 - projectionOfDesign D a a) * (5 / 6 - projectionOfDesign D b b)
                  - projectionOfDesign D a b ^ 2)
                - 5 / 36 * (5 / 3 - projectionOfDesign D a a - projectionOfDesign D b b)

/-- **THE PAIR-SUM LAW IS THE PAIR LAW.**  The two four-triple identities turn each pair mean
into one pair block minus the two complements. -/
theorem uniformShareTwoPairSumLaw_iff_pairLaw :
    UniformShareTwoPairSumLaw ↔ UniformShareTwoPairLaw := by
  constructor
  · intro h D huniform a b c d e f hnodup hlowC hlowT hle
    have hthrough := sum_four_triples_through_pair D hnodup
    have hoff := sum_four_triples_off_pair D huniform hnodup
    rcases h D huniform a b c d e f hnodup hlowC hlowT hle with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · intro h D huniform a b c d e f hnodup hlowC hlowT hle
    have hthrough := sum_four_triples_through_pair D hnodup
    have hoff := sum_four_triples_off_pair D huniform hnodup
    rcases h D huniform a b c d e f hnodup hlowC hlowT hle with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- **U FROM THE PAIR LAW.**  With the cross-family law proved, U is the pair law. -/
theorem uniformTopOneUniqueTwoNegative_of_pairLaw (h : UniformShareTwoPairLaw) :
    UniformTopOneUniqueTwoNegative :=
  uniformTopOneUniqueTwoNegative_of_pairSumLaw (uniformShareTwoPairSumLaw_iff_pairLaw.mpr h)

end Gtz
