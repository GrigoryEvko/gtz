/-
# Case I of the uniform `(6,3)` cell at a zero determinant, and the determinant form

`Gtz/Reduction/UniformCaseOneChain.lean` proves Case I for a triple with a positive determinant:
`Gtz.uniformCaseOne`.  The core of Case I, `Gtz.caseOneCore`, permits an eigenvalue equal to `1/6`.
This module uses that fact.  It proves Case I for a triple with a nonnegative determinant, and it
gives the open statement of the uniform `(6,3)` cell in its determinant form.

## The results

* `Gtz.exists_double_exchange_posSemidef_of_eigenvalues`: the bridge from the CS chart to two row
  matrices, from three facts about the eigenvalues of `Gᵀ G - 1`.  Two eigenvalues are at most
  zero, and the third eigenvalue is more than `4`.
* `Gtz.exists_double_exchange_posSemidef_of_caseOneCore_of_det_eq_zero`: the bridge at a zero
  determinant.
* `Gtz.uniformCaseOne_weak`: at a uniform design, a triple with a nonnegative determinant, no
  domination, and no domination of its complement gives a dominating triple.
* `Gtz.gtzOriginal_six_three_iff_someDeterminantNonneg`: the 1997 statement at `(6,3)` holds if
  and only if each uniform design has a triple with a nonnegative determinant.
* `Gtz.gtzOriginal_six_three_iff_not_exists_all_neg`: the 1997 statement at `(6,3)` holds if and
  only if no uniform design has twenty negative determinants.

So the one open statement of the uniform `(6,3)` cell is a statement about signs: the twenty
determinants `det (P[C] - (1/6) 1)` are not all negative.

## The zero determinant

Let `N = Gᵀ G - 1` be not positive semidefinite, with determinant zero, and let `Hᵀ H - 1` be not
positive semidefinite.  Then `N` has a negative eigenvalue, a zero eigenvalue, and an eigenvalue
above `4`.  The three indices are distinct.  In the CS chart the spectrum `μ = (N + 1)/6` has one
eigenvalue below `1/6`, one eigenvalue equal to `1/6`, and one eigenvalue above `5/6`.  The core
of Case I applies.
-/
import Mathlib
import Gtz.Reduction.UniformCaseOneChain

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The bridge from three eigenvalue facts -/

/-- **The bridge from three eigenvalue facts.**  Let `G` and `H` be `3 × 3` matrices with
`Gᵀ G + Hᵀ H = 6 • 1`.  Let two eigenvalues of `Gᵀ G - 1` be at most zero, and let the third
eigenvalue be more than `4`.  The core of Case I gives a row `c` of `G` and a row `d` of `H` such
that the exchange of the two rows makes the gap of `H` positive semidefinite.  The proof is the
CS chart of `Gtz.exists_double_exchange_posSemidef_of_caseOneCore`, with the eigenvalue facts as
hypotheses. -/
theorem exists_double_exchange_posSemidef_of_eigenvalues (hcore : CaseOneCore)
    (G H : Matrix (Fin 3) (Fin 3) ℝ) (hsum : Gᵀ * G + Hᵀ * H = (6 : ℝ) • 1)
    (hherm : (Gᵀ * G - 1).IsHermitian) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : hherm.eigenvalues i ≤ 0) (hj : hherm.eigenvalues j ≤ 0)
    (hl : 4 < hherm.eigenvalues l) :
    ∃ c d : Fin 3, (Hᵀ * H - atomMatrix (H d) + atomMatrix (G c) - 1).PosSemidef := by
  set N : Matrix (Fin 3) (Fin 3) ℝ := Gᵀ * G - 1 with hN
  have hHH : Hᵀ * H = (6 : ℝ) • 1 - Gᵀ * G := eq_sub_of_add_eq' hsum
  have hGG : Gᵀ * G = N + 1 := by
    rw [hN]
    abel
  -- The eigenvector matrix, with the large eigenvalue at the index `2`.
  set π : Fin 3 → Fin 3 := ![i, j, l] with hπ
  have hπinj : Function.Injective π := injective_vecCons_of_distinct hij hil hjl
  set Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k a => (hherm.eigenvectorBasis (π a)) k with hQ
  have hentryQ : ∀ k a, Q k a = (hherm.eigenvectorBasis (π a)) k := fun k a => rfl
  have hQQ : Qᵀ * Q = 1 := by
    ext a b
    have hdot := eigenvectorBasis_dotProduct hherm (π a) (π b)
    simp only [dotProduct] at hdot
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hentryQ]
    rw [hdot]
    by_cases hab : a = b
    · rw [ite_eq_left hab, ite_eq_left (congrArg π hab)]
    · rw [ite_eq_right hab, ite_eq_right fun hπab => hab (hπinj hπab)]
  have hQunit : IsUnit Q.det := Matrix.isUnit_det_of_left_inverse hQQ
  set eig : Fin 3 → ℝ := fun a => hherm.eigenvalues (π a) with heig
  have hentryEig : ∀ a, eig a = hherm.eigenvalues (π a) := fun a => rfl
  have hNQ : N * Q = Q * Matrix.diagonal eig := by
    ext k a
    have hvec := congrFun (hherm.mulVec_eigenvectorBasis (π a)) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hvec
    rw [Matrix.mul_apply, Matrix.mul_diagonal, hentryEig a, hentryQ k a, mul_comm, ← hvec]
    exact Finset.sum_congr rfl fun x _ => by rw [hentryQ x a]
  have hQNQ : Qᵀ * N * Q = Matrix.diagonal eig := by
    rw [Matrix.mul_assoc, hNQ, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  set σ : Fin 3 → ℝ := fun a => eig a + 1 with hσ
  have hentryσ : ∀ a, σ a = eig a + 1 := fun a => rfl
  have hdiagσ : Matrix.diagonal eig + (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal σ := by
    ext a b
    rw [Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply,
      hentryσ a]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  have hQGQ : Qᵀ * (Gᵀ * G) * Q = Matrix.diagonal σ := by
    rw [hGG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQQ, hQNQ]
    exact hdiagσ
  have hsixQ : Qᵀ * ((6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Q = (6 : ℝ) • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]
  have hQHQ : Qᵀ * (Hᵀ * H) * Q = Matrix.diagonal fun a => 6 - σ a := by
    rw [hHH, Matrix.mul_sub, Matrix.sub_mul, hQGQ, hsixQ]
    ext a b
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  -- The two frames of the chart.
  have hXX : (G * Q)ᵀ * (G * Q) = Matrix.diagonal σ := by
    rw [Matrix.transpose_mul, ← hQGQ]
    simp only [Matrix.mul_assoc]
  have hYY : (H * Q)ᵀ * (H * Q) = Matrix.diagonal fun a => 6 - σ a := by
    rw [Matrix.transpose_mul, ← hQHQ]
    simp only [Matrix.mul_assoc]
  obtain ⟨V, hVV, hXV⟩ := exists_orthogonal_of_transpose_mul_self_eq_diagonal (G * Q) σ hXX
  obtain ⟨W, hWW, hYW⟩ :=
    exists_orthogonal_of_transpose_mul_self_eq_diagonal (H * Q) (fun a => 6 - σ a) hYY
  have hYW' : ∀ d a, (H * Q) d a = Real.sqrt (6 - σ a) * W d a := hYW
  have hσnonneg : ∀ a, 0 ≤ σ a := fun a =>
    diagonal_nonneg_of_transpose_mul_self_eq_diagonal hXX a
  have hσle : ∀ a, 0 ≤ 6 - σ a := fun a =>
    diagonal_nonneg_of_transpose_mul_self_eq_diagonal hYY a
  -- The spectrum of the chart.
  set μ : Fin 3 → ℝ := fun a => σ a / 6 with hμ
  have hentryμ : ∀ a, μ a = σ a / 6 := fun a => rfl
  have hσ0 : σ 0 = hherm.eigenvalues i + 1 := rfl
  have hσ1 : σ 1 = hherm.eigenvalues j + 1 := rfl
  have hσ2 : σ 2 = hherm.eigenvalues l + 1 := rfl
  have hμ0 : 0 ≤ μ 0 := by
    rw [hentryμ]
    exact div_nonneg (hσnonneg 0) (by norm_num)
  have hμ0le : μ 0 ≤ 1 / 6 := by
    rw [hentryμ, hσ0]
    linarith
  have hμ1 : 0 ≤ μ 1 := by
    rw [hentryμ]
    exact div_nonneg (hσnonneg 1) (by norm_num)
  have hμ1le : μ 1 ≤ 1 / 6 := by
    rw [hentryμ, hσ1]
    linarith
  have hμ2 : 5 / 6 < μ 2 := by
    rw [hentryμ, hσ2]
    linarith
  have hμ2le : μ 2 ≤ 1 := by
    have hle := hσle 2
    rw [hentryμ]
    linarith
  obtain ⟨c, d, hpsd⟩ := hcore μ hμ0 hμ0le hμ1 hμ1le hμ2 hμ2le V W hVV hWW
  refine ⟨c, d, ?_⟩
  -- The gap of the exchange in the chart.
  have hRsymm : (Hᵀ * H - atomMatrix (H d) + atomMatrix (G c) - 1)ᵀ
      = Hᵀ * H - atomMatrix (H d) + atomMatrix (G c) - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_transpose, atomMatrix_transpose_self,
      atomMatrix_transpose_self, Matrix.transpose_one]
  have hrowY : Qᵀ *ᵥ H d = (H * Q) d := by
    rw [Matrix.mulVec_transpose, Matrix.mul_apply_eq_vecMul]
  have hrowX : Qᵀ *ᵥ G c = (G * Q) c := by
    rw [Matrix.mulVec_transpose, Matrix.mul_apply_eq_vecMul]
  have hconjY : Qᵀ * atomMatrix (H d) * Q = atomMatrix ((H * Q) d) := by
    have hconj := atomMatrix_conj Qᵀ (H d)
    rw [Matrix.transpose_transpose, hrowY] at hconj
    exact hconj.symm
  have hconjX : Qᵀ * atomMatrix (G c) * Q = atomMatrix ((G * Q) c) := by
    have hconj := atomMatrix_conj Qᵀ (G c)
    rw [Matrix.transpose_transpose, hrowX] at hconj
    exact hconj.symm
  have hchart : Qᵀ * (Hᵀ * H - atomMatrix (H d) + atomMatrix (G c) - 1) * Q
      = (Matrix.diagonal fun a => 6 - σ a) - atomMatrix ((H * Q) d)
        + atomMatrix ((G * Q) c) - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
      Matrix.sub_mul, hQHQ, hconjY, hconjX, Matrix.mul_one, hQQ]
  have hsixSqrt : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hsqrtσ : ∀ a, Real.sqrt (σ a) = Real.sqrt 6 * Real.sqrt (μ a) := by
    intro a
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), hentryμ]
    congr 1
    ring
  have hsqrtCo : ∀ a, Real.sqrt (6 - σ a) = Real.sqrt 6 * Real.sqrt (1 - μ a) := by
    intro a
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), hentryμ]
    congr 1
    ring
  have hgap : Qᵀ * (Hᵀ * H - atomMatrix (H d) + atomMatrix (G c) - 1) * Q
      = (6 : ℝ) • csDoubleGap μ (V c) (W d) := by
    rw [hchart]
    ext a b
    simp only [csDoubleGap, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [hXV c a, hXV c b, hYW' d a, hYW' d b, hsqrtσ a, hsqrtσ b, hsqrtCo a, hsqrtCo b]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      linear_combination (6 : ℝ) * hentryμ a
        + (Real.sqrt (μ a) * V c a * (Real.sqrt (μ a) * V c a)
          - Real.sqrt (1 - μ a) * W d a * (Real.sqrt (1 - μ a) * W d a)) * hsixSqrt
    · rw [ite_eq_right hab, ite_eq_right hab, ite_eq_right hab]
      linear_combination
        (Real.sqrt (μ a) * V c a * (Real.sqrt (μ b) * V c b)
          - Real.sqrt (1 - μ a) * W d a * (Real.sqrt (1 - μ b) * W d b)) * hsixSqrt
  rw [posSemidef_congr_right hRsymm hQunit, hgap]
  exact hpsd.smul (by norm_num)

/-! ## 2. The bridge at a zero determinant -/

/-- **The bridge at a zero determinant.**  Let `G` and `H` be `3 × 3` matrices with
`Gᵀ G + Hᵀ H = 6 • 1`.  Let `Gᵀ G - 1` and `Hᵀ H - 1` not be positive semidefinite, and let
`Gᵀ G - 1` have the determinant zero.  Then `Gᵀ G - 1` has a negative eigenvalue, a zero
eigenvalue, and an eigenvalue above `4`, and the core of Case I gives the two rows of a double
exchange with a positive semidefinite gap. -/
theorem exists_double_exchange_posSemidef_of_caseOneCore_of_det_eq_zero (hcore : CaseOneCore)
    (G H : Matrix (Fin 3) (Fin 3) ℝ) (hsum : Gᵀ * G + Hᵀ * H = (6 : ℝ) • 1)
    (hG : ¬ (Gᵀ * G - 1).PosSemidef) (hH : ¬ (Hᵀ * H - 1).PosSemidef)
    (hdet : (Gᵀ * G - 1).det = 0) :
    ∃ c d : Fin 3, (Hᵀ * H - atomMatrix (H d) + atomMatrix (G c) - 1).PosSemidef := by
  have hsymm : (Gᵀ * G - 1)ᵀ = Gᵀ * G - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  have hherm : (Gᵀ * G - 1).IsHermitian := isHermitian_of_transpose_eq hsymm
  -- A negative eigenvalue.
  obtain ⟨i, hi⟩ := exists_eigenvalue_neg_of_not_posSemidef hherm hG
  -- A zero eigenvalue.
  have hprod := det_eq_prod_eigenvalues_three hherm
  rw [hdet] at hprod
  have hzero : ∃ j : Fin 3, hherm.eigenvalues j = 0 := by
    rcases mul_eq_zero.mp hprod.symm with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  obtain ⟨j, hj⟩ := hzero
  -- An eigenvalue above `4`.
  have hHH : Hᵀ * H = (6 : ℝ) • 1 - Gᵀ * G := eq_sub_of_add_eq' hsum
  have hsix : (6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (4 : ℝ) • 1 + 1 + 1 := by
    rw [show (6 : ℝ) = 4 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  have hHform : Hᵀ * H - 1 = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (Gᵀ * G - 1) := by
    rw [hHH, hsix]
    abel
  rw [hHform] at hH
  obtain ⟨l, hl⟩ := exists_eigenvalue_gt_of_not_posSemidef_smul_one_sub hsymm hH
  have hl' : 4 < hherm.eigenvalues l := hl
  -- The three indices are distinct.
  have hij : i ≠ j := by
    intro hsame
    rw [hsame, hj] at hi
    exact lt_irrefl 0 hi
  have hil : i ≠ l := by
    intro hsame
    rw [hsame] at hi
    linarith
  have hjl : j ≠ l := by
    intro hsame
    rw [hsame] at hj
    linarith
  exact exists_double_exchange_posSemidef_of_eigenvalues hcore G H hsum hherm hij hil hjl
    hi.le hj.le hl'

/-! ## 3. Case I at a nonnegative determinant -/

/-- **Case I at a nonnegative determinant.**  At a uniform `(6,3)` design, let a triple `C` have
a nonnegative determinant, and let `C` and its complement not dominate.  Then some triple
dominates.  A positive determinant is `Gtz.uniformCaseOne`.  A zero determinant is the bridge at
a zero determinant: the gap block of `C` has the eigenvalue zero, and the block spectrum has the
eigenvalue `1/6`. -/
theorem uniformCaseOne_weak (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {C : Finset (Fin 6)} (hCmem : C ∈ uniformTriples) (hdom : ¬ Dominates D C)
    (hdomCompl : ¬ Dominates D Cᶜ) (hnonneg : 0 ≤ uniformTripleDet D C) :
    ∃ T ∈ uniformTriples, Dominates D T := by
  rcases hnonneg.lt_or_eq with hpos | hzero
  · exact uniformCaseOne D huniform C hCmem hdom hdomCompl hpos
  have hC := mem_uniformTriples.mp hCmem
  have hCc : Cᶜ.card = 3 := card_compl_three hC
  set G : Matrix (Fin 3) (Fin 3) ℝ := selectedAtomRows D (C.orderEmbOfFin hC) with hGdef
  set H : Matrix (Fin 3) (Fin 3) ℝ := selectedAtomRows D (Cᶜ.orderEmbOfFin hCc) with hHdef
  have hGG : Gᵀ * G = subsetSum D C := by
    rw [hGdef, transpose_mul_selectedAtomRows D _ (C.orderEmbOfFin hC).injective,
      image_orderEmbOfFin_eq hC]
  have hHH : Hᵀ * H = subsetSum D Cᶜ := by
    rw [hHdef, transpose_mul_selectedAtomRows D _ (Cᶜ.orderEmbOfFin hCc).injective,
      image_orderEmbOfFin_eq hCc]
  have hsum : Gᵀ * G + Hᵀ * H = (6 : ℝ) • 1 := by
    rw [hGG, hHH, subsetSum_add_subsetSum_compl_of_uniformWeight D huniform C]
    norm_num
  have hG : ¬ (Gᵀ * G - 1).PosSemidef := by
    rw [hGG]
    exact hdom
  have hH : ¬ (Hᵀ * H - 1).PosSemidef := by
    rw [hHH]
    exact hdomCompl
  have hdet : (Gᵀ * G - 1).det = 0 := by
    rw [hGG]
    have hprod : 0 < ∏ slot : Fin 3, D.weight (C.orderEmbOfFin hC slot) :=
      Finset.prod_pos fun slot _ => D.weight_pos _
    have hform := uniformTripleDet_eq_prod_weight_mul_det_subsetSum_sub_one D huniform hC
    rw [← hzero] at hform
    rcases mul_eq_zero.mp hform.symm with hweight | hdetZero
    · exact absurd hweight hprod.ne'
    · exact hdetZero
  obtain ⟨c, d, hpsd⟩ :=
    exists_double_exchange_posSemidef_of_caseOneCore_of_det_eq_zero caseOneCore G H hsum hG hH hdet
  have hec : C.orderEmbOfFin hC c ∈ C := Finset.orderEmbOfFin_mem C hC c
  have hfd : Cᶜ.orderEmbOfFin hCc d ∈ Cᶜ := Finset.orderEmbOfFin_mem Cᶜ hCc d
  have hnot : C.orderEmbOfFin hC c ∉ Cᶜ := fun hmem => (Finset.mem_compl.mp hmem) hec
  refine ⟨insert (C.orderEmbOfFin hC c) (Cᶜ.erase (Cᶜ.orderEmbOfFin hCc d)),
    mem_uniformTriples.mpr (card_insert_erase_eq_three hCc hnot hfd), ?_⟩
  rw [Dominates, subsetSum_insert_erase D hnot hfd, ← hHH]
  exact hpsd

/-! ## 4. The determinant form of the open statement -/

/-- **The determinant form.**  Each uniform `(6,3)` design has a triple with a nonnegative
determinant `det (P[C] - (1/6) 1)`.  The statement has no word about domination. -/
def UniformSomeDeterminantNonneg : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∃ T ∈ uniformTriples, 0 ≤ uniformTripleDet D T

/-- **The determinant form gives a dominating triple** at each uniform `(6,3)` design.  Take a
triple `C1` with the largest determinant.  This determinant is nonnegative.  If `C1` or its
complement dominates, the proof is complete.  If not, Case I at a nonnegative determinant gives a
dominating triple. -/
theorem exists_dominating_triple_of_someDeterminantNonneg (hsome : UniformSomeDeterminantNonneg)
    (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C := by
  obtain ⟨C1, hC1mem, hC1max⟩ :=
    Finset.exists_max_image uniformTriples (uniformTripleDet D) uniformTriples_nonempty
  have hC1 := mem_uniformTriples.mp hC1mem
  by_cases hdom : Dominates D C1
  · exact ⟨C1, hC1, hdom⟩
  by_cases hdomCompl : Dominates D C1ᶜ
  · exact ⟨C1ᶜ, card_compl_three hC1, hdomCompl⟩
  obtain ⟨T0, hT0mem, hT0⟩ := hsome D huniform
  have hnonneg : 0 ≤ uniformTripleDet D C1 := le_trans hT0 (hC1max T0 hT0mem)
  obtain ⟨T, hTmem, hTdom⟩ := uniformCaseOne_weak D huniform hC1mem hdom hdomCompl hnonneg
  exact ⟨T, mem_uniformTriples.mp hTmem, hTdom⟩

/-- **THE 1997 STATEMENT AT `(6,3)` FROM THE DETERMINANT FORM.**  If each uniform design has a
triple with a nonnegative determinant, `Gtz.GtzOriginal 6 3` holds. -/
theorem gtzOriginal_six_three_of_someDeterminantNonneg (hsome : UniformSomeDeterminantNonneg) :
    GtzOriginal 6 3 := by
  refine gtzOriginal_of_forall_uniform_dominates (by norm_num) fun D huniform => ?_
  refine exists_dominating_triple_of_someDeterminantNonneg hsome D fun c => ?_
  rw [huniform c]
  norm_num

/-- **The determinant form is a consequence of the 1997 statement.**  A dominating triple has a
positive semidefinite gap block, and its determinant is nonnegative. -/
theorem uniformSomeDeterminantNonneg_of_gtzOriginal (horiginal : GtzOriginal 6 3) :
    UniformSomeDeterminantNonneg := by
  intro D huniform
  obtain ⟨C, hC, hdom⟩ := exists_dominates_of_gtzOriginal_uniform (by norm_num) horiginal D
    fun c => by rw [huniform c]; norm_num
  exact ⟨C, mem_uniformTriples.mpr hC, uniformTripleDet_nonneg_of_dominates D huniform hC hdom⟩

/-- **THE EQUIVALENCE WITH THE DETERMINANT FORM.**  The 1997 statement at `(6,3)` holds if and
only if each uniform design has a triple with a nonnegative determinant. -/
theorem gtzOriginal_six_three_iff_someDeterminantNonneg :
    GtzOriginal 6 3 ↔ UniformSomeDeterminantNonneg :=
  ⟨uniformSomeDeterminantNonneg_of_gtzOriginal, gtzOriginal_six_three_of_someDeterminantNonneg⟩

/-- **THE EQUIVALENCE WITH THE SIGN FORM.**  The 1997 statement at `(6,3)` holds if and only if no
uniform design has twenty negative determinants. -/
theorem gtzOriginal_six_three_iff_not_exists_all_neg :
    GtzOriginal 6 3 ↔ ¬ ∃ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6)
      ∧ ∀ T ∈ uniformTriples, uniformTripleDet D T < 0 := by
  rw [gtzOriginal_six_three_iff_someDeterminantNonneg]
  constructor
  · rintro hsome ⟨D, huniform, hall⟩
    obtain ⟨T, hT, hnonneg⟩ := hsome D huniform
    exact absurd (hall T hT) (not_lt.mpr hnonneg)
  · intro hnone D huniform
    by_contra hno
    push Not at hno
    exact hnone ⟨D, huniform, hno⟩

end Gtz
