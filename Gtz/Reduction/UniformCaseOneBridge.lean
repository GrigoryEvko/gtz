/-
# Case I of the uniform `(6,3)` cell: the bridge from the CS chart to a design

`Gtz/Reduction/UniformCaseOneDefs.lean` gives two statements.  `Gtz.CaseOneCore` is a statement
about two orthogonal `3 × 3` matrices and a spectrum.  `Gtz.UniformCaseOne` is a statement about a
uniform `(6,3)` design.  This module proves that the first statement gives the second statement,
and it proves the chain to the 1997 statement.

## The results

* `Gtz.gtzOriginal_six_three_of_uniformCaseOne_of_W`: Case I and the open Prop W
  (`Gtz.UniformDominatorOfNonpositiveDeterminants`) give `Gtz.GtzOriginal 6 3`.  The proof takes a
  triple with the largest determinant.  The Props U and V of the TOP2 chain are not necessary.
* `Gtz.uniformCaseOne_of_caseOneCore`: the core of Case I gives Case I at each uniform design.
* `Gtz.gtzOriginal_six_three_of_caseOneCore_of_W`: the composition of the two results.

## The CS chart

Let `G` and `H` be the `3 × 3` matrices whose rows are the atoms of a triple `C` and of its
complement.  At the uniform weight `Gᵀ G + Hᵀ H = 6 • 1`.  The hypotheses of Case I say that the
block `N = Gᵀ G - 1` has two negative eigenvalues and an eigenvalue above `4`.  Let `Q` be an
orthogonal matrix of eigenvectors of `N`, with the large eigenvalue at the index `2`.  Then
`(G Q)ᵀ (G Q) = diag σ` and `(H Q)ᵀ (H Q) = diag (6 - σ)`.  A matrix `X` with `Xᵀ X = diag ν` is
`V · diag(√ν)` for an orthogonal matrix `V`
(`Gtz.exists_orthogonal_of_transpose_mul_self_eq_diagonal`).  A zero column of `X` gives a free
column of `V`, and the orthonormal extension of Mathlib supplies it.  With `μ = σ / 6` the gap of
the double exchange `{c} ∪ Cᶜ \ {d}` is congruent to `6 • csDoubleGap μ (V c) (W d)` through `Q`,
and a positive semidefinite gap is domination.
-/
import Mathlib
import Gtz.Reduction.UniformCaseOneDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The chain: Case I and W give the 1997 statement -/

/-- **Case I and W give a dominating triple** at each uniform `(6,3)` design.  Take a triple `C1`
with the largest determinant.  If `C1` or its complement dominates, the proof is complete.  If
the determinant of `C1` is positive, Case I gives a dominating triple.  If it is not positive,
each determinant is nonpositive, and W gives a dominating triple. -/
theorem exists_dominating_triple_of_uniformCaseOne_of_W
    (hI : UniformCaseOne) (hW : UniformDominatorOfNonpositiveDeterminants)
    (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C := by
  obtain ⟨C1, hC1mem, hC1max⟩ :=
    Finset.exists_max_image uniformTriples (uniformTripleDet D) uniformTriples_nonempty
  have hC1 := mem_uniformTriples.mp hC1mem
  by_cases hdom : Dominates D C1
  · exact ⟨C1, hC1, hdom⟩
  by_cases hdomCompl : Dominates D C1ᶜ
  · exact ⟨C1ᶜ, card_compl_three hC1, hdomCompl⟩
  by_cases hpos : 0 < uniformTripleDet D C1
  · obtain ⟨T, hTmem, hTdom⟩ := hI D huniform C1 hC1mem hdom hdomCompl hpos
    exact ⟨T, mem_uniformTriples.mp hTmem, hTdom⟩
  · have hnonpos : uniformTripleDet D C1 ≤ 0 := not_lt.mp hpos
    obtain ⟨T, hTmem, hTdom⟩ :=
      hW D huniform fun T hT => le_trans (hC1max T hT) hnonpos
    exact ⟨T, mem_uniformTriples.mp hTmem, hTdom⟩

/-- **THE CHAIN WITH CASE I.**  Case I at the uniform designs and the open Prop W give
`Gtz.GtzOriginal 6 3`, through the uniform-slice bridge
`Gtz.gtzOriginal_of_forall_uniform_dominates`. -/
theorem gtzOriginal_six_three_of_uniformCaseOne_of_W
    (hI : UniformCaseOne) (hW : UniformDominatorOfNonpositiveDeterminants) : GtzOriginal 6 3 := by
  refine gtzOriginal_of_forall_uniform_dominates (by norm_num) fun D huniform => ?_
  refine exists_dominating_triple_of_uniformCaseOne_of_W hI hW D fun c => ?_
  rw [huniform c]
  norm_num

/-! ## 2. The orthogonal completion of a matrix with orthogonal columns -/

/-- The columns of a matrix `X` with `Xᵀ X = diag ν` are orthogonal, and the column `i` has the
squared length `ν i`. -/
theorem sum_mul_column_of_transpose_mul_self_eq_diagonal {X : Matrix (Fin 3) (Fin 3) ℝ}
    {ν : Fin 3 → ℝ} (hX : Xᵀ * X = Matrix.diagonal ν) (i j : Fin 3) :
    ∑ c, X c i * X c j = if i = j then ν i else 0 := by
  have hentry : (Xᵀ * X) i j = Matrix.diagonal ν i j := by rw [hX]
  rw [Matrix.mul_apply, Matrix.diagonal_apply] at hentry
  simpa only [Matrix.transpose_apply] using hentry

/-- The diagonal of `Xᵀ X = diag ν` is nonnegative. -/
theorem diagonal_nonneg_of_transpose_mul_self_eq_diagonal {X : Matrix (Fin 3) (Fin 3) ℝ}
    {ν : Fin 3 → ℝ} (hX : Xᵀ * X = Matrix.diagonal ν) (i : Fin 3) : 0 ≤ ν i := by
  have hdiag := sum_mul_column_of_transpose_mul_self_eq_diagonal hX i i
  rw [ite_eq_left rfl] at hdiag
  rw [← hdiag]
  exact Finset.sum_nonneg fun c _ => mul_self_nonneg (X c i)

/-- **The orthogonal completion.**  A `3 × 3` matrix `X` with `Xᵀ X = diag ν` is
`V · diag(√ν)` for an orthogonal matrix `V`.  The column `i` of `V` is the column `i` of `X`
divided by `√(ν i)` when `ν i` is positive.  The other columns come from the orthonormal
extension of Mathlib. -/
theorem exists_orthogonal_of_transpose_mul_self_eq_diagonal (X : Matrix (Fin 3) (Fin 3) ℝ)
    (ν : Fin 3 → ℝ) (hX : Xᵀ * X = Matrix.diagonal ν) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ, V * Vᵀ = 1 ∧ ∀ c i, X c i = Real.sqrt (ν i) * V c i := by
  have hcol := fun i j => sum_mul_column_of_transpose_mul_self_eq_diagonal hX i j
  have hνnonneg := fun i => diagonal_nonneg_of_transpose_mul_self_eq_diagonal hX i
  set family : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    fun i => WithLp.toLp 2 (fun c => X c i / Real.sqrt (ν i)) with hfamily
  have hinner : ∀ i j : Fin 3, inner ℝ (family i) (family j)
      = (∑ c, X c i * X c j) / (Real.sqrt (ν i) * Real.sqrt (ν j)) := by
    intro i j
    rw [hfamily]
    simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [div_mul_div_comm, mul_comm (X c j) (X c i), mul_comm (Real.sqrt (ν j))]
  have hortho : Orthonormal ℝ (({i | 0 < ν i} : Set (Fin 3)).domRestrict family) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hipos : 0 < ν i := hi
    show inner ℝ (family i) (family j) = _
    rw [hinner i j, hcol i j]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt hipos.le]
      exact div_self hipos.ne'
    · rw [ite_eq_right hij, ite_eq_right fun hsub => hij (congrArg Subtype.val hsub), zero_div]
  obtain ⟨basis, hbasis⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3))
  set V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun c i => basis i c with hV
  have hentryV : ∀ c i, V c i = basis i c := fun c i => rfl
  have hleft : Vᵀ * V = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.mp basis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hij
    simp only [dotProduct] at hij
    rw [Matrix.mul_apply, Matrix.one_apply, ← hij]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.transpose_apply, hentryV c i, hentryV c j]
    exact mul_comm _ _
  refine ⟨V, mul_eq_one_comm.mp hleft, fun c i => ?_⟩
  rw [hentryV c i]
  by_cases hpos : 0 < ν i
  · rw [hbasis i hpos]
    have hsqrt : Real.sqrt (ν i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hcancel : Real.sqrt (ν i) * (X c i / Real.sqrt (ν i)) = X c i := by
      field_simp
    exact hcancel.symm
  · have hzero : ν i = 0 := le_antisymm (not_lt.mp hpos) (hνnonneg i)
    have hsum := hcol i i
    rw [ite_eq_left rfl, hzero] at hsum
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => mul_self_nonneg (X c i))).mp hsum c (Finset.mem_univ c)
    rw [mul_self_eq_zero.mp hterm, hzero, Real.sqrt_zero, zero_mul]

/-! ## 3. The bridge for two row matrices -/

/-- Three distinct labels of `Fin 3` are all the labels. -/
theorem fin_three_eq_of_distinct :
    ∀ i j l m : Fin 3, i ≠ j → i ≠ l → j ≠ l → m = i ∨ m = j ∨ m = l := by
  decide

/-- The enumeration `![i, j, l]` of three distinct labels is injective. -/
theorem injective_vecCons_of_distinct {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Function.Injective (![i, j, l] : Fin 3 → Fin 3) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact absurd hab hij
    | exact absurd hab.symm hij
    | exact absurd hab hil
    | exact absurd hab.symm hil
    | exact absurd hab hjl
    | exact absurd hab.symm hjl

/-- The determinant of `A Aᵀ - 1` is the determinant of `Aᵀ A - 1` for a square matrix. -/
theorem det_mul_transpose_sub_one_eq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * Aᵀ - 1).det = (Aᵀ * A - 1).det := by
  have hleft : A * Aᵀ - 1 = -(1 - A * Aᵀ) := by abel
  have hright : Aᵀ * A - 1 = -(1 - Aᵀ * A) := by abel
  rw [hleft, hright, Matrix.det_neg, Matrix.det_neg, Matrix.det_one_sub_mul_comm]

/-- An atom matrix is symmetric. -/
theorem atomMatrix_transpose_self (g : Fin 3 → ℝ) : (atomMatrix g)ᵀ = atomMatrix g := by
  ext a b
  simp only [Matrix.transpose_apply, atomMatrix, Matrix.vecMulVec_apply]
  exact mul_comm _ _

/-- **The bridge for two row matrices.**  Let `G` and `H` be `3 × 3` matrices with
`Gᵀ G + Hᵀ H = 6 • 1`.  Let `Gᵀ G - 1` and `Hᵀ H - 1` not be positive semidefinite, and let
`Gᵀ G - 1` have a positive determinant.  The core of Case I gives a row `c` of `G` and a row `d`
of `H` such that the exchange of the two rows makes the gap of `H` positive semidefinite. -/
theorem exists_double_exchange_posSemidef_of_caseOneCore (hcore : CaseOneCore)
    (G H : Matrix (Fin 3) (Fin 3) ℝ) (hsum : Gᵀ * G + Hᵀ * H = (6 : ℝ) • 1)
    (hG : ¬ (Gᵀ * G - 1).PosSemidef) (hH : ¬ (Hᵀ * H - 1).PosSemidef)
    (hdet : 0 < (Gᵀ * G - 1).det) :
    ∃ c d : Fin 3, (Hᵀ * H - atomMatrix (H d) + atomMatrix (G c) - 1).PosSemidef := by
  -- The block `N` and its eigenvalues.
  set N : Matrix (Fin 3) (Fin 3) ℝ := Gᵀ * G - 1 with hN
  have hsymm : Nᵀ = N := by
    rw [hN, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  have hherm : N.IsHermitian := isHermitian_of_transpose_eq hsymm
  obtain ⟨i, j, l, hij, hil, hjl, hi, hj, -⟩ :=
    (det_pos_and_not_posSemidef_iff hherm).mp ⟨hdet, hG⟩
  have hHH : Hᵀ * H = (6 : ℝ) • 1 - Gᵀ * G := eq_sub_of_add_eq' hsum
  have hGG : Gᵀ * G = N + 1 := by
    rw [hN]
    abel
  have hsix : (6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (4 : ℝ) • 1 + 1 + 1 := by
    rw [show (6 : ℝ) = 4 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  have hHform : Hᵀ * H - 1 = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - N := by
    rw [hHH, hGG, hsix]
    abel
  rw [hHform] at hH
  obtain ⟨m, hm⟩ := exists_eigenvalue_gt_of_not_posSemidef_smul_one_sub hsymm hH
  have hm' : 4 < hherm.eigenvalues m := hm
  have hl : 4 < hherm.eigenvalues l := by
    rcases fin_three_eq_of_distinct i j l m hij hil hjl with hmi | hmj | hml
    · rw [hmi] at hm'
      linarith
    · rw [hmj] at hm'
      linarith
    · rw [hml] at hm'
      exact hm'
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

/-! ## 4. The bridge for a uniform design -/

/-- The atom sum of the double exchange `{a} ∪ S \ {b}`: the atom of `a` goes in, and the atom
of `b` goes out. -/
theorem subsetSum_insert_erase (D : WeightedDesign 6 3) {S : Finset (Fin 6)} {a b : Fin 6}
    (ha : a ∉ S) (hb : b ∈ S) :
    subsetSum D (insert a (S.erase b))
      = subsetSum D S - atomMatrix (D.atom b) + atomMatrix (D.atom a) := by
  have hnot : a ∉ S.erase b := fun hmem => ha (Finset.mem_of_mem_erase hmem)
  rw [subsetSum, Finset.sum_insert hnot, Finset.sum_erase_eq_sub hb, subsetSum]
  abel

/-- The double exchange `{a} ∪ S \ {b}` of a triple `S` is a triple. -/
theorem card_insert_erase_eq_three {S : Finset (Fin 6)} (hS : S.card = 3) {a b : Fin 6}
    (ha : a ∉ S) (hb : b ∈ S) : (insert a (S.erase b)).card = 3 := by
  have hnot : a ∉ S.erase b := fun hmem => ha (Finset.mem_of_mem_erase hmem)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hb]
  omega

/-- **The triple determinant in atom form.**  The determinant of the gap block of a triple is the
product of the three weights times the determinant of the atom sum minus one. -/
theorem uniformTripleDet_eq_prod_weight_mul_det_subsetSum_sub_one (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3) :
    uniformTripleDet D C
      = (∏ slot : Fin 3, D.weight (C.orderEmbOfFin hC slot)) * (subsetSum D C - 1).det := by
  have hrows : (selectedAtomRows D (C.orderEmbOfFin hC))ᵀ * selectedAtomRows D (C.orderEmbOfFin hC)
      = subsetSum D C := by
    rw [transpose_mul_selectedAtomRows D _ (C.orderEmbOfFin hC).injective,
      image_orderEmbOfFin_eq hC]
  rw [uniformTripleDet_eq_det_gapBlock D hC,
    gapBlock_eq_projectionBlock_sub D (C.orderEmbOfFin hC).injective,
    ← weightDiagonal_eq_sixth D huniform (C.orderEmbOfFin hC),
    det_projectionBlock_sub_weightDiagonal, det_mul_transpose_sub_one_eq, hrows]

/-- **THE BRIDGE.**  The core of Case I gives Case I at each uniform `(6,3)` design.  The rows of
`G` and `H` are the atoms of the triple and of its complement.  The bridge for two row matrices
gives the two labels of a double exchange, and the exchange triple dominates. -/
theorem uniformCaseOne_of_caseOneCore (hcore : CaseOneCore) : UniformCaseOne := by
  intro D huniform C hCmem hdom hdomCompl hpos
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
  have hdet : 0 < (Gᵀ * G - 1).det := by
    rw [hGG]
    have hprod : 0 < ∏ slot : Fin 3, D.weight (C.orderEmbOfFin hC slot) :=
      Finset.prod_pos fun slot _ => D.weight_pos _
    rw [uniformTripleDet_eq_prod_weight_mul_det_subsetSum_sub_one D huniform hC] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).mp hprod
  obtain ⟨c, d, hpsd⟩ :=
    exists_double_exchange_posSemidef_of_caseOneCore hcore G H hsum hG hH hdet
  have hec : C.orderEmbOfFin hC c ∈ C := Finset.orderEmbOfFin_mem C hC c
  have hfd : Cᶜ.orderEmbOfFin hCc d ∈ Cᶜ := Finset.orderEmbOfFin_mem Cᶜ hCc d
  have hnot : C.orderEmbOfFin hC c ∉ Cᶜ := fun hmem => (Finset.mem_compl.mp hmem) hec
  refine ⟨insert (C.orderEmbOfFin hC c) (Cᶜ.erase (Cᶜ.orderEmbOfFin hCc d)),
    mem_uniformTriples.mpr (card_insert_erase_eq_three hCc hnot hfd), ?_⟩
  rw [Dominates, subsetSum_insert_erase D hnot hfd, ← hHH]
  exact hpsd

/-- **THE CHAIN WITH THE CORE.**  The core of Case I and the open Prop W give
`Gtz.GtzOriginal 6 3`. -/
theorem gtzOriginal_six_three_of_caseOneCore_of_W
    (hcore : CaseOneCore) (hW : UniformDominatorOfNonpositiveDeterminants) : GtzOriginal 6 3 :=
  gtzOriginal_six_three_of_uniformCaseOne_of_W (uniformCaseOne_of_caseOneCore hcore) hW

end Gtz
