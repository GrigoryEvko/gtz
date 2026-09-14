/-
# The uniform TOP2 chain: the pinned route to `Gtz.GtzOriginal 6 3`

At the uniform weight `1/6` a `(6,3)` design is a rank-three projector `P` on `ℝ^6`, and the
gap of a triple `C` is the block `K[C] = P[C] - (1/6) 1`.  The triple dominates exactly when
`K[C]` is positive semidefinite.  The TOP2 route reads the twenty determinants `D_C = det K[C]`
and picks a triple with the largest one, `C1`.  This module lands the proved parts of the route
and pins its open parts as three named Props.

## The proved parts

* **The mirror.**  The complementary block law of `Gtz/Wave/GaleInvolution.lean` says that
  `C^c` dominates exactly when `(2/3) 1 - K[C]` is positive semidefinite.  So `C1` or `C1^c`
  dominates unless `K[C1]` has an eigenvalue below zero and an eigenvalue above `2/3`.
* **The shape of a failure.**  A symmetric `3 x 3` block with `det > 0` and no domination has
  exactly two negative eigenvalues.  When no triple dominates, every block has a negative
  eigenvalue and an eigenvalue above `2/3`, and a positive determinant is the same as two
  negative eigenvalues.
* **L1, interlacing.**  If `K[C1]` has two negative eigenvalues, every triple that shares two
  atoms with `C1` fails.  The core is an inertia lemma: a symmetric `3 x 3` block with
  `det > 0` that is nonnegative on a plane is positive semidefinite.
* **L2, the mirror with a margin.**  If `(2/3) 1 - K[C1]` is positive definite, `C1^c`
  dominates with `D > 0`, and a triple that shares two atoms with `C1^c` dominates exactly
  when its determinant is nonnegative.
* **MU3, the floor.**  If `K[C1]` has two negative eigenvalues and `D_{C1} >= D_{C1^c}`, the
  largest eigenvalue of `P[C1]` is at least `21/26`.
* **The totals.**  `D_C + D_{C^c} = 31/54 - (2/3)(tr P[C] - e_2(P[C]))` at every triple, and
  the twenty determinants sum to `-7/27` at every uniform design.

## The open parts, pinned

* `UniformTopOneUniqueTwoNegative` (U): at a TOP1 failure, every triple other than `C1` with a
  positive determinant dominates.  Measured with margin `0.0265` in the second eigenvalue on
  79300 charts.
* `UniformSecondDeterminantPositive` (V): at a TOP1 failure where `K[C1]` has two negative
  eigenvalues and `C1^c` fails, some triple other than `C1` has a positive determinant.  Tight
  at tie C, where every dominator has `D = 0`.  V carries the content of the conjecture in its
  region.
* `UniformDominatorOfNonpositiveDeterminants` (W): if every determinant is nonpositive, some
  triple dominates.  A consequence of the conjecture, and its hypothesis region is the boundary
  `max_C D_C = 0` in every measurement.

`Gtz.gtzOriginal_six_three_of_uniformTopTwoChain` shows that U, V and W together give
`Gtz.GtzOriginal 6 3`.  This pins the route exactly.  It is not a reduction to easier
statements.  The docstrings of the three Props record their measured status.

## The candidate cubic

Section 8 lands the identity behind the failure of the totals in the SD5 record.  For a triple
`C` with gap block `K1`, the sum of the nine determinants of the triples that meet `C` in
exactly one atom is

    `3 det K1 - (4/3) e_2(K1) + (13/18) tr K1 - 5/9`,

in projection units `(72 det P[C] - 44 e_2(P[C]) + 30 tr P[C] - 25) / 24`.  The proof is the
block relation `K1 K1 + B Bᵀ = (2/3) K1 + (5/36) 1` of the projector, the trace form of
Cayley-Hamilton, and the mirror of the three invariants.  The cubic is `0` at tie C, `5/24` at
the design M, and negative near `μ_1 = μ_2 = 1/6`.  So V holds on the positive side of the cubic
(`Gtz.exists_ne_of_candidate_cubic_pos`) and the totals cannot give it on the negative side.
The sum of the nine determinants that meet `C` in two atoms is the companion cubic
`-3 det K1 + (2/3) e_2(K1) - (5/18) tr K1`, and the four families add to `-7/27`.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.LinAlg.PsdKit
import Gtz.LinAlg.ProjectionForm
import Gtz.Quantitative.WindowPolarity
import Gtz.Wave.ProjectionMinorShift
import Gtz.Wave.GaleInvolution
import Gtz.Wave.UniformShellSqueeze
import Gtz.Reduction.UniformSliceIdentification

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The uniform chart gap and its triple blocks -/

/-- The uniform chart gap `K = P - (1/6) 1` of a `(6,3)` design.  At the uniform weight `1/6`
the block `K[C]` is the Loewner gap of the triple `C`. -/
noncomputable def uniformGap (D : WeightedDesign 6 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  projectionOfDesign D - (1 / 6 : ℝ) • 1

/-- The uniform gap is symmetric. -/
theorem uniformGap_transpose (D : WeightedDesign 6 3) : (uniformGap D)ᵀ = uniformGap D := by
  rw [uniformGap, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    projectionOfDesign_transpose]

/-- The gap block along an enumeration of three labels. -/
noncomputable def gapBlock (D : WeightedDesign 6 3) (pick : Fin 3 → Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (uniformGap D).submatrix pick pick

/-- Every gap block is symmetric. -/
theorem gapBlock_transpose (D : WeightedDesign 6 3) (pick : Fin 3 → Fin 6) :
    (gapBlock D pick)ᵀ = gapBlock D pick := by
  rw [gapBlock, Matrix.transpose_submatrix, uniformGap_transpose]

/-- Every gap block is Hermitian. -/
theorem gapBlock_isHermitian (D : WeightedDesign 6 3) (pick : Fin 3 → Fin 6) :
    (gapBlock D pick).IsHermitian :=
  isHermitian_of_transpose_eq (gapBlock_transpose D pick)

/-- Along an injective enumeration the gap block is the projection block shifted by `1/6`. -/
theorem gapBlock_eq_projectionBlock_sub (D : WeightedDesign 6 3) {pick : Fin 3 → Fin 6}
    (hinj : Function.Injective pick) :
    gapBlock D pick = (projectionOfDesign D).submatrix pick pick - (1 / 6 : ℝ) • 1 := by
  rw [gapBlock, uniformGap]
  show (projectionOfDesign D).submatrix pick pick
      - (1 / 6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ).submatrix pick pick = _
  rw [Matrix.submatrix_one pick hinj]

/-- At the uniform weight the weight diagonal of every enumeration is `(1/6) 1`. -/
theorem weightDiagonal_eq_sixth (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    (pick : Fin 3 → Fin 6) :
    Matrix.diagonal (fun slot => D.weight (pick slot))
      = (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.smul_one_eq_diagonal]
  congr 1
  funext slot
  exact huniform (pick slot)

/-- **Domination is positive semidefiniteness of the gap block**, along any injective
enumeration of the triple. -/
theorem dominates_image_iff_posSemidef_gapBlock (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {pick : Fin 3 → Fin 6}
    (hinj : Function.Injective pick) :
    Dominates D (Finset.image pick Finset.univ) ↔ (gapBlock D pick).PosSemidef := by
  rw [dominates_iff_posSemidef_projectionBlock D pick hinj, weightDiagonal_eq_sixth D huniform,
    gapBlock_eq_projectionBlock_sub D hinj]

/-- Domination of a triple, read along its order embedding. -/
theorem dominates_iff_posSemidef_gapBlock (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3) :
    Dominates D C ↔ (gapBlock D (C.orderEmbOfFin hC)).PosSemidef := by
  conv_lhs => rw [← image_orderEmbOfFin_eq hC]
  exact dominates_image_iff_posSemidef_gapBlock D huniform (C.orderEmbOfFin hC).injective

/-- The triple determinant `D_C = det K[C]`, indexed by the subset itself. -/
noncomputable def uniformTripleDet (D : WeightedDesign 6 3) (C : Finset (Fin 6)) : ℝ :=
  ((uniformGap D).submatrix (Subtype.val : { c // c ∈ C } → Fin 6)
    (Subtype.val : { c // c ∈ C } → Fin 6)).det

/-- The twenty triples of six labels. -/
def uniformTriples : Finset (Finset (Fin 6)) :=
  (Finset.univ : Finset (Fin 6)).powersetCard 3

/-- Membership in the twenty triples is the cardinality condition. -/
theorem mem_uniformTriples {C : Finset (Fin 6)} : C ∈ uniformTriples ↔ C.card = 3 := by
  rw [uniformTriples, Finset.mem_powersetCard]
  exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ C, h⟩⟩

/-- The twenty triples are not empty. -/
theorem uniformTriples_nonempty : uniformTriples.Nonempty :=
  ⟨{0, 1, 2}, mem_uniformTriples.mpr (by decide)⟩

/-- The complement of a triple is a triple. -/
theorem compl_mem_uniformTriples {C : Finset (Fin 6)} (hC : C ∈ uniformTriples) :
    Cᶜ ∈ uniformTriples :=
  mem_uniformTriples.mpr (card_compl_three (mem_uniformTriples.mp hC))

/-- An injective enumeration of a subset is a bijection onto the subset. -/
theorem bijective_toSubtype_of_injective {pick : Fin 3 → Fin 6}
    (hinj : Function.Injective pick) :
    Function.Bijective (fun slot : Fin 3 =>
      (⟨pick slot, Finset.mem_image_of_mem pick (Finset.mem_univ slot)⟩ :
        { c // c ∈ Finset.image pick Finset.univ })) := by
  refine ⟨fun left right hlr => hinj (congrArg Subtype.val hlr), fun target => ?_⟩
  obtain ⟨slot, -, hslot⟩ := Finset.mem_image.mp target.2
  exact ⟨slot, Subtype.ext hslot⟩


/-- Two injective enumerations with the same image differ by a permutation of the slots. -/
theorem exists_perm_of_image_eq {pick other : Fin 3 → Fin 6}
    (hother : Function.Injective other)
    (himage : Finset.image pick Finset.univ = Finset.image other Finset.univ) :
    ∃ relabel : Equiv.Perm (Fin 3), other = pick ∘ relabel := by
  have hmem : ∀ slot : Fin 3, ∃ source : Fin 3, pick source = other slot := by
    intro slot
    have hin : other slot ∈ Finset.image pick Finset.univ := by
      rw [himage]
      exact Finset.mem_image_of_mem other (Finset.mem_univ slot)
    obtain ⟨source, -, hsource⟩ := Finset.mem_image.mp hin
    exact ⟨source, hsource⟩
  choose relabel hrelabel using hmem
  have hinj : Function.Injective relabel := by
    intro left right hequal
    apply hother
    rw [← hrelabel left, ← hrelabel right, hequal]
  refine ⟨Equiv.ofBijective relabel (Finite.injective_iff_bijective.mp hinj), ?_⟩
  funext slot
  exact (hrelabel slot).symm

/-- **The triple determinant along any injective enumeration** is the determinant of the gap
block along it. -/
theorem uniformTripleDet_image_eq_det_gapBlock (D : WeightedDesign 6 3) {pick : Fin 3 → Fin 6}
    (hinj : Function.Injective pick) :
    uniformTripleDet D (Finset.image pick Finset.univ) = (gapBlock D pick).det := by
  set relabel := Equiv.ofBijective _ (bijective_toSubtype_of_injective hinj)
  have hblock : gapBlock D pick
      = ((uniformGap D).submatrix (Subtype.val : { c // c ∈ Finset.image pick Finset.univ } → Fin 6)
          Subtype.val).submatrix relabel relabel := by
    rw [gapBlock, Matrix.submatrix_submatrix]
    rfl
  rw [uniformTripleDet, hblock, Matrix.det_submatrix_equiv_self]

/-- The triple determinant along the order embedding. -/
theorem uniformTripleDet_eq_det_gapBlock (D : WeightedDesign 6 3) {C : Finset (Fin 6)}
    (hC : C.card = 3) : uniformTripleDet D C = (gapBlock D (C.orderEmbOfFin hC)).det := by
  conv_lhs => rw [← image_orderEmbOfFin_eq hC]
  exact uniformTripleDet_image_eq_det_gapBlock D (C.orderEmbOfFin hC).injective

/-- Domination gives a nonnegative triple determinant. -/
theorem uniformTripleDet_nonneg_of_dominates (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hdom : Dominates D C) : 0 ≤ uniformTripleDet D C := by
  rw [uniformTripleDet_eq_det_gapBlock D hC]
  exact ((dominates_iff_posSemidef_gapBlock D huniform hC).mp hdom).det_nonneg

/-! ## 2. The mirror at the uniform weight, in gap form -/

/-- The order embedding of a double complement is the order embedding of the set. -/
theorem orderEmbOfFin_compl_compl {C : Finset (Fin 6)} (hC : C.card = 3)
    (hCC : Cᶜᶜ.card = 3) : ⇑(Cᶜᶜ.orderEmbOfFin hCC) = ⇑(C.orderEmbOfFin hC) := by
  refine Finset.orderEmbOfFin_unique hC (fun slot => ?_) (Cᶜᶜ.orderEmbOfFin hCC).strictMono
  have hmem := Finset.orderEmbOfFin_mem Cᶜᶜ hCC slot
  rwa [Finset.mem_compl, Finset.mem_compl, not_not] at hmem

/-- **The mirror.**  A triple dominates exactly when the complementary block sits below `2/3`
in gap units. -/
theorem dominates_iff_posSemidef_twoThirds_sub_gapBlock_compl (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3) :
    Dominates D C
      ↔ ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          - gapBlock D (Cᶜ.orderEmbOfFin (card_compl_three hC))).PosSemidef := by
  rw [dominates_iff_posSemidef_gapBlock D huniform hC,
    gapBlock_eq_projectionBlock_sub D (C.orderEmbOfFin hC).injective,
    posSemidef_projectionBlock_compl_iff D hC (level := (1 / 6 : ℝ)) (by norm_num) (by norm_num),
    gapBlock_eq_projectionBlock_sub D (Cᶜ.orderEmbOfFin (card_compl_three hC)).injective]
  refine Iff.of_eq (congrArg Matrix.PosSemidef ?_)
  rw [sub_sub_eq_add_sub, ← add_smul]
  norm_num

/-- **The mirror, read from the complement.**  The complement of a triple dominates exactly
when the block of the triple sits below `2/3` in gap units. -/
theorem dominates_compl_iff_posSemidef_twoThirds_sub_gapBlock (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3) :
    Dominates D Cᶜ
      ↔ ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          - gapBlock D (C.orderEmbOfFin hC)).PosSemidef := by
  rw [dominates_iff_posSemidef_twoThirds_sub_gapBlock_compl D huniform (card_compl_three hC),
    gapBlock, gapBlock, orderEmbOfFin_compl_compl hC]

/-- **The determinant mirror.**  `D_{C^c} = det((2/3) 1 - K[C])`. -/
theorem uniformTripleDet_compl_eq_det_twoThirds_sub_gapBlock (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hC : C.card = 3) :
    uniformTripleDet D Cᶜ
      = ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - gapBlock D (C.orderEmbOfFin hC)).det := by
  rw [uniformTripleDet_eq_det_gapBlock D (card_compl_three hC),
    gapBlock_eq_projectionBlock_sub D (Cᶜ.orderEmbOfFin (card_compl_three hC)).injective,
    ← det_projectionBlock_compl_sub_smul_one D (card_compl_three hC) (1 / 6),
    orderEmbOfFin_compl_compl hC, gapBlock_eq_projectionBlock_sub D (C.orderEmbOfFin hC).injective]
  congr 1
  rw [sub_sub_eq_add_sub, ← add_smul]
  norm_num

/-- **The strict mirror.**  If `(2/3) 1 - K[C]` is positive definite, the complement dominates
with a positive determinant.  This is the first half of L2. -/
theorem dominates_compl_and_uniformTripleDet_pos_of_posDef (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hposDef : ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - gapBlock D (C.orderEmbOfFin hC)).PosDef) :
    Dominates D Cᶜ ∧ 0 < uniformTripleDet D Cᶜ := by
  refine ⟨(dominates_compl_iff_posSemidef_twoThirds_sub_gapBlock D huniform hC).mpr
    hposDef.posSemidef, ?_⟩
  rw [uniformTripleDet_compl_eq_det_twoThirds_sub_gapBlock D hC]
  exact hposDef.det_pos

/-! ## 3. The inertia lemmas of a symmetric `3 x 3` block -/

/-- The eigenvectors of a Hermitian `3 x 3` block are orthonormal for the dot product. -/
theorem eigenvectorBasis_dotProduct {form : Matrix (Fin 3) (Fin 3) ℝ} (hherm : form.IsHermitian)
    (i j : Fin 3) :
    (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ) ⬝ᵥ ⇑(hherm.eigenvectorBasis j)
      = if i = j then 1 else 0 := by
  have hortho := orthonormal_iff_ite.mp hherm.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hortho
  rw [dotProduct_comm]
  exact hortho

/-- An eigenvector has unit length for the dot product. -/
theorem eigenvectorBasis_dotProduct_self {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) (i : Fin 3) :
    (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ) ⬝ᵥ ⇑(hherm.eigenvectorBasis i) = 1 := by
  simpa using eigenvectorBasis_dotProduct hherm i i

/-- Two distinct eigenvectors are orthogonal for the dot product. -/
theorem eigenvectorBasis_dotProduct_ne {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) {i j : Fin 3} (hij : i ≠ j) :
    (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ) ⬝ᵥ ⇑(hherm.eigenvectorBasis j) = 0 := by
  simpa [hij] using eigenvectorBasis_dotProduct hherm i j

/-- The quadratic form on a combination of two eigenvectors is diagonal. -/
theorem dotProduct_mulVec_eigen_combination {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) {i j : Fin 3} (hij : i ≠ j) (α β : ℝ) :
    (α • (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ) + β • ⇑(hherm.eigenvectorBasis j))
        ⬝ᵥ (form *ᵥ (α • (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ)
          + β • ⇑(hherm.eigenvectorBasis j)))
      = hherm.eigenvalues i * α ^ 2 + hherm.eigenvalues j * β ^ 2 := by
  have hvi := hherm.mulVec_eigenvectorBasis i
  have hvj := hherm.mulVec_eigenvectorBasis j
  have hii := eigenvectorBasis_dotProduct_self hherm i
  have hjj := eigenvectorBasis_dotProduct_self hherm j
  have hij' := eigenvectorBasis_dotProduct_ne hherm hij
  have hji := eigenvectorBasis_dotProduct_ne hherm (Ne.symm hij)
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hvi, hvj, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, hii, hjj, hij', hji, smul_eq_mul]
  ring

/-- A combination of two eigenvectors is zero only when the two coefficients vanish. -/
theorem eigen_combination_ne_zero {form : Matrix (Fin 3) (Fin 3) ℝ} (hherm : form.IsHermitian)
    {i j : Fin 3} (hij : i ≠ j) {α β : ℝ} (hcoeff : α ≠ 0 ∨ β ≠ 0) :
    α • (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ) + β • ⇑(hherm.eigenvectorBasis j) ≠ 0 := by
  intro hzero
  have hii := eigenvectorBasis_dotProduct_self hherm i
  have hjj := eigenvectorBasis_dotProduct_self hherm j
  have hij' := eigenvectorBasis_dotProduct_ne hherm hij
  have hji := eigenvectorBasis_dotProduct_ne hherm (Ne.symm hij)
  have hdoti := congrArg (fun v => v ⬝ᵥ (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ)) hzero
  have hdotj := congrArg (fun v => v ⬝ᵥ (⇑(hherm.eigenvectorBasis j) : Fin 3 → ℝ)) hzero
  simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, hii, hjj, hij',
    hji] at hdoti hdotj
  rcases hcoeff with hα | hβ
  · exact hα (by linarith)
  · exact hβ (by linarith)

/-- For two indices and a vector, some nonzero combination of the two eigenvectors is
orthogonal to the vector. -/
theorem exists_eigen_combination_orthogonal {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) (i j : Fin 3) (x : Fin 3 → ℝ) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      (α • (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ) + β • ⇑(hherm.eigenvectorBasis j)) ⬝ᵥ x
        = 0 := by
  set vi : Fin 3 → ℝ := ⇑(hherm.eigenvectorBasis i)
  set vj : Fin 3 → ℝ := ⇑(hherm.eigenvectorBasis j)
  by_cases hboth : vi ⬝ᵥ x = 0 ∧ vj ⬝ᵥ x = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hboth.1, hboth.2]
    simp
  · refine ⟨vj ⬝ᵥ x, -(vi ⬝ᵥ x), ?_, ?_⟩
    · by_contra hcontra
      push Not at hcontra
      exact hboth ⟨by simpa using hcontra.2, hcontra.1⟩
    · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring

/-- Some eigenvalue is negative when the block fails to be positive semidefinite. -/
theorem exists_eigenvalue_neg_of_not_posSemidef {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) (hnot : ¬ form.PosSemidef) :
    ∃ i : Fin 3, hherm.eigenvalues i < 0 := by
  rw [hherm.posSemidef_iff_eigenvalues_nonneg, Pi.le_def] at hnot
  push Not at hnot
  simpa using hnot

/-- A Hermitian `3 x 3` block that is not positive semidefinite and has a nonnegative
determinant has a negative eigenvalue and a second nonpositive one. -/
theorem exists_negative_pair_of_not_posSemidef {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) (hnot : ¬ form.PosSemidef) (hdet : 0 ≤ form.det) :
    ∃ i j : Fin 3, i ≠ j ∧ hherm.eigenvalues i < 0 ∧ hherm.eigenvalues j ≤ 0 := by
  have hprod := det_eq_prod_eigenvalues_three hherm
  obtain ⟨i, hi⟩ := exists_eigenvalue_neg_of_not_posSemidef hherm hnot
  rw [hprod] at hdet
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hi
  · have hrest : hherm.eigenvalues 1 * hherm.eigenvalues 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have := mul_neg_of_neg_of_pos hi hpos
      linarith [show hherm.eigenvalues 0 * hherm.eigenvalues 1 * hherm.eigenvalues 2
        = hherm.eigenvalues 0 * (hherm.eigenvalues 1 * hherm.eigenvalues 2) by ring]
    rcases mul_nonpos_iff.mp hrest with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact ⟨0, 2, by decide, hi, h2⟩
    · exact ⟨0, 1, by decide, hi, h1⟩
  · have hrest : hherm.eigenvalues 0 * hherm.eigenvalues 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have := mul_neg_of_neg_of_pos hi hpos
      linarith [show hherm.eigenvalues 0 * hherm.eigenvalues 1 * hherm.eigenvalues 2
        = hherm.eigenvalues 1 * (hherm.eigenvalues 0 * hherm.eigenvalues 2) by ring]
    rcases mul_nonpos_iff.mp hrest with ⟨-, h2⟩ | ⟨h0, -⟩
    · exact ⟨1, 2, by decide, hi, h2⟩
    · exact ⟨1, 0, by decide, hi, h0⟩
  · have hrest : hherm.eigenvalues 0 * hherm.eigenvalues 1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have := mul_neg_of_neg_of_pos hi hpos
      linarith [show hherm.eigenvalues 0 * hherm.eigenvalues 1 * hherm.eigenvalues 2
        = hherm.eigenvalues 2 * (hherm.eigenvalues 0 * hherm.eigenvalues 1) by ring]
    rcases mul_nonpos_iff.mp hrest with ⟨-, h1⟩ | ⟨h0, -⟩
    · exact ⟨2, 1, by decide, hi, h1⟩
    · exact ⟨2, 0, by decide, hi, h0⟩

/-- A zero eigenvalue kills the determinant. -/
theorem det_eq_zero_of_eigenvalue_eq_zero {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) {j : Fin 3} (hzero : hherm.eigenvalues j = 0) : form.det = 0 := by
  rw [det_eq_prod_eigenvalues_three hherm]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hzero <;>
    simp [hzero]

/-- **The inertia lemma.**  A symmetric `3 x 3` block with a positive determinant that is
nonnegative on the plane orthogonal to a nonzero vector is positive semidefinite.  A block
with two negative eigenvalues is negative on some direction of every plane. -/
theorem posSemidef_of_det_pos_of_nonneg_on_plane {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) (hdet : 0 < form.det) (x : Fin 3 → ℝ)
    (hplane : ∀ z : Fin 3 → ℝ, z ⬝ᵥ x = 0 → 0 ≤ z ⬝ᵥ (form *ᵥ z)) : form.PosSemidef := by
  by_contra hnot
  obtain ⟨i, j, hij, hi, hj⟩ := exists_negative_pair_of_not_posSemidef hherm hnot hdet.le
  have hjneg : hherm.eigenvalues j < 0 := by
    rcases hj.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (det_eq_zero_of_eigenvalue_eq_zero hherm heq) hdet.ne'
  obtain ⟨α, β, hcoeff, horth⟩ := exists_eigen_combination_orthogonal hherm i j x
  have hvalue := hplane _ horth
  rw [dotProduct_mulVec_eigen_combination hherm hij] at hvalue
  have hsqα : 0 ≤ α ^ 2 := sq_nonneg α
  have hsqβ : 0 ≤ β ^ 2 := sq_nonneg β
  rcases hcoeff with hα | hβ
  · have hαpos : 0 < α ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos hi hαpos, mul_nonpos_iff.mpr (Or.inr ⟨hjneg.le, hsqβ⟩)]
  · have hβpos : 0 < β ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos hjneg hβpos, mul_nonpos_iff.mpr (Or.inr ⟨hi.le, hsqα⟩)]

/-- **The strict inertia lemma.**  A symmetric `3 x 3` block with a nonnegative determinant
that is positive definite on the plane orthogonal to a vector is positive semidefinite. -/
theorem posSemidef_of_det_nonneg_of_pos_on_plane {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) (hdet : 0 ≤ form.det) (x : Fin 3 → ℝ)
    (hplane : ∀ z : Fin 3 → ℝ, z ⬝ᵥ x = 0 → z ≠ 0 → 0 < z ⬝ᵥ (form *ᵥ z)) :
    form.PosSemidef := by
  by_contra hnot
  obtain ⟨i, j, hij, hi, hj⟩ := exists_negative_pair_of_not_posSemidef hherm hnot hdet
  obtain ⟨α, β, hcoeff, horth⟩ := exists_eigen_combination_orthogonal hherm i j x
  have hvalue := hplane _ horth (eigen_combination_ne_zero hherm hij hcoeff)
  rw [dotProduct_mulVec_eigen_combination hherm hij] at hvalue
  have hsqα : 0 ≤ α ^ 2 := sq_nonneg α
  have hsqβ : 0 ≤ β ^ 2 := sq_nonneg β
  nlinarith [mul_nonpos_iff.mpr (Or.inr ⟨hi.le, hsqα⟩), mul_nonpos_iff.mpr (Or.inr ⟨hj, hsqβ⟩)]

/-- **The shape of a positive determinant without domination.**  A Hermitian `3 x 3` block
has a positive determinant and is not positive semidefinite exactly when it has two negative
eigenvalues and one positive eigenvalue. -/
theorem det_pos_and_not_posSemidef_iff {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) :
    (0 < form.det ∧ ¬ form.PosSemidef)
      ↔ ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ hherm.eigenvalues i < 0
          ∧ hherm.eigenvalues j < 0 ∧ 0 < hherm.eigenvalues l := by
  have hprod := det_eq_prod_eigenvalues_three hherm
  constructor
  · rintro ⟨hdet, hnot⟩
    obtain ⟨i, j, hij, hi, hj⟩ := exists_negative_pair_of_not_posSemidef hherm hnot hdet.le
    have hjneg : hherm.eigenvalues j < 0 := by
      rcases hj.lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd (det_eq_zero_of_eigenvalue_eq_zero hherm heq) hdet.ne'
    rw [hprod] at hdet
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij hi hjneg
    · exact ⟨0, 1, 2, by decide, by decide, by decide, hi, hjneg, by
        by_contra hle
        push Not at hle
        nlinarith [mul_pos_of_neg_of_neg hi hjneg]⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, hi, hjneg, by
        by_contra hle
        push Not at hle
        nlinarith [mul_pos_of_neg_of_neg hi hjneg]⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, hi, hjneg, by
        by_contra hle
        push Not at hle
        nlinarith [mul_pos_of_neg_of_neg hi hjneg]⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, hi, hjneg, by
        by_contra hle
        push Not at hle
        nlinarith [mul_pos_of_neg_of_neg hi hjneg]⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, hi, hjneg, by
        by_contra hle
        push Not at hle
        nlinarith [mul_pos_of_neg_of_neg hi hjneg]⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, hi, hjneg, by
        by_contra hle
        push Not at hle
        nlinarith [mul_pos_of_neg_of_neg hi hjneg]⟩
  · rintro ⟨i, j, l, hij, hil, hjl, hi, hj, hl⟩
    refine ⟨?_, ?_⟩
    · rw [hprod]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq,
          not_true_eq_false] at hij hil hjl hi hj hl <;>
        nlinarith [mul_pos_of_neg_of_neg hi hj]
    · intro hpsd
      exact absurd (hpsd.eigenvalues_nonneg i) (not_le.mpr hi)

/-- An eigenvalue is below every level whose reflected shift is positive definite. -/
theorem eigenvalue_lt_of_posDef_smul_one_sub {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) {level : ℝ}
    (hposDef : (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form).PosDef) (i : Fin 3) :
    hherm.eigenvalues i < level := by
  set v : Fin 3 → ℝ := ⇑(hherm.eigenvectorBasis i) with hv
  have hnonzero : v ≠ 0 :=
    (WithLp.ofLp_eq_zero (p := 2)).ne.2 (hherm.eigenvectorBasis.orthonormal.ne_zero i)
  have haction : form *ᵥ v = hherm.eigenvalues i • v := hherm.mulVec_eigenvectorBasis i
  have hshift : (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form) *ᵥ v
      = (level - hherm.eigenvalues i) • v := by
    rw [Matrix.sub_mulVec, haction, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hnonzero
  rw [star_trivial, hshift, dotProduct_smul, smul_eq_mul] at hquad
  have hlength : 0 < v ⬝ᵥ v := dotProduct_self_pos hnonzero
  by_contra hle
  push Not at hle
  have hnonpos : (level - hherm.eigenvalues i) * (v ⬝ᵥ v) ≤ 0 :=
    mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hlength.le⟩)
  linarith

/-- An eigenvalue is at most every level whose reflected shift is positive semidefinite. -/
theorem eigenvalue_le_of_posSemidef_smul_one_sub {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) {level : ℝ}
    (hpsd : (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form).PosSemidef) (i : Fin 3) :
    hherm.eigenvalues i ≤ level := by
  set v : Fin 3 → ℝ := ⇑(hherm.eigenvectorBasis i) with hv
  have hnonzero : v ≠ 0 :=
    (WithLp.ofLp_eq_zero (p := 2)).ne.2 (hherm.eigenvectorBasis.orthonormal.ne_zero i)
  have haction : form *ᵥ v = hherm.eigenvalues i • v := hherm.mulVec_eigenvectorBasis i
  have hshift : (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form) *ᵥ v
      = (level - hherm.eigenvalues i) • v := by
    rw [Matrix.sub_mulVec, haction, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  rw [star_trivial, hshift, dotProduct_smul, smul_eq_mul] at hquad
  have hlength : 0 < v ⬝ᵥ v := dotProduct_self_pos hnonzero
  by_contra hlt
  push Not at hlt
  nlinarith [mul_neg_of_neg_of_pos (by linarith : level - hherm.eigenvalues i < 0) hlength]

/-- Some eigenvalue exceeds every level whose reflected shift fails to be positive
semidefinite. -/
theorem exists_eigenvalue_gt_of_not_posSemidef_smul_one_sub {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) {level : ℝ}
    (hnot : ¬ (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form).PosSemidef) :
    ∃ i : Fin 3, level < (isHermitian_of_transpose_eq hsymm).eigenvalues i := by
  by_contra hall
  push Not at hall
  exact hnot (posSemidef_smul_one_sub_of_eigenvalues_le hsymm hall)


/-! ## 4. L1, L2 and MU3 -/

/-- Two enumerations that share their first two labels share the quadratic form on the plane
`z 2 = 0`: the third label does not enter. -/
theorem dotProduct_mulVec_gapBlock_shared (D : WeightedDesign 6 3) (a b c x : Fin 6)
    {z : Fin 3 → ℝ} (hz : z 2 = 0) :
    z ⬝ᵥ (gapBlock D ![a, b, c] *ᵥ z) = z ⬝ᵥ (gapBlock D ![a, b, x] *ᵥ z) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, gapBlock, Matrix.submatrix_apply, hz,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, zero_mul, add_zero]

/-- **L1, interlacing.**  If the block of `{a, b, c}` has a positive determinant and does not
dominate, then it has two negative eigenvalues and every block `{a, b, x}` through the same pair
fails.  No distinctness of the labels is necessary. -/
theorem not_posSemidef_gapBlock_of_shared_pair (D : WeightedDesign 6 3) {a b c x : Fin 6}
    (hdet : 0 < (gapBlock D ![a, b, c]).det) (hnot : ¬ (gapBlock D ![a, b, c]).PosSemidef) :
    ¬ (gapBlock D ![a, b, x]).PosSemidef := by
  intro hpsd
  apply hnot
  refine posSemidef_of_det_pos_of_nonneg_on_plane (gapBlock_isHermitian D _) hdet
    (Pi.single 2 1) fun z hz => ?_
  rw [dotProduct_single, mul_one] at hz
  rw [dotProduct_mulVec_gapBlock_shared D a b c x hz]
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 z
  rwa [star_trivial] at hquad

/-- **L2, the second half.**  If the block of `{a, b, c}` is positive definite, every block
`{a, b, x}` through the same pair dominates exactly when its determinant is nonnegative. -/
theorem posSemidef_gapBlock_iff_det_nonneg_of_posDef_shared (D : WeightedDesign 6 3)
    {a b c x : Fin 6} (hposDef : (gapBlock D ![a, b, c]).PosDef) :
    (gapBlock D ![a, b, x]).PosSemidef ↔ 0 ≤ (gapBlock D ![a, b, x]).det := by
  refine ⟨fun hpsd => hpsd.det_nonneg, fun hdet => ?_⟩
  refine posSemidef_of_det_nonneg_of_pos_on_plane (gapBlock_isHermitian D _) hdet
    (Pi.single 2 1) fun z hz hne => ?_
  rw [dotProduct_single, mul_one] at hz
  rw [← dotProduct_mulVec_gapBlock_shared D a b c x hz]
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hne
  rwa [star_trivial] at hquad

/-- **The scalar core of MU3.**  Two eigenvalues in `[-1/6, 0)`, a positive product, and the
mirror determinant below the determinant force the third eigenvalue to `25/39` or more. -/
theorem twentyFive_div_thirtyNine_le_of_two_negative_core {a b c : ℝ} (ha0 : -(1 / 6) ≤ a)
    (ha : a < 0) (hb0 : -(1 / 6) ≤ b) (hb : b < 0) (hpos : 0 < a * b * c)
    (hcompare : (2 / 3 - a) * (2 / 3 - b) * (2 / 3 - c) ≤ a * b * c) : 25 / 39 ≤ c := by
  have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  have hc : 0 < c := by
    by_contra hle
    push Not at hle
    have hnonpos : a * b * c ≤ 0 := mul_nonpos_iff.mpr (Or.inl ⟨hab.le, hle⟩)
    linarith
  have hA : 0 < 2 / 3 - a := by linarith
  have hB : 0 < 2 / 3 - b := by linarith
  have hna : -a ≤ (2 / 3 - a) / 5 := by linarith
  have hnb : -b ≤ (2 / 3 - b) / 5 := by linarith
  have hprod : -a * -b ≤ (2 / 3 - a) / 5 * ((2 / 3 - b) / 5) :=
    mul_le_mul hna hnb (by linarith) (by linarith)
  have hab' : a * b ≤ (2 / 3 - a) / 5 * ((2 / 3 - b) / 5) := by linarith [hprod]
  have hkey : (2 / 3 - a) * (2 / 3 - b) * (2 / 3 - c)
      ≤ (2 / 3 - a) * (2 / 3 - b) * (c / 25) := by
    calc (2 / 3 - a) * (2 / 3 - b) * (2 / 3 - c) ≤ a * b * c := hcompare
      _ ≤ (2 / 3 - a) / 5 * ((2 / 3 - b) / 5) * c := mul_le_mul_of_nonneg_right hab' hc.le
      _ = (2 / 3 - a) * (2 / 3 - b) * (c / 25) := by ring
  have hAB : 0 < (2 / 3 - a) * (2 / 3 - b) := mul_pos hA hB
  have hfinal := le_of_mul_le_mul_left hkey hAB
  linarith

/-- The eigenvalues of every gap block are at least `-1/6`: the projection block is positive
semidefinite. -/
theorem neg_sixth_le_eigenvalues_gapBlock (D : WeightedDesign 6 3) {pick : Fin 3 → Fin 6}
    (hinj : Function.Injective pick) (i : Fin 3) :
    -(1 / 6) ≤ (gapBlock_isHermitian D pick).eigenvalues i := by
  refine eigenvalue_ge_of_posSemidef_sub_smul_one (gapBlock_isHermitian D pick) (-(1 / 6)) ?_ i
  have hblock : gapBlock D pick - (-(1 / 6) : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = (projectionOfDesign D).submatrix pick pick := by
    rw [gapBlock_eq_projectionBlock_sub D hinj, neg_smul, sub_neg_eq_add, sub_add_cancel]
  rw [hblock]
  exact posSemidef_submatrix_projectionOfDesign D pick

/-- The eigenvalues of every gap block are at most `5/6`: the projection block is a
contraction. -/
theorem eigenvalues_gapBlock_le_fiveSixths (D : WeightedDesign 6 3) {pick : Fin 3 → Fin 6}
    (hinj : Function.Injective pick) (i : Fin 3) :
    (gapBlock_isHermitian D pick).eigenvalues i ≤ 5 / 6 := by
  refine eigenvalue_le_of_posSemidef_smul_one_sub (gapBlock_isHermitian D pick) ?_ i
  have hblock : (5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - gapBlock D pick
      = 1 - (projectionOfDesign D).submatrix pick pick := by
    rw [gapBlock_eq_projectionBlock_sub D hinj, sub_sub_eq_add_sub, ← add_smul]
    norm_num
  rw [hblock]
  exact posSemidef_one_sub_submatrix_projectionOfDesign D pick hinj

/-- The determinant of a gap block is the product of its three eigenvalues. -/
theorem det_gapBlock_eq_prod (D : WeightedDesign 6 3) (pick : Fin 3 → Fin 6) :
    (gapBlock D pick).det
      = (gapBlock_isHermitian D pick).eigenvalues 0 * (gapBlock_isHermitian D pick).eigenvalues 1
        * (gapBlock_isHermitian D pick).eigenvalues 2 :=
  det_eq_prod_eigenvalues_three (gapBlock_isHermitian D pick)

/-- The mirror determinant of a gap block is the product of the reflected eigenvalues. -/
theorem det_twoThirds_sub_gapBlock_eq_prod (D : WeightedDesign 6 3) (pick : Fin 3 → Fin 6) :
    ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - gapBlock D pick).det
      = (2 / 3 - (gapBlock_isHermitian D pick).eigenvalues 0)
        * (2 / 3 - (gapBlock_isHermitian D pick).eigenvalues 1)
        * (2 / 3 - (gapBlock_isHermitian D pick).eigenvalues 2) := by
  have hscalar : (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.scalar (Fin 3) (2 / 3) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  rw [hscalar, det_scalar_sub_eq_prod_eigenvalues (gapBlock_isHermitian D pick),
    Fin.prod_univ_three]

/-- **MU3.**  If a triple has a positive determinant, does not dominate, and its determinant is
at least the determinant of its complement, some eigenvalue of its gap block is at least
`25/39`.  In projection units this is the SD5 floor `21/26 = 25/39 + 1/6` on the largest
eigenvalue of `P[C]`, sharpened from the recorded `81/102`. -/
theorem exists_eigenvalue_ge_of_det_pos_of_det_compl_le (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hdet : 0 < uniformTripleDet D C) (hnot : ¬ Dominates D C)
    (hcompare : uniformTripleDet D Cᶜ ≤ uniformTripleDet D C) :
    ∃ i : Fin 3, 25 / 39 ≤ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i := by
  set pick : Fin 3 → Fin 6 := ⇑(C.orderEmbOfFin hC) with hpick
  have hherm := gapBlock_isHermitian D pick
  have hinj : Function.Injective pick := (C.orderEmbOfFin hC).injective
  rw [uniformTripleDet_eq_det_gapBlock D hC] at hdet hcompare
  rw [uniformTripleDet_compl_eq_det_twoThirds_sub_gapBlock D hC] at hcompare
  rw [dominates_iff_posSemidef_gapBlock D huniform hC] at hnot
  obtain ⟨i, j, l, hij, hil, hjl, hi, hj, -⟩ :=
    (det_pos_and_not_posSemidef_iff hherm).mp ⟨hdet, hnot⟩
  have hbox := neg_sixth_le_eigenvalues_gapBlock D hinj
  rw [det_gapBlock_eq_prod] at hdet hcompare
  rw [det_twoThirds_sub_gapBlock_eq_prod] at hcompare
  refine ⟨l, ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false]
      at hij hil hjl hi hj ⊢ <;>
    exact twentyFive_div_thirtyNine_le_of_two_negative_core (hbox _) hi (hbox _) hj
      (by linarith) (by linarith)

/-- **The shape of a failure, first half.**  A triple that does not dominate has a negative
eigenvalue in its gap block. -/
theorem exists_eigenvalue_neg_of_not_dominates (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hnot : ¬ Dominates D C) :
    ∃ i : Fin 3, (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i < 0 := by
  rw [dominates_iff_posSemidef_gapBlock D huniform hC] at hnot
  exact exists_eigenvalue_neg_of_not_posSemidef _ hnot

/-- **The shape of a failure, second half.**  When the complement of a triple does not
dominate, the gap block of the triple has an eigenvalue above `2/3`. -/
theorem exists_eigenvalue_gt_twoThirds_of_not_dominates_compl (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hnot : ¬ Dominates D Cᶜ) :
    ∃ i : Fin 3, 2 / 3 < (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i := by
  rw [dominates_compl_iff_posSemidef_twoThirds_sub_gapBlock D huniform hC] at hnot
  exact exists_eigenvalue_gt_of_not_posSemidef_smul_one_sub (gapBlock_transpose D _) hnot

/-- **The shape of a failure, the determinant.**  For a triple that does not dominate, a
positive determinant is exactly two negative eigenvalues and one positive eigenvalue. -/
theorem uniformTripleDet_pos_iff_of_not_dominates (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hnot : ¬ Dominates D C) :
    0 < uniformTripleDet D C
      ↔ ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l
          ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i < 0
          ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues j < 0
          ∧ 0 < (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues l := by
  rw [dominates_iff_posSemidef_gapBlock D huniform hC] at hnot
  rw [uniformTripleDet_eq_det_gapBlock D hC, ← det_pos_and_not_posSemidef_iff]
  exact ⟨fun hdet => ⟨hdet, hnot⟩, fun h => h.1⟩

/-- **The split.**  If the gap block of a triple is positive semidefinite, or the reflected
block `(2/3) 1 - K[C]` is, then a triple dominates.  This is the mirror branch of the chain,
and it is the shipped `Gtz.exists_dominating_of_split_at_pick` read in gap units. -/
theorem exists_dominating_triple_of_split (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hsplit : (gapBlock D (C.orderEmbOfFin hC)).PosSemidef
      ∨ ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - gapBlock D (C.orderEmbOfFin hC)).PosSemidef) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates D selected := by
  rcases hsplit with hlow | hhigh
  · exact ⟨C, hC, (dominates_iff_posSemidef_gapBlock D huniform hC).mpr hlow⟩
  · exact ⟨Cᶜ, card_compl_three hC,
      (dominates_compl_iff_posSemidef_twoThirds_sub_gapBlock D huniform hC).mpr hhigh⟩

/-! ## 5. The three open Props and the pinned chain -/

/-- **U, the uniqueness of the two-negative triple.**  At a TOP1 failure, that is at a uniform
design where a triple `C1` with the largest determinant does not dominate, every other triple
with a positive determinant dominates.  A positive determinant without domination is two
negative eigenvalues (`Gtz.det_pos_and_not_posSemidef_iff`), so U says that `C1` is the only
triple with two negative eigenvalues.

MEASURED, NOT PROVED.  On 79300 TOP1-failure charts of the SD5 run the least second eigenvalue
of `K[T]` over `T ≠ C1` is `+0.0638`, and an adversary of 1024 starts drives it to `+0.0265` at
the boundary of the TOP1-failure region in class 19.  At general weight the statement is false:
the exact TOP2 witness of SD5 has two leaders that share two atoms. -/
def UniformTopOneUniqueTwoNegative : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∀ C1 ∈ uniformTriples,
      (∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1) →
        ¬ Dominates D C1 →
          ∀ T ∈ uniformTriples, T ≠ C1 → 0 < uniformTripleDet D T → Dominates D T

/-- **V, a second positive determinant.**  At a TOP1 failure where `K[C1]` has two negative
eigenvalues and the complement `C1^c` also fails, some triple other than `C1` has a positive
determinant.  With U this triple dominates.

MEASURED, NOT PROVED, AND TIGHT.  In the region `μ_3(C1) > 5/6` the SD5 run finds
`D_{C2} > 0` at every chart, and the adversary drives the least eigenvalue of the top candidate
to `+1.49e-14` at tie C, where `μ_3 = 5/6` exactly and every dominator has `D = 0`.  So V is a
strict statement whose margin vanishes at tie C.  V carries the content of the conjecture in its
region: a dominator with `D = 0` inside the region refutes V and does not refute the
conjecture, and no such design is on record. -/
def UniformSecondDeterminantPositive : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∀ C1 ∈ uniformTriples,
      (∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1) →
        ¬ Dominates D C1 → ¬ Dominates D C1ᶜ → 0 < uniformTripleDet D C1 →
          ∃ T ∈ uniformTriples, T ≠ C1 ∧ 0 < uniformTripleDet D T

/-- **W, a dominator when every determinant is nonpositive.**  A consequence of the
conjecture: a dominator has a nonnegative determinant.  MEASURED: the least value of
`max_C D_C` over 1408 descents of SD5 is `+4.2e-16`, at tie A with thirteen dominators at the
maximum, so the hypothesis region of W is the boundary `max_C D_C = 0` in every measurement.
The totals cannot give W, because `Σ_C D_C = -7/27 < 0` at every uniform design. -/
def UniformDominatorOfNonpositiveDeterminants : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    (∀ T ∈ uniformTriples, uniformTripleDet D T ≤ 0) → ∃ T ∈ uniformTriples, Dominates D T

/-- **THE PINNED CHAIN.**  U, V and W give a dominating triple at every uniform `(6,3)`
design.  The proof is the TOP2 route: take a triple `C1` with the largest determinant.  If `C1`
or its complement dominates, done.  If `D_{C1} <= 0`, every determinant is nonpositive and W
gives a dominator.  Else `K[C1]` has two negative eigenvalues, V gives a second triple with a
positive determinant, and U says that this triple dominates. -/
theorem exists_dominating_triple_of_uniformTopTwoChain
    (hU : UniformTopOneUniqueTwoNegative) (hV : UniformSecondDeterminantPositive)
    (hW : UniformDominatorOfNonpositiveDeterminants) (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C := by
  obtain ⟨C1, hC1mem, hC1max⟩ :=
    Finset.exists_max_image uniformTriples (uniformTripleDet D) uniformTriples_nonempty
  have hC1 := mem_uniformTriples.mp hC1mem
  by_cases hdom : Dominates D C1
  · exact ⟨C1, hC1, hdom⟩
  by_cases hdomCompl : Dominates D C1ᶜ
  · exact ⟨C1ᶜ, card_compl_three hC1, hdomCompl⟩
  by_cases hpos : 0 < uniformTripleDet D C1
  · obtain ⟨T, hTmem, hTne, hTpos⟩ := hV D huniform C1 hC1mem hC1max hdom hdomCompl hpos
    exact ⟨T, mem_uniformTriples.mp hTmem,
      hU D huniform C1 hC1mem hC1max hdom T hTmem hTne hTpos⟩
  · push Not at hpos
    obtain ⟨T, hTmem, hTdom⟩ :=
      hW D huniform fun T hT => le_trans (hC1max T hT) hpos
    exact ⟨T, mem_uniformTriples.mp hTmem, hTdom⟩

/-- **THE ROUTE TO THE 1997 STATEMENT.**  U, V and W give `Gtz.GtzOriginal 6 3`, through the
shipped uniform-slice bridge `Gtz.gtzOriginal_of_forall_uniform_dominates`. -/
theorem gtzOriginal_six_three_of_uniformTopTwoChain
    (hU : UniformTopOneUniqueTwoNegative) (hV : UniformSecondDeterminantPositive)
    (hW : UniformDominatorOfNonpositiveDeterminants) : GtzOriginal 6 3 := by
  refine gtzOriginal_of_forall_uniform_dominates (by norm_num) fun D huniform => ?_
  refine exists_dominating_triple_of_uniformTopTwoChain hU hV hW D fun c => ?_
  rw [huniform c]
  norm_num

/-- **W is a consequence of the conjecture.**  The 1997 statement at `(6,3)` gives a dominator
at every uniform design, with no hypothesis on the determinants. -/
theorem uniformDominatorOfNonpositiveDeterminants_of_gtzOriginal (horiginal : GtzOriginal 6 3) :
    UniformDominatorOfNonpositiveDeterminants := by
  intro D huniform _
  obtain ⟨C, hC, hdom⟩ := exists_dominates_of_gtzOriginal_uniform (by norm_num) horiginal D
    fun c => by rw [huniform c]; norm_num
  exact ⟨C, mem_uniformTriples.mpr hC, hdom⟩

/-! ## 6. The totals: the pair identity and the sum of the twenty determinants -/

/-- **The pair identity.**  For every `3 x 3` block `B`, the determinant of `B - (1/6) 1` and
the determinant of `(5/6) 1 - B` add to `31/54 - (2/3)(tr B - e_2(B))`.  Both are values of
the characteristic cubic, so the identity is a ring identity in the nine entries. -/
theorem det_sub_sixth_add_det_fiveSixths_sub (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (B - (1 / 6 : ℝ) • 1).det + ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - B).det
      = 31 / 54 - 2 / 3 * (B.trace - secondInvariantOfThree B) := by
  have hlow := det_scalar_sub_eq_characteristicCubic B (1 / 6)
  have hhigh := det_scalar_sub_eq_characteristicCubic B (5 / 6)
  have hflip : Matrix.scalar (Fin 3) (1 / 6 : ℝ) - B = -(B - (1 / 6 : ℝ) • 1) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    abel
  rw [hflip, Matrix.det_neg, Fintype.card_fin] at hlow
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hhigh
  rw [hhigh]
  linear_combination (-1 : ℝ) * hlow

/-- **The pair identity on a triple.**  `D_C + D_{C^c} = 31/54 - (2/3)(tr P[C] - e_2(P[C]))`.
The right side is the sum of the two shifted characteristic values at `1/6` and `5/6`. -/
theorem uniformTripleDet_add_compl (D : WeightedDesign 6 3) {C : Finset (Fin 6)}
    (hC : C.card = 3) :
    uniformTripleDet D C + uniformTripleDet D Cᶜ
      = 31 / 54 - 2 / 3 * (((projectionOfDesign D).submatrix (C.orderEmbOfFin hC)
            (C.orderEmbOfFin hC)).trace
          - secondInvariantOfThree ((projectionOfDesign D).submatrix (C.orderEmbOfFin hC)
            (C.orderEmbOfFin hC))) := by
  rw [uniformTripleDet_compl_eq_det_twoThirds_sub_gapBlock D hC,
    uniformTripleDet_eq_det_gapBlock D hC,
    gapBlock_eq_projectionBlock_sub D (C.orderEmbOfFin hC).injective,
    ← det_sub_sixth_add_det_fiveSixths_sub]
  congr 2
  rw [sub_sub_eq_add_sub, ← add_smul]
  norm_num

/-- **The generating function of the uniform gap.**  `det(1 + X K) = (1 - X/6)^3 (1 + 5X/6)^3`
in `ℝ[X]`, from the shipped real identity `Gtz.det_one_add_smul_shifted_real` at every real point
other than `6`. -/
theorem det_one_add_X_smul_uniformGap (D : WeightedDesign 6 3) :
    (1 + (Polynomial.X : Polynomial ℝ) • (uniformGap D).map Polynomial.C).det
      = (1 - Polynomial.C (1 / 6 : ℝ) * Polynomial.X) ^ 3
        * (1 + Polynomial.C (5 / 6 : ℝ) * Polynomial.X) ^ 3 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := ({6} : Set ℝ)ᶜ) ?_
    (Set.Finite.infinite_compl (Set.finite_singleton (6 : ℝ)))
  intro r hr
  have hr6 : r ≠ 6 := by simpa using hr
  show Polynomial.eval r _ = Polynomial.eval r _
  have hleft : Polynomial.eval r
      (1 + (Polynomial.X : Polynomial ℝ) • (uniformGap D).map Polynomial.C).det
      = (1 + r • uniformGap D).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, apply_ite]
    ring
  have hbase : (1 : ℝ) - 1 / 6 * r ≠ 0 := by
    intro hzero
    apply hr6
    linarith
  rw [hleft, uniformGap, det_one_add_smul_shifted_real D (1 / 6) r hbase]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  norm_num

/-- The cubic coefficient of `(1 - a X)^3 (1 + b X)^3`. -/
theorem coeff_three_cubic_product (a b : ℝ) :
    ((1 - Polynomial.C a * Polynomial.X) ^ 3 * (1 + Polynomial.C b * Polynomial.X) ^ 3
        : Polynomial ℝ).coeff 3
      = b ^ 3 - 9 * a * b ^ 2 + 9 * a ^ 2 * b - a ^ 3 := by
  have hexp : ((1 - Polynomial.C a * Polynomial.X) ^ 3 * (1 + Polynomial.C b * Polynomial.X) ^ 3
        : Polynomial ℝ)
      = Polynomial.C 1 + Polynomial.C (3 * b - 3 * a) * Polynomial.X
        + Polynomial.C (3 * b ^ 2 - 9 * a * b + 3 * a ^ 2) * Polynomial.X ^ 2
        + Polynomial.C (b ^ 3 - 9 * a * b ^ 2 + 9 * a ^ 2 * b - a ^ 3) * Polynomial.X ^ 3
        + Polynomial.C (-3 * a * b ^ 3 + 9 * a ^ 2 * b ^ 2 - 3 * a ^ 3 * b) * Polynomial.X ^ 4
        + Polynomial.C (3 * a ^ 2 * b ^ 3 - 3 * a ^ 3 * b ^ 2) * Polynomial.X ^ 5
        + Polynomial.C (-(a ^ 3 * b ^ 3)) * Polynomial.X ^ 6 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X]
  norm_num

/-- **THE SUM OF THE TWENTY DETERMINANTS.**  `Σ_C D_C = -7/27` at every uniform `(6,3)` design.
The sum of the `3 x 3` principal minors is the cubic coefficient of the generating function
(`Matrix.coeff_det_one_add_X_smul_eq_sum_minors`), and the generating function is design
independent.  The sum is negative, so it cannot order the twenty determinants and cannot give W. -/
theorem sum_uniformTripleDet (D : WeightedDesign 6 3) :
    ∑ C ∈ uniformTriples, uniformTripleDet D C = -(7 / 27) := by
  have hminors := Matrix.coeff_det_one_add_X_smul_eq_sum_minors (uniformGap D) 3
  rw [det_one_add_X_smul_uniformGap, coeff_three_cubic_product] at hminors
  have hsum : ∑ C ∈ uniformTriples, uniformTripleDet D C
      = (5 / 6 : ℝ) ^ 3 - 9 * (1 / 6) * (5 / 6) ^ 2 + 9 * (1 / 6) ^ 2 * (5 / 6) - (1 / 6) ^ 3 :=
    hminors.symm
  rw [hsum]
  norm_num

/-! ## 7. The shape of the two open regions, and the finset forms of L1 and L2 -/

/-- A product of two positive numbers and a negative number is negative. -/
theorem mul_mul_neg_of_two_pos_of_neg {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : z < 0) :
    x * y * z < 0 :=
  mul_neg_of_pos_of_neg (mul_pos hx hy) hz

/-- **The mirror triple never carries V.**  In the region of V, where `K[C1]` has two negative
eigenvalues and `C1^c` fails, the determinant of `C1^c` is negative.  So the second positive
determinant that V asks for lives on one of the eighteen triples that meet `C1` in one or two
atoms, and by L1 on the nine that meet `C1` in one atom. -/
theorem uniformTripleDet_compl_neg_of_det_pos_of_not_dominates (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hdet : 0 < uniformTripleDet D C) (hnot : ¬ Dominates D C) (hnotc : ¬ Dominates D Cᶜ) :
    uniformTripleDet D Cᶜ < 0 := by
  set pick : Fin 3 → Fin 6 := ⇑(C.orderEmbOfFin hC) with hpick
  obtain ⟨i, j, l, hij, hil, hjl, hi, hj, hl⟩ :=
    (uniformTripleDet_pos_iff_of_not_dominates D huniform hC hnot).mp hdet
  obtain ⟨m, hm⟩ := exists_eigenvalue_gt_twoThirds_of_not_dominates_compl D huniform hC hnotc
  have hml : m = l := by
    have hmi : m ≠ i := fun h => by rw [h] at hm; linarith
    have hmj : m ≠ j := fun h => by rw [h] at hm; linarith
    omega
  rw [hml] at hm
  have hfac : (2 / 3 - (gapBlock_isHermitian D pick).eigenvalues i)
      * (2 / 3 - (gapBlock_isHermitian D pick).eigenvalues j)
      * (2 / 3 - (gapBlock_isHermitian D pick).eigenvalues l) < 0 :=
    mul_mul_neg_of_two_pos_of_neg (by linarith) (by linarith) (by linarith)
  rw [uniformTripleDet_compl_eq_det_twoThirds_sub_gapBlock D hC, det_twoThirds_sub_gapBlock_eq_prod]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false]
      at hij hil hjl hfac <;>
    linarith

/-- **The shape of the region of W.**  A triple whose determinant is nonpositive, that does not
dominate and whose complement does not dominate, has one negative eigenvalue, one eigenvalue
above `2/3`, and a third eigenvalue that is nonnegative.  This is exactly where a proof of W
from the block invariants stops: the three totals of a uniform design, the determinant sum
`-7/27`, the pair-minor sum `11/12` and the trace `2`, are each consistent with every block in
this shape, so W is not a consequence of the totals. -/
theorem eigenvalue_shape_of_det_nonpos_of_not_dominates (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hnot : ¬ Dominates D C) (hnotc : ¬ Dominates D Cᶜ) (hdet : uniformTripleDet D C ≤ 0) :
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l
      ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i < 0
      ∧ 0 ≤ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues j
      ∧ 2 / 3 < (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues l := by
  set pick : Fin 3 → Fin 6 := ⇑(C.orderEmbOfFin hC) with hpick
  obtain ⟨i, hi⟩ := exists_eigenvalue_neg_of_not_dominates D huniform hC hnot
  obtain ⟨l, hl⟩ := exists_eigenvalue_gt_twoThirds_of_not_dominates_compl D huniform hC hnotc
  have hil : i ≠ l := fun h => by rw [h] at hi; linarith
  rw [uniformTripleDet_eq_det_gapBlock D hC, det_gapBlock_eq_prod] at hdet
  have hlpos : 0 < (gapBlock_isHermitian D pick).eigenvalues l := by linarith
  have hthird : ∀ j : Fin 3, j ≠ i → j ≠ l → 0 ≤ (gapBlock_isHermitian D pick).eigenvalues j := by
    intro j hji hjl
    by_contra hneg
    push Not at hneg
    have hprod : 0 < (gapBlock_isHermitian D pick).eigenvalues i
        * (gapBlock_isHermitian D pick).eigenvalues j
        * (gapBlock_isHermitian D pick).eigenvalues l :=
      mul_pos (mul_pos_of_neg_of_neg hi hneg) hlpos
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq,
        not_true_eq_false] at hil hji hjl hprod <;>
      linarith
  fin_cases i <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false]
      at hil hi hl hthird
  · exact ⟨0, 2, 1, by decide, by decide, by decide, hi, hthird 2 (by decide) (by decide), hl⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, hi, hthird 1 (by decide) (by decide), hl⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, hi, hthird 2 (by decide) (by decide), hl⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, hi, hthird 0 (by decide) (by decide), hl⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, hi, hthird 1 (by decide) (by decide), hl⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, hi, hthird 0 (by decide) (by decide), hl⟩

/-- The full expansion of `(1 - a X)^3 (1 + b X)^3`. -/
theorem cubic_product_expansion (a b : ℝ) :
    ((1 - Polynomial.C a * Polynomial.X) ^ 3 * (1 + Polynomial.C b * Polynomial.X) ^ 3
        : Polynomial ℝ)
      = Polynomial.C 1 + Polynomial.C (3 * b - 3 * a) * Polynomial.X
        + Polynomial.C (3 * b ^ 2 - 9 * a * b + 3 * a ^ 2) * Polynomial.X ^ 2
        + Polynomial.C (b ^ 3 - 9 * a * b ^ 2 + 9 * a ^ 2 * b - a ^ 3) * Polynomial.X ^ 3
        + Polynomial.C (-3 * a * b ^ 3 + 9 * a ^ 2 * b ^ 2 - 3 * a ^ 3 * b) * Polynomial.X ^ 4
        + Polynomial.C (3 * a ^ 2 * b ^ 3 - 3 * a ^ 3 * b ^ 2) * Polynomial.X ^ 5
        + Polynomial.C (-(a ^ 3 * b ^ 3)) * Polynomial.X ^ 6 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

/-- The quadratic coefficient of `(1 - a X)^3 (1 + b X)^3`. -/
theorem coeff_two_cubic_product (a b : ℝ) :
    ((1 - Polynomial.C a * Polynomial.X) ^ 3 * (1 + Polynomial.C b * Polynomial.X) ^ 3
        : Polynomial ℝ).coeff 2
      = 3 * b ^ 2 - 9 * a * b + 3 * a ^ 2 := by
  rw [cubic_product_expansion]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X]
  norm_num

/-- **THE SUM OF THE FIFTEEN PAIR MINORS.**  `Σ_{|S| = 2} det K[S] = 11/12` at every uniform
`(6,3)` design.  Each pair sits in four triples, so `Σ_C e_2(K[C]) = 11/3`, the second total
of the SD5 record. -/
theorem sum_pairDet_uniformGap (D : WeightedDesign 6 3) :
    ∑ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2,
        ((uniformGap D).submatrix (Subtype.val : { c // c ∈ S } → Fin 6)
          (Subtype.val : { c // c ∈ S } → Fin 6)).det
      = 11 / 12 := by
  have hminors := Matrix.coeff_det_one_add_X_smul_eq_sum_minors (uniformGap D) 2
  rw [det_one_add_X_smul_uniformGap, coeff_two_cubic_product] at hminors
  rw [← hminors]
  norm_num

/-- **The trace of the uniform gap is `2`**: the trace of the projector is the rank three, and
the shift removes one. -/
theorem trace_uniformGap (D : WeightedDesign 6 3) : (uniformGap D).trace = 2 := by
  rw [uniformGap, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, trace_projectionOfDesign,
    Fintype.card_fin]
  norm_num

/-- Two triples that meet in two atoms are `{a, b, c}` and `{a, b, x}` with `a`, `b`, `c` distinct
and `x` different from `a` and `b`. -/
theorem exists_labels_of_inter_card_two {S T : Finset (Fin 6)} (hS : S.card = 3) (hT : T.card = 3)
    (hinter : (S ∩ T).card = 2) :
    ∃ a b c x : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ x ∧ b ≠ x ∧ S = {a, b, c} ∧ T = {a, b, x} := by
  obtain ⟨a, b, hab, hST⟩ := Finset.card_eq_two.mp hinter
  have hSdiff : (S \ T).card = 1 := by
    have := Finset.card_sdiff_add_card_inter S T
    omega
  have hTdiff : (T \ S).card = 1 := by
    have := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at this
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hSdiff
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hTdiff
  have haST : a ∈ S ∩ T := by rw [hST]; simp
  have hbST : b ∈ S ∩ T := by rw [hST]; simp
  have hcS : c ∈ S \ T := by rw [hc]; simp
  have hxT : x ∈ T \ S := by rw [hx]; simp
  rw [Finset.mem_inter] at haST hbST
  rw [Finset.mem_sdiff] at hcS hxT
  refine ⟨a, b, c, x, hab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hcS.2 (h ▸ haST.2)
  · intro h; exact hcS.2 (h ▸ hbST.2)
  · intro h; exact hxT.2 (h ▸ haST.1)
  · intro h; exact hxT.2 (h ▸ hbST.1)
  · ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      by_cases hyT : y ∈ T
      · have hmem : y ∈ S ∩ T := Finset.mem_inter.mpr ⟨hy, hyT⟩
        rw [hST] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have hmem : y ∈ S \ T := Finset.mem_sdiff.mpr ⟨hy, hyT⟩
        rw [hc] at hmem
        exact Or.inr (Or.inr (Finset.mem_singleton.mp hmem))
    · rintro (rfl | rfl | rfl)
      · exact haST.1
      · exact hbST.1
      · exact hcS.1
  · ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      by_cases hyS : y ∈ S
      · have hmem : y ∈ S ∩ T := Finset.mem_inter.mpr ⟨hyS, hy⟩
        rw [hST] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have hmem : y ∈ T \ S := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
        rw [hx] at hmem
        exact Or.inr (Or.inr (Finset.mem_singleton.mp hmem))
    · rintro (rfl | rfl | rfl)
      · exact haST.2
      · exact hbST.2
      · exact hxT.1

/-- The image of a three-label enumeration is the triple of its labels. -/
theorem image_vecCons_three_eq (a b c : Fin 6) :
    Finset.image ![a, b, c] Finset.univ = {a, b, c} := by
  ext y
  simp [Fin.exists_fin_succ, eq_comm]

/-- Domination of a triple of three distinct labels is positive semidefiniteness of the gap
block along the enumeration `![a, b, c]`. -/
theorem dominates_triple_iff_posSemidef_gapBlock_vecCons (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Dominates D {a, b, c} ↔ (gapBlock D ![a, b, c]).PosSemidef := by
  rw [← image_vecCons_three_eq]
  exact dominates_image_iff_posSemidef_gapBlock D huniform (injective_vecCons_three hab hac hbc)

/-- The determinant of a triple of three distinct labels along the enumeration `![a, b, c]`. -/
theorem uniformTripleDet_triple_eq_det_gapBlock_vecCons (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    uniformTripleDet D {a, b, c} = (gapBlock D ![a, b, c]).det := by
  rw [← image_vecCons_three_eq]
  exact uniformTripleDet_image_eq_det_gapBlock D (injective_vecCons_three hab hac hbc)

/-- **L1 on subsets.**  If `C1` has a positive determinant and does not dominate, every triple
that meets `C1` in two atoms fails. -/
theorem not_dominates_of_inter_card_two (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C1 T : Finset (Fin 6)} (hC1 : C1.card = 3)
    (hT : T.card = 3) (hinter : (C1 ∩ T).card = 2) (hdet : 0 < uniformTripleDet D C1)
    (hnot : ¬ Dominates D C1) : ¬ Dominates D T := by
  obtain ⟨a, b, c, x, hab, hac, hbc, hax, hbx, rfl, rfl⟩ :=
    exists_labels_of_inter_card_two hC1 hT hinter
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hac hbc] at hdet
  rw [dominates_triple_iff_posSemidef_gapBlock_vecCons D huniform hab hac hbc] at hnot
  rw [dominates_triple_iff_posSemidef_gapBlock_vecCons D huniform hab hax hbx]
  exact not_posSemidef_gapBlock_of_shared_pair D hdet hnot

/-- **L2 on subsets.**  If the reflected block `(2/3) 1 - K[C1]` is positive definite, that is
if `C1^c` dominates strictly, then every triple that meets `C1^c` in two atoms dominates exactly
when its determinant is nonnegative. -/
theorem dominates_iff_uniformTripleDet_nonneg_of_inter_compl_card_two (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C1 T : Finset (Fin 6)} (hC1 : C1.card = 3)
    (hT : T.card = 3) (hinter : (C1ᶜ ∩ T).card = 2)
    (hposDef : ((2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - gapBlock D (C1.orderEmbOfFin hC1)).PosDef) :
    Dominates D T ↔ 0 ≤ uniformTripleDet D T := by
  have hcompl := card_compl_three hC1
  obtain ⟨a, b, c, x, hab, hac, hbc, hax, hbx, hC1c, rfl⟩ :=
    exists_labels_of_inter_card_two hcompl hT hinter
  have hstrict : (gapBlock D ![a, b, c]).PosDef := by
    have hmirror : (gapBlock D (C1ᶜ.orderEmbOfFin hcompl)).PosDef := by
      rw [gapBlock_eq_projectionBlock_sub D (C1ᶜ.orderEmbOfFin hcompl).injective,
        posDef_projectionBlock_compl_iff D hcompl (level := (1 / 6 : ℝ)) (by norm_num)
          (by norm_num),
        orderEmbOfFin_compl_compl hC1]
      have hshape : (1 - 1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          - (projectionOfDesign D).submatrix (C1.orderEmbOfFin hC1) (C1.orderEmbOfFin hC1)
          = (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - gapBlock D (C1.orderEmbOfFin hC1) := by
        rw [gapBlock_eq_projectionBlock_sub D (C1.orderEmbOfFin hC1).injective,
          sub_sub_eq_add_sub, ← add_smul]
        norm_num
      rw [hshape]
      exact hposDef
    have himage : Finset.image (C1ᶜ.orderEmbOfFin hcompl) Finset.univ
        = Finset.image ![a, b, c] Finset.univ := by
      rw [image_orderEmbOfFin_eq hcompl, image_vecCons_three_eq, hC1c]
    obtain ⟨relabel, hrelabel⟩ :=
      exists_perm_of_image_eq (injective_vecCons_three hab hac hbc) himage
    rw [gapBlock, hrelabel, ← Matrix.submatrix_submatrix]
    exact hmirror.submatrix relabel.injective
  rw [dominates_triple_iff_posSemidef_gapBlock_vecCons D huniform hab hax hbx,
    uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hax hbx]
  exact posSemidef_gapBlock_iff_det_nonneg_of_posDef_shared D hstrict

/-! ## 8. The candidate cubic: the nine determinants that meet `C1` in one atom -/

/-- The uniform gap is symmetric, entry by entry. -/
theorem uniformGap_apply_symm (D : WeightedDesign 6 3) (i j : Fin 6) :
    uniformGap D i j = uniformGap D j i := by
  have h := congrFun (congrFun (uniformGap_transpose D) i) j
  rw [Matrix.transpose_apply] at h
  exact h.symm

/-- **The square of the uniform gap** is affine in the gap: `K K = (2/3) K + (5/36) 1`. -/
theorem uniformGap_mul_self (D : WeightedDesign 6 3) :
    uniformGap D * uniformGap D
      = (2 / 3 : ℝ) • uniformGap D + (5 / 36 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  rw [uniformGap]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, projectionOfDesign_mul_self]
  module

/-- The off-diagonal block of the gap between two enumerations. -/
noncomputable def uniformCrossBlock (D : WeightedDesign 6 3) (pick pickc : Fin 3 → Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (uniformGap D).submatrix pick pickc

/-- **The two-one sum**: the nine determinants of the triples with two labels from the first
enumeration and one label from the second. -/
noncomputable def twoOneSum (D : WeightedDesign 6 3) (pick pickc : Fin 3 → Fin 6) : ℝ :=
  ∑ x : Fin 3, ((gapBlock D ![pick 0, pick 1, pickc x]).det
    + (gapBlock D ![pick 0, pick 2, pickc x]).det + (gapBlock D ![pick 1, pick 2, pickc x]).det)

/-- **The two-one sum in trace form.**  With `K1` the block of the first enumeration, `K2` the
block of the second and `X = B Bᵀ` the square of the off-diagonal block,

    `Σ = tr K2 · e_2(K1) + tr(K1 X) - tr K1 · tr X`.

A ring identity in the entries after the symmetric entries are oriented. -/
theorem twoOneSum_eq_trace_form (D : WeightedDesign 6 3) (pick pickc : Fin 3 → Fin 6) :
    twoOneSum D pick pickc
      = (gapBlock D pickc).trace * secondInvariantOfThree (gapBlock D pick)
        + (gapBlock D pick * (uniformCrossBlock D pick pickc * (uniformCrossBlock D pick pickc)ᵀ)).trace
        - (gapBlock D pick).trace * (uniformCrossBlock D pick pickc * (uniformCrossBlock D pick pickc)ᵀ).trace := by
  have hsym : ∀ x i, uniformGap D (pickc x) (pick i) = uniformGap D (pick i) (pickc x) :=
    fun x i => uniformGap_apply_symm D _ _
  simp only [twoOneSum, gapBlock, uniformCrossBlock, Matrix.det_fin_three, Matrix.trace_fin_three,
    secondInvariantOfThree, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hsym]
  ring

/-- The trace of the square of a `3 x 3` block: `tr(A²) = (tr A)² - 2 e_2(A)`. -/
theorem trace_mul_self_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * A).trace = A.trace ^ 2 - 2 * secondInvariantOfThree A := by
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, secondInvariantOfThree]
  ring

/-- The trace of the cube of a `3 x 3` block, the trace form of Cayley-Hamilton:
`tr(A³) = (tr A)³ - 3 tr A e_2(A) + 3 det A`. -/
theorem trace_mul_self_mul_self_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * A * A).trace = A.trace ^ 3 - 3 * A.trace * secondInvariantOfThree A + 3 * A.det := by
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, secondInvariantOfThree,
    Matrix.det_fin_three]
  ring

/-- **The block relation of the projector**: for two enumerations that split the six labels,
`K1 K1 + B Bᵀ = (2/3) K1 + (5/36) 1`. -/
theorem gapBlock_mul_self_add_cross (D : WeightedDesign 6 3) {pick pickc : Fin 3 → Fin 6}
    (hinj : Function.Injective pick)
    (hsplit : ∀ f : Fin 6 → ℝ, ∑ y, f y = ∑ i, f (pick i) + ∑ x, f (pickc x)) :
    gapBlock D pick * gapBlock D pick + uniformCrossBlock D pick pickc * (uniformCrossBlock D pick pickc)ᵀ
      = (2 / 3 : ℝ) • gapBlock D pick + (5 / 36 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  have hK := congrFun (congrFun (uniformGap_mul_self D) (pick i)) (pick j)
  rw [Matrix.mul_apply, hsplit] at hK
  have hsym : ∀ x j, uniformGap D (pickc x) (pick j) = uniformGap D (pick j) (pickc x) :=
    fun x j => uniformGap_apply_symm D _ _
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hinj.eq_iff,
    hsym] at hK
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    gapBlock, uniformCrossBlock, Matrix.submatrix_apply, Matrix.one_apply, smul_eq_mul]
  exact hK

/-- The split of the six labels along a triple and its complement. -/
theorem sum_split_of_card_three {S : Finset (Fin 6)} (hS : S.card = 3) (f : Fin 6 → ℝ) :
    ∑ y, f y = ∑ i : Fin 3, f (S.orderEmbOfFin hS i)
      + ∑ x : Fin 3, f (Sᶜ.orderEmbOfFin (card_compl_three hS) x) := by
  have h1 : ∑ i : Fin 3, f (S.orderEmbOfFin hS i) = ∑ y ∈ S, f y := by
    rw [← Finset.sum_image fun _ _ _ _ h => (S.orderEmbOfFin hS).injective h,
      image_orderEmbOfFin_eq hS]
  have h2 : ∑ x : Fin 3, f (Sᶜ.orderEmbOfFin (card_compl_three hS) x) = ∑ y ∈ Sᶜ, f y := by
    rw [← Finset.sum_image fun _ _ _ _ h => (Sᶜ.orderEmbOfFin (card_compl_three hS)).injective h,
      image_orderEmbOfFin_eq (card_compl_three hS)]
  rw [h1, h2, Finset.sum_add_sum_compl]

/-- The traces of a block and of its complementary block add to `2`. -/
theorem trace_gapBlock_add_trace_gapBlock_compl (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) :
    (gapBlock D (S.orderEmbOfFin hS)).trace
      + (gapBlock D (Sᶜ.orderEmbOfFin (card_compl_three hS))).trace = 2 := by
  have h := trace_uniformGap D
  rw [Matrix.trace, sum_split_of_card_three hS] at h
  simp only [Matrix.diag] at h
  simp only [Matrix.trace, Matrix.diag, gapBlock, Matrix.submatrix_apply]
  exact h

/-- **The determinant mirror in gap units, at every shift**:
`det(K[C] - s 1) = det((2/3 - s) 1 - K[C^c])`. -/
theorem det_gapBlock_sub_smul_one_eq_compl (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) (s : ℝ) :
    (gapBlock D (S.orderEmbOfFin hS) - s • 1).det
      = ((2 / 3 - s) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          - gapBlock D (Sᶜ.orderEmbOfFin (card_compl_three hS))).det := by
  have h := det_projectionBlock_compl_sub_smul_one D hS (s + 1 / 6)
  rw [gapBlock_eq_projectionBlock_sub D (S.orderEmbOfFin hS).injective,
    gapBlock_eq_projectionBlock_sub D (Sᶜ.orderEmbOfFin (card_compl_three hS)).injective]
  have e1 : (projectionOfDesign D).submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)
        - (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - s • 1
      = (projectionOfDesign D).submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)
        - (s + 1 / 6) • 1 := by
    module
  have e2 : (2 / 3 - s) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - ((projectionOfDesign D).submatrix (Sᶜ.orderEmbOfFin (card_compl_three hS))
            (Sᶜ.orderEmbOfFin (card_compl_three hS)) - (1 / 6 : ℝ) • 1)
      = (1 - (s + 1 / 6)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (projectionOfDesign D).submatrix (Sᶜ.orderEmbOfFin (card_compl_three hS))
            (Sᶜ.orderEmbOfFin (card_compl_three hS)) := by
    module
  rw [e1, e2]
  exact h.symm

/-- The scalar matrix `c • 1` is `Matrix.scalar c`. -/
theorem smul_one_eq_scalar (c : ℝ) :
    c • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.scalar (Fin 3) c := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

/-- **The determinant of the complementary block** in the invariants of the block:
`det K[C^c] = 8/27 - (4/9) tr K[C] + (2/3) e_2(K[C]) - det K[C]`. -/
theorem det_gapBlock_compl_eq (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3) :
    (gapBlock D (Sᶜ.orderEmbOfFin (card_compl_three hS))).det
      = 8 / 27 - 4 / 9 * (gapBlock D (S.orderEmbOfFin hS)).trace
        + 2 / 3 * secondInvariantOfThree (gapBlock D (S.orderEmbOfFin hS))
        - (gapBlock D (S.orderEmbOfFin hS)).det := by
  have h := det_gapBlock_sub_smul_one_eq_compl D hS (2 / 3)
  rw [show (2 / 3 - 2 / 3 : ℝ) = 0 by norm_num, zero_smul, zero_sub, Matrix.det_neg,
    Fintype.card_fin] at h
  have hflip : gapBlock D (S.orderEmbOfFin hS) - (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = -(Matrix.scalar (Fin 3) (2 / 3 : ℝ) - gapBlock D (S.orderEmbOfFin hS)) := by
    rw [← smul_one_eq_scalar]
    abel
  rw [hflip, Matrix.det_neg, Fintype.card_fin, det_scalar_sub_eq_characteristicCubic] at h
  linear_combination h

/-- **The second invariant of the complementary block** in the invariants of the block:
`e_2(K[C^c]) = 4/3 - (4/3) tr K[C] + e_2(K[C])`. -/
theorem secondInvariantOfThree_gapBlock_compl_eq (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) :
    secondInvariantOfThree (gapBlock D (Sᶜ.orderEmbOfFin (card_compl_three hS)))
      = 4 / 3 - 4 / 3 * (gapBlock D (S.orderEmbOfFin hS)).trace
        + secondInvariantOfThree (gapBlock D (S.orderEmbOfFin hS)) := by
  have h := det_gapBlock_sub_smul_one_eq_compl D hS 0
  rw [zero_smul, sub_zero, sub_zero, smul_one_eq_scalar, det_scalar_sub_eq_characteristicCubic,
    det_gapBlock_compl_eq D hS] at h
  have htrace := trace_gapBlock_add_trace_gapBlock_compl D hS
  linear_combination (-3 / 2 : ℝ) * h + (2 / 3 : ℝ) * htrace

/-- **THE CANDIDATE CUBIC.**  The sum of the nine determinants of the triples that meet a triple
`C` in exactly one atom is an explicit cubic in the invariants of its gap block:

    `Σ_{|T ∩ C| = 1} D_T = 3 det K[C] - (4/3) e_2(K[C]) + (13/18) tr K[C] - 5/9`.

The proof is the trace form of the two-one sum for the complement, the block relation of the
projector, the trace form of Cayley-Hamilton, and the mirror of the invariants. -/
theorem twoOneSum_compl_eq_cubic (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3) :
    twoOneSum D (Sᶜ.orderEmbOfFin (card_compl_three hS)) (S.orderEmbOfFin hS)
      = 3 * (gapBlock D (S.orderEmbOfFin hS)).det
        - 4 / 3 * secondInvariantOfThree (gapBlock D (S.orderEmbOfFin hS))
        + 13 / 18 * (gapBlock D (S.orderEmbOfFin hS)).trace - 5 / 9 := by
  set K1 := gapBlock D (S.orderEmbOfFin hS) with hK1
  set K2 := gapBlock D (Sᶜ.orderEmbOfFin (card_compl_three hS)) with hK2
  set B := uniformCrossBlock D (Sᶜ.orderEmbOfFin (card_compl_three hS)) (S.orderEmbOfFin hS) with hB
  have hsplit : ∀ f : Fin 6 → ℝ,
      ∑ y, f y = ∑ i, f (Sᶜ.orderEmbOfFin (card_compl_three hS) i)
        + ∑ x, f (S.orderEmbOfFin hS x) := by
    intro f
    rw [sum_split_of_card_three hS f, add_comm]
  have hblock := gapBlock_mul_self_add_cross D
    (Sᶜ.orderEmbOfFin (card_compl_three hS)).injective hsplit
  have hX : B * Bᵀ = (2 / 3 : ℝ) • K2 + (5 / 36 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - K2 * K2 := by
    rw [← hblock]
    abel
  rw [twoOneSum_eq_trace_form, ← hK1, ← hK2, ← hB, hX]
  have htrX : ((2 / 3 : ℝ) • K2 + (5 / 36 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - K2 * K2).trace
      = 2 / 3 * K2.trace + 5 / 12 - (K2.trace ^ 2 - 2 * secondInvariantOfThree K2) := by
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, trace_mul_self_fin_three]
    simp only [smul_eq_mul]
    norm_num
  have htrKX : (K2 * ((2 / 3 : ℝ) • K2 + (5 / 36 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - K2 * K2)).trace
      = 2 / 3 * (K2.trace ^ 2 - 2 * secondInvariantOfThree K2) + 5 / 36 * K2.trace
        - (K2.trace ^ 3 - 3 * K2.trace * secondInvariantOfThree K2 + 3 * K2.det) := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ← mul_assoc,
      trace_mul_self_fin_three, trace_mul_self_mul_self_fin_three]
    simp only [smul_eq_mul]
  rw [htrX, htrKX]
  have htrace := trace_gapBlock_add_trace_gapBlock_compl D hS
  have hdet := det_gapBlock_compl_eq D hS
  have he2 := secondInvariantOfThree_gapBlock_compl_eq D hS
  rw [← hK1, ← hK2] at htrace hdet he2
  have htr2 : K2.trace = 2 - K1.trace := by linarith
  rw [htr2, hdet, he2]
  ring

/-- **The candidate cubic in projection units.**  With `P1 = P[C]`,
`Σ_{|T ∩ C| = 1} D_T = (72 det P1 - 44 e_2(P1) + 30 tr P1 - 25) / 24`. -/
theorem twoOneSum_compl_eq_cubic_projection (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) :
    twoOneSum D (Sᶜ.orderEmbOfFin (card_compl_three hS)) (S.orderEmbOfFin hS)
      = (72 * ((projectionOfDesign D).submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)).det
          - 44 * secondInvariantOfThree
              ((projectionOfDesign D).submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
          + 30 * ((projectionOfDesign D).submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)).trace
          - 25) / 24 := by
  rw [twoOneSum_compl_eq_cubic D hS, gapBlock_eq_projectionBlock_sub D (S.orderEmbOfFin hS).injective]
  set P1 := (projectionOfDesign D).submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS) with hP1
  have hdet : (P1 - (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = -((1 / 6 : ℝ) ^ 3 - P1.trace * (1 / 6) ^ 2 + secondInvariantOfThree P1 * (1 / 6)
          - P1.det) := by
    have hflip : P1 - (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = -(Matrix.scalar (Fin 3) (1 / 6 : ℝ) - P1) := by
      rw [← smul_one_eq_scalar]
      abel
    rw [hflip, Matrix.det_neg, Fintype.card_fin, det_scalar_sub_eq_characteristicCubic]
    ring
  have htrace : (P1 - (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = P1.trace - 1 / 2 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    norm_num
  rw [hdet, htrace, secondInvariantOfThree_sub_smul_one]
  ring

/-- The image of the enumeration `![pickc x, pickc y, pick i]` is not `S`: its first label is
outside `S`. -/
theorem candidate_image_ne {S : Finset (Fin 6)} (hS : S.card = 3) (x y i : Fin 3) :
    Finset.image ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
      Sᶜ.orderEmbOfFin (card_compl_three hS) y, S.orderEmbOfFin hS i] Finset.univ ≠ S := by
  intro heq
  have hmem : Sᶜ.orderEmbOfFin (card_compl_three hS) x
      ∈ Finset.image ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
        Sᶜ.orderEmbOfFin (card_compl_three hS) y, S.orderEmbOfFin hS i] Finset.univ :=
    Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  rw [heq] at hmem
  have hcompl := Finset.orderEmbOfFin_mem Sᶜ (card_compl_three hS) x
  exact (Finset.mem_compl.mp hcompl) hmem

/-- The three labels of a candidate enumeration are distinct. -/
theorem candidate_injective {S : Finset (Fin 6)} (hS : S.card = 3) {x y : Fin 3} (i : Fin 3)
    (hxy : x ≠ y) :
    Function.Injective ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
      Sᶜ.orderEmbOfFin (card_compl_three hS) y, S.orderEmbOfFin hS i] := by
  have hx := Finset.orderEmbOfFin_mem Sᶜ (card_compl_three hS) x
  have hy := Finset.orderEmbOfFin_mem Sᶜ (card_compl_three hS) y
  have hi := Finset.orderEmbOfFin_mem S hS i
  refine injective_vecCons_three ?_ ?_ ?_
  · exact fun h => hxy ((Sᶜ.orderEmbOfFin (card_compl_three hS)).injective h)
  · intro h
    rw [h] at hx
    exact (Finset.mem_compl.mp hx) hi
  · intro h
    rw [h] at hy
    exact (Finset.mem_compl.mp hy) hi

/-- **V ON THE POSITIVE SIDE OF THE CANDIDATE CUBIC.**  At every uniform design and every triple
`C` whose candidate cubic is positive, some triple other than `C` has a positive determinant.
No hypothesis on the order of the determinants is necessary.  With U this triple dominates. -/
theorem exists_ne_of_candidate_cubic_pos (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3)
    (hcubic : 0 < 3 * (gapBlock D (S.orderEmbOfFin hS)).det
      - 4 / 3 * secondInvariantOfThree (gapBlock D (S.orderEmbOfFin hS))
      + 13 / 18 * (gapBlock D (S.orderEmbOfFin hS)).trace - 5 / 9) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ 0 < uniformTripleDet D T := by
  rw [← twoOneSum_compl_eq_cubic D hS, twoOneSum] at hcubic
  have hzero : ∑ x : Fin 3, (0 : ℝ) < ∑ x : Fin 3,
      ((gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) 0,
          Sᶜ.orderEmbOfFin (card_compl_three hS) 1, S.orderEmbOfFin hS x]).det
        + (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) 0,
          Sᶜ.orderEmbOfFin (card_compl_three hS) 2, S.orderEmbOfFin hS x]).det
        + (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) 1,
          Sᶜ.orderEmbOfFin (card_compl_three hS) 2, S.orderEmbOfFin hS x]).det) := by
    simpa using hcubic
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hzero
  have hwitness : ∀ x y : Fin 3, x ≠ y →
      0 < (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) x,
          Sᶜ.orderEmbOfFin (card_compl_three hS) y, S.orderEmbOfFin hS i]).det →
      ∃ T ∈ uniformTriples, T ≠ S ∧ 0 < uniformTripleDet D T := by
    intro x y hxy hpos
    refine ⟨_, mem_uniformTriples.mpr ?_, candidate_image_ne hS x y i, ?_⟩
    · rw [Finset.card_image_of_injective _ (candidate_injective hS i hxy), Finset.card_univ,
        Fintype.card_fin]
    · rw [uniformTripleDet_image_eq_det_gapBlock D (candidate_injective hS i hxy)]
      exact hpos
  rcases le_or_gt (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) 0,
      Sᶜ.orderEmbOfFin (card_compl_three hS) 1, S.orderEmbOfFin hS i]).det 0 with h01 | h01
  · rcases le_or_gt (gapBlock D ![Sᶜ.orderEmbOfFin (card_compl_three hS) 0,
        Sᶜ.orderEmbOfFin (card_compl_three hS) 2, S.orderEmbOfFin hS i]).det 0 with h02 | h02
    · exact hwitness 1 2 (by decide) (by linarith)
    · exact hwitness 0 2 (by decide) h02
  · exact hwitness 0 1 (by decide) h01

/-! ## 9. Corollaries: the eigenvalue-free floor and TOP2 on the positive side of the cubic -/

/-- **MU3 without eigenvalues.**  Under the hypotheses of MU3 the reflected block
`(25/39) 1 - K[C]` is not positive definite: the largest eigenvalue of `P[C]` is at least
`21/26`. -/
theorem not_posDef_twentyFive_div_thirtyNine_sub_gapBlock (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hdet : 0 < uniformTripleDet D C) (hnot : ¬ Dominates D C)
    (hcompare : uniformTripleDet D Cᶜ ≤ uniformTripleDet D C) :
    ¬ ((25 / 39 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - gapBlock D (C.orderEmbOfFin hC)).PosDef := by
  intro hposDef
  obtain ⟨i, hi⟩ := exists_eigenvalue_ge_of_det_pos_of_det_compl_le D huniform hC hdet hnot hcompare
  have hlt := eigenvalue_lt_of_posDef_smul_one_sub (gapBlock_isHermitian D (C.orderEmbOfFin hC))
    hposDef i
  linarith

/-- **The shape of a design without a dominator.**  Every gap block has a negative eigenvalue
and an eigenvalue above `2/3`, and its determinant is positive exactly when it has two negative
eigenvalues and one positive eigenvalue. -/
theorem shape_of_no_dominator (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    (hnone : ∀ T ∈ uniformTriples, ¬ Dominates D T) {C : Finset (Fin 6)} (hC : C.card = 3) :
    (∃ i : Fin 3, (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i < 0)
      ∧ (∃ i : Fin 3, 2 / 3 < (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i)
      ∧ (0 < uniformTripleDet D C
          ↔ ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l
              ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues i < 0
              ∧ (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues j < 0
              ∧ 0 < (gapBlock_isHermitian D (C.orderEmbOfFin hC)).eigenvalues l) := by
  have hnot := hnone C (mem_uniformTriples.mpr hC)
  have hnotc := hnone Cᶜ (mem_uniformTriples.mpr (card_compl_three hC))
  exact ⟨exists_eigenvalue_neg_of_not_dominates D huniform hC hnot,
    exists_eigenvalue_gt_twoThirds_of_not_dominates_compl D huniform hC hnotc,
    uniformTripleDet_pos_iff_of_not_dominates D huniform hC hnot⟩

/-- **TOP2 on the positive side of the candidate cubic.**  Under U, at a TOP1 failure whose
top triple has a positive candidate cubic, some triple other than the top triple dominates.
The candidate cubic is `0` at tie C and `5/24` at the design M of the SD5 record. -/
theorem exists_dominates_ne_of_candidate_cubic_pos (hU : UniformTopOneUniqueTwoNegative)
    (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6) {C1 : Finset (Fin 6)}
    (hC1 : C1.card = 3)
    (hmax : ∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1)
    (hnot : ¬ Dominates D C1)
    (hcubic : 0 < 3 * (gapBlock D (C1.orderEmbOfFin hC1)).det
      - 4 / 3 * secondInvariantOfThree (gapBlock D (C1.orderEmbOfFin hC1))
      + 13 / 18 * (gapBlock D (C1.orderEmbOfFin hC1)).trace - 5 / 9) :
    ∃ T ∈ uniformTriples, T ≠ C1 ∧ Dominates D T := by
  obtain ⟨T, hTmem, hTne, hTpos⟩ := exists_ne_of_candidate_cubic_pos D hC1 hcubic
  exact ⟨T, hTmem, hTne,
    hU D huniform C1 (mem_uniformTriples.mpr hC1) hmax hnot T hTmem hTne hTpos⟩

/-- **The mirror, the candidate cubic and the totals close.**  The two determinants of a split,
the two-one sum of the split and the two-one sum of its reverse add to `-7/27`, a second proof
of the sum of the twenty determinants on the level of the four families. -/
theorem twoOneSum_eq_cubic (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3) :
    twoOneSum D (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin (card_compl_three hS))
      = -3 * (gapBlock D (S.orderEmbOfFin hS)).det
        + 2 / 3 * secondInvariantOfThree (gapBlock D (S.orderEmbOfFin hS))
        - 5 / 18 * (gapBlock D (S.orderEmbOfFin hS)).trace := by
  set K1 := gapBlock D (S.orderEmbOfFin hS) with hK1
  set K2 := gapBlock D (Sᶜ.orderEmbOfFin (card_compl_three hS)) with hK2
  set B := uniformCrossBlock D (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin (card_compl_three hS)) with hB
  have hblock := gapBlock_mul_self_add_cross D (S.orderEmbOfFin hS).injective
    (sum_split_of_card_three hS)
  have hX : B * Bᵀ = (2 / 3 : ℝ) • K1 + (5 / 36 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - K1 * K1 := by
    rw [← hblock]
    abel
  rw [twoOneSum_eq_trace_form, ← hK1, ← hK2, ← hB, hX]
  have htrX : ((2 / 3 : ℝ) • K1 + (5 / 36 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - K1 * K1).trace
      = 2 / 3 * K1.trace + 5 / 12 - (K1.trace ^ 2 - 2 * secondInvariantOfThree K1) := by
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, trace_mul_self_fin_three]
    simp only [smul_eq_mul]
    norm_num
  have htrKX : (K1 * ((2 / 3 : ℝ) • K1 + (5 / 36 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - K1 * K1)).trace
      = 2 / 3 * (K1.trace ^ 2 - 2 * secondInvariantOfThree K1) + 5 / 36 * K1.trace
        - (K1.trace ^ 3 - 3 * K1.trace * secondInvariantOfThree K1 + 3 * K1.det) := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ← mul_assoc,
      trace_mul_self_fin_three, trace_mul_self_mul_self_fin_three]
    simp only [smul_eq_mul]
  rw [htrX, htrKX]
  have htrace := trace_gapBlock_add_trace_gapBlock_compl D hS
  rw [← hK1, ← hK2] at htrace
  have htr2 : K2.trace = 2 - K1.trace := by linarith
  rw [htr2]
  ring

/-- **The four families add to `-7/27`.**  `D_C + D_{C^c} + Σ_{|T ∩ C| = 2} D_T
+ Σ_{|T ∩ C| = 1} D_T = -7/27`, a spectral identity with no enumeration of the twenty triples. -/
theorem four_families_sum (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3) :
    uniformTripleDet D S + uniformTripleDet D Sᶜ
      + twoOneSum D (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin (card_compl_three hS))
      + twoOneSum D (Sᶜ.orderEmbOfFin (card_compl_three hS)) (S.orderEmbOfFin hS)
      = -(7 / 27) := by
  rw [twoOneSum_eq_cubic D hS, twoOneSum_compl_eq_cubic D hS, uniformTripleDet_eq_det_gapBlock D hS,
    uniformTripleDet_eq_det_gapBlock D (card_compl_three hS), det_gapBlock_compl_eq D hS]
  ring

end Gtz
