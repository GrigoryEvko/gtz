/-
# Semantic bridge for zero-weight five-three tangent rigidity

This module instantiates the classified scalar Jacobian at the actual co-roots
of `FiveThreeOrientedCheckerboardData`.  It supplies the root laws and the two
explicit basis matrices used to factor the primal projection and its
rank-two complement.
-/
import Gtz.Wave.FiveThreeZeroWeightJacobian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

/-- The five positive co-roots in canonical slot order. -/
noncomputable def FiveThreeOrientedCheckerboardData.jacobianRoot
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 5 → ℝ :=
  fun slot => coRoot (naimarkSharpDesign data.frame (by norm_num))
    (data.relabel slot)

theorem FiveThreeOrientedCheckerboardData.jacobianRoot_pos
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (slot : Fin 5) :
    0 < data.jacobianRoot slot :=
  coRoot_pos (naimarkSharpDesign data.frame (by norm_num))
    (by norm_num) (data.relabel slot)

/-- The three root identities consumed by the scalar determinant factors. -/
theorem FiveThreeOrientedCheckerboardData.jacobianRoot_laws
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.jacobianRoot 0 ^ 2
        = 2*data.explicitRows.a^2/(2*data.explicitRows.a^2+1)
      ∧ data.jacobianRoot 1 ^ 2 + data.jacobianRoot 2 ^ 2
        = (4*data.explicitRows.b^2+1)/(2*data.explicitRows.b^2+1)
      ∧ data.jacobianRoot 3 ^ 2 + data.jacobianRoot 4 ^ 2
        = (4*data.explicitRows.g^2+1)/(2*data.explicitRows.g^2+1) := by
  obtain ⟨ht0, hbeta, hgamma⟩ := data.classWeight_eqs
  have hroot (slot : Fin 5) := data.coRoot_sq_eq slot
  have hda : 2*data.explicitRows.a^2+1 ≠ 0 := by positivity
  have hdb : 2*data.explicitRows.b^2+1 ≠ 0 := by positivity
  have hdg : 2*data.explicitRows.g^2+1 ≠ 0 := by positivity
  constructor
  · change coRoot (naimarkSharpDesign data.frame (by norm_num))
        (data.relabel 0)^2 = _
    rw [hroot, ht0]
    field_simp [hda]
    ring
  constructor
  · change coRoot (naimarkSharpDesign data.frame (by norm_num))
        (data.relabel 1)^2
        + coRoot (naimarkSharpDesign data.frame (by norm_num))
          (data.relabel 2)^2 = _
    rw [hroot, hroot]
    field_simp [hdb] at hbeta ⊢
    linarith
  · change coRoot (naimarkSharpDesign data.frame (by norm_num))
        (data.relabel 3)^2
        + coRoot (naimarkSharpDesign data.frame (by norm_num))
          (data.relabel 4)^2 = _
    rw [hroot, hroot]
    field_simp [hdg] at hgamma ⊢
    linarith

theorem FiveThreeOrientedCheckerboardData.jacobianFourthWeight_pos
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    0 < 1-data.jacobianRoot 4 ^ 2 := by
  have hroot := data.coRoot_sq_eq 4
  change 0 < 1 - coRoot (naimarkSharpDesign data.frame (by norm_num))
    (data.relabel 4)^2
  rw [hroot]
  simpa only [sub_sub_cancel] using design.weight_pos (data.relabel 4)

noncomputable def FiveThreeOrientedCheckerboardData.jacobianPrimalBasis
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    Matrix (Fin 5) (Fin 3) ℝ :=
  fun slot basis => fiveThreeJacobianPrimalBasis
    data.explicitRows.a data.explicitRows.b data.explicitRows.g
    (data.jacobianRoot 0) (data.jacobianRoot 1) (data.jacobianRoot 2)
    (data.jacobianRoot 3) (data.jacobianRoot 4) basis slot

noncomputable def FiveThreeOrientedCheckerboardData.jacobianSharpBasis
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    Matrix (Fin 5) (Fin 2) ℝ :=
  fun slot basis => fiveThreeJacobianSharpBasis
    data.explicitRows.a data.explicitRows.b data.explicitRows.g
    (data.jacobianRoot 0) (data.jacobianRoot 1) (data.jacobianRoot 2)
    (data.jacobianRoot 3) (data.jacobianRoot 4) basis slot

/-- The three explicit primal columns are linearly independent. -/
theorem FiveThreeOrientedCheckerboardData.jacobianPrimalBasis_mulVec_eq_zero
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (coeff : Fin 3 → ℝ)
    (hzero : data.jacobianPrimalBasis *ᵥ coeff = 0) :
    coeff = 0 := by
  let a := data.explicitRows.a
  let b := data.explicitRows.b
  let g := data.explicitRows.g
  let r0 := data.jacobianRoot 0
  let r1 := data.jacobianRoot 1
  let r3 := data.jacobianRoot 3
  have hr0 : 0 < r0 := data.jacobianRoot_pos 0
  have hr1 : 0 < r1 := data.jacobianRoot_pos 1
  have hr3 : 0 < r3 := data.jacobianRoot_pos 3
  have hcoordTwo := congrFun hzero 2
  have hcoordFour := congrFun hzero 4
  simp [jacobianPrimalBasis, fiveThreeJacobianPrimalBasis,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    a, b, g, r0, r1, r3] at hcoordTwo hcoordFour
  have hcoeffOne : coeff 1 = 0 :=
    hcoordTwo.resolve_left (data.jacobianRoot_pos 1).ne'
  have hcoeffTwo : coeff 2 = 0 :=
    hcoordFour.resolve_left (data.jacobianRoot_pos 3).ne'
  have hcoordZero := congrFun hzero 0
  simp [jacobianPrimalBasis, fiveThreeJacobianPrimalBasis,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    a, b, g, r0, r1, r3, hcoeffOne, hcoeffTwo] at hcoordZero
  have hclassScale : 0 < 4*b^2*g^2-1 := by
    dsimp only [a, b, g]
    nlinarith [sq_pos_of_pos data.explicitRows.a_pos,
      sq_pos_of_pos data.explicitRows.b_pos,
      sq_pos_of_pos data.explicitRows.g_pos,
      data.explicitRows.class_surface]
  have hcoeffZero : coeff 0 = 0 := by
    rcases hcoordZero with ((haZero | hscaleZero) | hrootZero) | hcoeff
    · exact False.elim (data.explicitRows.a_pos.ne' haZero)
    · exact False.elim (hclassScale.ne' hscaleZero)
    · exact False.elim (hr0.ne' hrootZero)
    · exact hcoeff
  funext slot
  fin_cases slot
  · exact hcoeffZero
  · exact hcoeffOne
  · exact hcoeffTwo

theorem FiveThreeOrientedCheckerboardData.jacobianPrimalBasis_mulVec_injective
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    Function.Injective data.jacobianPrimalBasis.mulVec := by
  intro left right heq
  have hzero : data.jacobianPrimalBasis *ᵥ (left-right) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  have := data.jacobianPrimalBasis_mulVec_eq_zero (left-right) hzero
  exact sub_eq_zero.mp this

/-- The two explicit sharp columns are linearly independent. -/
theorem FiveThreeOrientedCheckerboardData.jacobianSharpBasis_mulVec_eq_zero
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (coeff : Fin 2 → ℝ)
    (hzero : data.jacobianSharpBasis *ᵥ coeff = 0) :
    coeff = 0 := by
  let a := data.explicitRows.a
  let b := data.explicitRows.b
  let g := data.explicitRows.g
  let r0 := data.jacobianRoot 0
  let r1 := data.jacobianRoot 1
  have hr0 : 0 < r0 := data.jacobianRoot_pos 0
  have hr1 : 0 < r1 := data.jacobianRoot_pos 1
  have hcoordZero := congrFun hzero 0
  have hcoordOne := congrFun hzero 1
  simp [jacobianSharpBasis, fiveThreeJacobianSharpBasis,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    a, b, g, r0, r1] at hcoordZero hcoordOne
  have heqZero : selectionClassReadingAA a b g * coeff 0
      + selectionClassReadingAB a b g * coeff 1 = 0 := by
    have hproduct : r0 * (selectionClassReadingAA a b g * coeff 0
      + selectionClassReadingAB a b g * coeff 1) = 0 := by
      linear_combination hcoordZero
    exact (mul_eq_zero.mp hproduct).resolve_left hr0.ne'
  have heqOne : selectionClassReadingAB a b g * coeff 0
      + selectionClassReadingBB a b g * coeff 1 = 0 := by
    have hproduct : r1 * (selectionClassReadingAB a b g * coeff 0
      + selectionClassReadingBB a b g * coeff 1) = 0 := by
      linear_combination hcoordOne
    exact (mul_eq_zero.mp hproduct).resolve_left hr1.ne'
  have hminor := selectionClassReadingAA_mul_BB_sub_AB_sq_pos
    data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
      data.explicitRows.class_surface
  have hcoeffZero : coeff 0 = 0 := by
    have hproduct :
        (selectionClassReadingAA a b g * selectionClassReadingBB a b g
          - selectionClassReadingAB a b g^2) * coeff 0 = 0 := by
      linear_combination
        selectionClassReadingBB a b g * heqZero
          - selectionClassReadingAB a b g * heqOne
    exact (mul_eq_zero.mp hproduct).resolve_left hminor.ne'
  have hcoeffOne : coeff 1 = 0 := by
    have hproduct :
        (selectionClassReadingAA a b g * selectionClassReadingBB a b g
          - selectionClassReadingAB a b g^2) * coeff 1 = 0 := by
      linear_combination
        selectionClassReadingAA a b g * heqOne
          - selectionClassReadingAB a b g * heqZero
    exact (mul_eq_zero.mp hproduct).resolve_left hminor.ne'
  funext slot
  fin_cases slot
  · exact hcoeffZero
  · exact hcoeffOne

theorem FiveThreeOrientedCheckerboardData.jacobianSharpBasis_mulVec_injective
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    Function.Injective data.jacobianSharpBasis.mulVec := by
  intro left right heq
  have hzero : data.jacobianSharpBasis *ᵥ (left-right) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  have := data.jacobianSharpBasis_mulVec_eq_zero (left-right) hzero
  exact sub_eq_zero.mp this

theorem FiveThreeOrientedCheckerboardData.jacobianPrimalGram_isUnit
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    IsUnit (data.jacobianPrimalBasisᵀ * data.jacobianPrimalBasis).det :=
  isUnit_det_transpose_mul_self_of_mulVec_injective
    data.jacobianPrimalBasis data.jacobianPrimalBasis_mulVec_injective

theorem FiveThreeOrientedCheckerboardData.jacobianSharpGram_isUnit
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    IsUnit (data.jacobianSharpBasisᵀ * data.jacobianSharpBasis).det :=
  isUnit_det_transpose_mul_self_of_mulVec_injective
    data.jacobianSharpBasis data.jacobianSharpBasis_mulVec_injective

/-! ## Canonical projection algebra -/

/-- Signed relabeling commutes with transpose, without any sign hypothesis. -/
theorem signedRelabelMatrix_transpose
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (matrix : Matrix (Fin size) (Fin size) ℝ) :
    (signedRelabelMatrix relabel sign matrix)ᵀ
      = signedRelabelMatrix relabel sign matrixᵀ := by
  ext row column
  simp only [Matrix.transpose_apply, signedRelabelMatrix]
  ring

/-- Square-one signed relabeling preserves trace. -/
theorem trace_signedRelabelMatrix
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1)
    (matrix : Matrix (Fin size) (Fin size) ℝ) :
    Matrix.trace (signedRelabelMatrix relabel sign matrix)
      = Matrix.trace matrix := by
  rw [Matrix.trace, Matrix.trace]
  change (∑ label, sign label * sign label
      * matrix (relabel label) (relabel label))
    = ∑ label, matrix label label
  have hdiag (label : Fin size) :
      sign label * sign label * matrix (relabel label) (relabel label)
        = matrix (relabel label) (relabel label) := by
    have hsquare := hsign label
    rw [pow_two] at hsquare
    rw [hsquare, one_mul]
  simp_rw [hdiag]
  exact Equiv.sum_comp relabel (fun label => matrix label label)

theorem FiveThreeOrientedCheckerboardData.canonicalProjection_transpose
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    (fiveThreeCanonicalProjection data.explicitRows)ᵀ
      = fiveThreeCanonicalProjection data.explicitRows := by
  rw [fiveThreeCanonicalProjection, signedRelabelMatrix_transpose,
    projectionOfDesign_transpose]

theorem FiveThreeOrientedCheckerboardData.canonicalProjection_mul_self
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    fiveThreeCanonicalProjection data.explicitRows
        * fiveThreeCanonicalProjection data.explicitRows
      = fiveThreeCanonicalProjection data.explicitRows := by
  rw [fiveThreeCanonicalProjection,
    ← signedRelabelMatrix_mul data.relabel
      (fiveThreeOrientation data.explicitRows)]
  · rw [projectionOfDesign_mul_self]
  · intro label
    exact selectionClassOrientationFactor_sq
      data.explicitRows.signBeta_sq data.explicitRows.signGamma_sq
      data.explicitRows.betaMemberSign_sq
      data.explicitRows.gammaMemberSign_sq label

theorem FiveThreeOrientedCheckerboardData.canonicalProjection_trace
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    Matrix.trace (fiveThreeCanonicalProjection data.explicitRows) = 3 := by
  rw [fiveThreeCanonicalProjection,
    trace_signedRelabelMatrix data.relabel
      (fiveThreeOrientation data.explicitRows)]
  · exact trace_projectionOfDesign design
  · intro label
    exact selectionClassOrientationFactor_sq
      data.explicitRows.signBeta_sq data.explicitRows.signGamma_sq
      data.explicitRows.betaMemberSign_sq
      data.explicitRows.gammaMemberSign_sq label

theorem FiveThreeOrientedCheckerboardData.canonicalComplement_transpose
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    (1-fiveThreeCanonicalProjection data.explicitRows)ᵀ
      = 1-fiveThreeCanonicalProjection data.explicitRows := by
  rw [Matrix.transpose_sub, Matrix.transpose_one,
    data.canonicalProjection_transpose]

theorem FiveThreeOrientedCheckerboardData.canonicalComplement_mul_self
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    (1-fiveThreeCanonicalProjection data.explicitRows)
        * (1-fiveThreeCanonicalProjection data.explicitRows)
      = 1-fiveThreeCanonicalProjection data.explicitRows := by
  let projection := fiveThreeCanonicalProjection data.explicitRows
  have hidem : projection*projection = projection :=
    data.canonicalProjection_mul_self
  calc
    (1-projection)*(1-projection)
        = 1-projection-projection+projection*projection := by noncomm_ring
    _ = 1-projection := by rw [hidem]; abel

theorem FiveThreeOrientedCheckerboardData.canonicalComplement_trace
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    Matrix.trace (1-fiveThreeCanonicalProjection data.explicitRows) = 2 := by
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    data.canonicalProjection_trace]
  norm_num

/-! ## The two basis ranges -/

noncomputable def FiveThreeOrientedCheckerboardData.jacobianClearedComplement
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun first second => data.jacobianRoot first * data.jacobianRoot second
    * selectionClassClearedReadingGram
      data.explicitRows.a data.explicitRows.b data.explicitRows.g
      (selectionStratumClass first) (selectionStratumClass second)

/-- The cleared complement is `scale * (1-P)` on the actual canonical
projection. -/
theorem FiveThreeOrientedCheckerboardData.jacobianClearedComplement_eq
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.jacobianClearedComplement
      = selectionClassReadingScale data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
        • (1-fiveThreeCanonicalProjection data.explicitRows) := by
  ext first second
  have hentry := fiveThreeCanonicalProjection_cleared_apply
    data.explicitRows first second
  rw [jacobianClearedComplement, jacobianRoot,
    Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  change coRoot (naimarkSharpDesign data.frame (by norm_num))
        (data.relabel first)
      * coRoot (naimarkSharpDesign data.frame (by norm_num))
        (data.relabel second)
      * selectionClassClearedReadingGram
          data.explicitRows.a data.explicitRows.b data.explicitRows.g
          (selectionStratumClass first) (selectionStratumClass second)
    = _
  change _ = selectionClassReadingScale data.explicitRows.a
      data.explicitRows.b data.explicitRows.g
        * ((1 : Matrix (Fin 5) (Fin 5) ℝ) first second
          - fiveThreeCanonicalProjection data.explicitRows first second)
  linear_combination hentry

/-- The three primal basis columns lie in the kernel of the cleared
complement. -/
theorem FiveThreeOrientedCheckerboardData.jacobianClearedComplement_mul_primalBasis
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.jacobianClearedComplement * data.jacobianPrimalBasis = 0 := by
  ext row basis
  rw [Matrix.mul_apply]
  fin_cases basis
  · have hnull := selectionClassClearedReadingGram_mulVec_classNull
      data.explicitRows.class_surface
    have hcomponent := congrFun hnull (selectionStratumClass row)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.zero_apply] at hcomponent
    change
      selectionClassClearedReadingGram data.explicitRows.a
            data.explicitRows.b data.explicitRows.g
            (selectionStratumClass row) 0
          * (data.explicitRows.a
            * (4*data.explicitRows.b^2*data.explicitRows.g^2-1))
        + selectionClassClearedReadingGram data.explicitRows.a
            data.explicitRows.b data.explicitRows.g
            (selectionStratumClass row) 1
          * (-data.explicitRows.b*(2*data.explicitRows.g^2+1))
        + selectionClassClearedReadingGram data.explicitRows.a
            data.explicitRows.b data.explicitRows.g
            (selectionStratumClass row) 2
          * (-data.explicitRows.g*(2*data.explicitRows.b^2+1)) = 0
      at hcomponent
    have hclassZero : selectionStratumClass (0 : Fin 5) = 0 := rfl
    have hclassOne : selectionStratumClass (1 : Fin 5) = 1 := rfl
    have hclassThree : selectionStratumClass (3 : Fin 5) = 2 := rfl
    simp [jacobianClearedComplement, jacobianPrimalBasis,
      fiveThreeJacobianPrimalBasis, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four,
      hclassZero, hclassOne, hclassThree]
    field_simp [(data.jacobianRoot_pos 0).ne',
      (data.jacobianRoot_pos 1).ne', (data.jacobianRoot_pos 3).ne']
    linear_combination data.jacobianRoot row * hcomponent
  · fin_cases row <;>
      simp [jacobianClearedComplement, jacobianPrimalBasis,
        fiveThreeJacobianPrimalBasis,
        selectionClassClearedReadingGram, selectionStratumClass,
        dotProduct, Fin.sum_univ_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four] <;> ring
  · fin_cases row <;>
      simp [jacobianClearedComplement, jacobianPrimalBasis,
        fiveThreeJacobianPrimalBasis,
        selectionClassClearedReadingGram, selectionStratumClass,
        dotProduct, Fin.sum_univ_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

/-- The explicit primal columns are fixed by the canonical rank-three
projection. -/
theorem FiveThreeOrientedCheckerboardData.canonicalProjection_mul_primalBasis
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    fiveThreeCanonicalProjection data.explicitRows
        * data.jacobianPrimalBasis
      = data.jacobianPrimalBasis := by
  let scale := selectionClassReadingScale data.explicitRows.a
    data.explicitRows.b data.explicitRows.g
  let complement := 1-fiveThreeCanonicalProjection data.explicitRows
  have hscale : 0 < scale := selectionClassReadingScale_pos
    data.explicitRows.a_pos data.explicitRows.b_pos
      data.explicitRows.g_pos data.explicitRows.class_surface
  have hscaled : scale • (complement * data.jacobianPrimalBasis) = 0 := by
    rw [← Matrix.smul_mul]
    change (selectionClassReadingScale data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
        • (1-fiveThreeCanonicalProjection data.explicitRows))
          * data.jacobianPrimalBasis = 0
    rw [← data.jacobianClearedComplement_eq,
      data.jacobianClearedComplement_mul_primalBasis]
  have hcomplement : complement * data.jacobianPrimalBasis = 0 := by
    ext row basis
    have hentry := congrArg (fun matrix => matrix row basis) hscaled
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left hscale.ne'
  dsimp only [complement] at hcomplement
  rw [Matrix.sub_mul, Matrix.one_mul] at hcomplement
  exact (sub_eq_zero.mp hcomplement).symm

/-- The canonical rank-three projection is exactly the orthogonal projector
onto the three explicit primal columns. -/
theorem FiveThreeOrientedCheckerboardData.canonicalProjection_eq_primalBasis
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    fiveThreeCanonicalProjection data.explicitRows
      = data.jacobianPrimalBasis
          * (data.jacobianPrimalBasisᵀ * data.jacobianPrimalBasis)⁻¹
          * data.jacobianPrimalBasisᵀ :=
  projection_eq_basis_mul_gram_inv
    (fiveThreeCanonicalProjection data.explicitRows)
    data.jacobianPrimalBasis data.canonicalProjection_transpose
    data.canonicalProjection_mul_self data.canonicalProjection_trace
    data.canonicalProjection_mul_primalBasis data.jacobianPrimalGram_isUnit

/-- The cleared complement is a scalar-idempotent: its square is the common
class scale times itself. -/
theorem FiveThreeOrientedCheckerboardData.jacobianClearedComplement_mul_self
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.jacobianClearedComplement * data.jacobianClearedComplement
      = selectionClassReadingScale data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
        • data.jacobianClearedComplement := by
  rw [data.jacobianClearedComplement_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul,
    data.canonicalComplement_mul_self, smul_smul]

theorem FiveThreeOrientedCheckerboardData.jacobianSharpBasis_eq_column_zero
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (row : Fin 5) :
    data.jacobianSharpBasis row 0
      = data.jacobianClearedComplement row 0 / data.jacobianRoot 0 := by
  fin_cases row <;>
    simp [jacobianSharpBasis, fiveThreeJacobianSharpBasis,
      jacobianClearedComplement, selectionClassClearedReadingGram,
      selectionStratumClass,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [(data.jacobianRoot_pos 0).ne'] <;> ring

theorem FiveThreeOrientedCheckerboardData.jacobianSharpBasis_eq_column_one
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (row : Fin 5) :
    data.jacobianSharpBasis row 1
      = data.jacobianClearedComplement row 1 / data.jacobianRoot 1 := by
  fin_cases row <;>
    simp [jacobianSharpBasis, fiveThreeJacobianSharpBasis,
      jacobianClearedComplement, selectionClassClearedReadingGram,
      selectionStratumClass,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [(data.jacobianRoot_pos 1).ne'] <;> ring

/-- The cleared complement acts by its class scale on the two explicit sharp
columns. -/
theorem FiveThreeOrientedCheckerboardData.jacobianClearedComplement_mul_sharpBasis
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.jacobianClearedComplement * data.jacobianSharpBasis
      = selectionClassReadingScale data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
        • data.jacobianSharpBasis := by
  ext row basis
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases basis
  · calc
      ∑ middle, data.jacobianClearedComplement row middle
          * data.jacobianSharpBasis middle 0
          = ∑ middle, data.jacobianClearedComplement row middle
          * (data.jacobianClearedComplement middle 0
            / data.jacobianRoot 0) := by
              apply Finset.sum_congr rfl
              intro middle _
              rw [data.jacobianSharpBasis_eq_column_zero]
      _
          = (data.jacobianClearedComplement
              * data.jacobianClearedComplement) row 0
              / data.jacobianRoot 0 := by
                rw [Matrix.mul_apply, Finset.sum_div]
                apply Finset.sum_congr rfl
                intro middle _
                ring
      _ = (selectionClassReadingScale data.explicitRows.a
              data.explicitRows.b data.explicitRows.g
            • data.jacobianClearedComplement) row 0
              / data.jacobianRoot 0 := by
                rw [data.jacobianClearedComplement_mul_self]
      _ = selectionClassReadingScale data.explicitRows.a
              data.explicitRows.b data.explicitRows.g
            * data.jacobianSharpBasis row 0 := by
                rw [data.jacobianSharpBasis_eq_column_zero]
                simp only [Matrix.smul_apply, smul_eq_mul]
                ring
  · calc
      ∑ middle, data.jacobianClearedComplement row middle
          * data.jacobianSharpBasis middle 1
          = ∑ middle, data.jacobianClearedComplement row middle
          * (data.jacobianClearedComplement middle 1
            / data.jacobianRoot 1) := by
              apply Finset.sum_congr rfl
              intro middle _
              rw [data.jacobianSharpBasis_eq_column_one]
      _
          = (data.jacobianClearedComplement
              * data.jacobianClearedComplement) row 1
              / data.jacobianRoot 1 := by
                rw [Matrix.mul_apply, Finset.sum_div]
                apply Finset.sum_congr rfl
                intro middle _
                ring
      _ = (selectionClassReadingScale data.explicitRows.a
              data.explicitRows.b data.explicitRows.g
            • data.jacobianClearedComplement) row 1
              / data.jacobianRoot 1 := by
                rw [data.jacobianClearedComplement_mul_self]
      _ = selectionClassReadingScale data.explicitRows.a
              data.explicitRows.b data.explicitRows.g
            * data.jacobianSharpBasis row 1 := by
                rw [data.jacobianSharpBasis_eq_column_one]
                simp only [Matrix.smul_apply, smul_eq_mul]
                ring

/-- The two explicit sharp columns are fixed by the complementary rank-two
projection. -/
theorem FiveThreeOrientedCheckerboardData.canonicalComplement_mul_sharpBasis
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    (1-fiveThreeCanonicalProjection data.explicitRows)
        * data.jacobianSharpBasis
      = data.jacobianSharpBasis := by
  let scale := selectionClassReadingScale data.explicitRows.a
    data.explicitRows.b data.explicitRows.g
  have hscale : 0 < scale := selectionClassReadingScale_pos
    data.explicitRows.a_pos data.explicitRows.b_pos
      data.explicitRows.g_pos data.explicitRows.class_surface
  have hscaled : scale • ((1-fiveThreeCanonicalProjection data.explicitRows)
      * data.jacobianSharpBasis) = scale • data.jacobianSharpBasis := by
    rw [← Matrix.smul_mul]
    change (selectionClassReadingScale data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
        • (1-fiveThreeCanonicalProjection data.explicitRows))
          * data.jacobianSharpBasis = _
    rw [← data.jacobianClearedComplement_eq,
      data.jacobianClearedComplement_mul_sharpBasis]
  ext row basis
  have hentry := congrArg (fun matrix => matrix row basis) hscaled
  simp only [Matrix.smul_apply, smul_eq_mul] at hentry
  exact (mul_left_cancel₀ hscale.ne' hentry)

/-- The complementary rank-two projection is exactly the orthogonal
projector onto the two explicit sharp columns. -/
theorem FiveThreeOrientedCheckerboardData.canonicalComplement_eq_sharpBasis
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    1-fiveThreeCanonicalProjection data.explicitRows
      = data.jacobianSharpBasis
          * (data.jacobianSharpBasisᵀ * data.jacobianSharpBasis)⁻¹
          * data.jacobianSharpBasisᵀ :=
  projection_eq_basis_mul_gram_inv
    (1-fiveThreeCanonicalProjection data.explicitRows)
    data.jacobianSharpBasis data.canonicalComplement_transpose
    data.canonicalComplement_mul_self data.canonicalComplement_trace
    data.canonicalComplement_mul_sharpBasis data.jacobianSharpGram_isUnit

/-! ## The six-row semantic rigidity theorem -/

theorem FiveThreeOrientedCheckerboardData.primalTranspose_mulVec_descaledRow
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (active : Fin 8) :
    data.jacobianPrimalBasisᵀ *ᵥ
        fiveThreeJacobianDescaledRow
          data.explicitRows.a data.explicitRows.b data.explicitRows.g
          (data.jacobianRoot 0) (data.jacobianRoot 1)
          (data.jacobianRoot 2) (data.jacobianRoot 3)
          (data.jacobianRoot 4) active
      = fiveThreeJacobianX
          data.explicitRows.a data.explicitRows.b data.explicitRows.g
          (data.jacobianRoot 0) (data.jacobianRoot 1)
          (data.jacobianRoot 2) (data.jacobianRoot 3)
          (data.jacobianRoot 4) active := by
  funext basis
  rw [Matrix.mulVec]
  simp only [Matrix.transpose_apply]
  rw [fiveThreeJacobianX, dotProduct_comm]
  rfl

theorem FiveThreeOrientedCheckerboardData.sharpTranspose_mulVec_descaledRow
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (active : Fin 8) :
    data.jacobianSharpBasisᵀ *ᵥ
        fiveThreeJacobianDescaledRow
          data.explicitRows.a data.explicitRows.b data.explicitRows.g
          (data.jacobianRoot 0) (data.jacobianRoot 1)
          (data.jacobianRoot 2) (data.jacobianRoot 3)
          (data.jacobianRoot 4) active
      = fiveThreeJacobianY
          data.explicitRows.a data.explicitRows.b data.explicitRows.g
          (data.jacobianRoot 0) (data.jacobianRoot 1)
          (data.jacobianRoot 2) (data.jacobianRoot 3)
          (data.jacobianRoot 4) active := by
  funext basis
  rw [Matrix.mulVec]
  simp only [Matrix.transpose_apply]
  rw [fiveThreeJacobianY, dotProduct_comm]
  rfl

theorem FiveThreeOrientedCheckerboardData.jacobianY_three_eq_zero
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    fiveThreeJacobianY data.explicitRows.a data.explicitRows.b
        data.explicitRows.g (data.jacobianRoot 0) (data.jacobianRoot 1)
        (data.jacobianRoot 2) (data.jacobianRoot 3)
        (data.jacobianRoot 4) 3
      = fiveThreeJacobianY data.explicitRows.a data.explicitRows.b
        data.explicitRows.g (data.jacobianRoot 0) (data.jacobianRoot 1)
        (data.jacobianRoot 2) (data.jacobianRoot 3)
        (data.jacobianRoot 4) 0 := by
  funext basis
  fin_cases basis <;>
    simp [fiveThreeJacobianY, fiveThreeJacobianDescaledRow,
      fiveThreeJacobianSharpBasis, fiveThreeJacobianRoot,
      fiveThreeCanonicalProductRow, selectionNull013, selectionNull024,
      dotProduct, Fin.sum_univ_five] <;>
    field_simp [(data.jacobianRoot_pos 0).ne',
      (data.jacobianRoot_pos 1).ne', (data.jacobianRoot_pos 2).ne',
      (data.jacobianRoot_pos 3).ne', (data.jacobianRoot_pos 4).ne'] <;> ring

theorem FiveThreeOrientedCheckerboardData.jacobianY_one_eq_zero
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    fiveThreeJacobianY data.explicitRows.a data.explicitRows.b
        data.explicitRows.g (data.jacobianRoot 0) (data.jacobianRoot 1)
        (data.jacobianRoot 2) (data.jacobianRoot 3)
        (data.jacobianRoot 4) 1
      = fiveThreeJacobianY data.explicitRows.a data.explicitRows.b
        data.explicitRows.g (data.jacobianRoot 0) (data.jacobianRoot 1)
        (data.jacobianRoot 2) (data.jacobianRoot 3)
        (data.jacobianRoot 4) 0 := by
  funext basis
  fin_cases basis <;>
    simp [fiveThreeJacobianY, fiveThreeJacobianDescaledRow,
      fiveThreeJacobianSharpBasis, fiveThreeJacobianRoot,
      fiveThreeCanonicalProductRow, selectionNull013, selectionNull014,
      dotProduct, Fin.sum_univ_five] <;>
    field_simp [(data.jacobianRoot_pos 0).ne',
      (data.jacobianRoot_pos 1).ne', (data.jacobianRoot_pos 2).ne',
      (data.jacobianRoot_pos 3).ne', (data.jacobianRoot_pos 4).ne'] <;> ring

theorem FiveThreeOrientedCheckerboardData.jacobianY_seven_eq_six
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    fiveThreeJacobianY data.explicitRows.a data.explicitRows.b
        data.explicitRows.g (data.jacobianRoot 0) (data.jacobianRoot 1)
        (data.jacobianRoot 2) (data.jacobianRoot 3)
        (data.jacobianRoot 4) 7
      = fiveThreeJacobianY data.explicitRows.a data.explicitRows.b
        data.explicitRows.g (data.jacobianRoot 0) (data.jacobianRoot 1)
        (data.jacobianRoot 2) (data.jacobianRoot 3)
        (data.jacobianRoot 4) 6 := by
  funext basis
  fin_cases basis <;>
    simp [fiveThreeJacobianY, fiveThreeJacobianDescaledRow,
      fiveThreeJacobianSharpBasis, fiveThreeJacobianRoot,
      fiveThreeCanonicalProductRow, selectionNull134, selectionNull234,
      dotProduct, Fin.sum_univ_five] <;>
    field_simp [(data.jacobianRoot_pos 0).ne',
      (data.jacobianRoot_pos 1).ne', (data.jacobianRoot_pos 2).ne',
      (data.jacobianRoot_pos 3).ne', (data.jacobianRoot_pos 4).ne'] <;> ring

/-- **ZERO-WEIGHT SIX-ROW RIGIDITY AT EVERY CLASSIFIED FIVE-THREE TIE.**

Any Grassmannian tangent of the canonical projection whose six selected
active null rows have zero quadratic reading is the zero tangent.  This is
the design-level consumer of the two exact `3 x 3` determinant factors and
two plane-wedge factors. -/
theorem FiveThreeOrientedCheckerboardData.direction_eq_zero_of_sixJacobianReadings
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (direction : Matrix (Fin 5) (Fin 5) ℝ)
    (directionWeight : Fin 5 → ℝ)
    (htangent : IsChartTangent
      (fiveThreeCanonicalProjection data.explicitRows)
      direction directionWeight)
    (hreading : ∀ active : Fin 8,
      active = 0 ∨ active = 1 ∨ active = 3 ∨ active = 5
        ∨ active = 6 ∨ active = 7 →
      let row := fiveThreeJacobianDescaledRow
        data.explicitRows.a data.explicitRows.b data.explicitRows.g
        (data.jacobianRoot 0) (data.jacobianRoot 1)
        (data.jacobianRoot 2) (data.jacobianRoot 3)
        (data.jacobianRoot 4) active
      row ⬝ᵥ (direction *ᵥ row) = 0) :
    direction = 0 := by
  let primalMetric :=
    (data.jacobianPrimalBasisᵀ * data.jacobianPrimalBasis)⁻¹
  let sharpMetric :=
    (data.jacobianSharpBasisᵀ * data.jacobianSharpBasis)⁻¹
  let unknown := chartCrossCoordinates data.jacobianPrimalBasis
    data.jacobianSharpBasis primalMetric sharpMetric direction
  have hactive (active : Fin 8)
      (hselected : active = 0 ∨ active = 1 ∨ active = 3 ∨ active = 5
        ∨ active = 6 ∨ active = 7) :
      fiveThreeJacobianX
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4) active
        ⬝ᵥ (unknown *ᵥ fiveThreeJacobianY
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4) active) = 0 := by
    let row := fiveThreeJacobianDescaledRow
      data.explicitRows.a data.explicitRows.b data.explicitRows.g
      (data.jacobianRoot 0) (data.jacobianRoot 1)
      (data.jacobianRoot 2) (data.jacobianRoot 3)
      (data.jacobianRoot 4) active
    have hquad := tangent_quadForm_eq_two_mul_crossCoordinates
      (fiveThreeCanonicalProjection data.explicitRows) direction
      data.jacobianPrimalBasis data.jacobianSharpBasis
      primalMetric sharpMetric data.canonicalProjection_transpose
      htangent.isSymmetric htangent.rangeBlock_eq_zero
      htangent.kernelBlock_eq_zero data.canonicalProjection_eq_primalBasis
      data.canonicalComplement_eq_sharpBasis row
    have hzero := hreading active hselected
    dsimp only [row] at hzero
    rw [hzero] at hquad
    rw [data.primalTranspose_mulVec_descaledRow,
      data.sharpTranspose_mulVec_descaledRow] at hquad
    change 0 = 2 * (_ ⬝ᵥ (unknown *ᵥ _)) at hquad
    linarith
  have hfirst : ∀ row,
      fiveThreeJacobianFirstRows
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4) row
        ⬝ᵥ (unknown *ᵥ fiveThreeJacobianFirstPlane
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4)) = 0 := by
    intro row
    fin_cases row
    · simpa [fiveThreeJacobianFirstRows,
        fiveThreeJacobianFirstPlane] using hactive 0 (Or.inl rfl)
    · have h := hactive 3 (Or.inr (Or.inr (Or.inl rfl)))
      rw [data.jacobianY_three_eq_zero] at h
      simpa [fiveThreeJacobianFirstRows,
        fiveThreeJacobianFirstPlane] using h
    · have h := hactive 1 (Or.inr (Or.inl rfl))
      rw [data.jacobianY_one_eq_zero] at h
      simpa [fiveThreeJacobianFirstRows,
        fiveThreeJacobianFirstPlane] using h
  have hsecondZero :
      fiveThreeJacobianSecondRows
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4) 0
        ⬝ᵥ (unknown *ᵥ fiveThreeJacobianSecondPlane
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4)) = 0 :=
    by simpa [fiveThreeJacobianSecondRows,
        fiveThreeJacobianSecondPlane] using
      hactive 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hsecondOne :
      fiveThreeJacobianSecondRows
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4) 1
        ⬝ᵥ (unknown *ᵥ fiveThreeJacobianSecondPlane
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4)) = 0 :=
    by
      have h := hactive 7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      rw [data.jacobianY_seven_eq_six] at h
      simpa [fiveThreeJacobianSecondRows,
        fiveThreeJacobianSecondPlane] using h
  have hthird :
      fiveThreeJacobianSecondRows
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4) 2
        ⬝ᵥ (unknown *ᵥ fiveThreeJacobianThirdPlane
            data.explicitRows.a data.explicitRows.b data.explicitRows.g
            (data.jacobianRoot 0) (data.jacobianRoot 1)
            (data.jacobianRoot 2) (data.jacobianRoot 3)
            (data.jacobianRoot 4)) = 0 :=
    by simpa [fiveThreeJacobianSecondRows,
        fiveThreeJacobianThirdPlane] using
      hactive 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨hr0, hbeta, hgamma⟩ := data.jacobianRoot_laws
  have hunknown : unknown = 0 :=
    eq_zero_of_fiveThreeJacobian_grouped_readings
      data.explicitRows.a_pos data.explicitRows.b_pos
      data.explicitRows.g_pos (data.jacobianRoot_pos 0)
      (data.jacobianRoot_pos 1) (data.jacobianRoot_pos 2)
      (data.jacobianRoot_pos 3) (data.jacobianRoot_pos 4)
      data.jacobianFourthWeight_pos data.explicitRows.class_surface
      hr0 hbeta hgamma unknown hfirst hsecondZero hsecondOne hthird
  exact direction_eq_zero_of_chartCrossCoordinates_eq_zero
    (fiveThreeCanonicalProjection data.explicitRows) direction
    data.jacobianPrimalBasis data.jacobianSharpBasis
    primalMetric sharpMetric data.canonicalProjection_transpose
    htangent.isSymmetric htangent.rangeBlock_eq_zero
    htangent.kernelBlock_eq_zero data.canonicalProjection_eq_primalBasis
    data.canonicalComplement_eq_sharpBasis hunknown

end Gtz
