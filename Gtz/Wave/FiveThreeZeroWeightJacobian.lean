/-
# The grouped tensor kernel behind zero-weight five-three rigidity

Six selected active determinant slopes have a `3 x 2` tensor structure.  Three
rows share one range reading, two share a second, and the last carries a third.
The abstract elimination below reduces injectivity of the six equations to two
`3 x 3` row determinants and two planar wedges.  The classified scalar chart
will discharge those four nonvanishing conditions in two member/class-swapped
regions.
-/
import Gtz.Wave.FiveThreeTieSectionRecentering
import Gtz.Wave.RankTwoClassPairForce
import Gtz.Quantitative.JointChartIndexFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The alternating three-vector identity in a two-dimensional space. -/
theorem planeWedge_smul_add_identity
    (first second third : Fin 2 → ℝ) :
    planeWedge first second • third
      = planeWedge third second • first
        + planeWedge first third • second := by
  funext coordinate
  fin_cases coordinate <;>
    simp [planeWedge] <;> ring

/-- A square row matrix with nonzero determinant kills only the zero vector. -/
theorem eq_zero_of_forall_row_dotProduct_eq_zero_three
    (rows : Matrix (Fin 3) (Fin 3) ℝ) (target : Fin 3 → ℝ)
    (hdet : rows.det ≠ 0)
    (hrow : ∀ row, rows row ⬝ᵥ target = 0) :
    target = 0 := by
  have hmul : rows *ᵥ target = 0 := by
    funext row
    simpa only [Matrix.mulVec, Pi.zero_apply] using hrow row
  have hunit : IsUnit rows :=
    (Matrix.isUnit_iff_isUnit_det rows).mpr (isUnit_iff_ne_zero.mpr hdet)
  exact Matrix.mulVec_injective_of_isUnit hunit (by
    simpa only [Matrix.mulVec_zero] using hmul)

/-- **THE GROUPED SIX-TENSOR SYSTEM HAS TRIVIAL KERNEL.**

`firstRows` are the three rows carrying `firstPlane`.  Rows zero and one of
`secondRows` carry `secondPlane`; row two carries `thirdPlane`.  The two plane
wedges transfer the last equation onto `secondPlane`, after which both
three-row matrices are invertible. -/
theorem eq_zero_of_grouped_tensor_readings
    (firstRows secondRows : Matrix (Fin 3) (Fin 3) ℝ)
    (firstPlane secondPlane thirdPlane : Fin 2 → ℝ)
    (unknown : Matrix (Fin 3) (Fin 2) ℝ)
    (hfirstRows : firstRows.det ≠ 0)
    (hsecondRows : secondRows.det ≠ 0)
    (hfirstSecond : planeWedge firstPlane secondPlane ≠ 0)
    (hfirstThird : planeWedge firstPlane thirdPlane ≠ 0)
    (hfirst : ∀ row,
      firstRows row ⬝ᵥ (unknown *ᵥ firstPlane) = 0)
    (hsecondZero : secondRows 0 ⬝ᵥ (unknown *ᵥ secondPlane) = 0)
    (hsecondOne : secondRows 1 ⬝ᵥ (unknown *ᵥ secondPlane) = 0)
    (hthird : secondRows 2 ⬝ᵥ (unknown *ᵥ thirdPlane) = 0) :
    unknown = 0 := by
  have hkillFirst : unknown *ᵥ firstPlane = 0 :=
    eq_zero_of_forall_row_dotProduct_eq_zero_three
      firstRows (unknown *ᵥ firstPlane) hfirstRows hfirst
  have hplaneIdentity := planeWedge_smul_add_identity
    firstPlane secondPlane thirdPlane
  have himageIdentity := congrArg (fun vector => unknown *ᵥ vector)
    hplaneIdentity
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hkillFirst, smul_zero, zero_add] at himageIdentity
  have hsecondTwo : secondRows 2 ⬝ᵥ
      (unknown *ᵥ secondPlane) = 0 := by
    have hreading := congrArg
      (fun vector => secondRows 2 ⬝ᵥ vector) himageIdentity
    rw [dotProduct_smul, dotProduct_smul, hthird] at hreading
    simp only [smul_eq_mul, mul_zero] at hreading
    exact (mul_eq_zero.mp hreading.symm).resolve_left hfirstThird
  have hkillSecond : unknown *ᵥ secondPlane = 0 := by
    apply eq_zero_of_forall_row_dotProduct_eq_zero_three
      secondRows (unknown *ᵥ secondPlane) hsecondRows
    intro row
    fin_cases row
    · exact hsecondZero
    · exact hsecondOne
    · exact hsecondTwo
  ext row column
  let target : Fin 2 → ℝ := fun slot => unknown row slot
  have hfirstDot : firstPlane ⬝ᵥ target = 0 := by
    have hcoord := congrFun hkillFirst row
    simpa only [Matrix.mulVec, dotProduct_comm, Pi.zero_apply, target] using hcoord
  have hsecondDot : secondPlane ⬝ᵥ target = 0 := by
    have hcoord := congrFun hkillSecond row
    simpa only [Matrix.mulVec, dotProduct_comm, Pi.zero_apply, target] using hcoord
  have htarget := eq_zero_of_two_dotProduct_eq_zero_of_planeWedge_ne_zero
    firstPlane secondPlane target hfirstSecond hfirstDot hsecondDot
  have hcoord := congrFun htarget column
  simpa only [target, Pi.zero_apply, Matrix.zero_apply] using hcoord

/-! ## From projector tangents to a `3 x 2` cross matrix -/

noncomputable def chartCrossCoordinates
    {size : ℕ}
    (primalBasis : Matrix (Fin size) (Fin 3) ℝ)
    (sharpBasis : Matrix (Fin size) (Fin 2) ℝ)
    (primalMetric : Matrix (Fin 3) (Fin 3) ℝ)
    (sharpMetric : Matrix (Fin 2) (Fin 2) ℝ)
    (direction : Matrix (Fin size) (Fin size) ℝ) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  primalMetric * primalBasisᵀ * direction * sharpBasis * sharpMetric

/-- The projector's off-diagonal tangent corner factors through the explicit
cross-coordinate matrix. -/
theorem projection_tangent_corner_eq_basis_cross
    {size : ℕ}
    (projection direction : Matrix (Fin size) (Fin size) ℝ)
    (primalBasis : Matrix (Fin size) (Fin 3) ℝ)
    (sharpBasis : Matrix (Fin size) (Fin 2) ℝ)
    (primalMetric : Matrix (Fin 3) (Fin 3) ℝ)
    (sharpMetric : Matrix (Fin 2) (Fin 2) ℝ)
    (hprojection : projection
      = primalBasis * primalMetric * primalBasisᵀ)
    (hcomplement : 1 - projection
      = sharpBasis * sharpMetric * sharpBasisᵀ) :
    projection * direction * (1 - projection)
      = primalBasis
        * chartCrossCoordinates primalBasis sharpBasis
            primalMetric sharpMetric direction
        * sharpBasisᵀ := by
  rw [hcomplement, hprojection, chartCrossCoordinates]
  simp only [Matrix.mul_assoc]

/-- A tangent quadratic reading is twice its `3 x 2` cross-coordinate
reading. -/
theorem tangent_quadForm_eq_two_mul_crossCoordinates
    {size : ℕ}
    (projection direction : Matrix (Fin size) (Fin size) ℝ)
    (primalBasis : Matrix (Fin size) (Fin 3) ℝ)
    (sharpBasis : Matrix (Fin size) (Fin 2) ℝ)
    (primalMetric : Matrix (Fin 3) (Fin 3) ℝ)
    (sharpMetric : Matrix (Fin 2) (Fin 2) ℝ)
    (hprojectionSymm : projectionᵀ = projection)
    (hdirectionSymm : directionᵀ = direction)
    (hrange : projection * direction * projection = 0)
    (hkernel : (1-projection) * direction * (1-projection) = 0)
    (hprojection : projection
      = primalBasis * primalMetric * primalBasisᵀ)
    (hcomplement : 1 - projection
      = sharpBasis * sharpMetric * sharpBasisᵀ)
    (reading : Fin size → ℝ) :
    reading ⬝ᵥ (direction *ᵥ reading)
      = 2 * ((primalBasisᵀ *ᵥ reading) ⬝ᵥ
        (chartCrossCoordinates primalBasis sharpBasis
            primalMetric sharpMetric direction *ᵥ
          (sharpBasisᵀ *ᵥ reading))) := by
  rw [dotProduct_mulVec_eq_two_mul_of_tangent
    hprojectionSymm hdirectionSymm hrange hkernel]
  rw [projection_tangent_corner_eq_basis_cross
    projection direction primalBasis sharpBasis primalMetric sharpMetric
      hprojection hcomplement]
  have hbasic : reading ⬝ᵥ
      ((primalBasis
          * chartCrossCoordinates primalBasis sharpBasis
              primalMetric sharpMetric direction
          * sharpBasisᵀ) *ᵥ reading)
      = (primalBasisᵀ *ᵥ reading) ⬝ᵥ
          (chartCrossCoordinates primalBasis sharpBasis
              primalMetric sharpMetric direction *ᵥ
            (sharpBasisᵀ *ᵥ reading)) := by
    let crossMatrix := primalBasis
      * chartCrossCoordinates primalBasis sharpBasis
          primalMetric sharpMetric direction
      * sharpBasisᵀ
    change reading ⬝ᵥ (crossMatrix *ᵥ reading)
      = (primalBasisᵀ *ᵥ reading) ⬝ᵥ
          (chartCrossCoordinates primalBasis sharpBasis
              primalMetric sharpMetric direction *ᵥ
            (sharpBasisᵀ *ᵥ reading))
    dsimp only [crossMatrix]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hbasic]

/-- If the cross coordinates vanish, all four tangent blocks vanish and so
does the tangent itself. -/
theorem direction_eq_zero_of_chartCrossCoordinates_eq_zero
    {size : ℕ}
    (projection direction : Matrix (Fin size) (Fin size) ℝ)
    (primalBasis : Matrix (Fin size) (Fin 3) ℝ)
    (sharpBasis : Matrix (Fin size) (Fin 2) ℝ)
    (primalMetric : Matrix (Fin 3) (Fin 3) ℝ)
    (sharpMetric : Matrix (Fin 2) (Fin 2) ℝ)
    (hprojectionSymm : projectionᵀ = projection)
    (hdirectionSymm : directionᵀ = direction)
    (hrange : projection * direction * projection = 0)
    (hkernel : (1-projection) * direction * (1-projection) = 0)
    (hprojection : projection
      = primalBasis * primalMetric * primalBasisᵀ)
    (hcomplement : 1 - projection
      = sharpBasis * sharpMetric * sharpBasisᵀ)
    (hcross : chartCrossCoordinates primalBasis sharpBasis
      primalMetric sharpMetric direction = 0) :
    direction = 0 := by
  have hoff : projection * direction * (1-projection) = 0 := by
    rw [projection_tangent_corner_eq_basis_cross
      projection direction primalBasis sharpBasis primalMetric sharpMetric
        hprojection hcomplement, hcross, Matrix.mul_zero, Matrix.zero_mul]
  have hmirror : (1-projection) * direction * projection = 0 := by
    have htranspose := congrArg Matrix.transpose hoff
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hprojectionSymm,
      hdirectionSymm, Matrix.transpose_sub, Matrix.transpose_one,
      hprojectionSymm, Matrix.transpose_zero] at htranspose
    simpa only [Matrix.mul_assoc] using htranspose
  calc
    direction = projection * direction * projection
        + projection * direction * (1-projection)
        + (1-projection) * direction * projection
        + (1-projection) * direction * (1-projection) := by
          noncomm_ring
    _ = 0 := by rw [hrange, hoff, hmirror, hkernel]; abel

/-- **A FULL-RANK FIXED BASIS RECONSTRUCTS A SYMMETRIC PROJECTION.** -/
theorem projection_eq_basis_mul_gram_inv
    {size rank : ℕ}
    (projection : Matrix (Fin size) (Fin size) ℝ)
    (basis : Matrix (Fin size) (Fin rank) ℝ)
    (hsymm : projectionᵀ = projection)
    (hidem : projection * projection = projection)
    (htrace : Matrix.trace projection = (rank : ℝ))
    (hfixed : projection * basis = basis)
    (hgram : IsUnit (basisᵀ * basis).det) :
    projection = basis * (basisᵀ * basis)⁻¹ * basisᵀ := by
  let gram : Matrix (Fin rank) (Fin rank) ℝ := basisᵀ * basis
  let recovered : Matrix (Fin size) (Fin size) ℝ :=
    basis * gram⁻¹ * basisᵀ
  have hgramSymm : gramᵀ = gram := by
    dsimp only [gram]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hgramInvSymm : (gram⁻¹)ᵀ = gram⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hgramSymm]
  have hrecoveredSymm : recoveredᵀ = recovered := by
    dsimp only [recovered]
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hgramInvSymm]
    exact (Matrix.mul_assoc _ _ _).symm
  have hrecoveredIdem : recovered * recovered = recovered := by
    dsimp only [recovered, gram]
    calc
      (basis * (basisᵀ * basis)⁻¹ * basisᵀ)
            * (basis * (basisᵀ * basis)⁻¹ * basisᵀ)
          = basis * (((basisᵀ * basis)⁻¹ * (basisᵀ * basis))
              * (basisᵀ * basis)⁻¹) * basisᵀ := by
                simp only [Matrix.mul_assoc]
      _ = basis * (basisᵀ * basis)⁻¹ * basisᵀ := by
            rw [Matrix.nonsing_inv_mul _ hgram, Matrix.one_mul]
  have hprojectionRecovered : projection * recovered = recovered := by
    dsimp only [recovered]
    calc
      projection * (basis * gram⁻¹ * basisᵀ)
          = (projection * basis) * gram⁻¹ * basisᵀ := by
              simp only [Matrix.mul_assoc]
      _ = basis * gram⁻¹ * basisᵀ := by rw [hfixed]
  have hrecoveredProjection : recovered * projection = recovered := by
    have htranspose := congrArg Matrix.transpose hprojectionRecovered
    rw [Matrix.transpose_mul, hsymm, hrecoveredSymm] at htranspose
    exact htranspose
  have hrecoveredTrace : Matrix.trace recovered = (rank : ℝ) := by
    dsimp only [recovered]
    rw [Matrix.trace_mul_comm (basis * gram⁻¹) basisᵀ]
    have hone : basisᵀ * (basis * gram⁻¹) = 1 := by
      dsimp only [gram]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hgram]
    rw [hone, Matrix.trace_one, Fintype.card_fin]
  have hdiffSymm : (projection-recovered)ᵀ = projection-recovered := by
    rw [Matrix.transpose_sub, hsymm, hrecoveredSymm]
  have hdiffIdem : (projection-recovered)*(projection-recovered)
      = projection-recovered := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hidem,
      hprojectionRecovered, hrecoveredProjection, hrecoveredIdem]
    abel
  have hdiffTrace : Matrix.trace (projection-recovered) = 0 := by
    rw [Matrix.trace_sub, htrace, hrecoveredTrace, sub_self]
  have hzero := eq_zero_of_symm_idem_trace_zero
    hdiffSymm hdiffIdem hdiffTrace
  exact sub_eq_zero.mp hzero

/-- Injective columns have an invertible Gram matrix. -/
theorem isUnit_det_transpose_mul_self_of_mulVec_injective
    {rows cols : ℕ} (matrix : Matrix (Fin rows) (Fin cols) ℝ)
    (hinjective : Function.Injective matrix.mulVec) :
    IsUnit (matrixᵀ * matrix).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨vector, hvectorNe, hkernel⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have henergy : (matrix *ᵥ vector) ⬝ᵥ (matrix *ᵥ vector) = 0 := by
    have hform := congrArg (fun candidate => vector ⬝ᵥ candidate) hkernel
    rw [dotProduct_zero] at hform
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose] at hform
    exact hform
  have hmatrixZero : matrix *ᵥ vector = 0 :=
    eq_zero_of_dotProduct_self_eq_zero_fintype henergy
  apply hvectorNe
  apply hinjective
  simpa only [Matrix.mulVec_zero] using hmatrixZero

/-! ## The classified scalar instance -/

noncomputable def fiveThreeJacobianRoot
    (r0 r1 r2 r3 r4 : ℝ) : Fin 5 → ℝ := ![r0, r1, r2, r3, r4]

noncomputable def fiveThreeJacobianClassNull (a b g : ℝ) : Fin 3 → ℝ :=
  ![a*(4*b^2*g^2-1), -b*(2*g^2+1), -g*(2*b^2+1)]

/-- The class-reading Gram has the displayed null vector on the class
surface. -/
theorem selectionClassClearedReadingGram_mulVec_classNull
    {a b g : ℝ}
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    selectionClassClearedReadingGram a b g *ᵥ
      fiveThreeJacobianClassNull a b g = 0 := by
  funext row
  fin_cases row
  · simp [selectionClassClearedReadingGram, fiveThreeJacobianClassNull,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    linear_combination
      -a*(16*b^2*g^2-1) * hclass
  · simp [selectionClassClearedReadingGram, fiveThreeJacobianClassNull,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    ring
  · simp [selectionClassClearedReadingGram, fiveThreeJacobianClassNull,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    ring

/-- The first two class columns are independent on the positive class
surface. -/
theorem selectionClassReadingAA_mul_BB_sub_AB_sq_pos
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    0 < selectionClassReadingAA a b g * selectionClassReadingBB a b g
      - selectionClassReadingAB a b g ^ 2 := by
  have hscale : 0 < 16*b^2*g^2-1 := by
    nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb, sq_pos_of_pos hg]
  have hidentity : selectionClassReadingAA a b g
        * selectionClassReadingBB a b g
      - selectionClassReadingAB a b g ^ 2
      = a^2*(16*b^2*g^2-1)*(a^2+b^2+1) := by
    simp only [selectionClassReadingAA, selectionClassReadingBB,
      selectionClassReadingAB]
    linear_combination
      -2*a^2*(16*b^2*g^2-1) * hclass
  rw [hidentity]
  positivity

/-- Three explicit vectors spanning the primal range of the canonical
projection: the class-level kernel and the two within-class contrasts. -/
noncomputable def fiveThreeJacobianPrimalBasis
    (a b g r0 r1 r2 r3 r4 : ℝ) : Fin 3 → Fin 5 → ℝ :=
  ![![a*(4*b^2*g^2-1)/r0, -b*(2*g^2+1)/r1, 0,
      -g*(2*b^2+1)/r3, 0],
    ![0, r2, -r1, 0, 0],
    ![0, 0, 0, r4, -r3]]

/-- Two explicit columns spanning the complementary rank-two range. -/
noncomputable def fiveThreeJacobianSharpBasis
    (a b g r0 r1 r2 r3 r4 : ℝ) : Fin 2 → Fin 5 → ℝ :=
  ![![r0*selectionClassReadingAA a b g,
      r1*selectionClassReadingAB a b g,
      r2*selectionClassReadingAB a b g,
      r3*selectionClassReadingAG a b g,
      r4*selectionClassReadingAG a b g],
    ![r0*selectionClassReadingAB a b g,
      r1*selectionClassReadingBB a b g,
      r2*selectionClassReadingBB a b g,
      r3*selectionClassReadingBG a b g,
      r4*selectionClassReadingBG a b g]]

noncomputable def fiveThreeJacobianDescaledRow
    (a b g r0 r1 r2 r3 r4 : ℝ) (active : Fin 8) : Fin 5 → ℝ :=
  fun slot => fiveThreeCanonicalProductRow a b g active slot /
    fiveThreeJacobianRoot r0 r1 r2 r3 r4 slot

noncomputable def fiveThreeJacobianX
    (a b g r0 r1 r2 r3 r4 : ℝ) (active : Fin 8) : Fin 3 → ℝ :=
  fun basis => fiveThreeJacobianDescaledRow a b g r0 r1 r2 r3 r4 active ⬝ᵥ
    fiveThreeJacobianPrimalBasis a b g r0 r1 r2 r3 r4 basis

noncomputable def fiveThreeJacobianY
    (a b g r0 r1 r2 r3 r4 : ℝ) (active : Fin 8) : Fin 2 → ℝ :=
  fun basis => fiveThreeJacobianDescaledRow a b g r0 r1 r2 r3 r4 active ⬝ᵥ
    fiveThreeJacobianSharpBasis a b g r0 r1 r2 r3 r4 basis

/-- The three same-plane rows `013,024,014`. -/
noncomputable def fiveThreeJacobianFirstRows
    (a b g r0 r1 r2 r3 r4 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![fiveThreeJacobianX a b g r0 r1 r2 r3 r4 0,
    fiveThreeJacobianX a b g r0 r1 r2 r3 r4 3,
    fiveThreeJacobianX a b g r0 r1 r2 r3 r4 1]

/-- The two second-plane rows and the transfer row `134,234,124`. -/
noncomputable def fiveThreeJacobianSecondRows
    (a b g r0 r1 r2 r3 r4 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![fiveThreeJacobianX a b g r0 r1 r2 r3 r4 6,
    fiveThreeJacobianX a b g r0 r1 r2 r3 r4 7,
    fiveThreeJacobianX a b g r0 r1 r2 r3 r4 5]

noncomputable def fiveThreeJacobianFirstPlane
    (a b g r0 r1 r2 r3 r4 : ℝ) : Fin 2 → ℝ :=
  fiveThreeJacobianY a b g r0 r1 r2 r3 r4 0

noncomputable def fiveThreeJacobianSecondPlane
    (a b g r0 r1 r2 r3 r4 : ℝ) : Fin 2 → ℝ :=
  fiveThreeJacobianY a b g r0 r1 r2 r3 r4 6

noncomputable def fiveThreeJacobianThirdPlane
    (a b g r0 r1 r2 r3 r4 : ℝ) : Fin 2 → ℝ :=
  fiveThreeJacobianY a b g r0 r1 r2 r3 r4 5

/-- First planar wedge factor. -/
theorem planeWedge_fiveThreeJacobian_first_second
    (a b g r0 r1 r2 r3 r4 : ℝ)
    (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hr3 : r3 ≠ 0) (hr4 : r4 ≠ 0) :
    planeWedge
        (fiveThreeJacobianFirstPlane a b g r0 r1 r2 r3 r4)
        (fiveThreeJacobianSecondPlane a b g r0 r1 r2 r3 r4)
      = a^3*b*g*(2*a^2+1)*(16*b^2*g^2-1)^2 := by
  simp [fiveThreeJacobianFirstPlane, fiveThreeJacobianSecondPlane,
    fiveThreeJacobianY, fiveThreeJacobianDescaledRow,
    fiveThreeJacobianSharpBasis, fiveThreeJacobianRoot,
    fiveThreeCanonicalProductRow, selectionNull013, selectionNull134,
    selectionClassReadingAA, selectionClassReadingAB,
    selectionClassReadingAG, selectionClassReadingBB,
    selectionClassReadingBG, planeWedge, dotProduct, Fin.sum_univ_five,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hr0, hr1, hr2, hr3, hr4]
  ring

/-- Transfer planar wedge factor. -/
theorem planeWedge_fiveThreeJacobian_first_third
    (a b g r0 r1 r2 r3 r4 : ℝ)
    (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hr3 : r3 ≠ 0) (hr4 : r4 ≠ 0) :
    planeWedge
        (fiveThreeJacobianFirstPlane a b g r0 r1 r2 r3 r4)
        (fiveThreeJacobianThirdPlane a b g r0 r1 r2 r3 r4)
      = -(a^3*g^2*(4*a^2*b^2-1)*(16*b^2*g^2-1)^2) := by
  simp [fiveThreeJacobianFirstPlane, fiveThreeJacobianThirdPlane,
    fiveThreeJacobianY, fiveThreeJacobianDescaledRow,
    fiveThreeJacobianSharpBasis, fiveThreeJacobianRoot,
    fiveThreeCanonicalProductRow, selectionNull013, selectionNull124,
    selectionClassReadingAA, selectionClassReadingAB,
    selectionClassReadingAG, selectionClassReadingBB,
    selectionClassReadingBG, planeWedge, dotProduct, Fin.sum_univ_five,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hr0, hr1, hr2, hr3, hr4]
  ring

noncomputable def fiveThreeJacobianFirstNumerator
    (a b g r0 r1 r2 r3 r4 : ℝ) : ℝ :=
  (-8*a^2*b^2*g^2+2*a^2) * (r1^2+r2^2) * (r3^2+r4^2)
    + r0^2 * ((2*b^2+1)*(r1^2+r2^2)
      + (2*g^2+1)*(r3^2+r4^2))

/-- Raw factorization of the first `3 x 3` row determinant. -/
theorem fiveThreeJacobianFirstRows_det_cleared
    (a b g r0 r1 r2 r3 r4 : ℝ)
    (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hr3 : r3 ≠ 0) (hr4 : r4 ≠ 0) :
    r0^2*r1*r2*r3*r4
        * (fiveThreeJacobianFirstRows a b g r0 r1 r2 r3 r4).det
      = -(b^2*g^2
        * fiveThreeJacobianFirstNumerator a b g r0 r1 r2 r3 r4) := by
  rw [Matrix.det_fin_three]
  simp [fiveThreeJacobianFirstRows,
    fiveThreeJacobianX, fiveThreeJacobianDescaledRow,
    fiveThreeJacobianPrimalBasis, fiveThreeJacobianRoot,
    fiveThreeCanonicalProductRow, selectionNull013, selectionNull024,
    selectionNull014, dotProduct, Fin.sum_univ_five,
    fiveThreeJacobianFirstNumerator,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp [hr0, hr1, hr2, hr3, hr4]
  ring

/-- On the classified class surface and root laws, the first numerator is a
strictly negative product. -/
theorem fiveThreeJacobianFirstNumerator_eq
    {a b g r0 r1 r2 r3 r4 : ℝ}
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hr0 : r0^2 = 2*a^2/(2*a^2+1))
    (hbeta : r1^2+r2^2 = (4*b^2+1)/(2*b^2+1))
    (hgamma : r3^2+r4^2 = (4*g^2+1)/(2*g^2+1)) :
    fiveThreeJacobianFirstNumerator a b g r0 r1 r2 r3 r4
      = -2*(16*b^2*g^2-1)*(b^2+g^2+1)
          / ((2*b^2+1)*(2*g^2+1)) := by
  rw [fiveThreeJacobianFirstNumerator, hr0, hbeta, hgamma]
  have hda : 2*a^2+1 ≠ 0 := by nlinarith [sq_nonneg a]
  have hdb : 2*b^2+1 ≠ 0 := by nlinarith [sq_nonneg b]
  have hdg : 2*g^2+1 ≠ 0 := by nlinarith [sq_nonneg g]
  field_simp [hda, hdb, hdg]
  linear_combination
    2*(32*a^2*b^2*g^2 + 8*a^2*b^2 + 8*a^2*g^2
      + 2*a^2 + 16*b^2*g^2 - 1) * hclass

/-- The first three-row block is invertible everywhere in the positive
classified interior. -/
theorem fiveThreeJacobianFirstRows_det_pos
    {a b g r0 r1 r2 r3 r4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hr0pos : 0 < r0) (hr1pos : 0 < r1) (hr2pos : 0 < r2)
    (hr3pos : 0 < r3) (hr4pos : 0 < r4)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hr0 : r0^2 = 2*a^2/(2*a^2+1))
    (hbeta : r1^2+r2^2 = (4*b^2+1)/(2*b^2+1))
    (hgamma : r3^2+r4^2 = (4*g^2+1)/(2*g^2+1)) :
    0 < (fiveThreeJacobianFirstRows a b g r0 r1 r2 r3 r4).det := by
  have hscale : 0 < 16*b^2*g^2-1 := by
    nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb, sq_pos_of_pos hg]
  have hnum := fiveThreeJacobianFirstNumerator_eq
    hclass hr0 hbeta hgamma
  have hnumNeg : fiveThreeJacobianFirstNumerator a b g r0 r1 r2 r3 r4 < 0 := by
    rw [hnum]
    have htop : -2*(16*b^2*g^2-1)*(b^2+g^2+1) < 0 := by
      have hsum : 0 < b^2+g^2+1 := by positivity
      nlinarith
    exact div_neg_of_neg_of_pos htop (mul_pos
      (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg g]))
  have hdet := fiveThreeJacobianFirstRows_det_cleared
    a b g r0 r1 r2 r3 r4 hr0pos.ne' hr1pos.ne' hr2pos.ne'
      hr3pos.ne' hr4pos.ne'
  have hprefactor : 0 < r0^2*r1*r2*r3*r4 := by positivity
  have hbg : 0 < b^2*g^2 := by positivity
  nlinarith

noncomputable def fiveThreeJacobianSecondBracket
    (b g r1 r2 r3 r4 : ℝ) : ℝ :=
  (2*g^2+1)*(8*b^2*g^2*(r3^2-r4^2)-r3^2)
    + 2*g^2*(2*b^2+1)*(r1^2+r2^2)

/-- Raw factorization of the second three-row determinant. -/
theorem fiveThreeJacobianSecondRows_det_cleared
    (a b g r0 r1 r2 r3 r4 : ℝ)
    (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hr3 : r3 ≠ 0) (hr4 : r4 ≠ 0) :
    r1*r2*r3*r4
        * (fiveThreeJacobianSecondRows a b g r0 r1 r2 r3 r4).det
      = b * fiveThreeJacobianSecondBracket b g r1 r2 r3 r4 := by
  rw [Matrix.det_fin_three]
  simp [fiveThreeJacobianSecondRows,
    fiveThreeJacobianX, fiveThreeJacobianDescaledRow,
    fiveThreeJacobianPrimalBasis, fiveThreeJacobianRoot,
    fiveThreeCanonicalProductRow, selectionNull134, selectionNull234,
    selectionNull124, dotProduct, Fin.sum_univ_five,
    fiveThreeJacobianSecondBracket,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp [hr0, hr1, hr2, hr3, hr4]
  ring

/-- The second determinant's only sign-sensitive factor. -/
theorem fiveThreeJacobianSecondBracket_eq
    {b g r1 r2 r3 r4 : ℝ}
    (hbeta : r1^2+r2^2 = (4*b^2+1)/(2*b^2+1))
    (hgamma : r3^2+r4^2 = (4*g^2+1)/(2*g^2+1)) :
    fiveThreeJacobianSecondBracket b g r1 r2 r3 r4
      = (2*g^2+1)*(16*b^2*g^2-1)*(1-r4^2) := by
  rw [fiveThreeJacobianSecondBracket]
  have hdb : 2*b^2+1 ≠ 0 := by nlinarith [sq_nonneg b]
  have hdg : 2*g^2+1 ≠ 0 := by nlinarith [sq_nonneg g]
  rw [hbeta] at ⊢
  have hr3 : r3^2 = (4*g^2+1)/(2*g^2+1) - r4^2 := by linarith
  rw [hr3]
  field_simp [hdb, hdg]
  ring

/-- The second bracket is strictly positive; its strict factor is the fourth
member's positive weight `1-r4²`. -/
theorem fiveThreeJacobianSecondBracket_pos
    {b g r1 r2 r3 r4 : ℝ}
    (hscale : 0 < 16*b^2*g^2-1)
    (hweightFour : 0 < 1-r4^2)
    (hbeta : r1^2+r2^2 = (4*b^2+1)/(2*b^2+1))
    (hgamma : r3^2+r4^2 = (4*g^2+1)/(2*g^2+1)) :
    0 < fiveThreeJacobianSecondBracket b g r1 r2 r3 r4 := by
  rw [fiveThreeJacobianSecondBracket_eq hbeta hgamma]
  positivity

theorem fiveThreeJacobianSecondRows_det_pos
    {a b g r0 r1 r2 r3 r4 : ℝ}
    (hb : 0 < b) (hr0pos : 0 < r0) (hr1pos : 0 < r1)
    (hr2pos : 0 < r2) (hr3pos : 0 < r3) (hr4pos : 0 < r4)
    (hscale : 0 < 16*b^2*g^2-1)
    (hweightFour : 0 < 1-r4^2)
    (hbeta : r1^2+r2^2 = (4*b^2+1)/(2*b^2+1))
    (hgamma : r3^2+r4^2 = (4*g^2+1)/(2*g^2+1)) :
    0 < (fiveThreeJacobianSecondRows a b g r0 r1 r2 r3 r4).det := by
  have hbracket := fiveThreeJacobianSecondBracket_pos
    hscale hweightFour hbeta hgamma
  have hdet := fiveThreeJacobianSecondRows_det_cleared
    a b g r0 r1 r2 r3 r4 hr0pos.ne' hr1pos.ne' hr2pos.ne'
      hr3pos.ne' hr4pos.ne'
  have hprefactor : 0 < r1*r2*r3*r4 := by positivity
  have hcoefficient : 0 < b := hb
  nlinarith

/-- **THE CLASSIFIED SIX-SLOPE COEFFICIENT SYSTEM IS INJECTIVE.** -/
theorem eq_zero_of_fiveThreeJacobian_grouped_readings
    {a b g r0 r1 r2 r3 r4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hr0pos : 0 < r0) (hr1pos : 0 < r1) (hr2pos : 0 < r2)
    (hr3pos : 0 < r3) (hr4pos : 0 < r4)
    (hweightFour : 0 < 1-r4^2)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hr0 : r0^2 = 2*a^2/(2*a^2+1))
    (hbeta : r1^2+r2^2 = (4*b^2+1)/(2*b^2+1))
    (hgamma : r3^2+r4^2 = (4*g^2+1)/(2*g^2+1))
    (unknown : Matrix (Fin 3) (Fin 2) ℝ)
    (hfirst : ∀ row,
      fiveThreeJacobianFirstRows a b g r0 r1 r2 r3 r4 row ⬝ᵥ
        (unknown *ᵥ fiveThreeJacobianFirstPlane
          a b g r0 r1 r2 r3 r4) = 0)
    (hsecondZero :
      fiveThreeJacobianSecondRows a b g r0 r1 r2 r3 r4 0 ⬝ᵥ
        (unknown *ᵥ fiveThreeJacobianSecondPlane
          a b g r0 r1 r2 r3 r4) = 0)
    (hsecondOne :
      fiveThreeJacobianSecondRows a b g r0 r1 r2 r3 r4 1 ⬝ᵥ
        (unknown *ᵥ fiveThreeJacobianSecondPlane
          a b g r0 r1 r2 r3 r4) = 0)
    (hthird :
      fiveThreeJacobianSecondRows a b g r0 r1 r2 r3 r4 2 ⬝ᵥ
        (unknown *ᵥ fiveThreeJacobianThirdPlane
          a b g r0 r1 r2 r3 r4) = 0) :
    unknown = 0 := by
  have hscale : 0 < 16*b^2*g^2-1 := by
    nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb, sq_pos_of_pos hg]
  have habScale : 0 < 4*a^2*b^2-1 := by
    nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb, sq_pos_of_pos hg]
  have hfirstDet := fiveThreeJacobianFirstRows_det_pos
    ha hb hg hr0pos hr1pos hr2pos hr3pos hr4pos
      hclass hr0 hbeta hgamma
  have hsecondDet := fiveThreeJacobianSecondRows_det_pos
    (a := a) hb hr0pos hr1pos hr2pos hr3pos hr4pos
      hscale hweightFour hbeta hgamma
  have hwedgeFirst : planeWedge
      (fiveThreeJacobianFirstPlane a b g r0 r1 r2 r3 r4)
      (fiveThreeJacobianSecondPlane a b g r0 r1 r2 r3 r4) ≠ 0 := by
    rw [planeWedge_fiveThreeJacobian_first_second
      a b g r0 r1 r2 r3 r4 hr0pos.ne' hr1pos.ne' hr2pos.ne'
        hr3pos.ne' hr4pos.ne']
    positivity
  have hwedgeThird : planeWedge
      (fiveThreeJacobianFirstPlane a b g r0 r1 r2 r3 r4)
      (fiveThreeJacobianThirdPlane a b g r0 r1 r2 r3 r4) ≠ 0 := by
    rw [planeWedge_fiveThreeJacobian_first_third
      a b g r0 r1 r2 r3 r4 hr0pos.ne' hr1pos.ne' hr2pos.ne'
        hr3pos.ne' hr4pos.ne']
    have hproduct : 0 < a^3*g^2*(4*a^2*b^2-1)
        *(16*b^2*g^2-1)^2 := by positivity
    nlinarith
  exact eq_zero_of_grouped_tensor_readings
    (fiveThreeJacobianFirstRows a b g r0 r1 r2 r3 r4)
    (fiveThreeJacobianSecondRows a b g r0 r1 r2 r3 r4)
    (fiveThreeJacobianFirstPlane a b g r0 r1 r2 r3 r4)
    (fiveThreeJacobianSecondPlane a b g r0 r1 r2 r3 r4)
    (fiveThreeJacobianThirdPlane a b g r0 r1 r2 r3 r4)
    unknown hfirstDet.ne' hsecondDet.ne' hwedgeFirst hwedgeThird
      hfirst hsecondZero hsecondOne hthird

end Gtz
