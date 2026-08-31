/-
# Zero-weight tangent rigidity at every four-three tie

The complement of a `(4,3)` tie projection is `c c^T`.  A chart tangent has
only cross blocks, so it is controlled by `v = M c`, with `c.v=0`.  The four
total weak triples have the explicit null rows from
`FourThreeNullRowRigidity`; their tangent readings are twice `v.q_i`.
Four nonpositive readings therefore force `v=0` and then `M=0`.
-/
import Gtz.Wave.FourThreeNullRowRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **EVERY ZERO-WEIGHT ONE-SIDED TANGENT AT A FOUR-THREE TIE IS ZERO.** -/
theorem directionMatrix_eq_zero_of_fourThreeNullRows_nonpos
    (design : WeightedDesign 4 3) (htie : IsTie design)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection design left right = coVector left*coVector right)
    (directionMatrix : Matrix (Fin 4) (Fin 4) ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix 0)
    (hread : ∀ excluded,
      fourThreeNullRow coVector excluded ⬝ᵥ
        (directionMatrix *ᵥ fourThreeNullRow coVector excluded)
        ≤ 0) :
    directionMatrix = 0 := by
  let projection := projectionOfDesign design
  let complement := 1-projection
  have hcoDot : coVector ⬝ᵥ coVector = 1 := by
    simpa only [dotProduct] using hcoUnit
  have hcomplement : complement = atomMatrix coVector := by
    ext row column
    have hentry := hcoEntry row column
    simpa only [complement, complementProjection, atomMatrix,
      Matrix.vecMulVec_apply] using hentry
  have hsq (label : Fin 4) :
      3*coVector label^2 = 1-design.weight label := by
    have hentry := hcoEntry label label
    have hleverage := leverage_of_isTie (by norm_num) design htie label
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe := (design.weight_pos label).ne'
    field_simp [hweightNe] at hentry
    norm_num at hentry ⊢
    nlinarith
  let vector := directionMatrix *ᵥ coVector
  have hcomplementCo : complement *ᵥ coVector = coVector := by
    rw [hcomplement, atomMatrix_mulVec_eq_smul, hcoDot, one_smul]
  have hcomplementVector : complement *ᵥ vector = 0 := by
    have hblock := congrArg (fun matrix => matrix *ᵥ coVector)
      htangent.kernelBlock_eq_zero
    change (complement*directionMatrix*complement) *ᵥ coVector = 0 *ᵥ coVector
      at hblock
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hcomplementCo, Matrix.zero_mulVec] at hblock
    exact hblock
  have horth : coVector ⬝ᵥ vector = 0 := by
    rw [hcomplement, atomMatrix_mulVec_eq_smul] at hcomplementVector
    have hdot := congrArg (fun candidate => coVector ⬝ᵥ candidate)
      hcomplementVector
    rw [dotProduct_smul, hcoDot, dotProduct_zero] at hdot
    simpa only [smul_eq_mul, mul_one] using hdot
  have hprojectionVector : projection *ᵥ vector = vector := by
    dsimp only [complement] at hcomplementVector
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hcomplementVector
    exact (sub_eq_zero.mp hcomplementVector).symm
  have hread' : ∀ excluded,
      fourThreeNullRow coVector excluded ⬝ᵥ vector ≤ 0 := by
    intro excluded
    let row := fourThreeNullRow coVector excluded
    have hcoRow : coVector ⬝ᵥ row = 1 :=
      dotProduct_fourThreeNullRow_coVector design.weight coVector
        design.weight_pos design.weight_sum_one hsq excluded
    have hcomplementRow : complement *ᵥ row = coVector := by
      rw [hcomplement, atomMatrix_mulVec_eq_smul, hcoRow, one_smul]
    have hcorner :
        (projection*directionMatrix*complement) *ᵥ row = vector := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hcomplementRow, hprojectionVector]
    have hform := dotProduct_mulVec_eq_two_mul_of_tangent
      (projectionOfDesign_transpose design) htangent.isSymmetric
      htangent.rangeBlock_eq_zero htangent.kernelBlock_eq_zero row
    change row ⬝ᵥ (directionMatrix *ᵥ row)
      = 2*(row ⬝ᵥ ((projection*directionMatrix*complement) *ᵥ row)) at hform
    rw [hcorner] at hform
    have hraw : row ⬝ᵥ (directionMatrix *ᵥ row) ≤ 0 := by
      simpa only [row] using hread excluded
    linarith
  have hvectorZero : vector = 0 :=
    eq_zero_of_fourThreeNullRow_readings_nonpos
      design.weight coVector vector design.weight_pos design.weight_sum_one
      hsq horth (fun excluded => by
        rw [dotProduct_comm]
        exact hread' excluded)
  have hrightOff : directionMatrix*complement = 0 := by
    rw [hcomplement, atomMatrix, Matrix.mul_vecMulVec]
    change Matrix.vecMulVec vector coVector = 0
    rw [hvectorZero]
    ext row column
    simp
  have hleftOff : complement*directionMatrix = 0 := by
    have hcomplementSymm : complementᵀ = complement := by
      dsimp only [complement, projection]
      rw [Matrix.transpose_sub, Matrix.transpose_one,
        projectionOfDesign_transpose]
    have htranspose := congrArg Matrix.transpose hrightOff
    rw [Matrix.transpose_mul, htangent.isSymmetric,
      hcomplementSymm, Matrix.transpose_zero] at htranspose
    exact htranspose
  have hprojectionRightOff :
      projection*directionMatrix*complement = 0 := by
    rw [Matrix.mul_assoc, hrightOff, Matrix.mul_zero]
  have hcomplementLeftOff :
      complement*directionMatrix*projection = 0 := by
    rw [hleftOff, Matrix.zero_mul]
  calc
    directionMatrix = projection*directionMatrix*projection
        + projection*directionMatrix*complement
        + complement*directionMatrix*projection
        + complement*directionMatrix*complement := by
          dsimp only [projection, complement]
          noncomm_ring
    _ = 0 := by
      rw [htangent.rangeBlock_eq_zero, hprojectionRightOff,
        hcomplementLeftOff,
        htangent.kernelBlock_eq_zero]
      abel

end Gtz
