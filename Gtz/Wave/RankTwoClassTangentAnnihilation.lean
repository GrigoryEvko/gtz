/-
# The class-force annihilation of a Parseval tangent

Once the three class forces satisfy `F_i = T_i Λ x_i` for one symmetric conic
normalizer, their pairing with every linearized Parseval deformation vanishes.
This is the final generic differential identity behind first-order exclusion
of the Target-A spike face.
-/
import Gtz.Wave.RankTwoClassNormalizerAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- Trace pairing with a non-symmetric rank-one matrix. -/
theorem trace_mul_vecMulVec_pair_planar
    (form : Matrix (Fin 2) (Fin 2) ℝ) (left right : Fin 2 → ℝ) :
    Matrix.trace (form * Matrix.vecMulVec left right)
      = right ⬝ᵥ (form *ᵥ left) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The aggregated force at one class pairs with its own line to the class
weight `T_i = (2e_i+1)⁻¹`. -/
theorem rankTwoExcessClassForce_self_pairing
    (firstVec secondVec thirdVec : Fin 2 → ℝ)
    (firstExcess secondExcess thirdExcess : ℝ)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hfirstNorm : firstVec ⬝ᵥ firstVec = firstExcess + 1)
    (hfirstSecondSq : (firstVec ⬝ᵥ secondVec) ^ 2
      = firstExcess * secondExcess)
    (hfirstThirdSq : (firstVec ⬝ᵥ thirdVec) ^ 2
      = firstExcess * thirdExcess)
    (hexcess : 4 * firstExcess * secondExcess * thirdExcess
      = firstExcess + secondExcess + thirdExcess + 1) :
    firstVec ⬝ᵥ rankTwoExcessClassForce firstVec secondVec thirdVec
        firstExcess secondExcess thirdExcess
      = (2 * firstExcess + 1)⁻¹ := by
  have hfirstNe : firstExcess ≠ 0 := ne_of_gt hfirstExcess
  have hsecondNe : secondExcess ≠ 0 := ne_of_gt hsecondExcess
  have hthirdNe : thirdExcess ≠ 0 := ne_of_gt hthirdExcess
  have hfirstLevel : 2 * firstExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  have hsecondLevel : 2 * secondExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  have hthirdLevel : 2 * thirdExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  rw [rankTwoExcessClassForce]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hfirstNorm]
  field_simp [hfirstNe, hsecondNe, hthirdNe, hfirstLevel, hsecondLevel,
    hthirdLevel]
  rw [hfirstSecondSq, hfirstThirdSq]
  linear_combination -2 * secondExcess * thirdExcess * hexcess

/-- **A COMMON CONIC NORMALIZER ANNIHILATES EVERY PARSEVAL TANGENT.** -/
theorem sum_classForce_dot_tangent_eq_zero
    (firstVec secondVec thirdVec firstDelta secondDelta thirdDelta
      firstForce secondForce thirdForce : Fin 2 → ℝ)
    (normalizer : Matrix (Fin 2) (Fin 2) ℝ)
    (firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      firstWeightDelta secondWeightDelta thirdWeightDelta : ℝ)
    (hsymm : normalizerᵀ = normalizer)
    (hfirstMap : normalizer *ᵥ firstVec = (2 * firstExcess + 1) • firstForce)
    (hsecondMap : normalizer *ᵥ secondVec = (2 * secondExcess + 1) • secondForce)
    (hthirdMap : normalizer *ᵥ thirdVec = (2 * thirdExcess + 1) • thirdForce)
    (hfirstClass : (2 * firstExcess + 1) * firstWeight = 1)
    (hsecondClass : (2 * secondExcess + 1) * secondWeight = 1)
    (hthirdClass : (2 * thirdExcess + 1) * thirdWeight = 1)
    (hfirstConic : firstVec ⬝ᵥ (normalizer *ᵥ firstVec) = 1)
    (hsecondConic : secondVec ⬝ᵥ (normalizer *ᵥ secondVec) = 1)
    (hthirdConic : thirdVec ⬝ᵥ (normalizer *ᵥ thirdVec) = 1)
    (hweightTangent : firstWeightDelta + secondWeightDelta + thirdWeightDelta = 0)
    (hparsevalTangent :
      firstWeightDelta • atomMatrix firstVec
        + secondWeightDelta • atomMatrix secondVec
        + thirdWeightDelta • atomMatrix thirdVec
        + firstWeight • (Matrix.vecMulVec firstDelta firstVec
            + Matrix.vecMulVec firstVec firstDelta)
        + secondWeight • (Matrix.vecMulVec secondDelta secondVec
            + Matrix.vecMulVec secondVec secondDelta)
        + thirdWeight • (Matrix.vecMulVec thirdDelta thirdVec
            + Matrix.vecMulVec thirdVec thirdDelta) = 0) :
    firstForce ⬝ᵥ firstDelta + secondForce ⬝ᵥ secondDelta
      + thirdForce ⬝ᵥ thirdDelta = 0 := by
  have htrace := congrArg (fun tangent => Matrix.trace (normalizer * tangent)) hparsevalTangent
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    atomMatrix, trace_mul_vecMulVec_pair_planar, Matrix.mul_zero, Matrix.trace_zero,
    smul_eq_mul] at htrace
  have hfirstSym : firstVec ⬝ᵥ (normalizer *ᵥ firstDelta)
      = firstDelta ⬝ᵥ (normalizer *ᵥ firstVec) :=
    dot_mulVec_comm hsymm firstVec firstDelta
  have hsecondSym : secondVec ⬝ᵥ (normalizer *ᵥ secondDelta)
      = secondDelta ⬝ᵥ (normalizer *ᵥ secondVec) :=
    dot_mulVec_comm hsymm secondVec secondDelta
  have hthirdSym : thirdVec ⬝ᵥ (normalizer *ᵥ thirdDelta)
      = thirdDelta ⬝ᵥ (normalizer *ᵥ thirdVec) :=
    dot_mulVec_comm hsymm thirdVec thirdDelta
  rw [hfirstConic, hsecondConic, hthirdConic, hfirstSym, hsecondSym,
    hthirdSym] at htrace
  have hfirstForce : firstWeight
      * (firstDelta ⬝ᵥ (normalizer *ᵥ firstVec))
        = firstForce ⬝ᵥ firstDelta := by
    rw [hfirstMap, dotProduct_smul, smul_eq_mul, dotProduct_comm firstDelta firstForce]
    linear_combination (firstForce ⬝ᵥ firstDelta) * hfirstClass
  have hsecondForce : secondWeight
      * (secondDelta ⬝ᵥ (normalizer *ᵥ secondVec))
        = secondForce ⬝ᵥ secondDelta := by
    rw [hsecondMap, dotProduct_smul, smul_eq_mul, dotProduct_comm secondDelta secondForce]
    linear_combination (secondForce ⬝ᵥ secondDelta) * hsecondClass
  have hthirdForce : thirdWeight
      * (thirdDelta ⬝ᵥ (normalizer *ᵥ thirdVec))
        = thirdForce ⬝ᵥ thirdDelta := by
    rw [hthirdMap, dotProduct_smul, smul_eq_mul, dotProduct_comm thirdDelta thirdForce]
    linear_combination (thirdForce ⬝ᵥ thirdDelta) * hthirdClass
  nlinarith [htrace, hweightTangent, hfirstForce, hsecondForce, hthirdForce]

/-- **THE CLASSIFIED SPIKE KKT FORCE ANNIHILATES EVERY PARSEVAL TANGENT.**
This composes the explicit three-class normalizer, its conic readings, and the
generic tangent contraction. -/
theorem sum_rankTwoExcessClassForce_dot_tangent_eq_zero
    (firstVec secondVec thirdVec firstDelta secondDelta thirdDelta : Fin 2 → ℝ)
    (firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess
      firstWeightDelta secondWeightDelta thirdWeightDelta : ℝ)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hfirstNorm : firstVec ⬝ᵥ firstVec = firstExcess + 1)
    (hsecondNorm : secondVec ⬝ᵥ secondVec = secondExcess + 1)
    (hthirdNorm : thirdVec ⬝ᵥ thirdVec = thirdExcess + 1)
    (hfirstSecondSq : (firstVec ⬝ᵥ secondVec) ^ 2
      = firstExcess * secondExcess)
    (hfirstThirdSq : (firstVec ⬝ᵥ thirdVec) ^ 2
      = firstExcess * thirdExcess)
    (hsecondThirdSq : (secondVec ⬝ᵥ thirdVec) ^ 2
      = secondExcess * thirdExcess)
    (hgramDet : (firstExcess + 1) * (secondExcess + 1) * (thirdExcess + 1)
        + 2 * (firstVec ⬝ᵥ secondVec) * (firstVec ⬝ᵥ thirdVec)
          * (secondVec ⬝ᵥ thirdVec)
        - (firstExcess + 1) * (secondVec ⬝ᵥ thirdVec) ^ 2
        - (secondExcess + 1) * (firstVec ⬝ᵥ thirdVec) ^ 2
        - (thirdExcess + 1) * (firstVec ⬝ᵥ secondVec) ^ 2 = 0)
    (hexcess : 4 * firstExcess * secondExcess * thirdExcess
      = firstExcess + secondExcess + thirdExcess + 1)
    (hwedge : planeWedge firstVec secondVec ≠ 0)
    (hfirstClass : (2 * firstExcess + 1) * firstWeight = 1)
    (hsecondClass : (2 * secondExcess + 1) * secondWeight = 1)
    (hthirdClass : (2 * thirdExcess + 1) * thirdWeight = 1)
    (hweightTangent : firstWeightDelta + secondWeightDelta + thirdWeightDelta = 0)
    (hparsevalTangent :
      firstWeightDelta • atomMatrix firstVec
        + secondWeightDelta • atomMatrix secondVec
        + thirdWeightDelta • atomMatrix thirdVec
        + firstWeight • (Matrix.vecMulVec firstDelta firstVec
            + Matrix.vecMulVec firstVec firstDelta)
        + secondWeight • (Matrix.vecMulVec secondDelta secondVec
            + Matrix.vecMulVec secondVec secondDelta)
        + thirdWeight • (Matrix.vecMulVec thirdDelta thirdVec
            + Matrix.vecMulVec thirdVec thirdDelta) = 0) :
    rankTwoExcessClassForce firstVec secondVec thirdVec
          firstExcess secondExcess thirdExcess ⬝ᵥ firstDelta
      + rankTwoExcessClassForce secondVec firstVec thirdVec
          secondExcess firstExcess thirdExcess ⬝ᵥ secondDelta
      + rankTwoExcessClassForce thirdVec firstVec secondVec
          thirdExcess firstExcess secondExcess ⬝ᵥ thirdDelta = 0 := by
  obtain ⟨normalizer, hsymm, hfirstMap, hsecondMap, hthirdMap⟩ :=
    exists_rankTwoClassForce_normalizer firstVec secondVec thirdVec
      firstExcess secondExcess thirdExcess hfirstExcess hsecondExcess
      hthirdExcess hfirstNorm hsecondNorm hthirdNorm hfirstSecondSq
      hfirstThirdSq hsecondThirdSq hgramDet hexcess hwedge
  have hfirstSelf := rankTwoExcessClassForce_self_pairing
    firstVec secondVec thirdVec firstExcess secondExcess thirdExcess
      hfirstExcess hsecondExcess hthirdExcess hfirstNorm hfirstSecondSq
      hfirstThirdSq hexcess
  have hsecondSelf := rankTwoExcessClassForce_self_pairing
    secondVec firstVec thirdVec secondExcess firstExcess thirdExcess
      hsecondExcess hfirstExcess hthirdExcess hsecondNorm
      (by simpa only [dotProduct_comm secondVec firstVec, mul_comm] using hfirstSecondSq)
      hsecondThirdSq (by nlinarith [hexcess])
  have hthirdSelf := rankTwoExcessClassForce_self_pairing
    thirdVec firstVec secondVec thirdExcess firstExcess secondExcess
      hthirdExcess hfirstExcess hsecondExcess hthirdNorm
      (by simpa only [dotProduct_comm thirdVec firstVec, mul_comm] using hfirstThirdSq)
      (by simpa only [dotProduct_comm thirdVec secondVec, mul_comm] using hsecondThirdSq)
      (by nlinarith [hexcess])
  have hfirstConic : firstVec ⬝ᵥ (normalizer *ᵥ firstVec) = 1 := by
    rw [hfirstMap, dotProduct_smul, smul_eq_mul, hfirstSelf]
    exact mul_inv_cancel₀ (ne_of_gt (by linarith : 0 < 2 * firstExcess + 1))
  have hsecondConic : secondVec ⬝ᵥ (normalizer *ᵥ secondVec) = 1 := by
    rw [hsecondMap, dotProduct_smul, smul_eq_mul, hsecondSelf]
    exact mul_inv_cancel₀ (ne_of_gt (by linarith : 0 < 2 * secondExcess + 1))
  have hthirdConic : thirdVec ⬝ᵥ (normalizer *ᵥ thirdVec) = 1 := by
    rw [hthirdMap, dotProduct_smul, smul_eq_mul, hthirdSelf]
    exact mul_inv_cancel₀ (ne_of_gt (by linarith : 0 < 2 * thirdExcess + 1))
  exact sum_classForce_dot_tangent_eq_zero
    firstVec secondVec thirdVec firstDelta secondDelta thirdDelta
      (rankTwoExcessClassForce firstVec secondVec thirdVec
        firstExcess secondExcess thirdExcess)
      (rankTwoExcessClassForce secondVec firstVec thirdVec
        secondExcess firstExcess thirdExcess)
      (rankTwoExcessClassForce thirdVec firstVec secondVec
        thirdExcess firstExcess secondExcess)
      normalizer firstWeight secondWeight thirdWeight
      firstExcess secondExcess thirdExcess
      firstWeightDelta secondWeightDelta thirdWeightDelta hsymm
      hfirstMap hsecondMap hthirdMap hfirstClass hsecondClass hthirdClass
      hfirstConic hsecondConic hthirdConic hweightTangent hparsevalTangent

end Gtz
