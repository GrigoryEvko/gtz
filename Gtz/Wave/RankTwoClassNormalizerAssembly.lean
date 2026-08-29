/-
# The common normalizer of the three rank-two class forces

The excess-coordinate force compatibility is naturally written with the
class weights `T_i = (2 e_i + 1)⁻¹`.  Clearing those factors says that the
targets `(2 e_i + 1) F_i = F_i / T_i` are cross-compatible.  The generic
planar constructor then supplies one symmetric matrix mapping all three class
lines to these normalized forces.
-/
import Gtz.Wave.PlanarCompatibleNormalizer

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- The two incident terms in a class force may be listed in either order. -/
theorem rankTwoExcessClassForce_swap
    (firstVec secondVec thirdVec : Fin 2 → ℝ)
    (firstExcess secondExcess thirdExcess : ℝ) :
    rankTwoExcessClassForce firstVec secondVec thirdVec
        firstExcess secondExcess thirdExcess
      = rankTwoExcessClassForce firstVec thirdVec secondVec
        firstExcess thirdExcess secondExcess := by
  rw [rankTwoExcessClassForce, rankTwoExcessClassForce]
  module

/-- The denominator-cleared form of one force cross-compatibility. -/
theorem rankTwoExcessClassForce_scaled_cross_compatibility
    (firstVec secondVec thirdVec : Fin 2 → ℝ)
    (firstExcess secondExcess thirdExcess : ℝ)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hfirstNorm : firstVec ⬝ᵥ firstVec = firstExcess + 1)
    (hsecondNorm : secondVec ⬝ᵥ secondVec = secondExcess + 1)
    (hthirdPairProduct : (firstVec ⬝ᵥ thirdVec) * (secondVec ⬝ᵥ thirdVec)
      = -(thirdExcess * (firstVec ⬝ᵥ secondVec)))
    (hexcess : 4 * firstExcess * secondExcess * thirdExcess
      = firstExcess + secondExcess + thirdExcess + 1) :
    firstVec ⬝ᵥ ((2 * secondExcess + 1) •
        rankTwoExcessClassForce secondVec firstVec thirdVec
          secondExcess firstExcess thirdExcess)
      = secondVec ⬝ᵥ ((2 * firstExcess + 1) •
        rankTwoExcessClassForce firstVec secondVec thirdVec
          firstExcess secondExcess thirdExcess) := by
  have hcompat := rankTwoExcessClassForce_cross_compatibility
    firstVec secondVec thirdVec firstExcess secondExcess thirdExcess
      hfirstExcess hsecondExcess hthirdExcess hfirstNorm hsecondNorm
      hthirdPairProduct hexcess
  have hfirstLevel : 2 * firstExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  have hsecondLevel : 2 * secondExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [hfirstLevel, hsecondLevel] at hcompat
  simp only [dotProduct_smul, smul_eq_mul]
  nlinarith [hcompat]

/-- **THE THREE CLASS FORCES HAVE ONE SYMMETRIC NORMALIZER.** -/
theorem exists_rankTwoClassForce_normalizer
    (firstVec secondVec thirdVec : Fin 2 → ℝ)
    (firstExcess secondExcess thirdExcess : ℝ)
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
    (hwedge : planeWedge firstVec secondVec ≠ 0) :
    ∃ normalizer : Matrix (Fin 2) (Fin 2) ℝ,
      normalizerᵀ = normalizer
        ∧ normalizer *ᵥ firstVec
          = (2 * firstExcess + 1) •
              rankTwoExcessClassForce firstVec secondVec thirdVec
                firstExcess secondExcess thirdExcess
        ∧ normalizer *ᵥ secondVec
          = (2 * secondExcess + 1) •
              rankTwoExcessClassForce secondVec firstVec thirdVec
                secondExcess firstExcess thirdExcess
        ∧ normalizer *ᵥ thirdVec
          = (2 * thirdExcess + 1) •
              rankTwoExcessClassForce thirdVec firstVec secondVec
                thirdExcess firstExcess secondExcess := by
  have hproduct := rankTwoClass_pairing_product hexcess hfirstSecondSq
    hfirstThirdSq hsecondThirdSq hgramDet
  have hpairAtThird := rankTwoClass_pairing_pair_product
    hfirstExcess hsecondExcess hfirstSecondSq hproduct
  have hproductFirstThird : (firstVec ⬝ᵥ thirdVec) * (firstVec ⬝ᵥ secondVec)
      * (thirdVec ⬝ᵥ secondVec)
        = -(firstExcess * thirdExcess * secondExcess) := by
    rw [dotProduct_comm thirdVec secondVec]
    nlinarith [hproduct]
  have hpairAtSecond := rankTwoClass_pairing_pair_product
    hfirstExcess hthirdExcess hfirstThirdSq hproductFirstThird
  have hproductSecondThird : (secondVec ⬝ᵥ thirdVec) * (secondVec ⬝ᵥ firstVec)
      * (thirdVec ⬝ᵥ firstVec)
        = -(secondExcess * thirdExcess * firstExcess) := by
    rw [dotProduct_comm secondVec firstVec, dotProduct_comm thirdVec firstVec]
    nlinarith [hproduct]
  have hpairAtFirst := rankTwoClass_pairing_pair_product
    hsecondExcess hthirdExcess hsecondThirdSq hproductSecondThird
  have hcompatFirstSecond := rankTwoExcessClassForce_scaled_cross_compatibility
    firstVec secondVec thirdVec firstExcess secondExcess thirdExcess
      hfirstExcess hsecondExcess hthirdExcess hfirstNorm hsecondNorm
      hpairAtThird hexcess
  have hcompatFirstThird := rankTwoExcessClassForce_scaled_cross_compatibility
    firstVec thirdVec secondVec firstExcess thirdExcess secondExcess
      hfirstExcess hthirdExcess hsecondExcess hfirstNorm hthirdNorm
      (by simpa only [dotProduct_comm secondVec thirdVec] using hpairAtSecond)
      (by nlinarith [hexcess])
  have hcompatSecondThird := rankTwoExcessClassForce_scaled_cross_compatibility
    secondVec thirdVec firstVec secondExcess thirdExcess firstExcess
      hsecondExcess hthirdExcess hfirstExcess hsecondNorm hthirdNorm
      (by simpa only [dotProduct_comm firstVec thirdVec,
        dotProduct_comm firstVec secondVec] using hpairAtFirst)
      (by nlinarith [hexcess])
  rw [← rankTwoExcessClassForce_swap firstVec secondVec thirdVec
    firstExcess secondExcess thirdExcess] at hcompatFirstThird
  rw [← rankTwoExcessClassForce_swap secondVec firstVec thirdVec
    secondExcess firstExcess thirdExcess] at hcompatSecondThird
  rw [← rankTwoExcessClassForce_swap thirdVec firstVec secondVec
    thirdExcess firstExcess secondExcess] at hcompatSecondThird
  exact exists_symmetric_planarNormalizer_of_cross_compatible
    firstVec secondVec thirdVec
      ((2 * firstExcess + 1) •
        rankTwoExcessClassForce firstVec secondVec thirdVec
          firstExcess secondExcess thirdExcess)
      ((2 * secondExcess + 1) •
        rankTwoExcessClassForce secondVec firstVec thirdVec
          secondExcess firstExcess thirdExcess)
      ((2 * thirdExcess + 1) •
        rankTwoExcessClassForce thirdVec firstVec secondVec
          thirdExcess firstExcess secondExcess)
      hwedge hcompatFirstSecond hcompatFirstThird hcompatSecondThird

end Gtz
