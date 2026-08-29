/-
# The null force of one active rank-two class pair

For two cross-class atoms `x,y` in a rank-two tie, the pair gap has a unit
null vector `u`.  Writing `e_x=|x|^2-1`, `e_y=|y|^2-1`, the active force has
the denominator-free closed form

```
  (x.u) u = (e_y x - (x.y) y) / (e_x + e_y).
```

This is the vector layer immediately above the scalar null-reading dictionary
in `RankTwoClassPairMultiplier`.
-/
import Gtz.Wave.RankTwoClassPairMultiplier
import Gtz.Wave.RankTwoTieClassification

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- A planar vector orthogonal to two independent vectors is zero. -/
theorem eq_zero_of_two_dotProduct_eq_zero_of_planeWedge_ne_zero
    (first second target : Fin 2 → ℝ)
    (hwedge : planeWedge first second ≠ 0)
    (hfirst : first ⬝ᵥ target = 0) (hsecond : second ⬝ᵥ target = 0) :
    target = 0 := by
  have hfirstCoord : first 0 * target 0 + first 1 * target 1 = 0 := by
    simpa only [dotProduct, Fin.sum_univ_two] using hfirst
  have hsecondCoord : second 0 * target 0 + second 1 * target 1 = 0 := by
    simpa only [dotProduct, Fin.sum_univ_two] using hsecond
  have hwedgeCoord : first 0 * second 1 - first 1 * second 0 ≠ 0 := by
    simpa only [planeWedge] using hwedge
  have hzero : target 0 = 0 := by
    have hproduct : (first 0 * second 1 - first 1 * second 0) * target 0 = 0 := by
      linear_combination second 1 * hfirstCoord - first 1 * hsecondCoord
    exact (mul_eq_zero.mp hproduct).resolve_left hwedgeCoord
  have hone : target 1 = 0 := by
    have hproduct : (first 0 * second 1 - first 1 * second 0) * target 1 = 0 := by
      linear_combination first 0 * hsecondCoord - second 0 * hfirstCoord
    exact (mul_eq_zero.mp hproduct).resolve_left hwedgeCoord
  funext coordinate
  fin_cases coordinate
  · exact hzero
  · exact hone

/-- **THE ACTIVE PAIR NULL FORCE.**  Scalar kernel data and a nonzero wedge
determine the full vector force. -/
theorem rankTwoClassPair_nullForce_eq
    (firstVec secondVec unitNull : Fin 2 → ℝ)
    (firstExcess secondExcess : ℝ)
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hfirstNorm : firstVec ⬝ᵥ firstVec = firstExcess + 1)
    (hsecondNorm : secondVec ⬝ᵥ secondVec = secondExcess + 1)
    (hpairingSq : (firstVec ⬝ᵥ secondVec) ^ 2 = firstExcess * secondExcess)
    (hunitReads : (firstVec ⬝ᵥ unitNull) ^ 2
      + (secondVec ⬝ᵥ unitNull) ^ 2 = 1)
    (hkernelFirst : firstExcess * (firstVec ⬝ᵥ unitNull)
      + (firstVec ⬝ᵥ secondVec) * (secondVec ⬝ᵥ unitNull) = 0)
    (hkernelSecond : (firstVec ⬝ᵥ secondVec) * (firstVec ⬝ᵥ unitNull)
      + secondExcess * (secondVec ⬝ᵥ unitNull) = 0)
    (hwedge : planeWedge firstVec secondVec ≠ 0) :
    (firstVec ⬝ᵥ unitNull) • unitNull
      = (firstExcess + secondExcess)⁻¹ •
          (secondExcess • firstVec - (firstVec ⬝ᵥ secondVec) • secondVec) := by
  let firstRead := firstVec ⬝ᵥ unitNull
  let secondRead := secondVec ⬝ᵥ unitNull
  let pairing := firstVec ⬝ᵥ secondVec
  have hsumPos : 0 < firstExcess + secondExcess := add_pos hfirstExcess hsecondExcess
  have hbalance : firstExcess * firstRead ^ 2
      = secondExcess * secondRead ^ 2 := by
    linear_combination firstRead * hkernelFirst - secondRead * hkernelSecond
  have hfirstRead : (firstExcess + secondExcess) * firstRead ^ 2
      = secondExcess := by
    linear_combination hbalance + secondExcess * hunitReads
  have hproduct : (firstExcess + secondExcess) * firstRead * secondRead
      = -pairing := by
    linear_combination secondRead * hkernelFirst + firstRead * hkernelSecond
      - pairing * hunitReads
  let difference : Fin 2 → ℝ :=
    firstRead • unitNull
      - (firstExcess + secondExcess)⁻¹ •
          (secondExcess • firstVec - pairing • secondVec)
  have hdotFirst : firstVec ⬝ᵥ difference = 0 := by
    dsimp only [difference]
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hfirstNorm, pairing, firstRead]
    field_simp [ne_of_gt hsumPos]
    nlinarith [hfirstRead, hpairingSq]
  have hdotSecond : secondVec ⬝ᵥ difference = 0 := by
    dsimp only [difference]
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hsecondNorm, pairing, firstRead]
    rw [dotProduct_comm secondVec firstVec]
    field_simp [ne_of_gt hsumPos]
    nlinarith [hproduct]
  have hdiffZero := eq_zero_of_two_dotProduct_eq_zero_of_planeWedge_ne_zero
    firstVec secondVec difference hwedge hdotFirst hdotSecond
  apply sub_eq_zero.mp
  exact hdiffZero

end Gtz
