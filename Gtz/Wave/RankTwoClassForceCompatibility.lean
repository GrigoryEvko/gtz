/-
# Compatibility of the three rank-two class forces

This module assembles the excess-coordinate identities behind the spike KKT
normalizer.  If `e_i = l_i - 1` and `T_i` are the three class totals, then

```
  (2 e_i + 1) T_i = 1,   sum T_i = 1
```

implies `4 e1 e2 e3 = e1 + e2 + e3 + 1`.  Rank two of the three-line Gram
then orients the three cross pairings:

```
  c12 c13 c23 = -e1 e2 e3,
  c13 c23 = -e3 c12                         (cyclically).
```

Those identities are precisely the factors in the three cross-symmetry
defects of the multiplier-weighted class forces.
-/
import Gtz.Wave.RankTwoClassPairForce

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The sum of the three class weights, after using the class leverage laws,
is the cubic excess relation. -/
theorem rankTwoClass_excess_relation
    {firstWeight secondWeight thirdWeight firstExcess secondExcess thirdExcess : ℝ}
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hthirdExcess : 0 < thirdExcess)
    (hfirstClass : (2 * firstExcess + 1) * firstWeight = 1)
    (hsecondClass : (2 * secondExcess + 1) * secondWeight = 1)
    (hthirdClass : (2 * thirdExcess + 1) * thirdWeight = 1)
    (hweightSum : firstWeight + secondWeight + thirdWeight = 1) :
    4 * firstExcess * secondExcess * thirdExcess
      = firstExcess + secondExcess + thirdExcess + 1 := by
  have hfirstDenom : 0 < 2 * firstExcess + 1 := by linarith
  have hsecondDenom : 0 < 2 * secondExcess + 1 := by linarith
  have hthirdDenom : 0 < 2 * thirdExcess + 1 := by linarith
  have hfirstWeight : firstWeight = 1 / (2 * firstExcess + 1) := by
    rw [eq_div_iff (ne_of_gt hfirstDenom)]
    nlinarith [hfirstClass]
  have hsecondWeight : secondWeight = 1 / (2 * secondExcess + 1) := by
    rw [eq_div_iff (ne_of_gt hsecondDenom)]
    nlinarith [hsecondClass]
  have hthirdWeight : thirdWeight = 1 / (2 * thirdExcess + 1) := by
    rw [eq_div_iff (ne_of_gt hthirdDenom)]
    nlinarith [hthirdClass]
  rw [hfirstWeight, hsecondWeight, hthirdWeight] at hweightSum
  field_simp [ne_of_gt hfirstDenom, ne_of_gt hsecondDenom,
    ne_of_gt hthirdDenom] at hweightSum
  nlinarith [hweightSum]

/-- Rank two of the three-line Gram fixes the sign of the product of its three
cross pairings. -/
theorem rankTwoClass_pairing_product
    {firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird : ℝ}
    (hexcess : 4 * firstExcess * secondExcess * thirdExcess
      = firstExcess + secondExcess + thirdExcess + 1)
    (hfirstSecondSq : pairFirstSecond ^ 2 = firstExcess * secondExcess)
    (hfirstThirdSq : pairFirstThird ^ 2 = firstExcess * thirdExcess)
    (hsecondThirdSq : pairSecondThird ^ 2 = secondExcess * thirdExcess)
    (hgramDet : (firstExcess + 1) * (secondExcess + 1) * (thirdExcess + 1)
        + 2 * pairFirstSecond * pairFirstThird * pairSecondThird
        - (firstExcess + 1) * pairSecondThird ^ 2
        - (secondExcess + 1) * pairFirstThird ^ 2
        - (thirdExcess + 1) * pairFirstSecond ^ 2 = 0) :
    pairFirstSecond * pairFirstThird * pairSecondThird
      = -(firstExcess * secondExcess * thirdExcess) := by
  rw [hfirstSecondSq, hfirstThirdSq, hsecondThirdSq] at hgramDet
  nlinarith [hexcess, hgramDet]

/-- One cyclic two-pair product, obtained by cancelling the remaining nonzero
cross pairing. -/
theorem rankTwoClass_pairing_pair_product
    {firstExcess secondExcess thirdExcess pairFirstSecond pairFirstThird
      pairSecondThird : ℝ}
    (hfirstExcess : 0 < firstExcess) (hsecondExcess : 0 < secondExcess)
    (hfirstSecondSq : pairFirstSecond ^ 2 = firstExcess * secondExcess)
    (hproduct : pairFirstSecond * pairFirstThird * pairSecondThird
      = -(firstExcess * secondExcess * thirdExcess)) :
    pairFirstThird * pairSecondThird = -(thirdExcess * pairFirstSecond) := by
  have hpairNe : pairFirstSecond ≠ 0 := by
    intro hzero
    have hpositive : 0 < firstExcess * secondExcess :=
      mul_pos hfirstExcess hsecondExcess
    have hvanish : (0 : ℝ) = firstExcess * secondExcess := by
      simpa [hzero] using hfirstSecondSq
    linarith
  have hfactor : pairFirstSecond
      * (pairFirstThird * pairSecondThird + thirdExcess * pairFirstSecond) = 0 := by
    calc
      pairFirstSecond
          * (pairFirstThird * pairSecondThird + thirdExcess * pairFirstSecond)
          = pairFirstSecond * pairFirstThird * pairSecondThird
              + thirdExcess * pairFirstSecond ^ 2 := by ring
      _ = 0 := by rw [hproduct, hfirstSecondSq]; ring
  have hsum := (mul_eq_zero.mp hfactor).resolve_left hpairNe
  linarith

/-! ## The aggregated excess-coordinate force -/

/-- The multiplier-weighted force at the first of three classes, already
cancelled by the pair denominators. -/
noncomputable def rankTwoExcessClassForce
    (firstVec secondVec thirdVec : Fin 2 → ℝ)
    (firstExcess secondExcess thirdExcess : ℝ) : Fin 2 → ℝ :=
  (1 / (2 * firstExcess * (2 * thirdExcess + 1))
      + 1 / (2 * firstExcess * (2 * secondExcess + 1))) • firstVec
    - ((firstVec ⬝ᵥ secondVec)
        / (2 * firstExcess * secondExcess * (2 * thirdExcess + 1))) • secondVec
    - ((firstVec ⬝ᵥ thirdVec)
        / (2 * firstExcess * thirdExcess * (2 * secondExcess + 1))) • thirdVec

/-- **CROSS-SYMMETRY OF TWO CLASS FORCES.**  After dividing each force by its
class weight, the two cross pairings agree.  The third-class pairing product
and the cubic excess relation are exactly the two factors that close it. -/
theorem rankTwoExcessClassForce_cross_compatibility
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
    (2 * secondExcess + 1)⁻¹
        * (secondVec ⬝ᵥ
          rankTwoExcessClassForce firstVec secondVec thirdVec
            firstExcess secondExcess thirdExcess)
      = (2 * firstExcess + 1)⁻¹
        * (firstVec ⬝ᵥ
          rankTwoExcessClassForce secondVec firstVec thirdVec
            secondExcess firstExcess thirdExcess) := by
  have hfirstNe : firstExcess ≠ 0 := ne_of_gt hfirstExcess
  have hsecondNe : secondExcess ≠ 0 := ne_of_gt hsecondExcess
  have hthirdNe : thirdExcess ≠ 0 := ne_of_gt hthirdExcess
  have hfirstLevel : 2 * firstExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  have hsecondLevel : 2 * secondExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  have hthirdLevel : 2 * thirdExcess + 1 ≠ 0 := ne_of_gt (by linarith)
  have hreplaceFirst : firstExcess * (2 * thirdExcess + 1)
        * (firstVec ⬝ᵥ thirdVec) * (secondVec ⬝ᵥ thirdVec)
      = firstExcess * (2 * thirdExcess + 1)
        * (-(thirdExcess * (firstVec ⬝ᵥ secondVec))) := by
    calc
      firstExcess * (2 * thirdExcess + 1)
          * (firstVec ⬝ᵥ thirdVec) * (secondVec ⬝ᵥ thirdVec)
          = firstExcess * (2 * thirdExcess + 1)
              * ((firstVec ⬝ᵥ thirdVec) * (secondVec ⬝ᵥ thirdVec)) := by ring
      _ = _ := by rw [hthirdPairProduct]
  have hreplaceSecond : secondExcess * (2 * thirdExcess + 1)
        * (firstVec ⬝ᵥ thirdVec) * (secondVec ⬝ᵥ thirdVec)
      = secondExcess * (2 * thirdExcess + 1)
        * (-(thirdExcess * (firstVec ⬝ᵥ secondVec))) := by
    calc
      secondExcess * (2 * thirdExcess + 1)
          * (firstVec ⬝ᵥ thirdVec) * (secondVec ⬝ᵥ thirdVec)
          = secondExcess * (2 * thirdExcess + 1)
              * ((firstVec ⬝ᵥ thirdVec) * (secondVec ⬝ᵥ thirdVec)) := by ring
      _ = _ := by rw [hthirdPairProduct]
  rw [rankTwoExcessClassForce, rankTwoExcessClassForce]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hfirstNorm,
    hsecondNorm, dotProduct_comm secondVec firstVec]
  field_simp [hfirstNe, hsecondNe, hthirdNe, hfirstLevel, hsecondLevel,
    hthirdLevel]
  rw [hreplaceFirst, hreplaceSecond]
  linear_combination
    4 * (firstVec ⬝ᵥ secondVec) * thirdExcess
      * (firstExcess - secondExcess) * hexcess

end Gtz
