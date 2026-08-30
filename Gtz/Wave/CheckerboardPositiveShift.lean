/-
# A live two-by-two table moves into the strict interior

A strict checkerboard direction has signs `+,-,-,+`, up to global reversal.
For a nonnegative `2 x 2` table, positivity of every row and every column means
that one of the two checkerboard parity classes is already strictly positive.
A sufficiently small move toward the other parity then makes all four entries
strictly positive.

This is the convex end of the `(5,3)` positive-balance argument.  It is pure
real arithmetic and does not mention charts or designs.
-/
import Gtz.Wave.FiveThreeCrossBlockTightRows

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- Two positive coordinates survive one sufficiently small step against two
positive velocities. -/
theorem exists_pos_step_preserving_two
    {firstBase secondBase firstVelocity secondVelocity : ℝ}
    (hfirstBase : 0 < firstBase) (hsecondBase : 0 < secondBase)
    (hfirstVelocity : 0 < firstVelocity) (hsecondVelocity : 0 < secondVelocity) :
    ∃ step : ℝ, 0 < step
      ∧ 0 < firstBase - step * firstVelocity
      ∧ 0 < secondBase - step * secondVelocity := by
  let firstCap := firstBase / (2 * firstVelocity)
  let secondCap := secondBase / (2 * secondVelocity)
  let step := min firstCap secondCap
  have hfirstCap : 0 < firstCap := div_pos hfirstBase (mul_pos zero_lt_two hfirstVelocity)
  have hsecondCap : 0 < secondCap := div_pos hsecondBase (mul_pos zero_lt_two hsecondVelocity)
  have hstep : 0 < step := lt_min hfirstCap hsecondCap
  have hstepFirst : step ≤ firstCap := min_le_left _ _
  have hstepSecond : step ≤ secondCap := min_le_right _ _
  have hfirstBound : 2 * step * firstVelocity ≤ firstBase := by
    have := (le_div_iff₀ (mul_pos zero_lt_two hfirstVelocity)).mp hstepFirst
    nlinarith
  have hsecondBound : 2 * step * secondVelocity ≤ secondBase := by
    have := (le_div_iff₀ (mul_pos zero_lt_two hsecondVelocity)).mp hstepSecond
    nlinarith
  exact ⟨step, hstep, by nlinarith, by nlinarith⟩

/-- Live rows and columns force one checkerboard parity class to be positive. -/
theorem checkerboard_parity_positive_of_live
    {northwest northeast southwest southeast : ℝ}
    (hrowNorth : 0 < northwest ∨ 0 < northeast)
    (hrowSouth : 0 < southwest ∨ 0 < southeast)
    (hcolWest : 0 < northwest ∨ 0 < southwest)
    (hcolEast : 0 < northeast ∨ 0 < southeast) :
    (0 < northwest ∧ 0 < southeast) ∨ (0 < northeast ∧ 0 < southwest) := by
  by_cases hnorthwest : 0 < northwest
  · by_cases hsoutheast : 0 < southeast
    · exact Or.inl ⟨hnorthwest, hsoutheast⟩
    · exact Or.inr ⟨hcolEast.resolve_right hsoutheast,
        hrowSouth.resolve_right hsoutheast⟩
  · exact Or.inr ⟨hrowNorth.resolve_left hnorthwest,
      hcolWest.resolve_left hnorthwest⟩

/-- **A LIVE NONNEGATIVE `2 x 2` TABLE ENTERS THE STRICT INTERIOR ALONG A
STRICT CHECKERBOARD DIRECTION.** -/
theorem exists_strictlyPositive_shift_of_checkerboard
    {northwest northeast southwest southeast : ℝ}
    {dNW dNE dSW dSE : ℝ}
    (hnw : 0 ≤ northwest) (hne : 0 ≤ northeast)
    (hsw : 0 ≤ southwest) (hse : 0 ≤ southeast)
    (hrowNorth : 0 < northwest ∨ 0 < northeast)
    (hrowSouth : 0 < southwest ∨ 0 < southeast)
    (hcolWest : 0 < northwest ∨ 0 < southwest)
    (hcolEast : 0 < northeast ∨ 0 < southeast)
    (hrowSign : dNW * dNE < 0)
    (hcolSign : dNW * dSW < 0)
    (hfarSign : 0 < dNW * dSE) :
    ∃ shift : ℝ,
      0 < northwest + shift * dNW
        ∧ 0 < northeast + shift * dNE
        ∧ 0 < southwest + shift * dSW
        ∧ 0 < southeast + shift * dSE := by
  have hdNW : dNW ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hrowSign
    linarith
  have hparity := checkerboard_parity_positive_of_live
    hrowNorth hrowSouth hcolWest hcolEast
  rcases lt_or_gt_of_ne hdNW with hdNWneg | hdNWpos
  · have hdNEpos : 0 < dNE := by
      rcases (mul_neg_iff.mp hrowSign) with hcase | hcase
      · linarith
      · exact hcase.2
    have hdSWpos : 0 < dSW := by
      rcases (mul_neg_iff.mp hcolSign) with hcase | hcase
      · linarith
      · exact hcase.2
    have hdSEneg : dSE < 0 := by
      rcases (mul_pos_iff.mp hfarSign) with hcase | hcase
      · linarith
      · exact hcase.2
    rcases hparity with hdiagPos | hoffPos
    · rcases hdiagPos with ⟨hnwPos, hsePos⟩
      obtain ⟨step, hstep, hnwKeep, hseKeep⟩ :=
        exists_pos_step_preserving_two hnwPos hsePos
          (neg_pos.mpr hdNWneg) (neg_pos.mpr hdSEneg)
      refine ⟨step, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith [mul_pos hstep hdNEpos]
      · nlinarith [mul_pos hstep hdSWpos]
      · nlinarith
    · rcases hoffPos with ⟨hnePos, hswPos⟩
      obtain ⟨step, hstep, hneKeep, hswKeep⟩ :=
        exists_pos_step_preserving_two hnePos hswPos hdNEpos hdSWpos
      refine ⟨-step, ?_, ?_, ?_, ?_⟩
      · nlinarith [mul_pos hstep (neg_pos.mpr hdNWneg)]
      · nlinarith
      · nlinarith
      · nlinarith [mul_pos hstep (neg_pos.mpr hdSEneg)]
  · have hdNEneg : dNE < 0 := by
      rcases (mul_neg_iff.mp hrowSign) with hcase | hcase
      · exact hcase.2
      · linarith
    have hdSWneg : dSW < 0 := by
      rcases (mul_neg_iff.mp hcolSign) with hcase | hcase
      · exact hcase.2
      · linarith
    have hdSEpos : 0 < dSE := by
      rcases (mul_pos_iff.mp hfarSign) with hcase | hcase
      · exact hcase.2
      · linarith
    rcases hparity with hdiagPos | hoffPos
    · rcases hdiagPos with ⟨hnwPos, hsePos⟩
      obtain ⟨step, hstep, hnwKeep, hseKeep⟩ :=
        exists_pos_step_preserving_two hnwPos hsePos hdNWpos hdSEpos
      refine ⟨-step, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith [mul_pos hstep (neg_pos.mpr hdNEneg)]
      · nlinarith [mul_pos hstep (neg_pos.mpr hdSWneg)]
      · nlinarith
    · rcases hoffPos with ⟨hnePos, hswPos⟩
      obtain ⟨step, hstep, hneKeep, hswKeep⟩ :=
        exists_pos_step_preserving_two hnePos hswPos
          (neg_pos.mpr hdNEneg) (neg_pos.mpr hdSWneg)
      refine ⟨step, ?_, ?_, ?_, ?_⟩
      · nlinarith [mul_pos hstep hdNWpos]
      · nlinarith
      · nlinarith
      · nlinarith [mul_pos hstep hdSEpos]

end Gtz
