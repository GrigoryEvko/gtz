/-
# Endpoint reduction for a strict checkerboard multiplier shift

Orient a strict checkerboard direction so its northwest and southeast
velocities are positive and its northeast and southwest velocities are
negative.  Starting from a strictly positive `2 x 2` table, nonnegativity of
all four shifted entries cuts the shift parameter into one closed interval.

The lower endpoint kills one positive-parity entry, the upper endpoint kills
one negative-parity entry, and every affine cost is minimized at one of these
two endpoints.  This is the convex engine behind the measured five-three KKT
linear programs.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- Lower admissible checkerboard shift: the larger of the two lower bounds
from the positive-velocity parity. -/
noncomputable def checkerboardLowerShift
    (northwest southeast dNW dSE : ℝ) : ℝ :=
  max (-northwest / dNW) (-southeast / dSE)

/-- Upper admissible checkerboard shift: the smaller of the two upper bounds
from the negative-velocity parity. -/
noncomputable def checkerboardUpperShift
    (northeast southwest dNE dSW : ℝ) : ℝ :=
  min (-northeast / dNE) (-southwest / dSW)

/-- Every strict checkerboard product-sign pattern can be globally oriented
with positive northwest/southeast and negative northeast/southwest entries. -/
theorem exists_oriented_strict_checkerboard
    {cNW cNE cSW cSE : ℝ}
    (hrow : cNW * cNE < 0) (hcol : cNW * cSW < 0)
    (hfar : 0 < cNW * cSE) :
    ∃ dNW dNE dSW dSE : ℝ,
      ((dNW = cNW ∧ dNE = cNE ∧ dSW = cSW ∧ dSE = cSE)
        ∨ (dNW = -cNW ∧ dNE = -cNE ∧ dSW = -cSW ∧ dSE = -cSE))
      ∧ 0 < dNW ∧ dNE < 0 ∧ dSW < 0 ∧ 0 < dSE := by
  have hcNWNe : cNW ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hrow
    linarith
  rcases lt_or_gt_of_ne hcNWNe with hcNWNeg | hcNWPos
  · have hcNEPos : 0 < cNE := by
      nlinarith
    have hcSWPos : 0 < cSW := by
      nlinarith
    have hcSENeg : cSE < 0 := by
      nlinarith
    exact ⟨-cNW, -cNE, -cSW, -cSE, Or.inr ⟨rfl, rfl, rfl, rfl⟩,
      neg_pos.mpr hcNWNeg, neg_lt_zero.mpr hcNEPos, neg_lt_zero.mpr hcSWPos,
      neg_pos.mpr hcSENeg⟩
  · have hcNENeg : cNE < 0 := by
      nlinarith
    have hcSWNeg : cSW < 0 := by
      nlinarith
    have hcSEPos : 0 < cSE := by
      nlinarith
    exact ⟨cNW, cNE, cSW, cSE, Or.inl ⟨rfl, rfl, rfl, rfl⟩,
      hcNWPos, hcNENeg, hcSWNeg, hcSEPos⟩

/-- A positive-velocity coordinate is nonnegative exactly above its root. -/
theorem zero_le_add_shift_mul_iff_neg_div_le
    {base velocity shift : ℝ} (hvelocity : 0 < velocity) :
    0 ≤ base + shift * velocity ↔ -base / velocity ≤ shift := by
  rw [div_le_iff₀ hvelocity]
  constructor <;> intro h <;> linarith

/-- A negative-velocity coordinate is nonnegative exactly below its root. -/
theorem zero_le_add_shift_mul_iff_le_neg_div
    {base velocity shift : ℝ} (hvelocity : velocity < 0) :
    0 ≤ base + shift * velocity ↔ shift ≤ -base / velocity := by
  rw [le_div_iff_of_neg hvelocity]
  constructor <;> intro h <;> linarith

/-- The positive-velocity root is exact. -/
theorem add_neg_div_mul_self_eq_zero
    {base velocity : ℝ} (hvelocity : velocity ≠ 0) :
    base + (-base / velocity) * velocity = 0 := by
  field_simp [hvelocity]
  ring

/-- **THE EXACT CHECKERBOARD FEASIBILITY INTERVAL.** -/
theorem checkerboard_shift_nonneg_iff_mem_interval
    {northwest northeast southwest southeast : ℝ}
    {dNW dNE dSW dSE shift : ℝ}
    (hdNW : 0 < dNW) (hdNE : dNE < 0)
    (hdSW : dSW < 0) (hdSE : 0 < dSE) :
    (0 ≤ northwest + shift * dNW
      ∧ 0 ≤ northeast + shift * dNE
      ∧ 0 ≤ southwest + shift * dSW
      ∧ 0 ≤ southeast + shift * dSE)
      ↔ checkerboardLowerShift northwest southeast dNW dSE ≤ shift
        ∧ shift ≤ checkerboardUpperShift northeast southwest dNE dSW := by
  rw [zero_le_add_shift_mul_iff_neg_div_le hdNW,
    zero_le_add_shift_mul_iff_le_neg_div hdNE,
    zero_le_add_shift_mul_iff_le_neg_div hdSW,
    zero_le_add_shift_mul_iff_neg_div_le hdSE]
  simp only [checkerboardLowerShift, checkerboardUpperShift,
    max_le_iff, le_min_iff]
  tauto

/-- A positive base table places zero strictly inside its shift interval. -/
theorem checkerboard_lower_neg_and_upper_pos
    {northwest northeast southwest southeast : ℝ}
    {dNW dNE dSW dSE : ℝ}
    (hnw : 0 < northwest) (hne : 0 < northeast)
    (hsw : 0 < southwest) (hse : 0 < southeast)
    (hdNW : 0 < dNW) (hdNE : dNE < 0)
    (hdSW : dSW < 0) (hdSE : 0 < dSE) :
    checkerboardLowerShift northwest southeast dNW dSE < 0
      ∧ 0 < checkerboardUpperShift northeast southwest dNE dSW := by
  have hnwRoot : -northwest / dNW < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnw) hdNW
  have hseRoot : -southeast / dSE < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hse) hdSE
  have hneRoot : 0 < -northeast / dNE :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hne) hdNE
  have hswRoot : 0 < -southwest / dSW :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hsw) hdSW
  exact ⟨max_lt hnwRoot hseRoot, lt_min hneRoot hswRoot⟩

/-- The lower endpoint kills at least one positive-parity coordinate. -/
theorem checkerboard_lower_endpoint_zero
    {northwest southeast dNW dSE : ℝ}
    (hdNW : dNW ≠ 0) (hdSE : dSE ≠ 0) :
    northwest + checkerboardLowerShift northwest southeast dNW dSE * dNW = 0
      ∨ southeast + checkerboardLowerShift northwest southeast dNW dSE * dSE = 0 := by
  rcases le_total (-northwest / dNW) (-southeast / dSE) with hle | hle
  · right
    rw [checkerboardLowerShift, max_eq_right hle]
    exact add_neg_div_mul_self_eq_zero hdSE
  · left
    rw [checkerboardLowerShift, max_eq_left hle]
    exact add_neg_div_mul_self_eq_zero hdNW

/-- The upper endpoint kills at least one negative-parity coordinate. -/
theorem checkerboard_upper_endpoint_zero
    {northeast southwest dNE dSW : ℝ}
    (hdNE : dNE ≠ 0) (hdSW : dSW ≠ 0) :
    northeast + checkerboardUpperShift northeast southwest dNE dSW * dNE = 0
      ∨ southwest + checkerboardUpperShift northeast southwest dNE dSW * dSW = 0 := by
  rcases le_total (-northeast / dNE) (-southwest / dSW) with hle | hle
  · left
    rw [checkerboardUpperShift, min_eq_left hle]
    exact add_neg_div_mul_self_eq_zero hdNE
  · right
    rw [checkerboardUpperShift, min_eq_right hle]
    exact add_neg_div_mul_self_eq_zero hdSW

/-- Both interval endpoints are feasible nonnegative checkerboard tables. -/
theorem checkerboard_endpoints_nonneg
    {northwest northeast southwest southeast : ℝ}
    {dNW dNE dSW dSE : ℝ}
    (hnw : 0 < northwest) (hne : 0 < northeast)
    (hsw : 0 < southwest) (hse : 0 < southeast)
    (hdNW : 0 < dNW) (hdNE : dNE < 0)
    (hdSW : dSW < 0) (hdSE : 0 < dSE) :
    (0 ≤ northwest + checkerboardLowerShift northwest southeast dNW dSE * dNW
      ∧ 0 ≤ northeast + checkerboardLowerShift northwest southeast dNW dSE * dNE
      ∧ 0 ≤ southwest + checkerboardLowerShift northwest southeast dNW dSE * dSW
      ∧ 0 ≤ southeast + checkerboardLowerShift northwest southeast dNW dSE * dSE)
      ∧ (0 ≤ northwest + checkerboardUpperShift northeast southwest dNE dSW * dNW
      ∧ 0 ≤ northeast + checkerboardUpperShift northeast southwest dNE dSW * dNE
      ∧ 0 ≤ southwest + checkerboardUpperShift northeast southwest dNE dSW * dSW
      ∧ 0 ≤ southeast + checkerboardUpperShift northeast southwest dNE dSW * dSE) := by
  obtain ⟨hlowerNeg, hupperPos⟩ := checkerboard_lower_neg_and_upper_pos
    hnw hne hsw hse hdNW hdNE hdSW hdSE
  have hzeroFeasible : checkerboardLowerShift northwest southeast dNW dSE ≤ 0
      ∧ 0 ≤ checkerboardUpperShift northeast southwest dNE dSW :=
    ⟨hlowerNeg.le, hupperPos.le⟩
  have hlowerBounds : checkerboardLowerShift northwest southeast dNW dSE
      ≤ checkerboardUpperShift northeast southwest dNE dSW :=
    hzeroFeasible.1.trans hzeroFeasible.2
  constructor
  · exact (checkerboard_shift_nonneg_iff_mem_interval hdNW hdNE hdSW hdSE).mpr
      ⟨le_rfl, hlowerBounds⟩
  · exact (checkerboard_shift_nonneg_iff_mem_interval hdNW hdNE hdSW hdSE).mpr
      ⟨hlowerBounds, le_rfl⟩

/-- **EVERY AFFINE COST ON AN INTERVAL IS AT LEAST ONE ENDPOINT COST.** -/
theorem min_affine_endpoint_le
    {lower shift upper baseCost velocityCost : ℝ}
    (hlower : lower ≤ shift) (hupper : shift ≤ upper) :
    min (baseCost + lower * velocityCost)
        (baseCost + upper * velocityCost)
      ≤ baseCost + shift * velocityCost := by
  rcases le_total 0 velocityCost with hvelocity | hvelocity
  · have hmul := mul_le_mul_of_nonneg_right hlower hvelocity
    exact (min_le_left _ _).trans (by linarith)
  · have hmul := mul_le_mul_of_nonpos_right hupper hvelocity
    exact (min_le_right _ _).trans (by linarith)

end Gtz
