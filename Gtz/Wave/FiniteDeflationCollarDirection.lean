/-
# Eliminating the direction variable in the finite-deflation collar

After the sign-selected collapsing-class label is chosen, each cleared collar
residue has the form

```
  affine(Q) + cross * sqrt (Q * (1-Q)),    cross >= 0,
```

where `Q` is the squared vertical component of the inserted direction.  The
semicircle term is concave.  This module proves the two exact chord bounds
needed by the collar split:

* on `B <= Q <= 1`, compare with the chord from `B` to `1`;
* on `0 <= Q <= B`, compare with the chord from `0` to `B`.

Consequently positivity throughout either interval reduces to positivity at
its two endpoints.  The continuous direction variable is removed; the shared
nontrivial residue is the single endpoint `Q = B`.
-/
import Gtz.Wave.FiniteDeflationZeroClassCollar

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

noncomputable def collarSemicircle (energy : ℝ) : ℝ :=
  Real.sqrt (energy * (1 - energy))

/-- The semicircle lies above its chord from `boundary` to `1`. -/
theorem collarSemicircle_chord_to_one
    {boundary energy : ℝ}
    (hboundaryNonneg : 0 ≤ boundary) (hboundaryLt : boundary < 1)
    (hboundaryEnergy : boundary ≤ energy) (henergyLe : energy ≤ 1) :
    ((1 - energy) / (1 - boundary)) * collarSemicircle boundary
      ≤ collarSemicircle energy := by
  have hboundarySlack : 0 < 1 - boundary := by linarith
  have henergySlack : 0 ≤ 1 - energy := by linarith
  have hlambda : 0 ≤ (1 - energy) / (1 - boundary) :=
    div_nonneg henergySlack hboundarySlack.le
  have hboundaryRadicand : 0 ≤ boundary * (1 - boundary) :=
    mul_nonneg hboundaryNonneg hboundarySlack.le
  have henergyNonneg : 0 ≤ energy := le_trans hboundaryNonneg hboundaryEnergy
  have henergyRadicand : 0 ≤ energy * (1 - energy) :=
    mul_nonneg henergyNonneg henergySlack
  rw [collarSemicircle, collarSemicircle]
  have hleftNonneg : 0 ≤ ((1 - energy) / (1 - boundary))
      * Real.sqrt (boundary * (1 - boundary)) :=
    mul_nonneg hlambda (Real.sqrt_nonneg _)
  apply (Real.le_sqrt hleftNonneg henergyRadicand).2
  have hid :
      energy * (1 - energy)
          - (((1 - energy) / (1 - boundary))
              * Real.sqrt (boundary * (1 - boundary))) ^ 2
        = ((1 - energy) * (energy - boundary)) / (1 - boundary) := by
    rw [mul_pow, Real.sq_sqrt hboundaryRadicand]
    field_simp [hboundarySlack.ne']
    ring
  rw [← sub_nonneg]
  rw [hid]
  exact div_nonneg (mul_nonneg henergySlack (by linarith)) hboundarySlack.le

/-- The semicircle lies above its chord from `0` to `boundary`. -/
theorem collarSemicircle_chord_from_zero
    {boundary energy : ℝ}
    (hboundaryPos : 0 < boundary) (hboundaryLe : boundary ≤ 1)
    (henergyNonneg : 0 ≤ energy) (henergyBoundary : energy ≤ boundary) :
    (energy / boundary) * collarSemicircle boundary
      ≤ collarSemicircle energy := by
  have hboundarySlack : 0 ≤ 1 - boundary := by linarith
  have hmu : 0 ≤ energy / boundary := div_nonneg henergyNonneg hboundaryPos.le
  have hboundaryRadicand : 0 ≤ boundary * (1 - boundary) :=
    mul_nonneg hboundaryPos.le hboundarySlack
  have henergyLe : energy ≤ 1 := le_trans henergyBoundary hboundaryLe
  have henergySlack : 0 ≤ 1 - energy := by linarith
  have henergyRadicand : 0 ≤ energy * (1 - energy) :=
    mul_nonneg henergyNonneg henergySlack
  rw [collarSemicircle, collarSemicircle]
  have hleftNonneg : 0 ≤ (energy / boundary)
      * Real.sqrt (boundary * (1 - boundary)) :=
    mul_nonneg hmu (Real.sqrt_nonneg _)
  apply (Real.le_sqrt hleftNonneg henergyRadicand).2
  have hid :
      energy * (1 - energy)
          - ((energy / boundary)
              * Real.sqrt (boundary * (1 - boundary))) ^ 2
        = (energy * (boundary - energy)) / boundary := by
    rw [mul_pow, Real.sq_sqrt hboundaryRadicand]
    field_simp [hboundaryPos.ne']
    ring
  rw [← sub_nonneg]
  rw [hid]
  exact div_nonneg (mul_nonneg henergyNonneg (by linarith)) hboundaryPos.le

private theorem positive_convex_combo
    {weight leftValue rightValue : ℝ}
    (hweightNonneg : 0 ≤ weight) (hweightLe : weight ≤ 1)
    (hleft : 0 < leftValue) (hright : 0 < rightValue) :
    0 < weight * leftValue + (1 - weight) * rightValue := by
  by_cases hweightOne : weight = 1
  · rw [hweightOne]
    simpa using hleft
  · have hrightWeight : 0 < 1 - weight := sub_pos.mpr
      (lt_of_le_of_ne hweightLe hweightOne)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hweightNonneg hleft.le) (mul_pos hrightWeight hright)

/-- Positivity on `[boundary,1]` follows from the two endpoint values for an
affine function plus a nonnegative semicircle coefficient. -/
theorem affine_add_semicircle_pos_on_to_one
    {boundary energy baseBoundary baseOne cross : ℝ}
    (hboundaryNonneg : 0 ≤ boundary) (hboundaryLt : boundary < 1)
    (hboundaryEnergy : boundary ≤ energy) (henergyLe : energy ≤ 1)
    (hcross : 0 ≤ cross)
    (hatBoundary : 0 < baseBoundary + cross * collarSemicircle boundary)
    (hatOne : 0 < baseOne) :
    0 < ((1 - energy) / (1 - boundary)) * baseBoundary
        + (1 - (1 - energy) / (1 - boundary)) * baseOne
        + cross * collarSemicircle energy := by
  let weight := (1 - energy) / (1 - boundary)
  have hboundarySlack : 0 < 1 - boundary := by linarith
  have henergySlack : 0 ≤ 1 - energy := by linarith
  have hweightNonneg : 0 ≤ weight := div_nonneg henergySlack hboundarySlack.le
  have hweightLe : weight ≤ 1 := by
    dsimp only [weight]
    rw [div_le_one₀ hboundarySlack]
    linarith
  have hcombo := positive_convex_combo hweightNonneg hweightLe hatBoundary hatOne
  have hchord := collarSemicircle_chord_to_one
    hboundaryNonneg hboundaryLt hboundaryEnergy henergyLe
  have hcrossChord :
      cross * (weight * collarSemicircle boundary)
        ≤ cross * collarSemicircle energy := by
    exact mul_le_mul_of_nonneg_left (by simpa [weight] using hchord) hcross
  dsimp only [weight] at hcombo ⊢
  nlinarith

/-- Positivity on `[0,boundary]` follows from the two endpoint values. -/
theorem affine_add_semicircle_pos_on_from_zero
    {boundary energy baseZero baseBoundary cross : ℝ}
    (hboundaryPos : 0 < boundary) (hboundaryLe : boundary ≤ 1)
    (henergyNonneg : 0 ≤ energy) (henergyBoundary : energy ≤ boundary)
    (hcross : 0 ≤ cross)
    (hatZero : 0 < baseZero)
    (hatBoundary : 0 < baseBoundary + cross * collarSemicircle boundary) :
    0 < (1 - energy / boundary) * baseZero
        + (energy / boundary) * baseBoundary
        + cross * collarSemicircle energy := by
  let weight := energy / boundary
  have hweightNonneg : 0 ≤ weight := div_nonneg henergyNonneg hboundaryPos.le
  have hweightLe : weight ≤ 1 := by
    dsimp only [weight]
    rw [div_le_one₀ hboundaryPos]
    exact henergyBoundary
  have hcombo := positive_convex_combo hweightNonneg hweightLe
    hatBoundary hatZero
  have hchord := collarSemicircle_chord_from_zero
    hboundaryPos hboundaryLe henergyNonneg henergyBoundary
  have hcrossChord :
      cross * (weight * collarSemicircle boundary)
        ≤ cross * collarSemicircle energy := by
    exact mul_le_mul_of_nonneg_left (by simpa [weight] using hchord) hcross
  dsimp only [weight] at hcombo ⊢
  nlinarith

end Gtz
