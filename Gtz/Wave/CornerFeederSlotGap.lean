/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerCoweightCeiling
import Gtz.Wave.CornerScaleRegions

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The selection feeder does not reach the heavy slot region

Two landed statements look as if they compose, and they do not.  This file
proves the gap between them, so no lane spends a round on the route.

## The feeder

`Gtz.exists_inside_reading_ge` names an inside atom `a` and a probe `x` with

  `Σ_{d ∉ C} (1 - t_d) * (g_d . x)^2  ≤  (g_a . x)^2`,

from a refusal of the complement alone.  Call the left side the FLOOR.

## The region

`Gtz.two_lt_gapScale_of_heavy_slot` needs one inside label with
`4 < l_x + 3 * t_x`, and it then gives `2 < lam`.

## The gap, and why it is permanent

The floor is capped by the squared length of its own probe
(`Gtz.insideReadingFloor_le_normSq`).  The cap comes from Parseval: the same
refusal that makes the floor also puts it under the inside weighted total, and
that total is under `x . x`.  Cauchy-Schwarz turns the feeder into the leverage
bound `FLOOR ≤ l_a * (x . x)`, so the largest leverage the feeder can certify is
one (`Gtz.insideReading_leverage_bound_le_one`).

The heavy slot asks for `4 - 3 * t_a < l_a`, and every weight is under one
(`Gtz.weight_lt_one`), so the heavy slot asks for more than one.  The two
regions never meet: `Gtz.not_heavySlot_of_insideReadingFloor` shows that a floor
which certifies the heavy slot threshold is a contradiction, at EVERY design,
EVERY subset and EVERY probe.  No tie and no primitivity enter.

The feeder also adds nothing at a corner, where `1 ≤ l_a` is already free from
`Gtz.corner_one_le_leverage`.

## The fence

`Gtz.cornerFloor_obstruction` has corner weights `1/2, 0, 0` and inside
leverages `5/3, 34/25, 41/25`, so `l + 3*t` there is at most `19/6`, under four.
The heavy slot correctly does not fire at that object.  Nothing in this file
fires anywhere, so the fence is respected.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The floor is capped by the squared length of the probe -/

/-- **THE INSIDE WEIGHTED TOTAL IS UNDER THE SQUARED LENGTH.**  Parseval reads
the squared length as the weighted total over ALL labels, and every term is
nonnegative. -/
theorem sum_weight_mul_sq_le_normSq (D : WeightedDesign m 3) (C : Finset (Fin m))
    (x : Fin 3 → ℝ) :
    ∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
  classical
  rw [dotProduct_self_eq_sum_weight_mul_sq D x]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) ?_
  exact fun a _ _ => mul_nonneg (D.weight_pos a).le (sq_nonneg _)

/-- **THE CAP ON THE SELECTION FLOOR.**  At a subset whose complement refuses,
the co-weighted outside total at the refusal probe is under the squared length
of that probe. -/
theorem insideReadingFloor_le_normSq (D : WeightedDesign m 3) (C : Finset (Fin m))
    {x : Fin 3 → ℝ}
    (hsplit : ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2
      ≤ ∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ x) ^ 2) :
    ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x :=
  le_trans hsplit (sum_weight_mul_sq_le_normSq D C x)

/-- **THE FEEDER, WITH ITS CAP.**  The landed `Gtz.exists_inside_reading_ge`
again, with the extra conclusion that the floor never passes the squared length
of the probe.  Both conclusions come from the same refusal. -/
theorem exists_inside_reading_ge_capped (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hne : C.Nonempty) (hrefuse : ¬ (subsetSum D Cᶜ - 1).PosDef) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ ∃ a ∈ C,
      (∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ (D.atom a ⬝ᵥ x) ^ 2)
        ∧ ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
  classical
  rw [posDef_subsetSum_sub_one_iff_excessSplit] at hrefuse
  push Not at hrefuse
  obtain ⟨x, hx, hle⟩ := hrefuse
  rw [compl_compl] at hle
  obtain ⟨aStar, haStar, hmax⟩ :=
    C.exists_max_image (fun a => (D.atom a ⬝ᵥ x) ^ 2) hne
  refine ⟨x, hx, aStar, haStar, ?_, insideReadingFloor_le_normSq D C hle⟩
  have hbound : ∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ x) ^ 2
      ≤ (∑ a ∈ C, D.weight a) * (D.atom aStar ⬝ᵥ x) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (hmax a ha) (D.weight_pos a).le
  have hmass : ∑ a ∈ C, D.weight a ≤ 1 := by
    have htot := sum_weight_add_compl D C
    have hnn : 0 ≤ ∑ d ∈ Cᶜ, D.weight d :=
      Finset.sum_nonneg fun d _ => (D.weight_pos d).le
    linarith
  have hsq : (0 : ℝ) ≤ (D.atom aStar ⬝ᵥ x) ^ 2 := sq_nonneg _
  nlinarith [hle, hbound, hmass, hsq]

/-! ## 2. What the feeder gives as a leverage bound -/

/-- **THE FEEDER AS A LEVERAGE BOUND.**  Cauchy-Schwarz turns the reading of the
named atom into its leverage against the squared length of the probe. -/
theorem insideReading_leverage_floor (D : WeightedDesign m 3) (C : Finset (Fin m))
    {x : Fin 3 → ℝ} {a : Fin m}
    (hfeed : ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ (D.atom a ⬝ᵥ x) ^ 2) :
    ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2
      ≤ leverageOf (D.atom a) * (x ⬝ᵥ x) := by
  have hcs := dotProduct_sq_le_mul (D.atom a) x
  rw [← leverageOf_eq_dotProduct_self] at hcs
  linarith

/-- **THE FEEDER NEVER CERTIFIES A LEVERAGE ABOVE ONE.**  A number that the floor
puts under a leverage, against the squared length of the probe, is at most one.
The cap is the whole reason. -/
theorem insideReading_leverage_bound_le_one (D : WeightedDesign m 3) (C : Finset (Fin m))
    {x : Fin 3 → ℝ} (hx : x ≠ 0) {bound : ℝ}
    (hcap : ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x)
    (hbound : bound * (x ⬝ᵥ x) ≤ ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2) :
    bound ≤ 1 := by
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  have hstep : bound * (x ⬝ᵥ x) ≤ 1 * (x ⬝ᵥ x) := by linarith
  exact le_of_mul_le_mul_right (by linarith) hpos

/-! ## 3. The heavy slot asks for more than one -/

/-- **THE HEAVY SLOT THRESHOLD IS ABOVE ONE.**  Every weight of a design with at
least two atoms is under one, so `4 - 3*t_a` is above one. -/
theorem one_lt_heavySlot_threshold (D : WeightedDesign m 3) (hm : 2 ≤ m) (a : Fin m) :
    1 < 4 - 3 * D.weight a := by
  have hw := weight_lt_one D hm a
  linarith

/-! ## 4. The two never meet -/

/-- **THE FEEDER AND THE HEAVY SLOT DO NOT COMPOSE.**  A selection floor that
certifies the heavy slot threshold is a contradiction.  The floor is capped by
the squared length of its probe, and the threshold is strictly above that same
squared length.  No tie, no primitivity, no corner and no size enter beyond two
atoms.

This is a NEGATIVE result.  It says that the route
`Gtz.exists_inside_reading_ge` into `Gtz.two_lt_gapScale_of_heavy_slot` is
closed, and that a lane must not state the composition, because its antecedent
is unsatisfiable. -/
theorem not_heavySlot_of_insideReadingFloor (D : WeightedDesign m 3) (hm : 2 ≤ m)
    (C : Finset (Fin m)) {x : Fin 3 → ℝ} (hx : x ≠ 0) {a : Fin m}
    (hcap : ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x)
    (hfire : (4 - 3 * D.weight a) * (x ⬝ᵥ x)
      ≤ ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2) : False := by
  have hthr := one_lt_heavySlot_threshold D hm a
  have hbound := insideReading_leverage_bound_le_one D C hx hcap hfire
  linarith

/-- **THE SAME STATEMENT AT THE REFUSAL ITSELF.**  From the complement refusal
alone, the capped feeder gives a probe and an inside atom, and the heavy slot
threshold stays out of reach at that probe. -/
theorem exists_inside_reading_ge_not_heavySlot (D : WeightedDesign m 3) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (hne : C.Nonempty) (hrefuse : ¬ (subsetSum D Cᶜ - 1).PosDef) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ ∃ a ∈ C,
      (∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ (D.atom a ⬝ᵥ x) ^ 2)
        ∧ ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2
            < (4 - 3 * D.weight a) * (x ⬝ᵥ x) := by
  obtain ⟨x, hx, a, ha, hfeed, hcap⟩ := exists_inside_reading_ge_capped D C hne hrefuse
  refine ⟨x, hx, a, ha, hfeed, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  exact not_heavySlot_of_insideReadingFloor D hm C hx hcap hcon

/-- **AT A CORNER THE FEEDER ADDS NOTHING TO THE LEVERAGE.**  The landed
`Gtz.corner_one_le_leverage` already gives `1 ≤ l_a` with no probe, and the
feeder's own bound is at most one. -/
theorem insideReading_leverage_bound_le_corner_leverage (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a : Fin m} (ha : a ∈ C)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) {bound : ℝ}
    (hcap : ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x)
    (hbound : bound * (x ⬝ᵥ x) ≤ ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2) :
    bound ≤ leverageOf (D.atom a) := by
  have hone := corner_one_le_leverage D C hcard hlam hunit hgap ha
  have hle := insideReading_leverage_bound_le_one D C hx hcap hbound
  linarith

end Gtz

