/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerDeterminantKill

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The corner normalizer residual, fenced and restated

`Gtz.CornerNormalizerAxisBelowOne` (Gtz/Wave/CornerDeterminantKill.lean) carries
NO boundary hypothesis and NO primitivity hypothesis.  As written it is FALSE at
ordinary designs, and this file gives the exact reason in the kernel.

## The refutation shape

`Gtz.corner_gapScale_mul_normalizerAxisReading` proves `lam * (u . W u) = 2` at
every corner, with no tie, no primitivity and no size.  A corner of scale `lam`
in the range `0 < lam` and `lam <= 2` reads `u . W u = 2 / lam`, and that value
is at least one.  The residual asks for a value below one, so the residual fails
at that design.  `Gtz.not_cornerNormalizerAxisBelowOne_of_corner_gapScale_le_two`
is that statement.

A measurement outside the kernel found many refuters.  Approximately 53 percent
of the sampled positive-weight corner designs have a corner scale of at most two.
One refuter carries healthy weights, a minimum weight of 0.0087, atom lengths
above one, a corner scale of 1.309 and an axis reading of 1.528.  This file does
not build that design.  It proves the law that turns any such design into a
refutation.

## What is still a correct target

`Gtz.two_lt_gapScale_of_cornerNormalizerAxisBelowOne`
(Gtz/Wave/CornerDeterminantKill.lean:538) takes primitivity and the tie as
SEPARATE hypotheses, so that consumer stays correct.  Only the CONDITIONAL form
is a correct target, and `Gtz.CornerNormalizerAxisBelowOneAtBoundary` names it.
At a primitive `(6,3)` tie the corner gap scale is nonnegative
(`Gtz.corner_gapScale_nonneg_of_isTie`), so a refuter at the boundary must carry a
corner scale in the range `0 < lam` and `lam <= 2`.  The open question is if the
boundary contains such a corner.  The unconditional predicate is not the open
question.  No lane must use it as a target.
-/

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## Part 1 — the refutation law -/

/-- **THE RESIDUAL FORCES EVERY POSITIVE CORNER SCALE ABOVE TWO.**  The product
law fixes `lam * (u . W u) = 2`.  A positive scale makes the axis reading
positive, and the residual puts that reading below one. -/
theorem two_lt_corner_gapScale_of_cornerNormalizerAxisBelowOne_of_pos
    (D : WeightedDesign m 3) (hresidual : CornerNormalizerAxisBelowOne D)
    {normalizer : Matrix (Fin 3) (Fin 3) ℝ} (hnorm : IsNormalizerForm D normalizer)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hunit : u ⬝ᵥ u = 1) (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hpos : 0 < lam) : 2 < lam := by
  have hread := hresidual normalizer hnorm C hcard lam u hunit hgap
  have hprod := corner_gapScale_mul_normalizerAxisReading D hnorm C hcard hgap
  have hstep : lam * (u ⬝ᵥ (normalizer *ᵥ u)) < lam * 1 :=
    mul_lt_mul_of_pos_left hread hpos
  rw [mul_one, hprod] at hstep
  exact hstep

/-- **THE UNCONDITIONAL RESIDUAL IS REFUTED BY ONE CORNER OF SCALE AT MOST TWO.**
No tie, no primitivity and no size enter.  Every design that carries a normalizer
form and one unit corner of scale in the range `0 < lam` and `lam <= 2` refutes
the predicate. -/
theorem not_cornerNormalizerAxisBelowOne_of_corner_gapScale_le_two
    (D : WeightedDesign m 3) {normalizer : Matrix (Fin 3) (Fin 3) ℝ}
    (hnorm : IsNormalizerForm D normalizer) (C : Finset (Fin m)) (hcard : C.card = 3)
    {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hpos : 0 < lam) (hle : lam ≤ 2) : ¬ CornerNormalizerAxisBelowOne D := by
  intro hresidual
  have htwo := two_lt_corner_gapScale_of_cornerNormalizerAxisBelowOne_of_pos D hresidual
    hnorm C hcard hunit hgap hpos
  linarith

/-- **THE AXIS READING AT LEAST ONE IS THE SAME REFUTATION.**  The reading form of
the previous law, for a lane that measures the quadric and not the scale. -/
theorem not_cornerNormalizerAxisBelowOne_of_one_le_axisReading
    (D : WeightedDesign m 3) {normalizer : Matrix (Fin 3) (Fin 3) ℝ}
    (hnorm : IsNormalizerForm D normalizer) (C : Finset (Fin m)) (hcard : C.card = 3)
    {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hread : 1 ≤ u ⬝ᵥ (normalizer *ᵥ u)) : ¬ CornerNormalizerAxisBelowOne D :=
  fun hresidual => absurd (hresidual normalizer hnorm C hcard lam u hunit hgap)
    (not_lt.mpr hread)

/-! ## Part 2 — the conditional residual, which is the correct target -/

/-- **THE CORNER NORMALIZER RESIDUAL AT THE BOUNDARY.**  The conditional form of
`Gtz.CornerNormalizerAxisBelowOne`, restricted to a primitive `(6,3)` boundary
system.  This is the target of the corner lane.  The unconditional predicate is
refuted by `Gtz.not_cornerNormalizerAxisBelowOne_of_corner_gapScale_le_two`. -/
def CornerNormalizerAxisBelowOneAtBoundary (D : WeightedDesign 6 3) : Prop :=
  IsPrimitiveDesign D → IsTie D → CornerNormalizerAxisBelowOne D

/-- The conditional form is weaker than the unconditional one. -/
theorem cornerNormalizerAxisBelowOneAtBoundary_of_cornerNormalizerAxisBelowOne
    (D : WeightedDesign 6 3) (hresidual : CornerNormalizerAxisBelowOne D) :
    CornerNormalizerAxisBelowOneAtBoundary D := fun _ _ => hresidual

/-- **THE EXISTING CONSUMER ACCEPTS THE CONDITIONAL FORM.**  The landed
`Gtz.two_lt_gapScale_of_cornerNormalizerAxisBelowOne` already takes primitivity
and the tie as separate hypotheses, so the conditional residual supplies it with
no extra work. -/
theorem two_lt_gapScale_of_cornerNormalizerAxisBelowOneAtBoundary
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hresidual : CornerNormalizerAxisBelowOneAtBoundary D)
    {normalizer : Matrix (Fin 3) (Fin 3) ℝ} (hnorm : IsNormalizerForm D normalizer)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hunit : u ⬝ᵥ u = 1) (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    2 < lam :=
  two_lt_gapScale_of_cornerNormalizerAxisBelowOne D hprimitive htie
    (hresidual hprimitive htie) hnorm C hcard hunit hgap

/-- **WHAT A REFUTER AT THE BOUNDARY MUST LOOK LIKE.**  At a primitive `(6,3)`
boundary system the corner gap scale is nonnegative, and a scale of zero
contradicts the product law.  A refuter of the conditional residual carries a
corner of scale in the range `0 < lam` and `lam <= 2`.  This is the whole
remaining search space of the corner lane. -/
theorem corner_gapScale_le_two_of_not_axisBelowOne_at_boundary
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {normalizer : Matrix (Fin 3) (Fin 3) ℝ} (hnorm : IsNormalizerForm D normalizer)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hfail : ¬ u ⬝ᵥ (normalizer *ᵥ u) < 1) : 0 < lam ∧ lam ≤ 2 := by
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  have hbg : (cornerBackground D).PosDef :=
    posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  have hnonneg := corner_gapScale_nonneg_of_isTie D htie C hcompl hbg hgap
  have hprod := corner_gapScale_mul_normalizerAxisReading D hnorm C hcard hgap
  have hread : 1 ≤ u ⬝ᵥ (normalizer *ᵥ u) := not_lt.mp hfail
  have hpos : 0 < lam := by
    rcases eq_or_lt_of_le hnonneg with hzero | hpos
    · rw [← hzero, zero_mul] at hprod; norm_num at hprod
    · exact hpos
  have hstep : lam * 1 ≤ lam * (u ⬝ᵥ (normalizer *ᵥ u)) :=
    mul_le_mul_of_nonneg_left hread hpos.le
  rw [mul_one, hprod] at hstep
  exact ⟨hpos, hstep⟩

end Gtz
