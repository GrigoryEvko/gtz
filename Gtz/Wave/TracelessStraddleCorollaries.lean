/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.KOneStraddle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The traceless straddle at cardinality five and at cardinality four

`Gtz.traceless_quadric_straddle` takes an ARBITRARY label set `inside`.  The `K1`
tower reads it at cardinality three (`Gtz.kOne_straddle`) and the cross axis reads
it at cardinality two (`Gtz.crossAxis_straddle`).  The other cardinalities were
never read.  Two of them carry content.

## Cardinality five is a rigidity theorem

At `inside.card = 5` the complement is a single atom, and that atom must read the
form both strictly positive and strictly negative.  The hypotheses are therefore
contradictory:

  NO NONZERO TRACELESS SYMMETRIC FORM ANNIHILATES FIVE ATOMS OF A PRIMITIVE
  `(6,3)` TIE.

This is new.  `Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie` bars a form
on all SIX atoms inside the six-dimensional `Sym_3(ℝ)`.  The statement here bars
a TRACELESS form on FIVE, and the traceless forms are a five-dimensional space.

## Cardinality four is a sign law

At `inside.card = 4` the complement is a pair, and the straddle pins BOTH of its
atoms: their two readings are nonzero and carry opposite signs, so their product
is strictly negative.  There are fifteen four-subsets of `Fin 6`.

## The field

Both laws consume the off-conic clause.  `Gtz.traceless_quadric_straddle` closes
its escape branch with `Gtz.sixThree_not_isTie_of_isPrimitiveDesign_of_commonQuadric`,
whose realness is the count `6 = dim Sym_3(ℝ)` against `dim Herm_3(ℂ) = 9`.  Over
the complex numbers a common quadric always exists and both laws fail.  A version
of either law that survived complexification would be wrong.
-/

namespace Gtz

open Matrix Finset

/-! ## Part 1 — cardinality five -/

/-- **NO TRACELESS CONIC RUNS THROUGH FIVE ATOMS OF A PRIMITIVE TIE.**  The
complement of a five-set is a single atom, and the straddle asks that atom to
read the form on both sides of zero at once. -/
theorem not_traceless_quadric_through_five (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (inside : Finset (Fin 6))
    (hcard : inside.card = 5)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form) (hne : form ≠ 0)
    (htrace : Matrix.trace form = 0)
    (hinside : ∀ c ∈ inside, D.atom c ⬝ᵥ (form *ᵥ D.atom c) = 0) :
    False := by
  classical
  obtain ⟨⟨high, hhighMem, hhigh⟩, ⟨low, hlowMem, hlow⟩⟩ :=
    traceless_quadric_straddle D hprimitive htie inside hsym hne htrace hinside
  have hcompl : (insideᶜ : Finset (Fin 6)).card = 1 := by
    rw [Finset.card_compl, hcard]
    rfl
  obtain ⟨only, honly⟩ := Finset.card_eq_one.mp hcompl
  rw [honly, Finset.mem_singleton] at hhighMem hlowMem
  subst hhighMem
  rw [hlowMem] at hlow
  linarith

/-- **AT MOST FOUR ATOMS OF A PRIMITIVE TIE ANNIHILATE A TRACELESS CONIC.**  The
cardinality reading of the rigidity, and the shape a consumer wants. -/
theorem card_tracelessAnnihilator_le_four (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form) (hne : form ≠ 0)
    (htrace : Matrix.trace form = 0) :
    ((Finset.univ : Finset (Fin 6)).filter
      (fun c => D.atom c ⬝ᵥ (form *ᵥ D.atom c) = 0)).card ≤ 4 := by
  classical
  by_contra hbig
  push Not at hbig
  obtain ⟨five, hsub, hfive⟩ :=
    Finset.exists_subset_card_eq (show 5 ≤ ((Finset.univ : Finset (Fin 6)).filter
      (fun c => D.atom c ⬝ᵥ (form *ᵥ D.atom c) = 0)).card from hbig)
  refine not_traceless_quadric_through_five D hprimitive htie five hfive hsym hne htrace
    fun c hc => ?_
  exact (Finset.mem_filter.mp (hsub hc)).2

/-! ## Part 2 — cardinality four -/

/-- **THE PAIR OUTSIDE A FOUR-SET READS A TRACELESS CONIC WITH OPPOSITE SIGNS.**
The complement of a four-set is a pair, and the straddle pins both of its atoms.
Neither reading vanishes, and the two readings have opposite signs. -/
theorem tracelessReading_mul_tracelessReading_neg (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (inside : Finset (Fin 6))
    {first second : Fin 6} (hne' : first ≠ second)
    (hcompl : (insideᶜ : Finset (Fin 6)) = {first, second})
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form) (hne : form ≠ 0)
    (htrace : Matrix.trace form = 0)
    (hinside : ∀ c ∈ inside, D.atom c ⬝ᵥ (form *ᵥ D.atom c) = 0) :
    (D.atom first ⬝ᵥ (form *ᵥ D.atom first))
      * (D.atom second ⬝ᵥ (form *ᵥ D.atom second)) < 0 := by
  classical
  obtain ⟨⟨high, hhighMem, hhigh⟩, ⟨low, hlowMem, hlow⟩⟩ :=
    traceless_quadric_straddle D hprimitive htie inside hsym hne htrace hinside
  rw [hcompl, Finset.mem_insert, Finset.mem_singleton] at hhighMem hlowMem
  rcases hhighMem with hh | hh <;> rcases hlowMem with hl | hl <;> subst hh <;> subst hl
  · linarith
  · exact mul_neg_of_pos_of_neg hhigh hlow
  · exact mul_neg_of_neg_of_pos hlow hhigh
  · linarith

/-- **THE FOUR-SET SIGN LAW.**  Every four-set of a primitive `(6,3)` tie whose
atoms annihilate a nonzero traceless conic leaves a complementary pair whose two
readings are nonzero and of opposite sign. -/
theorem exists_tracelessStraddlePair_of_card_four (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (inside : Finset (Fin 6))
    (hcard : inside.card = 4)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form) (hne : form ≠ 0)
    (htrace : Matrix.trace form = 0)
    (hinside : ∀ c ∈ inside, D.atom c ⬝ᵥ (form *ᵥ D.atom c) = 0) :
    ∃ first second : Fin 6, first ≠ second
      ∧ (insideᶜ : Finset (Fin 6)) = {first, second}
      ∧ (D.atom first ⬝ᵥ (form *ᵥ D.atom first))
        * (D.atom second ⬝ᵥ (form *ᵥ D.atom second)) < 0 := by
  classical
  have hcompl : (insideᶜ : Finset (Fin 6)).card = 2 := by
    rw [Finset.card_compl, hcard]
    rfl
  obtain ⟨first, second, hne', hpair⟩ := Finset.card_eq_two.mp hcompl
  exact ⟨first, second, hne', hpair,
    tracelessReading_mul_tracelessReading_neg D hprimitive htie inside hne' hpair
      hsym hne htrace hinside⟩

end Gtz
