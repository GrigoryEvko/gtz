/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The producer of the corner form

`Gtz.CornerForm` is the probe-level reading of a corank-two corner: the three
inside atoms read every probe by the probe's own square plus the gap scale times
the squared axis reading.  A whole calculus rests on it.  Until this module the
tree carried no producer, so that calculus had no design-level entry.

This module supplies the entry.  `Gtz.cornerForm_of_corner` takes the corner
equation in its design vocabulary,

  `subsetSum D {x, y, z} - 1 = lam • atomMatrix u` ,

and returns `Gtz.CornerForm (D.atom x) (D.atom y) (D.atom z) u lam`.

## The proof

Move the identity across and expand the three-element atom sum.  Then read the
matrix identity at one probe.  Each of the four rank-one terms becomes a squared
pairing by `Gtz.dotProduct_atomMatrix_mulVec`, and the identity term becomes the
probe square by `Matrix.one_mulVec`.  Nothing else is necessary.  No positivity,
no tie, no weight, no unit axis.

## What arrives with the form

Every consumer of the corner form also wants the unit axis in the leverage
vocabulary.  `Gtz.leverageOf_eq_one_of_dotProduct_self_eq_one` converts the
`u ⬝ᵥ u = 1` that the corner packages carry into the `leverageOf u = 1` that the
calculus asks for.

## The subset form

Most callers hold a `Finset` of cardinality three, not three named labels.
`Gtz.exists_cornerForm_of_corner_card_three` extracts the three labels and gives
the form on them, and `Gtz.cornerForm_of_corner_mem` gives the form on three
named members of such a subset.
-/
import Gtz.Wave.CornerAxisCalculus

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The three-element atom sum -/

/-- The atom sum of a three-element subset, in matrices.  The tree carries at
least four other copies of this expansion, each in a module this one cannot
reach.  Refer to the module docstring of `Gtz.Wave.CornerFormBridge`. -/
theorem subsetSum_triple_eq_add_atomMatrix (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    subsetSum D ({x, y, z} : Finset (Fin m))
      = atomMatrix (D.atom x) + atomMatrix (D.atom y) + atomMatrix (D.atom z) := by
  classical
  rw [subsetSum, Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_insert (by simp [hyz]), Finset.sum_singleton, add_assoc]

/-! ## 2. The bridge -/

/-- **THE PRODUCER OF THE CORNER FORM.**  A three-element subset whose gap is a
multiple of one rank-one atom reads every probe by the corner form.  This is the
design-level entry to `Gtz.CornerForm` and to the axis calculus that rests on it.
No positivity, no tie, no weight, no unit axis. -/
theorem cornerForm_of_corner (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u) :
    CornerForm (D.atom x) (D.atom y) (D.atom z) u lam := by
  have hsum : atomMatrix (D.atom x) + atomMatrix (D.atom y) + atomMatrix (D.atom z)
      = 1 + lam • atomMatrix u := by
    rw [← subsetSum_triple_eq_add_atomMatrix D hxy hxz hyz, ← hgap]
    abel
  intro v
  have hread := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => v ⬝ᵥ (M *ᵥ v)) hsum
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_atomMatrix_mulVec] at hread
  linarith [hread]

/-- The unit axis, in the leverage vocabulary that the axis calculus reads. -/
theorem leverageOf_eq_one_of_dotProduct_self_eq_one {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    leverageOf u = 1 := by
  rw [leverageOf_eq_dotProduct]
  exact hu

/-! ## 3. The subset form -/

/-- **THE CORNER FORM AT A SUBSET.**  A corner given as a three-element `Finset`
carries the corner form on three labels that exhaust it. -/
theorem exists_cornerForm_of_corner_card_three (D : WeightedDesign m 3)
    {C : Finset (Fin m)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z
      ∧ C = ({x, y, z} : Finset (Fin m))
      ∧ CornerForm (D.atom x) (D.atom y) (D.atom z) u lam := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard
  subst hset
  exact ⟨x, y, z, hxy, hxz, hyz, rfl, cornerForm_of_corner D hxy hxz hyz hgap⟩

/-- **THE CORNER FORM AT THREE NAMED MEMBERS.**  Three distinct members of a
three-element corner exhaust it, so the corner form holds on them.  This is the
shape a caller wants when the three labels are already in hand. -/
theorem cornerForm_of_corner_mem (D : WeightedDesign m 3)
    {C : Finset (Fin m)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    CornerForm (D.atom x) (D.atom y) (D.atom z) u lam := by
  classical
  have hsub : ({x, y, z} : Finset (Fin m)) ⊆ C := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hcardTriple : ({x, y, z} : Finset (Fin m)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have heq : ({x, y, z} : Finset (Fin m)) = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcardTriple])
  exact cornerForm_of_corner D hxy hxz hyz (by rw [heq]; exact hgap)

end Gtz
