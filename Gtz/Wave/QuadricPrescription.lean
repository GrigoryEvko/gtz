/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Quantitative.RankTwoRealnessCount
import Gtz.Design.LineFreeConicBridge
import Gtz.Wave.TieStratumClassification

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# Six off-conic atoms prescribe every quadric reading

`Gtz.exists_traceless_quadric_through_four` counts five against four and finds a
form in the kernel.  This module counts six against six and finds the opposite
conclusion: the reading map is a bijection, so every prescription of six values
is met by exactly one symmetric form.

The count is the same coincidence that carries the realness of the cell.  The
symmetric forms of rank three are six-dimensional by
`Gtz.two_mul_finrank_symmetricSubmodule`, the atoms are six, and
`Gtz.HasNoCommonQuadric` says the reading map has trivial kernel.  Injective and
surjective then agree.

`Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie` discharges the hypothesis
at a primitive tie, so the prescription is available exactly on the stratum the
hinge lives on.  Over the complex numbers the count fails, because the Hermitian
forms of rank three have real dimension nine, so nothing here transports.

This is the injectivity half of the corner isolating functional.  The remaining
half converts a prescribed form back through the dual basis of the outside
moment, and it is not in this module.
-/

namespace Gtz

open Matrix Finset

/-- The reading of a symmetric form at six fixed vectors. -/
noncomputable def quadReadingSix (atoms : Fin 6 → (Fin 3 → ℝ)) :
    symmetricSubmodule 3 →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun form := fun index => atoms index ⬝ᵥ ((form : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ atoms index)
  map_add' := by
    intro leftForm rightForm
    funext index
    simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' := by
    intro scale form
    funext index
    simp [Matrix.smul_mulVec, dotProduct_smul]

/-- The symmetric forms of rank three are six-dimensional. -/
theorem finrank_symmetricSubmodule_atRankThree :
    Module.finrank ℝ (symmetricSubmodule 3) = 6 := by
  have h := two_mul_finrank_symmetricSubmodule 3
  omega

/-- **OFF-CONIC MAKES THE READING MAP INJECTIVE.**  Its kernel is exactly a common
quadric. -/
theorem injective_quadReadingSix_of_hasNoCommonQuadric (atoms : Fin 6 → (Fin 3 → ℝ))
    (hquad : HasNoCommonQuadric atoms) : Function.Injective (quadReadingSix atoms) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro form hmem
  have hsymm : (form : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = (form : Matrix (Fin 3) (Fin 3) ℝ) :=
    (mem_symmetricSubmodule_iff 3 _).mp form.2
  have hreads : ∀ index : Fin 6,
      atoms index ⬝ᵥ ((form : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ atoms index) = 0 := by
    intro index
    have hker : quadReadingSix atoms form = 0 := hmem
    have happly := congrFun hker index
    simpa [quadReadingSix] using happly
  exact Subtype.ext (hquad _ hsymm hreads)

/-- **SIX OFF-CONIC ATOMS PRESCRIBE EVERY READING.**  Injective on a six-dimensional
source into a six-dimensional target is surjective. -/
theorem surjective_quadReadingSix_of_hasNoCommonQuadric (atoms : Fin 6 → (Fin 3 → ℝ))
    (hquad : HasNoCommonQuadric atoms) : Function.Surjective (quadReadingSix atoms) := by
  have hdim : Module.finrank ℝ (symmetricSubmodule 3) = Module.finrank ℝ (Fin 6 → ℝ) := by
    rw [finrank_symmetricSubmodule_atRankThree, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (injective_quadReadingSix_of_hasNoCommonQuadric atoms hquad)

/-- **THE PRESCRIPTION, IN MATRIX VOCABULARY.**  Every target of six values is the
reading of exactly one symmetric form. -/
theorem exists_quadric_with_prescribed_readings (atoms : Fin 6 → (Fin 3 → ℝ))
    (hquad : HasNoCommonQuadric atoms) (target : Fin 6 → ℝ) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℝ, formᵀ = form
      ∧ ∀ index : Fin 6, atoms index ⬝ᵥ (form *ᵥ atoms index) = target index := by
  obtain ⟨form, hform⟩ := surjective_quadReadingSix_of_hasNoCommonQuadric atoms hquad target
  refine ⟨(form : Matrix (Fin 3) (Fin 3) ℝ), (mem_symmetricSubmodule_iff 3 _).mp form.2, ?_⟩
  intro index
  have happly := congrFun hform index
  simpa [quadReadingSix] using happly

/-- The prescription at a primitive tie, with the hypothesis discharged.

This is the shape the corner isolating functional consumes: prescribe zero at the
three outside atoms and a standard basis vector at the three inside ones. -/
theorem exists_quadric_with_prescribed_readings_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (target : Fin 6 → ℝ) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℝ, formᵀ = form
      ∧ ∀ index : Fin 6, D.atom index ⬝ᵥ (form *ᵥ D.atom index) = target index :=
  exists_quadric_with_prescribed_readings D.atom
    (hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie D hprimitive htie) target

/-- **THE PRESCRIBING FORM IS UNIQUE.**  Two symmetric forms with the same six
readings agree. -/
theorem eq_of_forall_quadReading_eq (atoms : Fin 6 → (Fin 3 → ℝ))
    (hquad : HasNoCommonQuadric atoms)
    {leftForm rightForm : Matrix (Fin 3) (Fin 3) ℝ}
    (hleft : leftFormᵀ = leftForm) (hright : rightFormᵀ = rightForm)
    (hreads : ∀ index : Fin 6,
      atoms index ⬝ᵥ (leftForm *ᵥ atoms index)
        = atoms index ⬝ᵥ (rightForm *ᵥ atoms index)) :
    leftForm = rightForm := by
  have hdiff : (leftForm - rightForm)ᵀ = leftForm - rightForm := by
    rw [Matrix.transpose_sub, hleft, hright]
  have hzero : ∀ index : Fin 6,
      atoms index ⬝ᵥ ((leftForm - rightForm) *ᵥ atoms index) = 0 := by
    intro index
    rw [Matrix.sub_mulVec, dotProduct_sub, hreads index, sub_self]
  have := hquad _ hdiff hzero
  linear_combination (norm := module) this

end Gtz
