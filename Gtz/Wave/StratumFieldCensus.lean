/-
# The field ledger of the `(6,3)` strata

The `(6,3)` normal form of a primitive real tie carries the clause
`Gtz.HasNoCommonQuadric` (`Gtz/Design/LineFreeConicBridge.lean`): the only
symmetric form annihilated by all six atoms is the zero form.  Over the reals
that clause is available because the six atom matrices live in `Sym 3`, whose
real dimension is `6` — exactly the number of atoms — so six of them CAN span.

Over the complex field the ambient space is `Herm 3`, of real dimension `9`, and
six matrices can never span it.  This file proves the resulting separation by a
pure dimension count, with no design hypothesis at all:

* `Gtz.exists_commonQuadric_complex_sixThree` — every six vectors in `ℂ ^ 3`
  admit a nonzero complex form that all six read at zero.
* `Gtz.exists_hermitian_commonQuadric_complex_sixThree` — the form can be taken
  Hermitian, which is the honest analogue of the real clause.
* `Gtz.not_complexHasNoCommonQuadric_sixThree` — hence the complex analogue of
  `Gtz.HasNoCommonQuadric` FAILS at every complex configuration.

The clause is therefore real-only, and the coincidence that makes it real is
`6 = Module.finrank ℝ (Sym 3)` against `6 < 9 = Module.finrank ℝ (Herm 3)`.
Any chain through `Gtz.hasNoCommonQuadric_of_stressFree` consumes realness.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace Gtz

open Matrix Module

/-- The six quadratic readings of a complex form against six complex vectors,
packaged as a `ℂ`-linear map on all three by three complex matrices. -/
noncomputable def complexQuadReading (atoms : Fin 6 → (Fin 3 → ℂ)) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun form := fun atomIndex => star (atoms atomIndex) ⬝ᵥ (form *ᵥ atoms atomIndex)
  map_add' formOne formTwo := by
    funext atomIndex
    simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' scale form := by
    funext atomIndex
    simp only [RingHom.id_apply, Matrix.smul_mulVec, dotProduct_smul, Pi.smul_apply,
      smul_eq_mul]

@[simp] theorem complexQuadReading_apply (atoms : Fin 6 → (Fin 3 → ℂ))
    (form : Matrix (Fin 3) (Fin 3) ℂ) (atomIndex : Fin 6) :
    complexQuadReading atoms form atomIndex
      = star (atoms atomIndex) ⬝ᵥ (form *ᵥ atoms atomIndex) := rfl

/-- Six is strictly less than nine: the target of the reading map is smaller than
its source. -/
theorem finrank_lt_complexQuadReading :
    finrank ℂ (Fin 6 → ℂ) < finrank ℂ (Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_matrix]
  simp

/-- **A COMMON QUADRIC ALWAYS EXISTS OVER `ℂ` AT SIZE SIX, RANK THREE.**  No
hypothesis on the vectors: the reading map goes from a nine dimensional space to
a six dimensional one, so its kernel is nonzero. -/
theorem exists_commonQuadric_complex_sixThree (atoms : Fin 6 → (Fin 3 → ℂ)) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℂ, form ≠ 0 ∧
      ∀ atomIndex, star (atoms atomIndex) ⬝ᵥ (form *ᵥ atoms atomIndex) = 0 := by
  have hker : LinearMap.ker (complexQuadReading atoms) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt finrank_lt_complexQuadReading
  obtain ⟨form, hmem, hne⟩ := (LinearMap.ker (complexQuadReading atoms)).ne_bot_iff.mp hker
  refine ⟨form, hne, fun atomIndex => ?_⟩
  have := LinearMap.mem_ker.mp hmem
  have hzero : complexQuadReading atoms form atomIndex = 0 := by rw [this]; rfl
  simpa using hzero

/-- The reading of the conjugate transpose is the conjugate of the reading. -/
theorem starDot_conjTranspose_mulVec (form : Matrix (Fin 3) (Fin 3) ℂ)
    (vector : Fin 3 → ℂ) :
    star vector ⬝ᵥ (formᴴ *ᵥ vector)
      = (starRingEnd ℂ) (star vector ⬝ᵥ (form *ᵥ vector)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    starRingEnd_apply, Fin.sum_univ_three, star_add, star_mul, star_star]
  ring

/-- **THE HERMITIAN FORM OF THE SAME FACT.**  The common quadric can be taken
Hermitian, so it is the honest analogue of the real clause. -/
theorem exists_hermitian_commonQuadric_complex_sixThree (atoms : Fin 6 → (Fin 3 → ℂ)) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℂ, form ≠ 0 ∧ form.IsHermitian ∧
      ∀ atomIndex, star (atoms atomIndex) ⬝ᵥ (form *ᵥ atoms atomIndex) = 0 := by
  obtain ⟨raw, hrawNe, hrawZero⟩ := exists_commonQuadric_complex_sixThree atoms
  have hstar : ∀ atomIndex, star (atoms atomIndex) ⬝ᵥ (rawᴴ *ᵥ atoms atomIndex) = 0 := by
    intro atomIndex
    rw [starDot_conjTranspose_mulVec, hrawZero atomIndex, map_zero]
  set formOne : Matrix (Fin 3) (Fin 3) ℂ := raw + rawᴴ with hformOne
  set formTwo : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • (raw - rawᴴ) with hformTwo
  have hreadOne : ∀ atomIndex, star (atoms atomIndex) ⬝ᵥ (formOne *ᵥ atoms atomIndex) = 0 := by
    intro atomIndex
    rw [hformOne, Matrix.add_mulVec, dotProduct_add, hrawZero, hstar, add_zero]
  have hreadTwo : ∀ atomIndex, star (atoms atomIndex) ⬝ᵥ (formTwo *ᵥ atoms atomIndex) = 0 := by
    intro atomIndex
    rw [hformTwo, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec,
      dotProduct_sub, hrawZero, hstar, sub_zero, smul_zero]
  have hhermOne : formOne.IsHermitian := by
    show formOneᴴ = formOne
    rw [hformOne, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    exact add_comm _ _
  have hhermTwo : formTwo.IsHermitian := by
    show formTwoᴴ = formTwo
    rw [hformTwo, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    simp only [Complex.star_def, Complex.conj_I]
    module
  by_cases hOne : formOne = 0
  · refine ⟨formTwo, ?_, hhermTwo, hreadTwo⟩
    intro hTwo
    apply hrawNe
    have hsum : formOne - Complex.I • formTwo = (2 : ℂ) • raw := by
      rw [hformOne, hformTwo, smul_smul, Complex.I_mul_I]
      module
    rw [hOne, hTwo, smul_zero, sub_zero] at hsum
    rcases smul_eq_zero.mp hsum.symm with htwo | hzero
    · exact absurd htwo two_ne_zero
    · exact hzero
  · exact ⟨formOne, hOne, hhermOne, hreadOne⟩

/-- The complex analogue of `Gtz.HasNoCommonQuadric`. -/
def ComplexHasNoCommonQuadric (atoms : Fin 6 → (Fin 3 → ℂ)) : Prop :=
  ∀ form : Matrix (Fin 3) (Fin 3) ℂ, form.IsHermitian →
    (∀ atomIndex, star (atoms atomIndex) ⬝ᵥ (form *ᵥ atoms atomIndex) = 0) → form = 0

/-- **THE CLAUSE IS REAL ONLY.**  The complex analogue of
`Gtz.HasNoCommonQuadric` fails at EVERY six vectors in `ℂ ^ 3`, so every chain
that passes through `Gtz.hasNoCommonQuadric_of_stressFree` consumes realness. -/
theorem not_complexHasNoCommonQuadric_sixThree (atoms : Fin 6 → (Fin 3 → ℂ)) :
    ¬ ComplexHasNoCommonQuadric atoms := by
  intro hno
  obtain ⟨form, hne, hherm, hread⟩ := exists_hermitian_commonQuadric_complex_sixThree atoms
  exact hne (hno form hherm hread)

end Gtz
