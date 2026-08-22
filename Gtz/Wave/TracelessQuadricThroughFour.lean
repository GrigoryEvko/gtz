/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Quantitative.RankTwoRealnessCount
import Gtz.Wave.TracelessStraddleCorollaries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# A traceless quadric through any four points of the plane of forms

`Gtz.traceless_quadric_straddle` reads a nonzero traceless symmetric form that
annihilates part of a primitive tie, and it says the remaining atoms straddle
zero.  At four annihilated atoms the remaining pair reads with strictly opposite
signs, which is `Gtz.tracelessReading_mul_tracelessReading_neg`.

That law waits for a form.  This module supplies one, at every four vectors and
with no design in sight.  The traceless symmetric forms of rank three are a
five-dimensional real space by
`Gtz.finrank_symmetricTracelessSubmodule_atRankThree`, and four atoms impose four
linear conditions, so the reading map cannot be injective.

The consequence is that the four-set sign law becomes UNCONDITIONAL, and it
holds at each of the fifteen four-subsets of a primitive tie at once.
-/

namespace Gtz

open Matrix Finset

/-- The reading of a traceless symmetric form at four fixed vectors. -/
noncomputable def tracelessQuadReadingFour (atoms : Fin 4 → (Fin 3 → ℝ)) :
    symmetricTracelessSubmodule 3 →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun form := fun index => atoms index ⬝ᵥ ((form : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ atoms index)
  map_add' := by
    intro leftForm rightForm
    funext index
    simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' := by
    intro scale form
    funext index
    simp [Matrix.smul_mulVec, dotProduct_smul]

/-- **FOUR POINTS NEVER PIN A TRACELESS QUADRIC.**  The traceless symmetric forms
of rank three are five-dimensional, and four atoms impose four conditions.

No design and no genericity enters.  The four vectors may repeat. -/
theorem exists_traceless_quadric_through_four (atoms : Fin 4 → (Fin 3 → ℝ)) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℝ, formᵀ = form ∧ Matrix.trace form = 0
      ∧ form ≠ 0 ∧ ∀ index : Fin 4, atoms index ⬝ᵥ (form *ᵥ atoms index) = 0 := by
  classical
  have hnotInjective : ¬ Function.Injective (tracelessQuadReadingFour atoms) := by
    intro hinjective
    have hbound := LinearMap.finrank_le_finrank_of_injective hinjective
    rw [finrank_symmetricTracelessSubmodule_atRankThree, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hbound
    omega
  rw [← LinearMap.ker_eq_bot] at hnotInjective
  obtain ⟨form, hmem, hnonzero⟩ := (Submodule.ne_bot_iff _).mp hnotInjective
  obtain ⟨hsymm, htrace⟩ := (mem_symmetricTracelessSubmodule_iff 3
    (form : Matrix (Fin 3) (Fin 3) ℝ)).mp form.2
  refine ⟨(form : Matrix (Fin 3) (Fin 3) ℝ), hsymm, htrace, ?_, ?_⟩
  · intro hzero
    exact hnonzero (Subtype.ext hzero)
  · intro index
    have hker : tracelessQuadReadingFour atoms form = 0 := hmem
    have happly := congrFun hker index
    simpa [tracelessQuadReadingFour] using happly

/-- **THE FOUR-SET SIGN LAW, UNCONDITIONAL.**  At a primitive tie the two atoms
outside any four of the six read a common traceless quadric with strictly
opposite signs, and neither reads zero.

The form is supplied rather than assumed, so this holds at each of the fifteen
four-subsets at once. -/
theorem exists_tracelessReading_mul_neg_of_card_four (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (inside : Finset (Fin 6))
    (hcard : inside.card = 4) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℝ, formᵀ = form ∧ Matrix.trace form = 0 ∧ form ≠ 0
      ∧ (∀ c ∈ inside, D.atom c ⬝ᵥ (form *ᵥ D.atom c) = 0)
      ∧ (∃ d ∈ insideᶜ, 0 < D.atom d ⬝ᵥ (form *ᵥ D.atom d))
      ∧ (∃ e ∈ insideᶜ, D.atom e ⬝ᵥ (form *ᵥ D.atom e) < 0) := by
  classical
  set enumerate : {label // label ∈ inside} ≃ Fin 4 := inside.equivFinOfCardEq hcard
    with henumerate
  obtain ⟨form, hsymm, htrace, hnonzero, hreads⟩ :=
    exists_traceless_quadric_through_four
      (fun index : Fin 4 => D.atom ((enumerate.symm index : {label // label ∈ inside}) : Fin 6))
  have hinside : ∀ c ∈ inside, D.atom c ⬝ᵥ (form *ᵥ D.atom c) = 0 := by
    intro c hc
    have hread := hreads (enumerate ⟨c, hc⟩)
    rwa [Equiv.symm_apply_apply] at hread
  obtain ⟨hpos, hneg⟩ :=
    traceless_quadric_straddle D hprimitive htie inside hsymm hnonzero htrace hinside
  exact ⟨form, hsymm, htrace, hnonzero, hinside, hpos, hneg⟩

end Gtz
