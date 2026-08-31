/-
# The eight exact active gaps of the explicit five-three tie section

Every canonical active triple is complementary to a pair meeting two distinct
classes of the explicit rank-two split-class tie.  That pair is an erasure in
the reduced `(3,2)` simplex tie and therefore dominates.  Sharp duality flips
it to domination by the primal triple, whose gap determinant is zero because
the primal section is a tie.
-/
import Gtz.Wave.FiveThreeSimpleMergeLimitExclusion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- A pair meeting distinct sharp classes dominates the explicit rank-two
split-class section. -/
theorem dominates_fiveThreeSharpTieSection_of_class_ne
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1)
    {first second : Fin 5}
    (hclass : fiveThreeSharpClass first ≠ fiveThreeSharpClass second) :
    Dominates (fiveThreeSharpTieSection weight hpos hsum) {first, second} := by
  let selected : Finset (Fin 5) := {first, second}
  have hlabel : first ≠ second := fun h => hclass (congrArg fiveThreeSharpClass h)
  have hinjective : Set.InjOn fiveThreeSharpClass selected := by
    intro left hleft right hright heq
    simp only [selected, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hleft hright
    rcases hleft with rfl | rfl <;> rcases hright with rfl | rfl
    · rfl
    · exact False.elim (hclass heq)
    · exact False.elim (hclass heq.symm)
    · rfl
  have hcard : (selected.image fiveThreeSharpClass).card = 2 := by
    rw [Finset.card_image_of_injOn hinjective]
    simp [selected, hlabel]
  obtain ⟨missing, himage⟩ := exists_erase_eq_of_card_eq
    (selected.image fiveThreeSharpClass) hcard
  let totals := classTotalWeight fiveThreeSharpClass weight
  let reduced := simplexTieDesign totals (by norm_num)
    (classTotalWeight_pos fiveThreeSharpClass_surjective hpos)
    (classTotalWeight_sum hsum)
  have hreducedTie : IsTie reduced :=
    simplexTieDesign_isTie totals (by norm_num)
      (classTotalWeight_pos fiveThreeSharpClass_surjective hpos)
      (classTotalWeight_sum hsum)
  have hdomReduced : Dominates reduced (selected.image fiveThreeSharpClass) := by
    rw [himage]
    exact forall_dominates_erase_of_isTie (by norm_num) reduced
      hreducedTie missing
  change Dominates
    (splitClassDesign fiveThreeSharpClass weight (by norm_num)
      fiveThreeSharpClass_surjective hpos hsum) selected
  rw [Dominates,
    subsetSum_splitClassDesign_of_injOn fiveThreeSharpClass weight
      (by norm_num) fiveThreeSharpClass_surjective hpos hsum hinjective]
  exact hdomReduced

/-- Every canonical active triple dominates the primal section. -/
theorem dominates_fiveThreePrimalTieSection_active
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) (active : Fin 8) :
    Dominates (fiveThreePrimalTieSection weight hpos hsum)
      (fiveThreeActiveTriple active) := by
  let sharp := fiveThreeSharpTieSection weight hpos hsum
  let frame := fiveThreeSharpTieSectionFrame weight hpos hsum
  have hflip (first second : Fin 5)
      (hclass : fiveThreeSharpClass first ≠ fiveThreeSharpClass second) :
      Dominates (fiveThreePrimalTieSection weight hpos hsum)
        ({first, second} : Finset (Fin 5))ᶜ := by
    have hsharp : Dominates sharp {first, second} :=
      dominates_fiveThreeSharpTieSection_of_class_ne weight hpos hsum hclass
    have hcard : ({first, second} : Finset (Fin 5)).card = 2 := by
      have hne : first ≠ second := fun h => hclass (congrArg fiveThreeSharpClass h)
      simp [hne]
    have h := (dominates_iff_dominates_naimarkSharpDesign_compl_finset
      (D := sharp) frame (by norm_num) ({first, second} : Finset (Fin 5))
      hcard).mp hsharp
    simpa only [sharp, frame, fiveThreePrimalTieSection] using h
  fin_cases active
  · have hcomp : ({2, 4} : Finset (Fin 5))ᶜ = {0, 1, 3} := by decide
    have h := hflip 2 4 (by decide)
    rw [hcomp] at h
    exact h
  · have hcomp : ({2, 3} : Finset (Fin 5))ᶜ = {0, 1, 4} := by decide
    have h := hflip 2 3 (by decide)
    rw [hcomp] at h
    exact h
  · have hcomp : ({1, 4} : Finset (Fin 5))ᶜ = {0, 2, 3} := by decide
    have h := hflip 1 4 (by decide)
    rw [hcomp] at h
    exact h
  · have hcomp : ({1, 3} : Finset (Fin 5))ᶜ = {0, 2, 4} := by decide
    have h := hflip 1 3 (by decide)
    rw [hcomp] at h
    exact h
  · have hcomp : ({0, 4} : Finset (Fin 5))ᶜ = {1, 2, 3} := by decide
    have h := hflip 0 4 (by decide)
    rw [hcomp] at h
    exact h
  · have hcomp : ({0, 3} : Finset (Fin 5))ᶜ = {1, 2, 4} := by decide
    have h := hflip 0 3 (by decide)
    rw [hcomp] at h
    exact h
  · have hcomp : ({0, 2} : Finset (Fin 5))ᶜ = {1, 3, 4} := by decide
    have h := hflip 0 2 (by decide)
    rw [hcomp] at h
    exact h
  · have hcomp : ({0, 1} : Finset (Fin 5))ᶜ = {2, 3, 4} := by decide
    have h := hflip 0 1 (by decide)
    rw [hcomp] at h
    exact h

/-- Consequently all eight canonical primal-section gap determinants vanish
exactly, at every positive weight vector. -/
theorem fiveThreePrimalTieSection_active_gapDet_eq_zero
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) (active : Fin 8) :
    (subsetSum (fiveThreePrimalTieSection weight hpos hsum)
      (fiveThreeActiveTriple active)-1).det = 0 := by
  exact gapDet_eq_zero_of_dominates_of_isTie
    (fiveThreePrimalTieSection weight hpos hsum)
    (fiveThreePrimalTieSection_isTie weight hpos hsum)
    (by fin_cases active <;> decide)
    (dominates_fiveThreePrimalTieSection_active weight hpos hsum active)

end Gtz
