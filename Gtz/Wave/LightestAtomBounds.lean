/-
# The lightest atom and its deflation bounds

The lightest atom of a weighted design has weight at most the reciprocal of
the size.  When the deflation erases that atom, every deflated weight is at
least `t / (1 - t)`, with `t` the erased weight.  As a result the regime
`t -> 1` is out of reach for the lightest-atom deflation program, and a
vanishing class weight of the erased design forces `t -> 0`.
-/
import Gtz.Wave.FiniteDeflationCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- **THE LIGHTEST ATOM IS AT MOST THE RECIPROCAL SIZE.**  Some atom has the
minimum weight, and that weight times the size is at most one. -/
theorem exists_lightest_weight {m k : ℕ} (D : WeightedDesign (m + 1) k) :
    ∃ c : Fin (m + 1), (∀ d : Fin (m + 1), D.weight c ≤ D.weight d)
      ∧ ((m : ℝ) + 1) * D.weight c ≤ 1 := by
  obtain ⟨c, -, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin (m + 1))) D.weight ⟨0, Finset.mem_univ 0⟩
  refine ⟨c, fun d => hmin d (Finset.mem_univ d), ?_⟩
  have hsum : (Finset.univ : Finset (Fin (m + 1))).card • D.weight c
      ≤ ∑ d, D.weight d :=
    Finset.card_nsmul_le_sum Finset.univ D.weight (D.weight c)
      fun d _ => hmin d (Finset.mem_univ d)
  rw [Finset.card_univ, Fintype.card_fin, D.weight_sum_one, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

/-- The lightest atom of a `(6,3)` design has weight at most one sixth. -/
theorem exists_lightest_weight_sixThree (D : WeightedDesign 6 3) :
    ∃ c : Fin 6, (∀ d : Fin 6, D.weight c ≤ D.weight d)
      ∧ 6 * D.weight c ≤ 1 := by
  obtain ⟨c, hmin, hbound⟩ := exists_lightest_weight (m := 5) D
  refine ⟨c, hmin, ?_⟩
  have hsix : ((5 : ℕ) : ℝ) + 1 = 6 := by norm_num
  rw [hsix] at hbound
  exact hbound

/-- **THE DEFLATED WEIGHT FLOOR AT THE LIGHTEST ATOM.**  When the erased atom
is the lightest, every deflated weight is at least `t / (1 - t)`. -/
theorem deflatedDesign_weight_floor_of_lightest {m k : ℕ}
    (D : WeightedDesign (m + 1) k) (d : Fin (m + 1))
    (R : Matrix (Fin k) (Fin k) ℝ) (hs : 0 < 1 - D.weight d)
    (hRPR : Rᵀ * (1 - D.weight d • atomMatrix (D.atom d)) * R = 1)
    (hlight : ∀ c : Fin (m + 1), D.weight d ≤ D.weight c) (i : Fin m) :
    D.weight d / (1 - D.weight d) ≤ (deflatedDesign D d R hs hRPR).weight i := by
  have hweight : (deflatedDesign D d R hs hRPR).weight i
      = D.weight (d.succAbove i) / (1 - D.weight d) := rfl
  rw [hweight]
  gcongr
  exact hlight (d.succAbove i)

end Gtz
