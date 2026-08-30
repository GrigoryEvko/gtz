/-
# Every nontrivial centered split is detected by an adjacent dominator

At any atom of a primitive `(5,3)` tie, the exact split obstruction supplies
two adjacent weak dominators with unit simple nulls `u,v` such that the target
atom, `u`, and `v` are independent.  A nonzero velocity tangent to the target
sphere cannot be orthogonal to both nulls.  Hence one adjacent dominator has a
nonzero line-pair slope, and one of the two split signs has strictly positive
slope there.
-/
import Gtz.Wave.WeightedSplitCentering

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- Three independent vectors have no common nonzero orthogonal direction. -/
theorem eq_zero_of_three_dotProduct_zero_of_tripleBracket_ne
    {first second third probe : Fin 3 → ℝ}
    (hbracket : tripleBracket first second third ≠ 0)
    (hfirst : first ⬝ᵥ probe = 0)
    (hsecond : second ⬝ᵥ probe = 0)
    (hthird : third ⬝ᵥ probe = 0) :
    probe = 0 := by
  by_contra hprobe
  exact hbracket (tripleBracket_eq_zero_of_forall_dotProduct_eq_zero
    first second third probe hprobe hfirst hsecond hthird)

/-- **EVERY NONZERO CENTERED SPLIT HAS A NONZERO ADJACENT NULL SLOPE.** -/
theorem exists_adjacentDominator_nonzero_splitSlope_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) (target : Fin 5)
    (velocity : Fin 3 → ℝ) (hvelocity : velocity ≠ 0)
    (hcenter : D.atom target ⬝ᵥ velocity = 0) :
    ∃ a other : Fin 5, ∃ nullProbe : Fin 3 → ℝ,
      a ≠ target ∧ a ≠ other ∧ target ≠ other
        ∧ Dominates D {a, target, other}
        ∧ nullProbe ⬝ᵥ nullProbe = 1
        ∧ (subsetSum D {a, target, other} - 1) *ᵥ nullProbe = 0
        ∧ KernelIsLine (subsetSum D {a, target, other} - 1) nullProbe
        ∧ D.atom target ⬝ᵥ nullProbe ≠ 0
        ∧ nullProbe ⬝ᵥ
            (linePairForm (D.atom target) velocity *ᵥ nullProbe) ≠ 0 := by
  obtain ⟨a, x, y, u, v, hat, hax, hay, htx, hty, hxy,
    hdomX, hdomY, huUnit, hvUnit, huNull, hvNull, huLine, hvLine,
    huRead, hvRead, hbracket⟩ :=
      exists_twoUnitSimpleNull_splitObstruction_at_atom_fiveThree
        D htie hprimitive target
  have hvelocityReads : velocity ⬝ᵥ u ≠ 0 ∨ velocity ⬝ᵥ v ≠ 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨huZero, hvZero⟩ := hnot
    have htargetZero : D.atom target ⬝ᵥ velocity = 0 := hcenter
    have huZero' : u ⬝ᵥ velocity = 0 := by rw [dotProduct_comm]; exact huZero
    have hvZero' : v ⬝ᵥ velocity = 0 := by rw [dotProduct_comm]; exact hvZero
    exact hvelocity (eq_zero_of_three_dotProduct_zero_of_tripleBracket_ne
      hbracket htargetZero huZero' hvZero')
  rcases hvelocityReads with huVelocity | hvVelocity
  · refine ⟨a, x, u, hat, hax, htx, hdomX, huUnit, huNull, huLine,
      huRead, ?_⟩
    rw [quadForm_linePairForm]
    exact mul_ne_zero (by norm_num) (mul_ne_zero huRead (by
      simpa only [dotProduct_comm velocity u] using huVelocity))
  · refine ⟨a, y, v, hat, hay, hty, hdomY, hvUnit, hvNull, hvLine,
      hvRead, ?_⟩
    rw [quadForm_linePairForm]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hvRead (by
      simpa only [dotProduct_comm velocity v] using hvVelocity))

/-- **ONE OF THE TWO SPLIT SIGNS HAS STRICTLY POSITIVE SLOPE.** -/
theorem exists_adjacentDominator_positive_signedSplitSlope_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) (target : Fin 5)
    (velocity : Fin 3 → ℝ) (hvelocity : velocity ≠ 0)
    (hcenter : D.atom target ⬝ᵥ velocity = 0) :
    ∃ a other : Fin 5, ∃ nullProbe : Fin 3 → ℝ,
      a ≠ target ∧ a ≠ other ∧ target ≠ other
        ∧ Dominates D {a, target, other}
        ∧ nullProbe ⬝ᵥ nullProbe = 1
        ∧ (subsetSum D {a, target, other} - 1) *ᵥ nullProbe = 0
        ∧ KernelIsLine (subsetSum D {a, target, other} - 1) nullProbe
        ∧ D.atom target ⬝ᵥ nullProbe ≠ 0
        ∧ (0 < nullProbe ⬝ᵥ
              (linePairForm (D.atom target) velocity *ᵥ nullProbe)
          ∨ 0 < nullProbe ⬝ᵥ
              ((-linePairForm (D.atom target) velocity) *ᵥ nullProbe)) := by
  obtain ⟨a, other, probe, hat, hao, hto, hdom, hunit, hnull, hline,
    hread, hslope⟩ :=
      exists_adjacentDominator_nonzero_splitSlope_fiveThree
        D htie hprimitive target velocity hvelocity hcenter
  refine ⟨a, other, probe, hat, hao, hto, hdom, hunit, hnull, hline,
    hread, ?_⟩
  rcases lt_or_gt_of_ne hslope with hneg | hpos
  · exact Or.inr (by
      simp only [Matrix.neg_mulVec, dotProduct_neg]
      linarith)
  · exact Or.inl hpos

end Gtz
