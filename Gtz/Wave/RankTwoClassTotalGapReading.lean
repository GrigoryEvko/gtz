/-
# Total-gap inverse readings in the canonical three-class Gram

For canonical rank-two class representatives with Gram

```
  [1+a²,  ab,   ag]
  [ab,   1+b², -bg]
  [ag,   -bg,  1+g²],
```

the unweighted five-atom total gap is
`A(u) + 2 A(v) + 2 A(w) - I`.  Pairing its inverse equation against the three
representatives gives one `3 x 3` linear system.  This module lands the
division-free Cramer identities for that system.
-/
import Gtz.Wave.RankTwoTieClassChartLaws
import Gtz.Wave.SelectionStratumSemantic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The canonical unweighted total gap of one singleton and two doubled
classes. -/
noncomputable def selectionClassTotalGap
    (alpha beta gamma : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  atomMatrix alpha + (2 : ℝ) • atomMatrix beta
    + (2 : ℝ) • atomMatrix gamma - 1

/-- **CRAMER'S RULE FOR THE CANONICAL CLASS SYSTEM, DIVISION-FREE.** -/
theorem selectionClassLinearSystem_cramer
    {a b g rhs0 rhs1 rhs2 sol0 sol1 sol2 : ℝ}
    (h0 : a^2*sol0 + 2*a*b*sol1 + 2*a*g*sol2 = rhs0)
    (h1 : a*b*sol0 + (1+2*b^2)*sol1 - 2*b*g*sol2 = rhs1)
    (h2 : a*g*sol0 - 2*b*g*sol1 + (1+2*g^2)*sol2 = rhs2) :
    -(a^2*(16*b^2*g^2-1))*sol0
        = (2*b^2+2*g^2+1)*rhs0
          - (8*a*b*g^2+2*a*b)*rhs1
          - (8*a*b^2*g+2*a*g)*rhs2
      ∧ -(a^2*(16*b^2*g^2-1))*sol1
        = -(4*a*b*g^2+a*b)*rhs0 + a^2*rhs1 + 4*a^2*b*g*rhs2
      ∧ -(a^2*(16*b^2*g^2-1))*sol2
        = -(4*a*b^2*g+a*g)*rhs0 + 4*a^2*b*g*rhs1 + a^2*rhs2 := by
  constructor
  · linear_combination
      (2*b^2+2*g^2+1)*h0
        - (8*a*b*g^2+2*a*b)*h1
        - (8*a*b^2*g+2*a*g)*h2
  constructor
  · linear_combination
      -(4*a*b*g^2+a*b)*h0 + a^2*h1 + 4*a^2*b*g*h2
  · linear_combination
      -(4*a*b^2*g+a*g)*h0 + 4*a^2*b*g*h1 + a^2*h2

/-- The inverse readings against one right-hand class vector satisfy the
canonical class linear system. -/
theorem selectionClassTotalGap_reading_system
    (alpha beta gamma : Fin 2 → ℝ) (a b g : ℝ)
    (hAA : alpha ⬝ᵥ alpha = 1+a^2)
    (hBB : beta ⬝ᵥ beta = 1+b^2)
    (hGG : gamma ⬝ᵥ gamma = 1+g^2)
    (hAB : alpha ⬝ᵥ beta = a*b)
    (hAG : alpha ⬝ᵥ gamma = a*g)
    (hBG : beta ⬝ᵥ gamma = -(b*g))
    (hunit : IsUnit (selectionClassTotalGap alpha beta gamma).det)
    (target : Fin 2 → ℝ) :
    let sol0 := alpha ⬝ᵥ ((selectionClassTotalGap alpha beta gamma)⁻¹ *ᵥ target)
    let sol1 := beta ⬝ᵥ ((selectionClassTotalGap alpha beta gamma)⁻¹ *ᵥ target)
    let sol2 := gamma ⬝ᵥ ((selectionClassTotalGap alpha beta gamma)⁻¹ *ᵥ target)
    a^2*sol0 + 2*a*b*sol1 + 2*a*g*sol2 = alpha ⬝ᵥ target
      ∧ a*b*sol0 + (1+2*b^2)*sol1 - 2*b*g*sol2 = beta ⬝ᵥ target
      ∧ a*g*sol0 - 2*b*g*sol1 + (1+2*g^2)*sol2 = gamma ⬝ᵥ target := by
  dsimp only
  let inverseTarget := (selectionClassTotalGap alpha beta gamma)⁻¹ *ᵥ target
  have hsolve : selectionClassTotalGap alpha beta gamma *ᵥ inverseTarget = target := by
    dsimp only [inverseTarget]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have halpha := congrArg (fun vector => alpha ⬝ᵥ vector) hsolve
  have hbeta := congrArg (fun vector => beta ⬝ᵥ vector) hsolve
  have hgamma := congrArg (fun vector => gamma ⬝ᵥ vector) hsolve
  have hBA : beta ⬝ᵥ alpha = a*b := by rw [dotProduct_comm]; exact hAB
  have hGA : gamma ⬝ᵥ alpha = a*g := by rw [dotProduct_comm]; exact hAG
  have hGB : gamma ⬝ᵥ beta = -(b*g) := by rw [dotProduct_comm]; exact hBG
  simp only [selectionClassTotalGap, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, atomMatrix_mulVec_eq_smul,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
    hAA, hBB, hGG, hAB, hAG, hBG, hBA, hGA, hGB] at halpha hbeta hgamma
  dsimp only [inverseTarget] at halpha hbeta hgamma
  exact ⟨by linarith [halpha], by linarith [hbeta], by linarith [hgamma]⟩

/-- **ALL SIX CANONICAL TOTAL-GAP INVERSE READINGS, CLEARED.** -/
theorem selectionClassTotalGap_inverse_readings
    (alpha beta gamma : Fin 2 → ℝ) (a b g : ℝ)
    (hAA : alpha ⬝ᵥ alpha = 1+a^2)
    (hBB : beta ⬝ᵥ beta = 1+b^2)
    (hGG : gamma ⬝ᵥ gamma = 1+g^2)
    (hAB : alpha ⬝ᵥ beta = a*b)
    (hAG : alpha ⬝ᵥ gamma = a*g)
    (hBG : beta ⬝ᵥ gamma = -(b*g))
    (hunit : IsUnit (selectionClassTotalGap alpha beta gamma).det) :
    let gapInv := (selectionClassTotalGap alpha beta gamma)⁻¹
    a^2*(16*b^2*g^2-1) * (alpha ⬝ᵥ (gapInv *ᵥ alpha))
        = 16*a^2*b^2*g^2-a^2-2*b^2-2*g^2-1
      ∧ a^2*(16*b^2*g^2-1) * (alpha ⬝ᵥ (gapInv *ᵥ beta))
        = a*b*(4*g^2+1)
      ∧ a^2*(16*b^2*g^2-1) * (alpha ⬝ᵥ (gapInv *ᵥ gamma))
        = a*g*(4*b^2+1)
      ∧ a^2*(16*b^2*g^2-1) * (beta ⬝ᵥ (gapInv *ᵥ beta))
        = a^2*(8*b^2*g^2-1)
      ∧ a^2*(16*b^2*g^2-1) * (beta ⬝ᵥ (gapInv *ᵥ gamma))
        = -(2*a^2*b*g)
      ∧ a^2*(16*b^2*g^2-1) * (gamma ⬝ᵥ (gapInv *ᵥ gamma))
        = a^2*(8*b^2*g^2-1) := by
  dsimp only
  obtain ⟨ha0, ha1, ha2⟩ := selectionClassTotalGap_reading_system
    alpha beta gamma a b g hAA hBB hGG hAB hAG hBG hunit alpha
  obtain ⟨hb0, hb1, hb2⟩ := selectionClassTotalGap_reading_system
    alpha beta gamma a b g hAA hBB hGG hAB hAG hBG hunit beta
  obtain ⟨hg0, hg1, hg2⟩ := selectionClassTotalGap_reading_system
    alpha beta gamma a b g hAA hBB hGG hAB hAG hBG hunit gamma
  obtain ⟨haa, hba, hga⟩ := selectionClassLinearSystem_cramer ha0 ha1 ha2
  obtain ⟨hab, hbb, hgb⟩ := selectionClassLinearSystem_cramer hb0 hb1 hb2
  obtain ⟨hag, hbg, hgg⟩ := selectionClassLinearSystem_cramer hg0 hg1 hg2
  have hBA : beta ⬝ᵥ alpha = a*b := by rw [dotProduct_comm]; exact hAB
  have hGA : gamma ⬝ᵥ alpha = a*g := by rw [dotProduct_comm]; exact hAG
  have hGB : gamma ⬝ᵥ beta = -(b*g) := by rw [dotProduct_comm]; exact hBG
  rw [hAA, hBA, hGA] at haa
  rw [hAB, hBB, hGB] at hab
  rw [hAG, hBG, hGG] at hag
  rw [hAB, hBB, hGB] at hbb
  rw [hAG, hBG, hGG] at hbg
  rw [hAG, hBG, hGG] at hgg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -haa
  · linear_combination -hab
  · linear_combination -hag
  · linear_combination -hbb
  · linear_combination -hbg
  · linear_combination -hgg

end Gtz
