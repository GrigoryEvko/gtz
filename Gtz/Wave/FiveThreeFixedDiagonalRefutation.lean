/-
# The diagonal equations do not force fixed-multiplier positivity

The moving marginals require the Grassmann commutator.  The same is true for
the four fixed coefficients: this exact rational point satisfies the positive
class-weight laws, the class surface, multiplier nonnegativity, and all five
cleared stationary diagonal equations, while `nu4 = 0`.

Thus any proof of fixed-coefficient positivity must consume commutation (or an
equivalent Grassmann equation); the five diagonal rows alone cannot prove it.
-/
import Gtz.Wave.FiveThreeMovingLiveness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- An interior rational class-weight point. -/
noncomputable def fiveThreeFixedDiagonalWitnessWeight : Fin 5 → ℝ :=
  ![3/4, 1/100, 9/100, 7/50, 1/100]

/-- Its exact class excess squares `(A,B,G)`. -/
noncomputable def fiveThreeFixedDiagonalWitnessClass : Fin 3 → ℝ :=
  ![1/6, 9/2, 17/6]

/-- A nonnegative raw multiplier with the first fixed coefficient dead. -/
noncomputable def fiveThreeFixedDiagonalWitnessMultiplier : Fin 8 → ℝ :=
  ![1/2250, 104/19125, 0, 0, 0, 3/850, 1/750, 1/500]

theorem fiveThreeFixedDiagonalWitnessWeight_pos (slot : Fin 5) :
    0 < fiveThreeFixedDiagonalWitnessWeight slot := by
  fin_cases slot <;> simp [fiveThreeFixedDiagonalWitnessWeight]

theorem fiveThreeFixedDiagonalWitnessWeight_sum_one :
    ∑ slot : Fin 5, fiveThreeFixedDiagonalWitnessWeight slot = 1 := by
  simp [Fin.sum_univ_five, fiveThreeFixedDiagonalWitnessWeight] <;> norm_num

theorem fiveThreeFixedDiagonalWitnessMultiplier_nonneg (active : Fin 8) :
    0 ≤ fiveThreeFixedDiagonalWitnessMultiplier active := by
  fin_cases active <;> simp [fiveThreeFixedDiagonalWitnessMultiplier] <;> norm_num

/-- The witness satisfies all three rank-two class leverage laws and the
canonical class surface. -/
theorem fiveThreeFixedDiagonalWitness_class_laws :
    let weight := fiveThreeFixedDiagonalWitnessWeight
    let cls := fiveThreeFixedDiagonalWitnessClass
    (2*cls 0+1)*weight 0 = 1
      ∧ (2*cls 1+1)*(weight 1+weight 2) = 1
      ∧ (2*cls 2+1)*(weight 3+weight 4) = 1
      ∧ cls 0+cls 1+cls 2+1 = 4*cls 0*cls 1*cls 2 := by
  simp [fiveThreeFixedDiagonalWitnessWeight,
    fiveThreeFixedDiagonalWitnessClass] <;> norm_num

/-- **ALL FIVE CLEARED DIAGONAL EQUATIONS HOLD EXACTLY.** -/
theorem fiveThreeFixedDiagonalWitness_cleared_diagonals :
    let weight := fiveThreeFixedDiagonalWitnessWeight
    let cls := fiveThreeFixedDiagonalWitnessClass
    let nu := fiveThreeFixedDiagonalWitnessMultiplier
    20*cls 0*cls 1*cls 2*(nu 0+nu 1+nu 2+nu 3) = 1-weight 0
      ∧ 5*cls 2*(nu 0+nu 1)+20*cls 1*cls 2*(nu 4+nu 5)+5*nu 6
          = 1-weight 1
      ∧ 5*cls 2*(nu 2+nu 3)+20*cls 1*cls 2*(nu 4+nu 5)+5*nu 7
          = 1-weight 2
      ∧ 5*cls 1*(nu 0+nu 2)+5*nu 4+20*cls 1*cls 2*(nu 6+nu 7)
          = 1-weight 3
      ∧ 5*cls 1*(nu 1+nu 3)+5*nu 5+20*cls 1*cls 2*(nu 6+nu 7)
          = 1-weight 4 := by
  simp [fiveThreeFixedDiagonalWitnessWeight,
    fiveThreeFixedDiagonalWitnessClass,
    fiveThreeFixedDiagonalWitnessMultiplier] <;> norm_num

theorem fiveThreeFixedDiagonalWitness_fixed_zero :
    fiveThreeFixedDiagonalWitnessMultiplier 4 = 0 := by
  simp [fiveThreeFixedDiagonalWitnessMultiplier]

/-- **DIAGONAL-ONLY FIXED POSITIVITY IS FALSE.**  This packages the witness as
the direct negation of the tempting universal scalar implication. -/
theorem not_fixedMultiplier_pos_of_classLaws_and_clearedDiagonals :
    ¬ (∀ (weight : Fin 5 → ℝ) (cls : Fin 3 → ℝ) (nu : Fin 8 → ℝ),
      (∀ slot, 0 < weight slot) → ∑ slot, weight slot = 1 →
      (∀ active, 0 ≤ nu active) →
      (2*cls 0+1)*weight 0 = 1 →
      (2*cls 1+1)*(weight 1+weight 2) = 1 →
      (2*cls 2+1)*(weight 3+weight 4) = 1 →
      cls 0+cls 1+cls 2+1 = 4*cls 0*cls 1*cls 2 →
      20*cls 0*cls 1*cls 2*(nu 0+nu 1+nu 2+nu 3) = 1-weight 0 →
      5*cls 2*(nu 0+nu 1)+20*cls 1*cls 2*(nu 4+nu 5)+5*nu 6
          = 1-weight 1 →
      5*cls 2*(nu 2+nu 3)+20*cls 1*cls 2*(nu 4+nu 5)+5*nu 7
          = 1-weight 2 →
      5*cls 1*(nu 0+nu 2)+5*nu 4+20*cls 1*cls 2*(nu 6+nu 7)
          = 1-weight 3 →
      5*cls 1*(nu 1+nu 3)+5*nu 5+20*cls 1*cls 2*(nu 6+nu 7)
          = 1-weight 4 →
      0 < nu 4) := by
  intro hall
  obtain ⟨hA, hB, hG, hsurface⟩ :=
    fiveThreeFixedDiagonalWitness_class_laws
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    fiveThreeFixedDiagonalWitness_cleared_diagonals
  have hpos := hall fiveThreeFixedDiagonalWitnessWeight
    fiveThreeFixedDiagonalWitnessClass fiveThreeFixedDiagonalWitnessMultiplier
    fiveThreeFixedDiagonalWitnessWeight_pos
    fiveThreeFixedDiagonalWitnessWeight_sum_one
    fiveThreeFixedDiagonalWitnessMultiplier_nonneg
    hA hB hG hsurface h0 h1 h2 h3 h4
  rw [fiveThreeFixedDiagonalWitness_fixed_zero] at hpos
  exact lt_irrefl 0 hpos

end Gtz
