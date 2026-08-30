/-
# A common physical quadric gives a signed chart-balance direction

Let `V` be the scaled Parseval frame of a weighted design, so
`V^T V = I` and its chart projection is `P = V V^T`.  A symmetric physical
form `Q` lifts to the index-space form

```
  A = V Q V^T.
```

The lift is supported on the range of `P` on both sides, hence commutes with
`P`.  Its diagonal entries are the weighted quadric readings
`t_i g_i^T Q g_i`.  Thus a common quadric through all atoms gives a
zero-diagonal commuting form—the homogeneous direction in the balanced
multiplier equations.  Because `V^T V = I`, the lift is injective in `Q`.

Every five atoms in `R^3` carry a nonzero common symmetric quadric, so every
`(5,3)` design has a nonzero signed chart-balance direction.  The remaining
five-three multiplier problem is only to express this canonical direction in
the span of the eight active tight projectors with the transportation sign
pattern.
-/
import Gtz.Quantitative.ChartDiamondValueZero
import Gtz.LinAlg.ProjectionForm

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size rank : ℕ}

/-- The index-space lift `V Q V^T` of a physical quadratic form. -/
noncomputable def chartQuadricLift (D : WeightedDesign size rank)
    (form : Matrix (Fin rank) (Fin rank) ℝ) :
    Matrix (Fin size) (Fin size) ℝ :=
  scaledAtomRows D * form * (scaledAtomRows D)ᵀ

/-- The lift's entries are the two weighted physical readings. -/
theorem chartQuadricLift_apply (D : WeightedDesign size rank)
    (form : Matrix (Fin rank) (Fin rank) ℝ) (row col : Fin size) :
    chartQuadricLift D form row col
      = Real.sqrt (D.weight row) * Real.sqrt (D.weight col)
          * (D.atom row ⬝ᵥ (form *ᵥ D.atom col)) := by
  simp only [chartQuadricLift, Matrix.mul_apply, Matrix.transpose_apply,
    scaledAtomRows, Matrix.of_apply, dotProduct, Matrix.mulVec]
  calc
    (∑ rightCoord, (∑ leftCoord,
        Real.sqrt (D.weight row) * D.atom row leftCoord
          * form leftCoord rightCoord)
        * (Real.sqrt (D.weight col) * D.atom col rightCoord))
      = ∑ rightCoord, ∑ leftCoord,
          (Real.sqrt (D.weight row) * D.atom row leftCoord
            * form leftCoord rightCoord)
          * (Real.sqrt (D.weight col) * D.atom col rightCoord) := by
            apply Finset.sum_congr rfl
            intro rightCoord _
            rw [Finset.sum_mul]
    _ = ∑ leftCoord, ∑ rightCoord,
          (Real.sqrt (D.weight row) * D.atom row leftCoord
            * form leftCoord rightCoord)
          * (Real.sqrt (D.weight col) * D.atom col rightCoord) :=
        Finset.sum_comm
    _ = ∑ leftCoord,
          (Real.sqrt (D.weight row) * Real.sqrt (D.weight col))
            * (D.atom row leftCoord
              * ∑ rightCoord, form leftCoord rightCoord * D.atom col rightCoord) := by
      apply Finset.sum_congr rfl
      intro leftCoord _
      calc
        (∑ rightCoord,
            (Real.sqrt (D.weight row) * D.atom row leftCoord
              * form leftCoord rightCoord)
            * (Real.sqrt (D.weight col) * D.atom col rightCoord))
          = ∑ rightCoord,
              (Real.sqrt (D.weight row) * Real.sqrt (D.weight col))
                * (D.atom row leftCoord
                  * (form leftCoord rightCoord * D.atom col rightCoord)) := by
                    apply Finset.sum_congr rfl
                    intro rightCoord _
                    ring
        _ = (Real.sqrt (D.weight row) * Real.sqrt (D.weight col))
              * (D.atom row leftCoord
                * ∑ rightCoord,
                    form leftCoord rightCoord * D.atom col rightCoord) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
    _ = Real.sqrt (D.weight row) * Real.sqrt (D.weight col)
          * ∑ leftCoord, D.atom row leftCoord
            * ∑ rightCoord, form leftCoord rightCoord * D.atom col rightCoord := by
      rw [Finset.mul_sum]

/-- A symmetric physical form has a symmetric chart lift. -/
theorem chartQuadricLift_transpose (D : WeightedDesign size rank)
    {form : Matrix (Fin rank) (Fin rank) ℝ} (hsymm : formᵀ = form) :
    (chartQuadricLift D form)ᵀ = chartQuadricLift D form := by
  rw [chartQuadricLift, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsymm]
  exact (Matrix.mul_assoc _ _ _).symm

/-- The chart projection acts as the identity on the lift from the left. -/
theorem projection_mul_chartQuadricLift (D : WeightedDesign size rank)
    (form : Matrix (Fin rank) (Fin rank) ℝ) :
    projectionOfDesign D * chartQuadricLift D form = chartQuadricLift D form := by
  rw [projectionOfDesign, chartQuadricLift]
  calc
    (scaledAtomRows D * (scaledAtomRows D)ᵀ)
          * (scaledAtomRows D * form * (scaledAtomRows D)ᵀ)
        = scaledAtomRows D
            * (((scaledAtomRows D)ᵀ * scaledAtomRows D) * form)
            * (scaledAtomRows D)ᵀ := by
              simp only [Matrix.mul_assoc]
    _ = scaledAtomRows D * form * (scaledAtomRows D)ᵀ := by
      rw [transpose_mul_scaledAtomRows, Matrix.one_mul]

/-- The chart projection acts as the identity on the lift from the right. -/
theorem chartQuadricLift_mul_projection (D : WeightedDesign size rank)
    (form : Matrix (Fin rank) (Fin rank) ℝ) :
    chartQuadricLift D form * projectionOfDesign D = chartQuadricLift D form := by
  rw [projectionOfDesign, chartQuadricLift]
  calc
    (scaledAtomRows D * form * (scaledAtomRows D)ᵀ)
          * (scaledAtomRows D * (scaledAtomRows D)ᵀ)
        = scaledAtomRows D * form
            * ((scaledAtomRows D)ᵀ * scaledAtomRows D)
            * (scaledAtomRows D)ᵀ := by
              simp only [Matrix.mul_assoc]
    _ = scaledAtomRows D * form * (scaledAtomRows D)ᵀ := by
      rw [transpose_mul_scaledAtomRows, Matrix.mul_one]

/-- Every lifted physical form commutes with the chart projection. -/
theorem projection_commutes_chartQuadricLift (D : WeightedDesign size rank)
    (form : Matrix (Fin rank) (Fin rank) ℝ) :
    projectionOfDesign D * chartQuadricLift D form
      = chartQuadricLift D form * projectionOfDesign D := by
  rw [projection_mul_chartQuadricLift, chartQuadricLift_mul_projection]

/-- The lift is injective: multiplying back by `V^T` and `V` recovers the
physical form. -/
theorem chartQuadricLift_eq_zero_iff (D : WeightedDesign size rank)
    (form : Matrix (Fin rank) (Fin rank) ℝ) :
    chartQuadricLift D form = 0 ↔ form = 0 := by
  constructor
  · intro hzero
    have hpull := congrArg
      (fun assembly => (scaledAtomRows D)ᵀ * assembly * scaledAtomRows D) hzero
    have hrecover : (scaledAtomRows D)ᵀ * chartQuadricLift D form
        * scaledAtomRows D = form := by
      rw [chartQuadricLift]
      calc
        (scaledAtomRows D)ᵀ *
              (scaledAtomRows D * form * (scaledAtomRows D)ᵀ) * scaledAtomRows D
            = ((scaledAtomRows D)ᵀ * scaledAtomRows D) * form
                * ((scaledAtomRows D)ᵀ * scaledAtomRows D) := by
                  simp only [Matrix.mul_assoc]
        _ = form := by
          rw [transpose_mul_scaledAtomRows, Matrix.one_mul, Matrix.mul_one]
    rw [hrecover] at hpull
    simpa using hpull
  · rintro rfl
    simp [chartQuadricLift]

/-- Conversely, a matrix supported on the chart range is recovered by lifting
its physical pullback `V^T A V`. -/
theorem chartQuadricLift_recover_of_range
    (D : WeightedDesign size rank)
    {direction : Matrix (Fin size) (Fin size) ℝ}
    (hleft : projectionOfDesign D * direction = direction)
    (hright : direction * projectionOfDesign D = direction) :
    chartQuadricLift D
        ((scaledAtomRows D)ᵀ * direction * scaledAtomRows D) = direction := by
  rw [chartQuadricLift]
  calc
    scaledAtomRows D
          * ((scaledAtomRows D)ᵀ * direction * scaledAtomRows D)
          * (scaledAtomRows D)ᵀ
        = (scaledAtomRows D * (scaledAtomRows D)ᵀ)
            * direction * (scaledAtomRows D * (scaledAtomRows D)ᵀ) := by
              simp only [Matrix.mul_assoc]
    _ = projectionOfDesign D * direction * projectionOfDesign D := by
      rw [projectionOfDesign]
    _ = direction := by rw [hleft, hright]

/-- The diagonal of the lift is the weight times the physical quadric
reading. -/
theorem chartQuadricLift_diagonal (D : WeightedDesign size rank)
    (form : Matrix (Fin rank) (Fin rank) ℝ) (label : Fin size) :
    chartQuadricLift D form label label
      = D.weight label
          * (D.atom label ⬝ᵥ (form *ᵥ D.atom label)) := by
  rw [chartQuadricLift_apply, Real.mul_self_sqrt (D.weight_pos label).le]

/-- A symmetric zero-diagonal range form pulls back to a nonzero common
physical quadric.  This is the converse of the construction above. -/
theorem commonQuadric_of_nonzero_zeroDiagonal_rangeForm
    (D : WeightedDesign size rank)
    {direction : Matrix (Fin size) (Fin size) ℝ}
    (hdirectionNe : direction ≠ 0) (hsymm : directionᵀ = direction)
    (hdiag : ∀ label, direction label label = 0)
    (hleft : projectionOfDesign D * direction = direction)
    (hright : direction * projectionOfDesign D = direction) :
    let form := (scaledAtomRows D)ᵀ * direction * scaledAtomRows D
    form ≠ 0 ∧ formᵀ = form
      ∧ ∀ label, D.atom label ⬝ᵥ (form *ᵥ D.atom label) = 0 := by
  let form := (scaledAtomRows D)ᵀ * direction * scaledAtomRows D
  have hlift : chartQuadricLift D form = direction :=
    chartQuadricLift_recover_of_range D hleft hright
  have hformNe : form ≠ 0 := by
    intro hzero
    rw [hzero] at hlift
    simp [chartQuadricLift] at hlift
    exact hdirectionNe hlift.symm
  have hformSymm : formᵀ = form := by
    dsimp only [form]
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsymm]
    exact (Matrix.mul_assoc _ _ _).symm
  refine ⟨hformNe, hformSymm, ?_⟩
  intro label
  have hread := chartQuadricLift_diagonal D form label
  rw [hlift, hdiag] at hread
  exact (mul_eq_zero.mp hread.symm).resolve_left (D.weight_pos label).ne'

/-- A common quadric therefore lifts to a zero-diagonal commuting matrix. -/
theorem chartQuadricLift_diagonal_eq_zero_of_commonQuadric
    (D : WeightedDesign size rank)
    {form : Matrix (Fin rank) (Fin rank) ℝ}
    (hquadric : ∀ label, D.atom label ⬝ᵥ (form *ᵥ D.atom label) = 0)
    (label : Fin size) :
    chartQuadricLift D form label label = 0 := by
  rw [chartQuadricLift_diagonal, hquadric, mul_zero]

/-- **EVERY FIVE-ATOM RANK-THREE DESIGN HAS A NONZERO ZERO-DIAGONAL
COMMUTING RANGE FORM.** -/
theorem exists_nonzero_chartBalanceDirection_fiveThree
    (D : WeightedDesign 5 3) :
    ∃ direction : Matrix (Fin 5) (Fin 5) ℝ,
      direction ≠ 0 ∧ directionᵀ = direction
        ∧ (∀ label, direction label label = 0)
        ∧ projectionOfDesign D * direction = direction
        ∧ direction * projectionOfDesign D = direction := by
  obtain ⟨form, hformNe, hsymm, hquadric⟩ :=
    exists_commonQuadric_of_design_five D
  refine ⟨chartQuadricLift D form,
    (chartQuadricLift_eq_zero_iff D form).not.mpr hformNe,
    chartQuadricLift_transpose D hsymm,
    chartQuadricLift_diagonal_eq_zero_of_commonQuadric D hquadric,
    projection_mul_chartQuadricLift D form,
    chartQuadricLift_mul_projection D form⟩

end Gtz
