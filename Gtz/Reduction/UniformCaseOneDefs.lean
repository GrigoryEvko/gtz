/-
# Case I of the uniform `(6,3)` cell: the statements

At the uniform weight `1/6` a `(6,3)` design is a rank-three projector `P` on `ℝ^6`.  For a triple
`T`, let `μ` be the spectrum of the block `P[T]`.  Case I is the region where two eigenvalues are at
most `1/6` and the third eigenvalue is more than `5/6`.  The module gives the two statements of
Case I and no proof.

## The CS chart

Choose an orthonormal basis of `ℝ^3` in which the frame operator of the three atoms of `T` is
`diag μ`.  In this basis the three atoms of `T` are the rows `√μ_i · v_c i` of a matrix
`V · diag(√μ)`, and the three atoms of `T^c` are the rows `√(1 - μ_i) · w_d i` of a matrix
`W · diag(√(1 - μ))`.  The matrices `V` and `W` are orthogonal.  The double exchange
`{c} ∪ T^c \ {d}` dominates exactly when the matrix `Gtz.csDoubleGap μ (V c) (W d)` is positive
semidefinite.

## The statements

* `Gtz.CaseOneCore`: for each spectrum of Case I and each two orthogonal matrices, some double
  exchange has a positive semidefinite gap.  This is a statement about `3 × 3` real matrices.
* `Gtz.UniformCaseOne`: at a uniform design, a triple with a positive determinant, no domination,
  and no domination of its complement gives a dominating triple.
-/
import Mathlib
import Gtz.Reduction.UniformTopTwoChain

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- The gap matrix of a double exchange in the CS chart of a bisection.  The vector `v` is a row of
the frame of `T`, and the vector `w` is a row of the frame of `T^c`.  The matrix is
`diag(5/6 - μ) + p pᵀ - q qᵀ` with `p i = √(μ i) · v i` and `q i = √(1 - μ i) · w i`. -/
noncomputable def csDoubleGap (μ v w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i => 5 / 6 - μ i)
    + Matrix.vecMulVec (fun i => Real.sqrt (μ i) * v i) (fun i => Real.sqrt (μ i) * v i)
    - Matrix.vecMulVec (fun i => Real.sqrt (1 - μ i) * w i) (fun i => Real.sqrt (1 - μ i) * w i)

/-- **The core of Case I.**  Let the spectrum have two eigenvalues in `[0, 1/6]` and the third
eigenvalue in `(5/6, 1]`.  For each two orthogonal `3 × 3` matrices `V` and `W`, some row `c` of
`V` and some row `d` of `W` give a positive semidefinite gap matrix of the double exchange. -/
def CaseOneCore : Prop :=
  ∀ μ : Fin 3 → ℝ, 0 ≤ μ 0 → μ 0 ≤ 1 / 6 → 0 ≤ μ 1 → μ 1 ≤ 1 / 6 → 5 / 6 < μ 2 → μ 2 ≤ 1 →
    ∀ V W : Matrix (Fin 3) (Fin 3) ℝ, V * Vᵀ = 1 → W * Wᵀ = 1 →
      ∃ c d : Fin 3, (csDoubleGap μ (V c) (W d)).PosSemidef

/-- **Case I at a uniform design.**  If a triple `C` has a positive determinant, and `C` and its
complement do not dominate, some triple dominates.  The hypotheses say that the gap block of `C`
has two negative eigenvalues and an eigenvalue above `2/3`. -/
def UniformCaseOne : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∀ C ∈ uniformTriples, ¬ Dominates D C → ¬ Dominates D Cᶜ → 0 < uniformTripleDet D C →
      ∃ T ∈ uniformTriples, Dominates D T

end Gtz
