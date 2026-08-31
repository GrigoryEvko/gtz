/-
# The full split-profile null span at a four-three tie

For a split target, the three total triples containing it are indexed by the
three excluded labels different from the target.  Their chart profile is the
reading of `scaledAtomRows * velocity` against the explicit rows `q_i`.
That scaled vector lies in the projection range and is therefore orthogonal
to the corank-one co-vector.  The three-row rigidity theorem forces it to
zero, and Parseval makes the physical velocity zero.
-/
import Gtz.Wave.FourThreeRecenteredTwoSplitExtraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

noncomputable def fourThreeSplitProfile
    (design : WeightedDesign 4 3) (coVector : Fin 4 → ℝ)
    (target : Fin 4) (velocity : Fin 3 → ℝ) (excluded : Fin 4) : ℝ :=
  if excluded = target then 0
  else fourThreeNullRow coVector excluded ⬝ᵥ
    (scaledAtomRows design *ᵥ velocity)

/-- **THE THREE INCIDENT FOUR-THREE SPLIT PROFILES HAVE TRIVIAL PHYSICAL
KERNEL.** -/
theorem velocity_eq_zero_of_fourThreeSplitProfile
    (design : WeightedDesign 4 3) (htie : IsTie design)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection design left right = coVector left*coVector right)
    (target : Fin 4) (velocity : Fin 3 → ℝ)
    (hprofile : ∀ excluded,
      fourThreeSplitProfile design coVector target velocity excluded = 0) :
    velocity = 0 := by
  have hcoDot : coVector ⬝ᵥ coVector = 1 := by
    simpa only [dotProduct] using hcoUnit
  have hcomplement : 1-projectionOfDesign design = atomMatrix coVector := by
    ext row column
    have hentry := hcoEntry row column
    simpa only [complementProjection, atomMatrix,
      Matrix.vecMulVec_apply] using hentry
  have hsq (label : Fin 4) :
      3*coVector label^2 = 1-design.weight label := by
    have hentry := hcoEntry label label
    have hleverage := leverage_of_isTie (by norm_num) design htie label
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe := (design.weight_pos label).ne'
    field_simp [hweightNe] at hentry
    norm_num at hentry ⊢
    nlinarith
  let scaled := scaledAtomRows design *ᵥ velocity
  have hprojectionScaled : projectionOfDesign design *ᵥ scaled = scaled :=
    projectionOfDesign_mulVec_scaledAtomRows_mulVec design velocity
  have hcomplementScaled : (1-projectionOfDesign design) *ᵥ scaled = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hprojectionScaled, sub_self]
  have horth : coVector ⬝ᵥ scaled = 0 := by
    rw [hcomplement, atomMatrix_mulVec_eq_smul] at hcomplementScaled
    have hdot := congrArg (fun candidate => coVector ⬝ᵥ candidate)
      hcomplementScaled
    rw [dotProduct_smul, hcoDot, dotProduct_zero] at hdot
    simpa only [smul_eq_mul, mul_one] using hdot
  have hread : ∀ excluded, excluded ≠ target →
      scaled ⬝ᵥ fourThreeNullRow coVector excluded = 0 := by
    intro excluded hne
    have h := hprofile excluded
    rw [fourThreeSplitProfile, if_neg hne] at h
    rw [dotProduct_comm]
    exact h
  have hscaledZero : scaled = 0 :=
    eq_zero_of_fourThreeNullRow_three_readings
      design.weight coVector scaled design.weight_pos design.weight_sum_one
      hsq horth target hread
  have hpull := congrArg
    (fun vector => (scaledAtomRows design)ᵀ *ᵥ vector) hscaledZero
  dsimp only [scaled] at hpull
  rw [Matrix.mulVec_mulVec, transpose_mul_scaledAtomRows,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hpull
  exact hpull

end Gtz
