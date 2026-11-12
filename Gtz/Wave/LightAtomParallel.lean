/-
# Two light atoms on one tight heavy triple are parallel

This file gives a kernel proof of the light-atom lemma of TH1 (report th1, section 4).

Let `a₁`, `a₂`, `a₃` be vectors of `ℝ³`.  The heavy gap `a₁ a₁ᵀ + a₂ a₂ᵀ + a₃ a₃ᵀ - 1` is
positive semidefinite and singular.  A light vector `q` makes each of the three triples
`{q, a₂, a₃}`, `{a₁, q, a₃}` and `{a₁, a₂, q}` positive semidefinite and singular.  Then the
light vector is unique up to sign (`Gtz.lightAtom_eq_or_eq_neg`).  The design form
(`Gtz.atom_eq_or_eq_neg_of_cConfiguration`) reads: if a triple `H` and the six triples
`c + p` and `c' + p` (`p` a pair of `H`) each dominate and are singular, then the atoms
`c` and `c'` are parallel.  A primitive design has no such seven tight triples
(`Gtz.not_isPrimitiveDesign_of_cConfiguration`).

## The crux corollary

At a `(6,3)` crux with the chart value `v`, each triple of the argmax family is tight for
the scaled atoms `√(t_c / (t_c + v)) g_c` (`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`).
So no crux has a C-configuration in its argmax family
(`Gtz.SixThreeCrux.false_of_cConfiguration_mem_chartArgmaxFamily`).  Each family of
seventeen or more triples of `Fin 6` holds a C-configuration
(`Gtz.exists_isCConfiguration_of_seventeen_le_card`).  So a crux has at most sixteen
active blocks (`Gtz.SixThreeCrux.card_chartArgmaxFamily_le_sixteen`), and the rungs
seventeen to twenty of the index ladder are theorems
(`Gtz.isSixThreeActiveCountExcluded_of_seventeen_le`).

## The proof

The proof uses no eigenbasis and no inverse matrix.  Put `A` for the heavy gap and `N`
for its adjugate.  The vector `n = N q` is a null vector of `A`, and `κ = qᵀ N q` is the
determinant of `A + q qᵀ`.  The three light conditions make `A + q qᵀ` injective.  So `κ`
is positive, and the adjugate is the rank-one form `κ N = n nᵀ`.  The atoms of the heavy
triple are a basis, and no atom is orthogonal to `n` (TH1, step 5).

The determinant of each light gap is a quadratic equation in the light vector `p`.  Put
`s = n ⬝ p`, `μ = n ⬝ a` and `Q z = (n × z)ᵀ A (n × z)`.  Then the equation is the
paraboloid `|n|⁴ (μ⁻² - s⁻²) = κ Q (p / s - a / μ)`.  The three paraboloids have the same
quadratic part.  So the difference of two equations is linear in the point `p / s`.  Two
linear equations and the level `n ⬝ (p / s) = 1` fix the point.  Then the level equation
fixes `s²`, and the light vector is fixed up to sign.  The second light vector needs only
the three singular conditions (`Gtz.lightAtom_eq_or_eq_neg_of_det_eq_zero`).

## The field

The statement is real-only.  Over the complex field each light condition is a Hermitian
equation, and the difference of two equations fixes only the real part of a pairing.  So
the two linear equations are two real equations on a point with four real coordinates,
and the light vector is not unique (TH1, section 3).  In this file the real field enters
in `Gtz.LightAtom.plane_point_unique`.  There the expansion
`Q (X - Y) = Q X - 2 B (X, Y) + Q Y` holds with the full bilinear form `B`, and a real
vector with a zero square norm is zero.  The crux corollary is real-only for the same
reason.

## Reused names

`Gtz.atomMatrix`, `Gtz.subsetSum`, `Gtz.Dominates`, `Gtz.IsPrimitiveDesign`,
`Gtz.posSemidef_atomMatrix`, `Gtz.vecMulVec_mulVec_eq`, `Gtz.dot_mulVec_comm`,
`Gtz.det_add_atomMatrix_fin_three` and `Gtz.subsetSum_triple_of_ne` come from the tree.
The crux part uses `Gtz.SixThreeCrux.weight_add_value_pos`,
`Gtz.SixThreeCrux.exists_multiplier_isChartStationaryData`,
`Gtz.lambdaMinMat_gap_submatrix_le_chartObjective`,
`Gtz.lambdaMinMat_submatrix_eq_of_range_eq`, `Gtz.le_lambdaMinMat_iff_posSemidef_sub_smul_one`,
`Gtz.exists_unit_eigenvector_lambdaMinMat`, `Gtz.projectionOfDesign_apply`,
`Gtz.transpose_mul_self_eq_sum_rows`, `Gtz.posSemidef_transpose_mul_sub_one_comm` and
`Gtz.det_transpose_mul_sub_one_comm`.
The cross product identities `cross_dot_cross`, `dot_self_cross`, `dot_cross_self` and
`triple_product_permutation` come from Mathlib.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Core.Sanity
import Gtz.LinAlg.SchurRankOne
import Gtz.Design.PrimitiveTightClassification
import Gtz.Design.PlaneBranchComplementSelector
import Gtz.Ties.RankTwoTripleGapSplit
import Gtz.LinAlg.PsdKit
import Gtz.LinAlg.LambdaMinReindex
import Gtz.Design.GaleDualWindow
import Gtz.Quantitative.HollowInvolution
import Gtz.Wave.ChartBlockCeiling
import Gtz.Wave.CruxNoFloorAtom
import Gtz.Quantitative.SixThreeIndexLadderSpine

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- The gap matrix of three vectors of `ℝ³`: the sum of the three atoms minus the
identity. -/
def lightTripleGap (first second third : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix first + atomMatrix second + atomMatrix third - 1

/-- A tight gap: a positive semidefinite matrix with determinant zero. -/
def IsTightGap (gap : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  gap.PosSemidef ∧ gap.det = 0

/-- A tight subset of a design: the subset dominates, and it does not dominate
strictly. -/
def IsTightSubset {size rank : ℕ} (D : WeightedDesign size rank) (C : Finset (Fin size)) :
    Prop :=
  Dominates D C ∧ ¬ (subsetSum D C - 1).PosDef

namespace LightAtom

/-! ## Quadratic forms of atoms and gaps -/

/-- The form of an atom at a vector is the square of the dot product. -/
theorem quad_atom (g x : Fin 3 → ℝ) : x ⬝ᵥ (atomMatrix g *ᵥ x) = (g ⬝ᵥ x) ^ 2 := by
  rw [atomMatrix, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm x g]
  ring

/-- The form of a matrix plus one atom minus an other atom. -/
theorem quad_add_sub_atom (form : Matrix (Fin 3) (Fin 3) ℝ) (light gone x : Fin 3 → ℝ) :
    x ⬝ᵥ ((form + atomMatrix light - atomMatrix gone) *ᵥ x)
      = x ⬝ᵥ (form *ᵥ x) + (light ⬝ᵥ x) ^ 2 - (gone ⬝ᵥ x) ^ 2 := by
  rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, quad_atom, quad_atom]

/-- The form of a triple gap is the sum of the three squared dot products minus the
square norm. -/
theorem quad_gap (first second third x : Fin 3 → ℝ) :
    x ⬝ᵥ (lightTripleGap first second third *ᵥ x)
      = (first ⬝ᵥ x) ^ 2 + (second ⬝ᵥ x) ^ 2 + (third ⬝ᵥ x) ^ 2 - x ⬝ᵥ x := by
  rw [lightTripleGap, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_add, quad_atom, quad_atom, quad_atom]

/-- A triple gap is symmetric. -/
theorem gap_transpose (first second third : Fin 3 → ℝ) :
    (lightTripleGap first second third)ᵀ = lightTripleGap first second third := by
  simp only [lightTripleGap, atomMatrix, transpose_sub, transpose_add, transpose_vecMulVec,
    transpose_one]

/-- A triple gap does not change when the first two vectors change places. -/
theorem gap_swap (first second third : Fin 3 → ℝ) :
    lightTripleGap first second third = lightTripleGap second first third := by
  simp only [lightTripleGap]
  abel

/-- A triple gap does not change under a cyclic shift of the three vectors. -/
theorem gap_rotate (first second third : Fin 3 → ℝ) :
    lightTripleGap first second third = lightTripleGap second third first := by
  simp only [lightTripleGap]
  abel

/-- A positive semidefinite real form is nonnegative at each vector. -/
theorem quad_nonneg {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosSemidef) (x : Fin 3 → ℝ) :
    0 ≤ x ⬝ᵥ (X *ᵥ x) := by
  have h := hX.dotProduct_mulVec_nonneg x
  rwa [star_trivial] at h

/-- A positive semidefinite real form with value zero at a vector kills the vector. -/
theorem mulVec_eq_zero_of_quad {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosSemidef)
    {x : Fin 3 → ℝ} (hx : x ⬝ᵥ (X *ᵥ x) = 0) : X *ᵥ x = 0 := by
  have h := hX.dotProduct_mulVec_zero_iff x
  rw [star_trivial] at h
  exact h.mp hx

/-- The square norm of a real vector is nonnegative. -/
theorem dot_self_nonneg' (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- The square norm of a nonzero real vector is positive. -/
theorem dot_self_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rcases (dot_self_nonneg' x).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hx

/-! ## Polynomial identities in dimension three -/

/-- **The rank-two update of a determinant.**  For each `3 × 3` matrix,
`det (F + p pᵀ - g gᵀ) = det F + pᵀ adj(F) p - gᵀ adj(F) g - (p × g)ᵀ F (p × g)`. -/
theorem det_add_sub_atom (form : Matrix (Fin 3) (Fin 3) ℝ) (light gone : Fin 3 → ℝ) :
    (form + atomMatrix light - atomMatrix gone).det
      = form.det + light ⬝ᵥ (form.adjugate *ᵥ light) - gone ⬝ᵥ (form.adjugate *ᵥ gone)
        - (light ⨯₃ gone) ⬝ᵥ (form *ᵥ (light ⨯₃ gone)) := by
  simp only [det_fin_three, adjugate_fin_three, atomMatrix, Matrix.add_apply,
    Matrix.sub_apply, Matrix.vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_three,
    cross_apply, cons_val_zero,
    cons_val_one, head_cons, cons_val_two, tail_cons, of_apply]
  ring

/-- **The adjugate has rank one modulo the determinant.**  For each `3 × 3` matrix the
two by two minor of the adjugate form is the determinant times a form. -/
theorem adjugate_minor (form : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    x ⬝ᵥ (form.adjugate *ᵥ x) * (y ⬝ᵥ (form.adjugate *ᵥ y))
        - x ⬝ᵥ (form.adjugate *ᵥ y) * (y ⬝ᵥ (form.adjugate *ᵥ x))
      = form.det * ((x ⨯₃ y) ⬝ᵥ (form *ᵥ (x ⨯₃ y))) := by
  simp only [det_fin_three, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three,
    cross_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons, of_apply]
  ring

/-- **The frame identity of the cross product.**
`|n|² (p × g) + n × ((n ⬝ g) p - (n ⬝ p) g) = (n ⬝ (p × g)) n`. -/
theorem cross_frame (n p g : Fin 3 → ℝ) :
    (n ⬝ᵥ n) • (p ⨯₃ g) + n ⨯₃ ((n ⬝ᵥ g) • p - (n ⬝ᵥ p) • g)
      = (n ⬝ᵥ (p ⨯₃ g)) • n := by
  funext i
  fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The Cramer identity, crossed with `n`.**
`(u ⬝ (w × n)) (n × d) = (d ⬝ (w × n)) (n × u) + (u ⬝ (d × n)) (n × w)`. -/
theorem cross_cramer (n u w d : Fin 3 → ℝ) :
    (u ⬝ᵥ (w ⨯₃ n)) • (n ⨯₃ d)
      = (d ⬝ᵥ (w ⨯₃ n)) • (n ⨯₃ u) + (u ⬝ᵥ (d ⨯₃ n)) • (n ⨯₃ w) := by
  funext i
  fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The triple product of two differences. -/
theorem triple_sub (n x y z : Fin 3 → ℝ) :
    (z - x) ⬝ᵥ ((z - y) ⨯₃ n)
      = x ⬝ᵥ (y ⨯₃ n) + y ⬝ᵥ (z ⨯₃ n) + z ⬝ᵥ (x ⨯₃ n) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply, cons_val_zero,
    cons_val_one, head_cons, cons_val_two, tail_cons]
  ring

/-- The triple product against a fourth vector. -/
theorem triple_frame (n x y z : Fin 3 → ℝ) :
    (n ⬝ᵥ n) * (x ⬝ᵥ (y ⨯₃ z))
      = (n ⬝ᵥ z) * (x ⬝ᵥ (y ⨯₃ n)) + (n ⬝ᵥ x) * (y ⬝ᵥ (z ⨯₃ n))
        + (n ⬝ᵥ y) * (z ⬝ᵥ (x ⨯₃ n)) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    head_cons, cons_val_two, tail_cons]
  ring

/-- Three points on the level `n ⬝ x = 1`: the triple product of two differences and
`n` is `|n|²` times the triple product of the points. -/
theorem triple_sub_of_level {n x y z : Fin 3 → ℝ} (hx : n ⬝ᵥ x = 1) (hy : n ⬝ᵥ y = 1)
    (hz : n ⬝ᵥ z = 1) :
    (z - x) ⬝ᵥ ((z - y) ⨯₃ n) = (n ⬝ᵥ n) * (x ⬝ᵥ (y ⨯₃ z)) := by
  rw [triple_sub, triple_frame n x y z, hx, hy, hz]
  ring

/-- The triple product of three scaled vectors. -/
theorem triple_smul (r s t : ℝ) (x y z : Fin 3 → ℝ) :
    (r • x) ⬝ᵥ ((s • y) ⨯₃ (t • z)) = r * s * t * (x ⬝ᵥ (y ⨯₃ z)) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
  ring

/-! ## The heavy gap and the light vector -/

/-- A form of a positive semidefinite gap, expanded at a difference. -/
theorem quad_sub {A : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Aᵀ = A) (X Y : Fin 3 → ℝ) :
    (X - Y) ⬝ᵥ (A *ᵥ (X - Y))
      = X ⬝ᵥ (A *ᵥ X) - 2 * (X ⬝ᵥ (A *ᵥ Y)) + Y ⬝ᵥ (A *ᵥ Y) := by
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, dot_mulVec_comm hsym Y X]
  ring

/-- A bilinear form, expanded at two differences. -/
theorem bilin_sub_sub (A : Matrix (Fin 3) (Fin 3) ℝ) (X X' Y Y' : Fin 3 → ℝ) :
    (X - X') ⬝ᵥ (A *ᵥ (Y - Y'))
      = X ⬝ᵥ (A *ᵥ Y) - X ⬝ᵥ (A *ᵥ Y') - X' ⬝ᵥ (A *ᵥ Y) + X' ⬝ᵥ (A *ᵥ Y') := by
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  ring

/-- The three light conditions make the heavy gap plus the light atom injective. -/
theorem gap_add_atom_injective {a₁ a₂ a₃ q : Fin 3 → ℝ}
    (hheavy : (lightTripleGap a₁ a₂ a₃).PosSemidef)
    (hone : (lightTripleGap q a₂ a₃).PosSemidef) (htwo : (lightTripleGap a₁ q a₃).PosSemidef)
    (hthree : (lightTripleGap a₁ a₂ q).PosSemidef) {y : Fin 3 → ℝ}
    (hy : (lightTripleGap a₁ a₂ a₃ + atomMatrix q) *ᵥ y = 0) : y = 0 := by
  have hzero : y ⬝ᵥ ((lightTripleGap a₁ a₂ a₃ + atomMatrix q) *ᵥ y) = 0 := by
    rw [hy, dotProduct_zero]
  rw [add_mulVec, dotProduct_add, quad_atom, quad_gap] at hzero
  have k₀ := quad_nonneg hheavy y
  have k₁ := quad_nonneg hone y
  have k₂ := quad_nonneg htwo y
  have k₃ := quad_nonneg hthree y
  rw [quad_gap] at k₀ k₁ k₂ k₃
  have hyy : y ⬝ᵥ y = 0 := by
    nlinarith [sq_nonneg (a₁ ⬝ᵥ y), sq_nonneg (a₂ ⬝ᵥ y), sq_nonneg (a₃ ⬝ᵥ y),
      sq_nonneg (q ⬝ᵥ y), dot_self_nonneg' y]
  exact dotProduct_self_eq_zero.mp hyy

/-- The heavy atoms are a basis: their triple product is not zero. -/
theorem triple_ne_zero_of_heavy {a₁ a₂ a₃ : Fin 3 → ℝ}
    (hheavy : (lightTripleGap a₁ a₂ a₃).PosSemidef) : a₁ ⬝ᵥ (a₂ ⨯₃ a₃) ≠ 0 := by
  intro htriple
  rw [triple_product_eq_det] at htriple
  obtain ⟨y, hyne, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htriple
  have h₁ : a₁ ⬝ᵥ y = 0 := by
    have h := congrFun hy 0
    simpa [mulVec] using h
  have h₂ : a₂ ⬝ᵥ y = 0 := by
    have h := congrFun hy 1
    simpa [mulVec] using h
  have h₃ : a₃ ⬝ᵥ y = 0 := by
    have h := congrFun hy 2
    simpa [mulVec] using h
  have k := quad_nonneg hheavy y
  rw [quad_gap, h₁, h₂, h₃] at k
  have hpos := dot_self_pos hyne
  linarith

/-- The adjugate form at the light vector is the determinant of the heavy gap plus the
light atom, and it is positive. -/
theorem light_det_pos {A : Matrix (Fin 3) (Fin 3) ℝ} {q : Fin 3 → ℝ} (hA : A.PosSemidef)
    (hdet : A.det = 0) (hinj : ∀ y, (A + atomMatrix q) *ᵥ y = 0 → y = 0) :
    0 < q ⬝ᵥ (A.adjugate *ᵥ q) := by
  have hsum : (A + atomMatrix q).det = q ⬝ᵥ (A.adjugate *ᵥ q) := by
    rw [det_add_atomMatrix_fin_three, hdet, zero_add]
  have hpsd : (A + atomMatrix q).PosSemidef := hA.add (posSemidef_atomMatrix q)
  have hne : (A + atomMatrix q).det ≠ 0 := by
    intro h0
    obtain ⟨y, hyne, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hyne (hinj y hy)
  rw [← hsum]
  exact lt_of_le_of_ne hpsd.det_nonneg (Ne.symm hne)

/-- The adjugate of a singular matrix, applied to a vector, gives a null vector. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hdet : A.det = 0)
    (q : Fin 3 → ℝ) : A *ᵥ (A.adjugate *ᵥ q) = 0 := by
  rw [mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]

/-- **The adjugate of a singular symmetric matrix is a rank-one form.**
`(qᵀ N q) (xᵀ N x) = (n ⬝ x)²` with `N = adj A` and `n = N q`. -/
theorem adjugate_rankOne {A : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Aᵀ = A) (hdet : A.det = 0)
    (q x : Fin 3 → ℝ) :
    q ⬝ᵥ (A.adjugate *ᵥ q) * (x ⬝ᵥ (A.adjugate *ᵥ x)) = ((A.adjugate *ᵥ q) ⬝ᵥ x) ^ 2 := by
  have hN : (A.adjugate)ᵀ = A.adjugate := by rw [adjugate_transpose, hsym]
  have h := adjugate_minor A x q
  rw [hdet, zero_mul, dot_mulVec_comm hN q x] at h
  rw [dotProduct_comm (A.adjugate *ᵥ q) x]
  linear_combination h

/-- The kernel of the heavy gap meets the plane `n ⬝ x = 0` only at zero. -/
theorem eq_zero_of_kernel {A : Matrix (Fin 3) (Fin 3) ℝ} {q n x : Fin 3 → ℝ} {κ : ℝ}
    (hinj : ∀ y, (A + atomMatrix q) *ᵥ y = 0 → y = 0) (hAn : A *ᵥ n = 0)
    (hqn : q ⬝ᵥ n = κ) (hκ : κ ≠ 0) (hnn : n ⬝ᵥ n ≠ 0) (hx : A *ᵥ x = 0)
    (hnx : n ⬝ᵥ x = 0) : x = 0 := by
  have h₁ : A *ᵥ (κ • x - (q ⬝ᵥ x) • n) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hx, hAn, smul_zero, smul_zero, sub_zero]
  have h₂ : q ⬝ᵥ (κ • x - (q ⬝ᵥ x) • n) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hqn, smul_eq_mul, smul_eq_mul]
    ring
  have hy : (A + atomMatrix q) *ᵥ (κ • x - (q ⬝ᵥ x) • n) = 0 := by
    rw [add_mulVec, h₁, zero_add, atomMatrix, vecMulVec_mulVec_eq, h₂, zero_smul]
  have hzero := hinj _ hy
  have hdot : n ⬝ᵥ (κ • x - (q ⬝ᵥ x) • n) = 0 := by rw [hzero, dotProduct_zero]
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hnx, smul_eq_mul, smul_eq_mul]
    at hdot
  have hqx : q ⬝ᵥ x = 0 := by
    have hprod : (q ⬝ᵥ x) * (n ⬝ᵥ n) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exact absurd h hnn
  rw [hqx, zero_smul, sub_zero] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left hκ

/-- **No heavy atom is orthogonal to the null vector (TH1, step 5).**  The gap of the
light vector and the two kept atoms is positive semidefinite.  The probe
`κ ν - (q ⬝ ν) n` with `ν` the cross product of the two kept atoms gives the value
`-κ² |ν|²` if the left atom is orthogonal to `n`. -/
theorem light_reading_ne_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    {gone kept₁ kept₂ q n : Fin 3 → ℝ} {κ : ℝ}
    (hA : A = lightTripleGap gone kept₁ kept₂) (hsym : Aᵀ = A) (hAn : A *ᵥ n = 0)
    (hqn : q ⬝ᵥ n = κ) (hκ : κ ≠ 0) (htriple : gone ⬝ᵥ (kept₁ ⨯₃ kept₂) ≠ 0)
    (hlight : (A + atomMatrix q - atomMatrix gone).PosSemidef) : n ⬝ᵥ gone ≠ 0 := by
  intro hgone
  have hk₁ : kept₁ ⬝ᵥ (kept₁ ⨯₃ kept₂) = 0 := dot_self_cross kept₁ kept₂
  have hk₂ : kept₂ ⬝ᵥ (kept₁ ⨯₃ kept₂) = 0 := dot_cross_self kept₁ kept₂
  have hne : kept₁ ⨯₃ kept₂ ≠ 0 := by
    intro h
    apply htriple
    rw [h, dotProduct_zero]
  have hνν := dot_self_pos hne
  have hqx : q ⬝ᵥ (κ • (kept₁ ⨯₃ kept₂) - (q ⬝ᵥ (kept₁ ⨯₃ kept₂)) • n) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hqn, smul_eq_mul, smul_eq_mul]
    ring
  have hgx : gone ⬝ᵥ (κ • (kept₁ ⨯₃ kept₂) - (q ⬝ᵥ (kept₁ ⨯₃ kept₂)) • n)
      = κ * (gone ⬝ᵥ (kept₁ ⨯₃ kept₂)) := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_comm gone n, hgone,
      smul_eq_mul, smul_eq_mul]
    ring
  have hAx : A *ᵥ (κ • (kept₁ ⨯₃ kept₂) - (q ⬝ᵥ (kept₁ ⨯₃ kept₂)) • n)
      = κ • (A *ᵥ (kept₁ ⨯₃ kept₂)) := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hAn, smul_zero, sub_zero]
  have hnAν : n ⬝ᵥ (A *ᵥ (kept₁ ⨯₃ kept₂)) = 0 := by
    rw [dot_mulVec_comm hsym, hAn, dotProduct_zero]
  have hνAν : (kept₁ ⨯₃ kept₂) ⬝ᵥ (A *ᵥ (kept₁ ⨯₃ kept₂))
      = (gone ⬝ᵥ (kept₁ ⨯₃ kept₂)) ^ 2 - (kept₁ ⨯₃ kept₂) ⬝ᵥ (kept₁ ⨯₃ kept₂) := by
    rw [hA, quad_gap, hk₁, hk₂]
    ring
  have hxAx : (κ • (kept₁ ⨯₃ kept₂) - (q ⬝ᵥ (kept₁ ⨯₃ kept₂)) • n)
        ⬝ᵥ (A *ᵥ (κ • (kept₁ ⨯₃ kept₂) - (q ⬝ᵥ (kept₁ ⨯₃ kept₂)) • n))
      = κ ^ 2 * ((gone ⬝ᵥ (kept₁ ⨯₃ kept₂)) ^ 2
          - (kept₁ ⨯₃ kept₂) ⬝ᵥ (kept₁ ⨯₃ kept₂)) := by
    rw [hAx, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_dotProduct, hnAν, hνAν,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hquad := quad_nonneg hlight (κ • (kept₁ ⨯₃ kept₂) - (q ⬝ᵥ (kept₁ ⨯₃ kept₂)) • n)
  rw [quad_add_sub_atom, hxAx, hqx, hgx] at hquad
  have hκ2 : 0 < κ ^ 2 := lt_of_le_of_ne (sq_nonneg κ) (Ne.symm (pow_ne_zero 2 hκ))
  nlinarith [mul_pos hκ2 hνν]

/-- The form of the heavy gap at the cross product of `n` and a vector. -/
def crossForm (A : Matrix (Fin 3) (Fin 3) ℝ) (n z : Fin 3 → ℝ) : ℝ :=
  (n ⨯₃ z) ⬝ᵥ (A *ᵥ (n ⨯₃ z))

/-- **The paraboloid equation of a singular light gap.**  The determinant of
`A + p pᵀ - g gᵀ` is zero, and `g` is not orthogonal to `n`.  Then `p` is not orthogonal
to `n`, and `|n|⁴ ((n ⬝ g)⁻² - (n ⬝ p)⁻²) = κ Q (p / (n ⬝ p) - g / (n ⬝ g))`. -/
theorem light_equation {A : Matrix (Fin 3) (Fin 3) ℝ} {n p g : Fin 3 → ℝ} {κ : ℝ}
    (hsym : Aᵀ = A) (hA : A.PosSemidef) (hdet : A.det = 0) (hAn : A *ᵥ n = 0)
    (hκ : 0 < κ) (hrank : ∀ x, κ * (x ⬝ᵥ (A.adjugate *ᵥ x)) = (n ⬝ᵥ x) ^ 2)
    (hg : n ⬝ᵥ g ≠ 0) (hsing : (A + atomMatrix p - atomMatrix g).det = 0) :
    n ⬝ᵥ p ≠ 0 ∧
      (n ⬝ᵥ n) ^ 2 * ((n ⬝ᵥ g)⁻¹ ^ 2 - (n ⬝ᵥ p)⁻¹ ^ 2)
        = κ * crossForm A n ((n ⬝ᵥ p)⁻¹ • p - (n ⬝ᵥ g)⁻¹ • g) := by
  have hexp := det_add_sub_atom A p g
  rw [hsing, hdet] at hexp
  have hp := hrank p
  have hg' := hrank g
  have hone : (n ⬝ᵥ p) ^ 2 - (n ⬝ᵥ g) ^ 2 = κ * ((p ⨯₃ g) ⬝ᵥ (A *ᵥ (p ⨯₃ g))) := by
    linear_combination (-1 : ℝ) * hp + hg' - κ * hexp
  have hQ : 0 ≤ (p ⨯₃ g) ⬝ᵥ (A *ᵥ (p ⨯₃ g)) := quad_nonneg hA _
  have hgpos : 0 < (n ⬝ᵥ g) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg))
  have hs : n ⬝ᵥ p ≠ 0 := by
    intro h0
    rw [h0] at hone
    nlinarith [mul_nonneg hκ.le hQ]
  refine ⟨hs, ?_⟩
  have hscale : (n ⬝ᵥ g) • p - (n ⬝ᵥ p) • g
      = ((n ⬝ᵥ g) * (n ⬝ᵥ p)) • ((n ⬝ᵥ p)⁻¹ • p - (n ⬝ᵥ g)⁻¹ • g) := by
    rw [smul_sub, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one,
      mul_comm (n ⬝ᵥ g) (n ⬝ᵥ p), mul_assoc, mul_inv_cancel₀ hg, mul_one]
  have hcross : n ⨯₃ ((n ⬝ᵥ g) • p - (n ⬝ᵥ p) • g)
      = ((n ⬝ᵥ g) * (n ⬝ᵥ p)) • (n ⨯₃ ((n ⬝ᵥ p)⁻¹ • p - (n ⬝ᵥ g)⁻¹ • g)) := by
    rw [hscale, map_smul]
  have hZ := eq_sub_of_add_eq (cross_frame n p g)
  rw [hcross] at hZ
  have hnAW : n ⬝ᵥ (A *ᵥ (n ⨯₃ ((n ⬝ᵥ p)⁻¹ • p - (n ⬝ᵥ g)⁻¹ • g))) = 0 := by
    rw [dot_mulVec_comm hsym, hAn, dotProduct_zero]
  have hQ1 : ((n ⬝ᵥ n) • (p ⨯₃ g)) ⬝ᵥ (A *ᵥ ((n ⬝ᵥ n) • (p ⨯₃ g)))
      = (n ⬝ᵥ n) ^ 2 * ((p ⨯₃ g) ⬝ᵥ (A *ᵥ (p ⨯₃ g))) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hQ2 : ((n ⬝ᵥ n) • (p ⨯₃ g)) ⬝ᵥ (A *ᵥ ((n ⬝ᵥ n) • (p ⨯₃ g)))
      = ((n ⬝ᵥ g) * (n ⬝ᵥ p)) ^ 2 * crossForm A n ((n ⬝ᵥ p)⁻¹ • p - (n ⬝ᵥ g)⁻¹ • g) := by
    rw [hZ, mulVec_sub, mulVec_smul, mulVec_smul, hAn, smul_zero, zero_sub, dotProduct_neg,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      hnAW, crossForm, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have key : (n ⬝ᵥ n) ^ 2 * ((n ⬝ᵥ p) ^ 2 - (n ⬝ᵥ g) ^ 2)
      = κ * (((n ⬝ᵥ g) * (n ⬝ᵥ p)) ^ 2
          * crossForm A n ((n ⬝ᵥ p)⁻¹ • p - (n ⬝ᵥ g)⁻¹ • g)) := by
    rw [hone, ← hQ2, hQ1]
    ring
  have hμs : ((n ⬝ᵥ g) * (n ⬝ᵥ p)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hg hs)
  have hginv : (n ⬝ᵥ g) * (n ⬝ᵥ g)⁻¹ = 1 := mul_inv_cancel₀ hg
  have hpinv : (n ⬝ᵥ p) * (n ⬝ᵥ p)⁻¹ = 1 := mul_inv_cancel₀ hs
  apply mul_left_cancel₀ hμs
  linear_combination key
    + (n ⬝ᵥ n) ^ 2 * (n ⬝ᵥ p) ^ 2 * ((n ⬝ᵥ g) * (n ⬝ᵥ g)⁻¹ + 1) * hginv
    - (n ⬝ᵥ n) ^ 2 * (n ⬝ᵥ g) ^ 2 * ((n ⬝ᵥ p) * (n ⬝ᵥ p)⁻¹ + 1) * hpinv

/-- **Two linear equations fix the point.**  The points `v` and `v'` lie on the level
`n ⬝ x = 1`.  They have the same differences of the cross form against `c₁, c₂` and
against `c₁, c₃`, and the three points `cᵢ` span with `n`.  Then `v = v'`.  This is the
step that needs the real field. -/
theorem plane_point_unique {A : Matrix (Fin 3) (Fin 3) ℝ} {n c₁ c₂ c₃ v v' : Fin 3 → ℝ}
    (hsym : Aᵀ = A) (hA : A.PosSemidef) (hnn : n ⬝ᵥ n ≠ 0)
    (hker : ∀ x, A *ᵥ x = 0 → n ⬝ᵥ x = 0 → x = 0)
    (hv : n ⬝ᵥ v = 1) (hv' : n ⬝ᵥ v' = 1)
    (hbasis : (c₁ - c₂) ⬝ᵥ ((c₁ - c₃) ⨯₃ n) ≠ 0)
    (h₂ : crossForm A n (v - c₁) - crossForm A n (v - c₂)
      = crossForm A n (v' - c₁) - crossForm A n (v' - c₂))
    (h₃ : crossForm A n (v - c₁) - crossForm A n (v - c₃)
      = crossForm A n (v' - c₁) - crossForm A n (v' - c₃)) : v = v' := by
  simp only [crossForm, map_sub, quad_sub hsym] at h₂ h₃
  have e₂ : (n ⨯₃ (v - v')) ⬝ᵥ (A *ᵥ (n ⨯₃ (c₁ - c₂))) = 0 := by
    rw [map_sub, map_sub, bilin_sub_sub]
    linarith
  have e₃ : (n ⨯₃ (v - v')) ⬝ᵥ (A *ᵥ (n ⨯₃ (c₁ - c₃))) = 0 := by
    rw [map_sub, map_sub, bilin_sub_sub]
    linarith
  have hcr := congrArg (fun z => (n ⨯₃ (v - v')) ⬝ᵥ (A *ᵥ z))
    (cross_cramer n (c₁ - c₂) (c₁ - c₃) (v - v'))
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, e₂, e₃,
    mul_zero, add_zero] at hcr
  have hQD : (n ⨯₃ (v - v')) ⬝ᵥ (A *ᵥ (n ⨯₃ (v - v'))) = 0 :=
    (mul_eq_zero.mp hcr).resolve_left hbasis
  have hAD := mulVec_eq_zero_of_quad hA hQD
  have hD : n ⨯₃ (v - v') = 0 := hker _ hAD (dot_self_cross n (v - v'))
  have hnd : n ⬝ᵥ (v - v') = 0 := by rw [dotProduct_sub, hv, hv', sub_self]
  have hlag := cross_dot_cross n (v - v') n (v - v')
  rw [hD, zero_dotProduct, hnd, zero_mul, sub_zero] at hlag
  have hdd : (v - v') ⬝ᵥ (v - v') = 0 := by
    rcases mul_eq_zero.mp hlag.symm with h | h
    · exact absurd h hnn
    · exact h
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdd)

end LightAtom

open LightAtom

/-- **THE LIGHT-ATOM LEMMA, STRONG FORM.**  The heavy gap of `a₁, a₂, a₃` is positive
semidefinite and singular.  The light vector `q` makes the three gaps `{q, a₂, a₃}`,
`{a₁, q, a₃}` and `{a₁, a₂, q}` positive semidefinite and singular.  A second vector `q'`
makes the same three gaps singular.  Then `q' = q` or `q' = -q`.  The statement is
real-only: over the complex field the light vector is not unique. -/
theorem lightAtom_eq_or_eq_neg_of_det_eq_zero {a₁ a₂ a₃ q q' : Fin 3 → ℝ}
    (hheavy : (lightTripleGap a₁ a₂ a₃).PosSemidef)
    (hheavyDet : (lightTripleGap a₁ a₂ a₃).det = 0)
    (hone : (lightTripleGap q a₂ a₃).PosSemidef) (htwo : (lightTripleGap a₁ q a₃).PosSemidef)
    (hthree : (lightTripleGap a₁ a₂ q).PosSemidef)
    (honeDet : (lightTripleGap q a₂ a₃).det = 0) (htwoDet : (lightTripleGap a₁ q a₃).det = 0)
    (hthreeDet : (lightTripleGap a₁ a₂ q).det = 0)
    (honeDet' : (lightTripleGap q' a₂ a₃).det = 0)
    (htwoDet' : (lightTripleGap a₁ q' a₃).det = 0)
    (hthreeDet' : (lightTripleGap a₁ a₂ q').det = 0) :
    q' = q ∨ q' = -q := by
  have hinj : ∀ y, (lightTripleGap a₁ a₂ a₃ + atomMatrix q) *ᵥ y = 0 → y = 0 :=
    fun y hy => gap_add_atom_injective hheavy hone htwo hthree hy
  have hτ := triple_ne_zero_of_heavy hheavy
  have hsym := gap_transpose a₁ a₂ a₃
  have hg₁ : ∀ p, lightTripleGap p a₂ a₃
      = lightTripleGap a₁ a₂ a₃ + atomMatrix p - atomMatrix a₁ := fun p => by
    simp only [lightTripleGap]
    abel
  have hg₂ : ∀ p, lightTripleGap a₁ p a₃
      = lightTripleGap a₁ a₂ a₃ + atomMatrix p - atomMatrix a₂ := fun p => by
    simp only [lightTripleGap]
    abel
  have hg₃ : ∀ p, lightTripleGap a₁ a₂ p
      = lightTripleGap a₁ a₂ a₃ + atomMatrix p - atomMatrix a₃ := fun p => by
    simp only [lightTripleGap]
    abel
  have hA₂ : lightTripleGap a₁ a₂ a₃ = lightTripleGap a₂ a₃ a₁ := gap_rotate a₁ a₂ a₃
  have hA₃ : lightTripleGap a₁ a₂ a₃ = lightTripleGap a₃ a₁ a₂ := by
    rw [hA₂, gap_rotate a₂ a₃ a₁]
  rw [hg₁ q] at hone honeDet
  rw [hg₁ q'] at honeDet'
  rw [hg₂ q] at htwo htwoDet
  rw [hg₂ q'] at htwoDet'
  rw [hg₃ q] at hthree hthreeDet
  rw [hg₃ q'] at hthreeDet'
  obtain ⟨A, hAdef⟩ : ∃ A, lightTripleGap a₁ a₂ a₃ = A := ⟨_, rfl⟩
  rw [hAdef] at hheavy hheavyDet hone htwo hthree
  rw [hAdef] at honeDet htwoDet hthreeDet honeDet' htwoDet' hthreeDet'
  rw [hAdef] at hinj hsym hA₂ hA₃
  obtain ⟨n, hn⟩ : ∃ n, n = A.adjugate *ᵥ q := ⟨_, rfl⟩
  have hκ : 0 < q ⬝ᵥ n := by
    rw [hn]
    exact light_det_pos hheavy hheavyDet hinj
  have hAn : A *ᵥ n = 0 := by
    rw [hn]
    exact mulVec_adjugate_mulVec hheavyDet q
  have hrank : ∀ x, (q ⬝ᵥ n) * (x ⬝ᵥ (A.adjugate *ᵥ x)) = (n ⬝ᵥ x) ^ 2 := fun x => by
    rw [hn]
    exact adjugate_rankOne hsym hheavyDet q x
  have hnn : n ⬝ᵥ n ≠ 0 := by
    intro h
    have hn0 : n = 0 := dotProduct_self_eq_zero.mp h
    rw [hn0, dotProduct_zero] at hκ
    exact lt_irrefl 0 hκ
  have hker : ∀ x, A *ᵥ x = 0 → n ⬝ᵥ x = 0 → x = 0 :=
    fun x hx hnx => eq_zero_of_kernel hinj hAn rfl hκ.ne' hnn hx hnx
  have hτ₂ : a₂ ⬝ᵥ (a₃ ⨯₃ a₁) ≠ 0 := by
    rwa [← triple_product_permutation a₁ a₂ a₃]
  have hτ₃ : a₃ ⬝ᵥ (a₁ ⨯₃ a₂) ≠ 0 := by
    rwa [← triple_product_permutation a₂ a₃ a₁, ← triple_product_permutation a₁ a₂ a₃]
  have hμ₁ : n ⬝ᵥ a₁ ≠ 0 :=
    light_reading_ne_zero hAdef.symm hsym hAn rfl hκ.ne' hτ hone
  have hμ₂ : n ⬝ᵥ a₂ ≠ 0 :=
    light_reading_ne_zero hA₂ hsym hAn rfl hκ.ne' hτ₂ htwo
  have hμ₃ : n ⬝ᵥ a₃ ≠ 0 :=
    light_reading_ne_zero hA₃ hsym hAn rfl hκ.ne' hτ₃ hthree
  obtain ⟨hs, he₁⟩ := light_equation hsym hheavy hheavyDet hAn hκ hrank hμ₁ honeDet
  obtain ⟨-, he₂⟩ := light_equation hsym hheavy hheavyDet hAn hκ hrank hμ₂ htwoDet
  obtain ⟨-, he₃⟩ := light_equation hsym hheavy hheavyDet hAn hκ hrank hμ₃ hthreeDet
  obtain ⟨hs', he₁'⟩ := light_equation hsym hheavy hheavyDet hAn hκ hrank hμ₁ honeDet'
  obtain ⟨-, he₂'⟩ := light_equation hsym hheavy hheavyDet hAn hκ hrank hμ₂ htwoDet'
  obtain ⟨-, he₃'⟩ := light_equation hsym hheavy hheavyDet hAn hκ hrank hμ₃ hthreeDet'
  have hlevel : ∀ x : Fin 3 → ℝ, n ⬝ᵥ x ≠ 0 → n ⬝ᵥ ((n ⬝ᵥ x)⁻¹ • x) = 1 := fun x hx => by
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hx]
  have h₂ : crossForm A n ((n ⬝ᵥ q)⁻¹ • q - (n ⬝ᵥ a₁)⁻¹ • a₁)
        - crossForm A n ((n ⬝ᵥ q)⁻¹ • q - (n ⬝ᵥ a₂)⁻¹ • a₂)
      = crossForm A n ((n ⬝ᵥ q')⁻¹ • q' - (n ⬝ᵥ a₁)⁻¹ • a₁)
        - crossForm A n ((n ⬝ᵥ q')⁻¹ • q' - (n ⬝ᵥ a₂)⁻¹ • a₂) := by
    apply mul_left_cancel₀ hκ.ne'
    linear_combination -he₁ + he₂ + he₁' - he₂'
  have h₃ : crossForm A n ((n ⬝ᵥ q)⁻¹ • q - (n ⬝ᵥ a₁)⁻¹ • a₁)
        - crossForm A n ((n ⬝ᵥ q)⁻¹ • q - (n ⬝ᵥ a₃)⁻¹ • a₃)
      = crossForm A n ((n ⬝ᵥ q')⁻¹ • q' - (n ⬝ᵥ a₁)⁻¹ • a₁)
        - crossForm A n ((n ⬝ᵥ q')⁻¹ • q' - (n ⬝ᵥ a₃)⁻¹ • a₃) := by
    apply mul_left_cancel₀ hκ.ne'
    linear_combination -he₁ + he₃ + he₁' - he₃'
  have hbasis : ((n ⬝ᵥ a₁)⁻¹ • a₁ - (n ⬝ᵥ a₂)⁻¹ • a₂)
      ⬝ᵥ (((n ⬝ᵥ a₁)⁻¹ • a₁ - (n ⬝ᵥ a₃)⁻¹ • a₃) ⨯₃ n) ≠ 0 := by
    rw [triple_sub_of_level (hlevel a₂ hμ₂) (hlevel a₃ hμ₃) (hlevel a₁ hμ₁),
      ← triple_product_permutation, triple_smul]
    exact mul_ne_zero hnn (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hμ₁)
      (inv_ne_zero hμ₂)) (inv_ne_zero hμ₃)) hτ)
  have hvv : (n ⬝ᵥ q)⁻¹ • q = (n ⬝ᵥ q')⁻¹ • q' :=
    plane_point_unique hsym hheavy hnn hker (hlevel q hs) (hlevel q' hs') hbasis h₂ h₃
  have hss : (n ⬝ᵥ q') ^ 2 = (n ⬝ᵥ q) ^ 2 := by
    rw [hvv] at he₁
    have h := mul_left_cancel₀ (pow_ne_zero 2 hnn) (he₁.trans he₁'.symm)
    have hinv : ((n ⬝ᵥ q) ^ 2)⁻¹ = ((n ⬝ᵥ q') ^ 2)⁻¹ := by
      rw [← inv_pow, ← inv_pow]
      linarith
    exact (inv_inj.mp hinv).symm
  have hq : q = (n ⬝ᵥ q) • ((n ⬝ᵥ q)⁻¹ • q) := by
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hq' : q' = (n ⬝ᵥ q') • ((n ⬝ᵥ q)⁻¹ • q) := by
    rw [hvv, smul_smul, mul_inv_cancel₀ hs', one_smul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hss with h | h
  · left
    rw [hq', h, ← hq]
  · right
    rw [hq', h, neg_smul, ← hq]

/-- **THE LIGHT-ATOM LEMMA.**  The heavy gap of `a₁, a₂, a₃` is tight, and each of the
two vectors `q` and `q'` makes the three gaps `{q, a₂, a₃}`, `{a₁, q, a₃}` and
`{a₁, a₂, q}` tight.  Then `q' = q` or `q' = -q`.  The statement is real-only. -/
theorem lightAtom_eq_or_eq_neg {a₁ a₂ a₃ q q' : Fin 3 → ℝ}
    (hheavy : IsTightGap (lightTripleGap a₁ a₂ a₃))
    (hone : IsTightGap (lightTripleGap q a₂ a₃)) (htwo : IsTightGap (lightTripleGap a₁ q a₃))
    (hthree : IsTightGap (lightTripleGap a₁ a₂ q))
    (hone' : IsTightGap (lightTripleGap q' a₂ a₃))
    (htwo' : IsTightGap (lightTripleGap a₁ q' a₃))
    (hthree' : IsTightGap (lightTripleGap a₁ a₂ q')) :
    q' = q ∨ q' = -q :=
  lightAtom_eq_or_eq_neg_of_det_eq_zero hheavy.1 hheavy.2 hone.1 htwo.1 hthree.1 hone.2
    htwo.2 hthree.2 hone'.2 htwo'.2 hthree'.2

/-- A tight triple of distinct labels has a tight triple gap. -/
theorem isTightGap_of_isTightSubset {size : ℕ} {D : WeightedDesign size 3} {x y z : Fin size}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (htight : IsTightSubset D {x, y, z}) :
    IsTightGap (lightTripleGap (D.atom x) (D.atom y) (D.atom z)) := by
  have hgap : subsetSum D {x, y, z} - 1 = lightTripleGap (D.atom x) (D.atom y) (D.atom z) := by
    rw [subsetSum_triple_of_ne D hxy hxz hyz, lightTripleGap]
  obtain ⟨hdom, hnot⟩ := htight
  rw [Dominates, hgap] at hdom
  rw [hgap] at hnot
  refine ⟨hdom, ?_⟩
  by_contra hne
  exact hnot (hdom.posDef_iff_det_ne_zero.mpr hne)

/-- **THE DESIGN FORM: A C-CONFIGURATION FORCES A PARALLEL PAIR.**  At a design of rank
three, the triple `{j, k, l}` is tight.  The two labels `c` and `c'` are outside the
triple, and each of the six triples `c + p` and `c' + p` (`p` a pair of `{j, k, l}`) is
tight.  Then `D.atom c' = D.atom c` or `D.atom c' = -D.atom c`.  Tight means: the triple
dominates, and it does not dominate strictly.  The statement is real-only. -/
theorem atom_eq_or_eq_neg_of_cConfiguration {size : ℕ} (D : WeightedDesign size 3)
    {j k l c c' : Fin size} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hcj : c ≠ j) (hck : c ≠ k) (hcl : c ≠ l)
    (hc'j : c' ≠ j) (hc'k : c' ≠ k) (hc'l : c' ≠ l)
    (hheavy : IsTightSubset D {j, k, l})
    (hckl : IsTightSubset D {c, k, l}) (hcjl : IsTightSubset D {c, j, l})
    (hcjk : IsTightSubset D {c, j, k})
    (hc'kl : IsTightSubset D {c', k, l}) (hc'jl : IsTightSubset D {c', j, l})
    (hc'jk : IsTightSubset D {c', j, k}) :
    D.atom c' = D.atom c ∨ D.atom c' = -D.atom c := by
  have tH := isTightGap_of_isTightSubset hjk hjl hkl hheavy
  have t₁ := isTightGap_of_isTightSubset hck hcl hkl hckl
  have t₂ := isTightGap_of_isTightSubset hcj hcl hjl hcjl
  have t₃ := isTightGap_of_isTightSubset hcj hck hjk hcjk
  have t₁' := isTightGap_of_isTightSubset hc'k hc'l hkl hc'kl
  have t₂' := isTightGap_of_isTightSubset hc'j hc'l hjl hc'jl
  have t₃' := isTightGap_of_isTightSubset hc'j hc'k hjk hc'jk
  rw [gap_swap] at t₂ t₂'
  rw [gap_rotate] at t₃ t₃'
  exact lightAtom_eq_or_eq_neg tH t₁ t₂ t₃ t₁' t₂' t₃'

/-- **A PRIMITIVE DESIGN HAS NO C-CONFIGURATION.**  At a primitive design of rank three,
no tight triple `{j, k, l}` and two distinct labels `c ≠ c'` outside it make the six
triples `c + p` and `c' + p` tight.  The statement is real-only. -/
theorem not_isPrimitiveDesign_of_cConfiguration {size : ℕ} (D : WeightedDesign size 3)
    {j k l c c' : Fin size} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hcj : c ≠ j) (hck : c ≠ k) (hcl : c ≠ l)
    (hc'j : c' ≠ j) (hc'k : c' ≠ k) (hc'l : c' ≠ l) (hcc' : c ≠ c')
    (hheavy : IsTightSubset D {j, k, l})
    (hckl : IsTightSubset D {c, k, l}) (hcjl : IsTightSubset D {c, j, l})
    (hcjk : IsTightSubset D {c, j, k})
    (hc'kl : IsTightSubset D {c', k, l}) (hc'jl : IsTightSubset D {c', j, l})
    (hc'jk : IsTightSubset D {c', j, k}) :
    ¬ IsPrimitiveDesign D := by
  intro hprim
  rcases atom_eq_or_eq_neg_of_cConfiguration D hjk hjl hkl hcj hck hcl hc'j hc'k hc'l
      hheavy hckl hcjl hcjk hc'kl hc'jl hc'jk with h | h
  · exact hprim c c' 1 hcc' (by rw [one_smul]; exact h)
  · exact hprim c c' (-1) hcc' (by rw [neg_one_smul]; exact h)

/-! ## The count lemma: seventeen triples of `Fin 6` hold a C-configuration -/

/-- A C-configuration in a family of triples of `Fin 6`: a triple `{j, k, l}` of the
family and two distinct labels `c` and `c'` outside it, with the six triples `c + p` and
`c' + p` (`p` a pair of `{j, k, l}`) in the family.  The sixth label is free. -/
def IsCConfiguration (family : Finset (Finset (Fin 6))) (j k l c c' : Fin 6) : Prop :=
  j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ c ≠ j ∧ c ≠ k ∧ c ≠ l ∧ c' ≠ j ∧ c' ≠ k ∧ c' ≠ l ∧ c ≠ c' ∧
    {j, k, l} ∈ family ∧ {c, k, l} ∈ family ∧ {c, j, l} ∈ family ∧ {c, j, k} ∈ family ∧
    {c', k, l} ∈ family ∧ {c', j, l} ∈ family ∧ {c', j, k} ∈ family

namespace LightAtom

/-- **A light point.**  A family of at most three triples of `Fin 6` has a point `w` that
at most one of the triples avoids.  Each triple avoids three points, so the counts of
the avoided triples have the sum `3 |family| ≤ 9`, and six counts of two or more have
the sum `12` or more. -/
theorem exists_point_avoid_le_one (missing : Finset (Finset (Fin 6)))
    (hcard : ∀ T ∈ missing, T.card = 3) (hsize : missing.card ≤ 3) :
    ∃ w : Fin 6, (missing.filter fun T => w ∉ T).card ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hcompl : ∀ T ∈ missing, (Finset.univ.filter fun w : Fin 6 => w ∉ T).card = 3 := by
    intro T hT
    have hset : (Finset.univ.filter fun w : Fin 6 => w ∉ T) = Tᶜ := by
      ext w
      simp
    rw [hset, Finset.card_compl, Fintype.card_fin, hcard T hT]
  have hswap : ∑ w : Fin 6, (missing.filter fun T => w ∉ T).card
      = ∑ T ∈ missing, (Finset.univ.filter fun w : Fin 6 => w ∉ T).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hcompl, Finset.sum_const, smul_eq_mul] at hswap
  have hlow : ∑ _w : Fin 6, 2 ≤ ∑ w : Fin 6, (missing.filter fun T => w ∉ T).card :=
    Finset.sum_le_sum fun w _ => hcon w
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlow
  omega

/-- Two shifts of a point of `Fin 6` are distinct from the point and from each other. -/
theorem shift_ne (w : Fin 6) : w + 1 ≠ w + 2 ∧ w + 1 ≠ w ∧ w + 2 ≠ w := by
  fin_cases w <;> decide

end LightAtom

/-- **SEVENTEEN TRIPLES HOLD A C-CONFIGURATION.**  Each family of seventeen or more
triples of `Fin 6` contains a C-configuration.  At most three triples are missing.  A
point `w` exists that at most one missing triple avoids
(`Gtz.LightAtom.exists_point_avoid_le_one`).  Take a pair `{c, c'}` off `w` inside that
missing triple, and take the triple `{j, k, l}` of the three remaining labels.  The seven
triples of the configuration avoid `w`, and none of them contains the pair, so none of
them is missing.  An exhaustive count by script (not a kernel fact) finds 30 families of
sixteen triples with no C-configuration, so the bound seventeen is sharp. -/
theorem exists_isCConfiguration_of_seventeen_le_card (family : Finset (Finset (Fin 6)))
    (hfamily : ∀ T ∈ family, T.card = 3) (hcard : 17 ≤ family.card) :
    ∃ j k l c c' : Fin 6, IsCConfiguration family j k l c c' := by
  classical
  have hsub : family ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) :=
    fun T hT => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hfamily T hT⟩
  have hallCard : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).card = 20 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rfl
  have hmissingCard :
      (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) \ family).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hsub, hallCard]
    omega
  have hmissingTriple : ∀ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) \ family,
      T.card = 3 :=
    fun T hT => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hT).1).2
  obtain ⟨w, hw⟩ := LightAtom.exists_point_avoid_le_one _ hmissingTriple hmissingCard
  obtain ⟨c, c', hcc', hcw, hc'w, hpair⟩ : ∃ c c' : Fin 6, c ≠ c' ∧ c ≠ w ∧ c' ≠ w ∧
      ∀ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) \ family,
        w ∉ T → c ∈ T ∧ c' ∈ T := by
    by_cases hex : ∃ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) \ family, w ∉ T
    · obtain ⟨T, hT, hwT⟩ := hex
      have hTcard := hmissingTriple T hT
      obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hTeq⟩ := Finset.card_eq_three.mp hTcard
      refine ⟨p₁, p₂, h₁₂, ?_, ?_, ?_⟩
      · intro h
        apply hwT
        rw [hTeq, ← h]
        simp
      · intro h
        apply hwT
        rw [hTeq, ← h]
        simp
      · intro T' hT' hwT'
        have heq : T' = T := Finset.card_le_one.mp hw T' (Finset.mem_filter.mpr ⟨hT', hwT'⟩)
          T (Finset.mem_filter.mpr ⟨hT, hwT⟩)
        rw [heq, hTeq]
        simp
    · push Not at hex
      obtain ⟨h₁₂, h₁, h₂⟩ := LightAtom.shift_ne w
      exact ⟨w + 1, w + 2, h₁₂, h₁, h₂, fun T hT hwT => absurd (hex T hT) hwT⟩
  have hthree : ((Finset.univ : Finset (Fin 6)) \ {w, c, c'}).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_eq_three.mpr ⟨w, c, c', hcw.symm, hc'w.symm, hcc', rfl⟩]
  obtain ⟨j, k, l, hjk, hjl, hkl, hH⟩ := Finset.card_eq_three.mp hthree
  have hmemH : ∀ x, x ∈ ({j, k, l} : Finset (Fin 6)) → x ≠ w ∧ x ≠ c ∧ x ≠ c' := by
    intro x hx
    rw [← hH] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    exact hx
  obtain ⟨hjw, hjc, hjc'⟩ := hmemH j (by simp)
  obtain ⟨hkw, hkc, hkc'⟩ := hmemH k (by simp)
  obtain ⟨hlw, hlc, hlc'⟩ := hmemH l (by simp)
  have hin : ∀ T : Finset (Fin 6), T.card = 3 → w ∉ T → ¬ (c ∈ T ∧ c' ∈ T) → T ∈ family := by
    intro T hT hwT hnot
    by_contra hTF
    exact hnot (hpair T (Finset.mem_sdiff.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩, hTF⟩) hwT)
  refine ⟨j, k, l, c, c', hjk, hjl, hkl, hjc.symm, hkc.symm, hlc.symm, hjc'.symm, hkc'.symm,
    hlc'.symm, hcc', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hin _ (Finset.card_eq_three.mpr ⟨j, k, l, hjk, hjl, hkl, rfl⟩)
      (by simp [hjw.symm, hkw.symm, hlw.symm]) (by simp [hjc.symm, hkc.symm, hlc.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c, k, l, hkc.symm, hlc.symm, hkl, rfl⟩)
      (by simp [hcw.symm, hkw.symm, hlw.symm]) (by simp [hcc'.symm, hkc'.symm, hlc'.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c, j, l, hjc.symm, hlc.symm, hjl, rfl⟩)
      (by simp [hcw.symm, hjw.symm, hlw.symm]) (by simp [hcc'.symm, hjc'.symm, hlc'.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c, j, k, hjc.symm, hkc.symm, hjk, rfl⟩)
      (by simp [hcw.symm, hjw.symm, hkw.symm]) (by simp [hcc'.symm, hjc'.symm, hkc'.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c', k, l, hkc'.symm, hlc'.symm, hkl, rfl⟩)
      (by simp [hc'w.symm, hkw.symm, hlw.symm]) (by simp [hcc', hkc.symm, hlc.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c', j, l, hjc'.symm, hlc'.symm, hjl, rfl⟩)
      (by simp [hc'w.symm, hjw.symm, hlw.symm]) (by simp [hcc', hjc.symm, hlc.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c', j, k, hjc'.symm, hkc'.symm, hjk, rfl⟩)
      (by simp [hc'w.symm, hjw.symm, hkw.symm]) (by simp [hcc', hjc.symm, hkc.symm])

/-! ## The crux corollary -/

/-- The scaled atom of a crux: `√(t_c / (t_c + v)) g_c` with `v` the chart value.  The
congruence by `diag (1 / √(t_c + v))` takes the shifted chart block of an argmax triple
to the Gram gap of these atoms. -/
noncomputable def cruxScaledAtom (crux : SixThreeCrux) (atomIndex : Fin 6) : Fin 3 → ℝ :=
  (Real.sqrt (crux.design.weight atomIndex)
      / Real.sqrt (crux.design.weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)))
    • crux.design.atom atomIndex

namespace LightAtom

/-- Three distinct labels give an injective vector of labels. -/
theorem vec3_injective {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (![x, y, z] : Fin 3 → Fin 6) := by
  have hyx := hxy.symm
  have hzx := hxz.symm
  have hzy := hyz.symm
  intro i i' h
  fin_cases i <;> fin_cases i' <;> simp_all

/-- The range of the vector of three labels is the triple. -/
theorem range_vec3 (x y z : Fin 6) :
    Set.range (![x, y, z] : Fin 3 → Fin 6) = ↑({x, y, z} : Finset (Fin 6)) := by
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty]
  ext w
  simp
  tauto

end LightAtom

/-- **AN ARGMAX TRIPLE OF A CRUX IS TIGHT FOR THE SCALED ATOMS.**  Each triple `C` of the
argmax family has the block value `v`, so the shifted block `W[C] - v 1` is positive
semidefinite and singular.  The congruence by `diag (1 / √(t_c + v))` (positive by
`Gtz.SixThreeCrux.weight_add_value_pos`) and the square transpose flip make the gap of
the scaled atoms tight. -/
theorem SixThreeCrux.isTightGap_cruxScaledAtom (crux : SixThreeCrux) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hmem : ({x, y, z} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    IsTightGap (lightTripleGap (cruxScaledAtom crux x) (cruxScaledAtom crux y)
      (cruxScaledAtom crux z)) := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hpos : ∀ atomIndex, 0 < crux.design.weight atomIndex
      + chartObjective (chartPointOfDesign crux.design) :=
    fun atomIndex => crux.weight_add_value_pos hdata atomIndex
  obtain ⟨hcard, hbound⟩ := (mem_chartArgmaxFamily_iff _ _).mp hmem
  rw [chartBlockValue, dite_eq_left hcard, chartGapRaw_chartConfig] at hbound
  have hceil := lambdaMinMat_gap_submatrix_le_chartObjective (chartPointOfDesign crux.design)
    hcard
  rw [chartGapRaw_chartConfig] at hceil
  have hinj := LightAtom.vec3_injective hxy hxz hyz
  have hrange : Set.range (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hcard)
      = Set.range (![x, y, z] : Fin 3 → Fin 6) := by
    rw [Finset.range_orderEmbOfFin, LightAtom.range_vec3]
  have hvalue : lambdaMinMat ((chartPointGap (chartPointOfDesign crux.design)).submatrix
      ![x, y, z] ![x, y, z]) = chartObjective (chartPointOfDesign crux.design) := by
    rw [← lambdaMinMat_submatrix_eq_of_range_eq _ _ _
      (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hcard).injective hinj hrange]
    exact le_antisymm hceil hbound
  have hsym : ((chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
      ![x, y, z])ᵀ = (chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
      ![x, y, z] := by
    rw [Matrix.transpose_submatrix, chartPointGap_transpose]
  have hpsd := (le_lambdaMinMat_iff_posSemidef_sub_smul_one _ hsym
    (chartObjective (chartPointOfDesign crux.design))).mp hvalue.ge
  have hherm : ((chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
      ![x, y, z]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
  have hdet : ((chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
      ![x, y, z] - chartObjective (chartPointOfDesign crux.design) • 1).det = 0 := by
    obtain ⟨eigenVec, hunit, heigen⟩ := exists_unit_eigenvector_lambdaMinMat _ hherm
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨eigenVec, ?_, ?_⟩
    · intro h0
      rw [h0, dotProduct_zero] at hunit
      exact zero_ne_one hunit
    · funext i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, heigen i,
        hvalue, Pi.smul_apply, smul_eq_mul, sub_self, Pi.zero_apply]
  have hchart : (chartPointOfDesign crux.design).chart = projectionOfDesign crux.design := rfl
  have hweight : (chartPointOfDesign crux.design).weight = crux.design.weight := rfl
  set value := chartObjective (chartPointOfDesign crux.design) with hvalueDef
  set rows : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i coord => cruxScaledAtom crux (![x, y, z] i) coord with hrows
  set scale : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal fun i => (Real.sqrt (crux.design.weight (![x, y, z] i) + value))⁻¹
    with hscale
  have hcongr : rows * rowsᵀ - 1
      = scale * ((chartPointGap (chartPointOfDesign crux.design)).submatrix ![x, y, z]
          ![x, y, z] - value • 1) * scaleᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hscale, Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hσ := Real.mul_self_sqrt (hpos (![x, y, z] i)).le
    have hσne : Real.sqrt (crux.design.weight (![x, y, z] i) + value) ≠ 0 :=
      (Real.sqrt_pos.mpr (hpos (![x, y, z] i))).ne'
    have hu := mul_inv_cancel₀ hσne
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.transpose_apply, hrows,
        Matrix.of_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, chartPointGap,
        hchart, hweight, Matrix.diagonal_apply_eq, projectionOfDesign_apply,
        cruxScaledAtom, Pi.smul_apply, dotProduct, Fin.sum_univ_three]
      rw [← hvalueDef]
      linear_combination (Real.sqrt (crux.design.weight (![x, y, z] i) + value)
          * (Real.sqrt (crux.design.weight (![x, y, z] i) + value))⁻¹ + 1) * hu
        - (Real.sqrt (crux.design.weight (![x, y, z] i) + value))⁻¹ ^ 2 * hσ
    · have hpick : ![x, y, z] i ≠ ![x, y, z] j := fun h => hij (hinj h)
      simp only [Matrix.sub_apply, Matrix.transpose_apply, hrows,
        Matrix.of_apply, Matrix.one_apply_ne hij,
        Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, chartPointGap,
        hchart, hweight, Matrix.diagonal_apply_ne _ hpick, projectionOfDesign_apply,
        cruxScaledAtom, Pi.smul_apply, dotProduct, Fin.sum_univ_three]
      rw [← hvalueDef]
      ring
  have hKpsd : (rows * rowsᵀ - 1).PosSemidef := by
    rw [hcongr]
    exact hpsd.mul_mul_conjTranspose_same scale
  have hKdet : (rows * rowsᵀ - 1).det = 0 := by
    rw [hcongr, Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul]
  have hsum : rowsᵀ * rows - 1
      = lightTripleGap (cruxScaledAtom crux x) (cruxScaledAtom crux y)
          (cruxScaledAtom crux z) := by
    rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three, lightTripleGap]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← hsum]
    exact (posSemidef_transpose_mul_sub_one_comm rows).mpr hKpsd
  · rw [← hsum, det_transpose_mul_sub_one_comm]
    exact hKdet

/-- **NO CRUX HAS A C-CONFIGURATION IN ITS ARGMAX FAMILY.**  The seven argmax triples are
tight for the scaled atoms (`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`).  The
light-atom lemma makes the scaled atoms `c` and `c'` parallel, so the design atoms `c`
and `c'` are parallel, against `Gtz.SixThreeCrux.hasNoParallelPair`.  The statement is
real-only.  A 256-bit numerical check of the coordinator (not a kernel fact) finds a
complex crux of count fourteen with a C-configuration in its argmax family and no
parallel pair. -/
theorem SixThreeCrux.false_of_cConfiguration_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {j k l c c' : Fin 6}
    (hconfig : IsCConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      j k l c c') : False := by
  obtain ⟨hjk, hjl, hkl, hcj, hck, hcl, hc'j, hc'k, hc'l, hcc', hH, h₁, h₂, h₃, h₁', h₂', h₃'⟩ :=
    hconfig
  have tH := crux.isTightGap_cruxScaledAtom hjk hjl hkl hH
  have t₁ := crux.isTightGap_cruxScaledAtom hck hcl hkl h₁
  have t₂ := crux.isTightGap_cruxScaledAtom hcj hcl hjl h₂
  have t₃ := crux.isTightGap_cruxScaledAtom hcj hck hjk h₃
  have t₁' := crux.isTightGap_cruxScaledAtom hc'k hc'l hkl h₁'
  have t₂' := crux.isTightGap_cruxScaledAtom hc'j hc'l hjl h₂'
  have t₃' := crux.isTightGap_cruxScaledAtom hc'j hc'k hjk h₃'
  rw [gap_swap] at t₂ t₂'
  rw [gap_rotate] at t₃ t₃'
  have hpar := lightAtom_eq_or_eq_neg tH t₁ t₂ t₃ t₁' t₂' t₃'
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hfactor : ∀ atomIndex, 0 < Real.sqrt (crux.design.weight atomIndex)
      / Real.sqrt (crux.design.weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) := fun atomIndex =>
    div_pos (Real.sqrt_pos.mpr (crux.design.weight_pos atomIndex))
      (Real.sqrt_pos.mpr (crux.weight_add_value_pos hdata atomIndex))
  set κ := Real.sqrt (crux.design.weight c)
      / Real.sqrt (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
    with hκ
  set κ' := Real.sqrt (crux.design.weight c')
      / Real.sqrt (crux.design.weight c' + chartObjective (chartPointOfDesign crux.design))
    with hκ'
  have hκ'ne : κ' ≠ 0 := (hfactor c').ne'
  have hback : crux.design.atom c' = κ'⁻¹ • (κ' • crux.design.atom c') := by
    rw [smul_smul, inv_mul_cancel₀ hκ'ne, one_smul]
  apply crux.hasNoParallelPair
  rcases hpar with h | h
  · refine ⟨c, c', κ'⁻¹ * κ, hcc', ?_⟩
    have h' : κ' • crux.design.atom c' = κ • crux.design.atom c := h
    rw [hback, h', smul_smul]
  · refine ⟨c, c', -(κ'⁻¹ * κ), hcc', ?_⟩
    have h' : κ' • crux.design.atom c' = -(κ • crux.design.atom c) := h
    rw [hback, h', smul_neg, smul_smul, neg_smul]

/-- **AT MOST SIXTEEN ACTIVE BLOCKS AT A CRUX.**  A crux with seventeen or more argmax
triples holds a C-configuration in its argmax family
(`Gtz.exists_isCConfiguration_of_seventeen_le_card`), and no crux holds one
(`Gtz.SixThreeCrux.false_of_cConfiguration_mem_chartArgmaxFamily`).  Real-only. -/
theorem SixThreeCrux.card_chartArgmaxFamily_le_sixteen (crux : SixThreeCrux) :
    (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 16 := by
  by_contra hmany
  have hfamily : ∀ T ∈ chartArgmaxFamily (chartPointOfDesign crux.design), T.card = 3 :=
    fun T hT => ((mem_chartArgmaxFamily_iff _ T).mp hT).1
  obtain ⟨j, k, l, c, c', hconfig⟩ :=
    exists_isCConfiguration_of_seventeen_le_card _ hfamily (by omega)
  exact crux.false_of_cConfiguration_mem_chartArgmaxFamily hconfig

/-- **THE RUNGS SEVENTEEN TO TWENTY OF THE INDEX LADDER.**  No `(6,3)` counterexample has
seventeen or more active blocks.  With rung four (`Gtz.isSixThreeActiveCountExcluded_four`)
and the floor five of the tree, the residual of the ladder is the counts `5` to `16`.
Real-only. -/
theorem isSixThreeActiveCountExcluded_of_seventeen_le (count : ℕ) (hcount : 17 ≤ count) :
    IsSixThreeActiveCountExcluded count := by
  intro crux hequal
  have hceiling := crux.card_chartArgmaxFamily_le_sixteen
  omega

end Gtz
