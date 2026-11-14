/-
# Three orthogonal pairs: a full-pair triple is above (agent LA21)

## What this module does

It is the kernel text of Theorem O' of agent OC2 (report `oc2_report.txt`, sections 3 and 9).
Three pairs `(uₚ, vₚ)` of orthonormal vectors of `ℝ³` have positive weights `sₚ, tₚ` with
`sₚ + tₚ < 1`.  Put `S = Σₚ (sₚ uₚ uₚᵀ + tₚ vₚ vₚᵀ)`.  A transversal has one atom of each pair, and
its gap is `K = (the sum of its three dyads) - S`.  A full-pair triple has the two atoms of a
pair `p` and one atom `x` of an other pair, and its gap is `uₚ uₚᵀ + vₚ vₚᵀ + x xᵀ - S`.

**Theorem O'.**  The gap of each of the eight transversals has a determinant that is not
negative, and the six atoms are not in one plane.  Then the gap of one of the twelve full-pair
triples has a positive determinant (`Gtz.OctahedronO.exists_fullPair_det_pos`).  If also
`S < 1` on the plane of each pair, this gap is positive definite
(`Gtz.OctahedronO.exists_fullPair_posDef`).

## The proof

Put `Πₚ = uₚ uₚᵀ + vₚ vₚᵀ`, `Δₚ = uₚ uₚᵀ - vₚ vₚᵀ`, `eₚ = uₚ × vₚ`, `aₚ = 1 - sₚ - tₚ`,
`bₚ = tₚ - sₚ` and `M = Σₚ Πₚ - 2 S = Σₚ (aₚ Πₚ + bₚ Δₚ)`.

1. **One variable** (`det_add_smul_pairDiff`): for each matrix `A` the number
   `det (A + x Δ) - (1 - x²) eᵀ A e` is affine in `x`.  A polynomial identity with no hypothesis
   on the pair.
2. **The cube** (`cube_identity`, `cube_nonneg`, `face_cube`): the number
   `det X(τ) - Σₚ (1 - τₚ²) eₚᵀ X(τ) eₚ` with `X(τ) = M + Σₚ τₚ Δₚ` is affine in each `τₚ`.  It
   is not negative at the eight vertices, so it is not negative in the cube.
3. **A face** (`face_bound`, `face_ineq`): at the two points `τ = ± (unit vector of q)` the
   prune of the four full-pair triples of the face gives
   `a_q (G_p + G_r - G_q + V²) ≤ 2 (|b_p| + |b_r|) G_q`.
4. **The volume** (`volume_bound`): at the point `τ = -b` the matrix is `Σₚ aₚ Πₚ`, and its
   determinant has a closed form in the weights and the normals.
5. **The count** (`count`): the three face inequalities and the volume inequality give
   `G₁ = G₂ = G₃ = 0`.  Then the three normals are parallel and the atoms are in one plane.
6. **The eigenvalue step** (`posDef_of_plane_of_det_pos`): a symmetric matrix that is positive
   on a plane and has a positive determinant is positive definite.

## Deviations from the hand text

The steps 7 and 8 of the hand text have no division and no choice of a sign in the kernel
text.  The two inequalities of a face (`ε = 1` and `ε = -1`) have the weights `(1 - b_q) / 2`
and `(1 + b_q) / 2`, and the term of `tr (Δ_q B_q)` goes away.  The count is a sum of the three
face inequalities with the factors `a_p a_r` and the volume inequality.  The result is
`4 a₁ a₂ a₃ V² + Σ_q G_q (a_r ξ_p + a_p ξ_r) ≤ 0` with `ξ_p = 1 - (a_p + |b_p|)² > 0`.

## The crux form

No crux has the octahedron (the class with the mask 31200) as its argmax family:
`Gtz.SixThreeCrux.false_of_octahedron_chartArgmaxFamily` and
`Gtz.SixThreeCrux.false_of_class31200_eq_chartArgmaxFamily`.  The bridge has three parts.

1. **Lemma O of HF14 in the chart** (`sandwich_apply_eq_zero_of_separated`): two labels that
   each active subset separates have the entry zero in `P Ξ P`, for the chart `P` and the
   assembly `Ξ` of a chart datum.
2. **The level conic is positive definite** (`assemblyRangeBlock_posDef`): the range block
   `Ω = Vᵀ Ξ V` is positive semidefinite (`Gtz.assemblyRangeBlock_posSemidef`) and regular
   (`Gtz.SixThreeCrux.hasRegularAssemblyQuadric`).  The matrix `6 Ω` reads one at each scaled
   atom.
3. **The sphere gauge.**  With a root `Rᵀ R = 6 Ω` the vectors `R a_c` are unit vectors, the two
   vectors of a separated pair are orthogonal, the level weights `t_c + v` have the frame
   operator `S = R Rᵀ`, and each gap is the congruence image of the gap of the scaled atoms.

The hypothesis of the crux form is an equality of families.  A family that holds the
octahedron and one more triple is not in the scope: Lemma O needs that each triple of the
family is a transversal.

## Field status

Real-only as used: the eigenvalue step and the sign steps are real.
-/
import Mathlib
import Gtz.Wave.PairIdentity
import Gtz.Wave.TwinEleven
import Gtz.Wave.LevelConicPencil
import Gtz.Wave.CruxUnitNormalForm
import Gtz.Wave.RegularAssemblyQuadric

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace OctahedronO

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The two forms of a pair -/

/-- The sum of the two dyads of a pair: `u uᵀ + v vᵀ`.  For an orthonormal pair it is the
projection to the plane of the pair. -/
def pairSum (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix u + atomMatrix v

/-- The difference of the two dyads of a pair: `u uᵀ - v vᵀ`. -/
def pairDiff (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix u - atomMatrix v

/-- The quadratic form of the sum of the two dyads. -/
theorem quad_pairSum (u v n : Fin 3 → ℝ) :
    n ⬝ᵥ (pairSum u v *ᵥ n) = (u ⬝ᵥ n) ^ 2 + (v ⬝ᵥ n) ^ 2 := by
  rw [pairSum, add_mulVec, dotProduct_add, quad_atom, quad_atom]

/-- The quadratic form of the difference of the two dyads. -/
theorem quad_pairDiff (u v n : Fin 3 → ℝ) :
    n ⬝ᵥ (pairDiff u v *ᵥ n) = (u ⬝ᵥ n) ^ 2 - (v ⬝ᵥ n) ^ 2 := by
  rw [pairDiff, sub_mulVec, dotProduct_sub, quad_atom, quad_atom]

/-- The difference of the two dyads is zero at the cross product of the pair. -/
theorem quad_pairDiff_cross (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (pairDiff u v *ᵥ (u ⨯₃ v)) = 0 := by
  rw [quad_pairDiff, dot_self_cross, dot_cross_self]
  ring

/-! ## Polynomial identities with no hypothesis on the vectors -/

/-- **ONE VARIABLE (OC2, section 9, L2 and L3).**  For each matrix `A`, each pair `u, v` and each
number `x`: the determinant of `A + x Δ` is the affine interpolation of its values at `x = 1`
and `x = -1`, plus `(1 - x²) eᵀ A e` with `e = u × v`.  The reason: the adjugate of `Δ` is
`-e eᵀ`, and the determinant of `Δ` is zero.  A polynomial identity. -/
theorem det_add_smul_pairDiff (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) (x : ℝ) :
    (A + x • pairDiff u v).det
      = (1 + x) / 2 * (A + pairDiff u v).det + (1 - x) / 2 * (A - pairDiff u v).det
        + (1 - x ^ 2) * ((u ⨯₃ v) ⬝ᵥ (A *ᵥ (u ⨯₃ v))) := by
  simp only [Matrix.det_fin_three, pairDiff, atomMatrix, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, cross_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The identity of one variable at `x = 0`: the determinant of `A` is the mean of the
determinants of `A + Δ` and `A - Δ`, plus `eᵀ A e`. -/
theorem det_eq_half (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    A.det = (A + pairDiff u v).det / 2 + (A - pairDiff u v).det / 2
      + (u ⨯₃ v) ⬝ᵥ (A *ᵥ (u ⨯₃ v)) := by
  have h := det_add_smul_pairDiff A u v 0
  rw [zero_smul, add_zero] at h
  linarith

/-- **The dyad of a cross product.**  For each two vectors `u, v`:
`(u × v) (u × v)ᵀ = (|u|² |v|² - (u ⬝ v)²) 1 - |v|² u uᵀ - |u|² v vᵀ + (u ⬝ v) (u vᵀ + v uᵀ)`.
A polynomial identity. -/
theorem atomMatrix_cross (u v : Fin 3 → ℝ) :
    atomMatrix (u ⨯₃ v)
      = ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (v ⬝ᵥ v) • atomMatrix u - (u ⬝ᵥ u) • atomMatrix v
        + (u ⬝ᵥ v) • (vecMulVec u v + vecMulVec v u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [atomMatrix, Matrix.vecMulVec_apply, cross_apply, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The dot product of `u` with `(u × v) × w`. -/
theorem dot_cross_cross_left (u v w : Fin 3 → ℝ) :
    u ⬝ᵥ ((u ⨯₃ v) ⨯₃ w) = (u ⬝ᵥ v) * (u ⬝ᵥ w) - (u ⬝ᵥ u) * (v ⬝ᵥ w) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    head_cons, cons_val_two, tail_cons]
  ring

/-- The dot product of `v` with `(u × v) × w`. -/
theorem dot_cross_cross_right (u v w : Fin 3 → ℝ) :
    v ⬝ᵥ ((u ⨯₃ v) ⨯₃ w) = (v ⬝ᵥ v) * (u ⬝ᵥ w) - (u ⬝ᵥ v) * (v ⬝ᵥ w) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    head_cons, cons_val_two, tail_cons]
  ring

/-- The dot product of `u` with `w × (u × v)`. -/
theorem dot_cross_cross_left' (u v w : Fin 3 → ℝ) :
    u ⬝ᵥ (w ⨯₃ (u ⨯₃ v)) = (u ⬝ᵥ u) * (v ⬝ᵥ w) - (u ⬝ᵥ v) * (u ⬝ᵥ w) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    head_cons, cons_val_two, tail_cons]
  ring

/-- The dot product of `v` with `w × (u × v)`. -/
theorem dot_cross_cross_right' (u v w : Fin 3 → ℝ) :
    v ⬝ᵥ (w ⨯₃ (u ⨯₃ v)) = (u ⬝ᵥ v) * (v ⬝ᵥ w) - (v ⬝ᵥ v) * (u ⬝ᵥ w) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    head_cons, cons_val_two, tail_cons]
  ring

/-- **The form of the adjugate at a cross product.**  For each matrix `K` and each two vectors
`u, v`: `(u × v)ᵀ adj(K) (u × v) = (uᵀ K u) (vᵀ K v) - (uᵀ K v) (vᵀ K u)`.  A polynomial
identity. -/
theorem quad_adjugate_cross (K : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (K.adjugate *ᵥ (u ⨯₃ v))
      = (u ⬝ᵥ (K *ᵥ u)) * (v ⬝ᵥ (K *ᵥ v)) - (u ⬝ᵥ (K *ᵥ v)) * (v ⬝ᵥ (K *ᵥ u)) := by
  simp only [Matrix.adjugate_fin_three, cross_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.of_apply]
  ring

/-- **The determinant of a combination of the identity and three dyads.**  A polynomial
identity: `det (c - Σ aᵢ eᵢ eᵢᵀ) = c³ - c² Σ aᵢ |eᵢ|² + c Σ aᵢ aⱼ (|eᵢ|² |eⱼ|² - (eᵢ ⬝ eⱼ)²)
- a₁ a₂ a₃ det[e₁, e₂, e₃]²`. -/
theorem det_frameCombo (c a1 a2 a3 : ℝ) (e1 e2 e3 : Fin 3 → ℝ) :
    (c • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a1 • atomMatrix e1 - a2 • atomMatrix e2
        - a3 • atomMatrix e3).det
      = c ^ 3 - c ^ 2 * (a1 * (e1 ⬝ᵥ e1) + a2 * (e2 ⬝ᵥ e2) + a3 * (e3 ⬝ᵥ e3))
        + c * (a1 * a2 * ((e1 ⬝ᵥ e1) * (e2 ⬝ᵥ e2) - (e1 ⬝ᵥ e2) ^ 2)
          + a1 * a3 * ((e1 ⬝ᵥ e1) * (e3 ⬝ᵥ e3) - (e1 ⬝ᵥ e3) ^ 2)
          + a2 * a3 * ((e2 ⬝ᵥ e2) * (e3 ⬝ᵥ e3) - (e2 ⬝ᵥ e3) ^ 2))
        - a1 * a2 * a3 * (e1 ⬝ᵥ (e2 ⨯₃ e3)) ^ 2 := by
  simp [Matrix.det_fin_three, atomMatrix, Matrix.vecMulVec_apply, cross_apply, dotProduct,
    Fin.sum_univ_three]
  ring

/-! ## An orthonormal pair -/

/-- The cross product of an orthonormal pair is a unit vector. -/
theorem cross_dot_self_eq_one {u v : Fin 3 → ℝ} (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 := by
  rw [cross_dot_cross, huu, hvv, huv, dotProduct_comm v u, huv]
  ring

/-- **The frame identity (OC2, section 9, L1).**  The dyad of the cross product of an
orthonormal pair is the identity minus the two dyads of the pair. -/
theorem atomMatrix_cross_eq {u v : Fin 3 → ℝ} (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) : atomMatrix (u ⨯₃ v) = 1 - pairSum u v := by
  rw [atomMatrix_cross, huu, hvv, huv, pairSum]
  module

/-- The squares of the two dot products of an orthonormal pair with a vector `n`: their sum is
`|n|²` minus the square of the dot product with the normal. -/
theorem pair_sq {u v : Fin 3 → ℝ} (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (n : Fin 3 → ℝ) : (u ⬝ᵥ n) ^ 2 + (v ⬝ᵥ n) ^ 2 = n ⬝ᵥ n - ((u ⨯₃ v) ⬝ᵥ n) ^ 2 := by
  have h := quad_pairSum u v n
  have e : pairSum u v = 1 - atomMatrix (u ⨯₃ v) := by
    rw [atomMatrix_cross_eq huu hvv huv]
    abel
  rw [e, sub_mulVec, one_mulVec, dotProduct_sub, quad_atom] at h
  linear_combination (-1 : ℝ) * h

/-! ## The eigenvalue step -/

/-- **A SYMMETRIC MATRIX THAT IS POSITIVE ON A PLANE AND HAS A POSITIVE DETERMINANT IS POSITIVE
DEFINITE (OC2, step 6 and section 9, L17).**  The plane is the plane of an orthonormal pair
`u, v` with the normal `e = u × v`.

The proof.  Put `α = uᵀ K u`, `β = uᵀ K v`, `γ = vᵀ K v`.  The plane gives `α > 0` and
`α γ - β² > 0`, and `κ = eᵀ adj(K) e = α γ - β²`.  Put `w = adj(K) e`, so `K w = det(K) e`.  For
a vector `z` the probe `n = κ z - (e ⬝ z) w` is in the plane, and
`nᵀ K n = κ² zᵀ K z - κ det(K) (e ⬝ z)²`.  If `zᵀ K z ≤ 0`, then `e ⬝ z = 0`, and `z` is in the
plane.  Real-only. -/
theorem posDef_of_plane_of_det_pos {K : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Kᵀ = K)
    {u v : Fin 3 → ℝ} (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (hplane : ∀ n : Fin 3 → ℝ, n ≠ 0 → n ⬝ᵥ (u ⨯₃ v) = 0 → 0 < n ⬝ᵥ (K *ᵥ n))
    (hdet : 0 < K.det) : K.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
  rw [star_trivial]
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = u ⨯₃ v := ⟨_, rfl⟩
  rw [← he] at hplane
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at huu
    exact zero_ne_one huu
  have hue : u ⬝ᵥ e = 0 := by rw [he]; exact dot_self_cross u v
  have hve : v ⬝ᵥ e = 0 := by rw [he]; exact dot_cross_self u v
  have hα : 0 < u ⬝ᵥ (K *ᵥ u) := hplane u hu0 hue
  have hvu : v ⬝ᵥ (K *ᵥ u) = u ⬝ᵥ (K *ᵥ v) := dot_mulVec_comm hsym v u
  -- the second minor of the plane
  have hminor : 0 < (u ⬝ᵥ (K *ᵥ u)) * (v ⬝ᵥ (K *ᵥ v)) - (u ⬝ᵥ (K *ᵥ v)) ^ 2 := by
    obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ,
        n = (u ⬝ᵥ (K *ᵥ v)) • u - (u ⬝ᵥ (K *ᵥ u)) • v := ⟨_, rfl⟩
    have hnv : n ⬝ᵥ v = -(u ⬝ᵥ (K *ᵥ u)) := by
      rw [hn, sub_dotProduct, smul_dotProduct, smul_dotProduct, huv, hvv]
      simp
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, zero_dotProduct] at hnv
      linarith
    have hne : n ⬝ᵥ e = 0 := by
      rw [hn, sub_dotProduct, smul_dotProduct, smul_dotProduct, hue, hve]
      simp
    have hq := hplane n hn0 hne
    have hexp : n ⬝ᵥ (K *ᵥ n) = (u ⬝ᵥ (K *ᵥ u))
        * ((u ⬝ᵥ (K *ᵥ u)) * (v ⬝ᵥ (K *ᵥ v)) - (u ⬝ᵥ (K *ᵥ v)) ^ 2) := by
      rw [hn]
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hvu]
      ring
    rw [hexp] at hq
    exact (mul_pos_iff_of_pos_left hα).mp hq
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = e ⬝ᵥ (K.adjugate *ᵥ e) := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef, he, quad_adjugate_cross, hvu]
    linarith
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = K.adjugate *ᵥ e := ⟨_, rfl⟩
  have hKw : K *ᵥ w = K.det • e := by
    rw [hw, mulVec_mulVec, mul_adjugate, Matrix.smul_mulVec, one_mulVec]
  have hew : e ⬝ᵥ w = κ := by rw [hw, hκdef]
  -- the probe
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = κ • z - (e ⬝ᵥ z) • w := ⟨_, rfl⟩
  have hne : n ⬝ᵥ e = 0 := by
    rw [hn, sub_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm w e, hew,
      dotProduct_comm z e]
    simp only [smul_eq_mul]
    ring
  have hzw : z ⬝ᵥ (K *ᵥ w) = K.det * (e ⬝ᵥ z) := by
    rw [hKw, dotProduct_smul, smul_eq_mul, dotProduct_comm z e]
  have hwz : w ⬝ᵥ (K *ᵥ z) = K.det * (e ⬝ᵥ z) := by
    rw [dot_mulVec_comm hsym w z, hzw]
  have hww : w ⬝ᵥ (K *ᵥ w) = K.det * κ := by
    rw [hKw, dotProduct_smul, smul_eq_mul, dotProduct_comm w e, hew]
  have hexp : n ⬝ᵥ (K *ᵥ n)
      = κ ^ 2 * (z ⬝ᵥ (K *ᵥ z)) - κ * K.det * (e ⬝ᵥ z) ^ 2 := by
    rw [hn]
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hzw, hwz, hww]
    ring
  have hnn : 0 ≤ n ⬝ᵥ (K *ᵥ n) := by
    by_cases h0 : n = 0
    · rw [h0, mulVec_zero, dotProduct_zero]
    · exact (hplane n h0 hne).le
  rw [hexp] at hnn
  have hez : e ⬝ᵥ z = 0 := by
    have h1 : 0 < κ * K.det := mul_pos hκ hdet
    have h2 : κ ^ 2 * (z ⬝ᵥ (K *ᵥ z)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ) hle
    have h3 : κ * K.det * (e ⬝ᵥ z) ^ 2 ≤ 0 := by linarith
    have h4 : (e ⬝ᵥ z) ^ 2 ≤ 0 := by
      by_contra hpos
      rw [not_le] at hpos
      have := mul_pos h1 hpos
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg _))
  have hpos := hplane z hz (by rw [dotProduct_comm]; exact hez)
  linarith

/-! ## The cube -/

/-- **THE CUBE IDENTITY (OC2, step 1 and section 9, L4 to L6).**  For each matrix `M`, three
pairs and three numbers `x, y, z`: the determinant of `X = M + x Δ₁ + y Δ₂ + z Δ₃` is the
interpolation of its values at the eight vertices of the cube, plus
`Σₚ (1 - τₚ²) eₚᵀ X eₚ`.  Seven uses of the identity of one variable.  No hypothesis on the
pairs. -/
theorem cube_identity (M : Matrix (Fin 3) (Fin 3) ℝ) (u1 v1 u2 v2 u3 v3 : Fin 3 → ℝ)
    (x y z : ℝ) :
    (M + x • pairDiff u1 v1 + y • pairDiff u2 v2 + z • pairDiff u3 v3).det
      = (1 + x) / 2 * ((1 + y) / 2
            * ((1 + z) / 2 * (M + pairDiff u1 v1 + pairDiff u2 v2 + pairDiff u3 v3).det
              + (1 - z) / 2 * (M + pairDiff u1 v1 + pairDiff u2 v2 - pairDiff u3 v3).det)
          + (1 - y) / 2
            * ((1 + z) / 2 * (M + pairDiff u1 v1 - pairDiff u2 v2 + pairDiff u3 v3).det
              + (1 - z) / 2 * (M + pairDiff u1 v1 - pairDiff u2 v2 - pairDiff u3 v3).det))
        + (1 - x) / 2 * ((1 + y) / 2
            * ((1 + z) / 2 * (M - pairDiff u1 v1 + pairDiff u2 v2 + pairDiff u3 v3).det
              + (1 - z) / 2 * (M - pairDiff u1 v1 + pairDiff u2 v2 - pairDiff u3 v3).det)
          + (1 - y) / 2
            * ((1 + z) / 2 * (M - pairDiff u1 v1 - pairDiff u2 v2 + pairDiff u3 v3).det
              + (1 - z) / 2 * (M - pairDiff u1 v1 - pairDiff u2 v2 - pairDiff u3 v3).det))
        + (1 - x ^ 2) * ((u1 ⨯₃ v1) ⬝ᵥ ((M + x • pairDiff u1 v1 + y • pairDiff u2 v2
            + z • pairDiff u3 v3) *ᵥ (u1 ⨯₃ v1)))
        + (1 - y ^ 2) * ((u2 ⨯₃ v2) ⬝ᵥ ((M + x • pairDiff u1 v1 + y • pairDiff u2 v2
            + z • pairDiff u3 v3) *ᵥ (u2 ⨯₃ v2)))
        + (1 - z ^ 2) * ((u3 ⨯₃ v3) ⬝ᵥ ((M + x • pairDiff u1 v1 + y • pairDiff u2 v2
            + z • pairDiff u3 v3) *ᵥ (u3 ⨯₃ v3))) := by
  have hx := det_add_smul_pairDiff (M + y • pairDiff u2 v2 + z • pairDiff u3 v3) u1 v1 x
  have hyp := det_add_smul_pairDiff (M + pairDiff u1 v1 + z • pairDiff u3 v3) u2 v2 y
  have hym := det_add_smul_pairDiff (M - pairDiff u1 v1 + z • pairDiff u3 v3) u2 v2 y
  have hzpp := det_add_smul_pairDiff (M + pairDiff u1 v1 + pairDiff u2 v2) u3 v3 z
  have hzpm := det_add_smul_pairDiff (M + pairDiff u1 v1 - pairDiff u2 v2) u3 v3 z
  have hzmp := det_add_smul_pairDiff (M - pairDiff u1 v1 + pairDiff u2 v2) u3 v3 z
  have hzmm := det_add_smul_pairDiff (M - pairDiff u1 v1 - pairDiff u2 v2) u3 v3 z
  have e0 : M + y • pairDiff u2 v2 + z • pairDiff u3 v3 + x • pairDiff u1 v1
      = M + x • pairDiff u1 v1 + y • pairDiff u2 v2 + z • pairDiff u3 v3 := by abel
  have e1 : M + y • pairDiff u2 v2 + z • pairDiff u3 v3 + pairDiff u1 v1
      = M + pairDiff u1 v1 + z • pairDiff u3 v3 + y • pairDiff u2 v2 := by abel
  have e2 : M + y • pairDiff u2 v2 + z • pairDiff u3 v3 - pairDiff u1 v1
      = M - pairDiff u1 v1 + z • pairDiff u3 v3 + y • pairDiff u2 v2 := by abel
  have e3 : M + pairDiff u1 v1 + z • pairDiff u3 v3 + pairDiff u2 v2
      = M + pairDiff u1 v1 + pairDiff u2 v2 + z • pairDiff u3 v3 := by abel
  have e4 : M + pairDiff u1 v1 + z • pairDiff u3 v3 - pairDiff u2 v2
      = M + pairDiff u1 v1 - pairDiff u2 v2 + z • pairDiff u3 v3 := by abel
  have e5 : M - pairDiff u1 v1 + z • pairDiff u3 v3 + pairDiff u2 v2
      = M - pairDiff u1 v1 + pairDiff u2 v2 + z • pairDiff u3 v3 := by abel
  have e6 : M - pairDiff u1 v1 + z • pairDiff u3 v3 - pairDiff u2 v2
      = M - pairDiff u1 v1 - pairDiff u2 v2 + z • pairDiff u3 v3 := by abel
  rw [e0, e1, e2] at hx
  rw [e3, e4] at hyp
  rw [e5, e6] at hym
  simp only [add_mulVec, sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, quad_pairDiff_cross] at hx hyp hym hzpp hzpm hzmp hzmm ⊢
  linear_combination hx + (1 + x) / 2 * hyp + (1 - x) / 2 * hym
    + (1 + x) / 2 * ((1 + y) / 2) * hzpp + (1 + x) / 2 * ((1 - y) / 2) * hzpm
    + (1 - x) / 2 * ((1 + y) / 2) * hzmp + (1 - x) / 2 * ((1 - y) / 2) * hzmm

/-- **THE CUBE INEQUALITY.**  The determinant of `M ± Δ₁ ± Δ₂ ± Δ₃` is not negative at each of
the eight sign choices.  Then for each point `(x, y, z)` of the cube `[-1, 1]³` the determinant
of `X = M + x Δ₁ + y Δ₂ + z Δ₃` is at least `Σₚ (1 - τₚ²) eₚᵀ X eₚ`. -/
theorem cube_nonneg (M : Matrix (Fin 3) (Fin 3) ℝ) (u1 v1 u2 v2 u3 v3 : Fin 3 → ℝ)
    {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h1 : 0 ≤ (M + pairDiff u1 v1 + pairDiff u2 v2 + pairDiff u3 v3).det)
    (h2 : 0 ≤ (M + pairDiff u1 v1 + pairDiff u2 v2 - pairDiff u3 v3).det)
    (h3 : 0 ≤ (M + pairDiff u1 v1 - pairDiff u2 v2 + pairDiff u3 v3).det)
    (h4 : 0 ≤ (M + pairDiff u1 v1 - pairDiff u2 v2 - pairDiff u3 v3).det)
    (h5 : 0 ≤ (M - pairDiff u1 v1 + pairDiff u2 v2 + pairDiff u3 v3).det)
    (h6 : 0 ≤ (M - pairDiff u1 v1 + pairDiff u2 v2 - pairDiff u3 v3).det)
    (h7 : 0 ≤ (M - pairDiff u1 v1 - pairDiff u2 v2 + pairDiff u3 v3).det)
    (h8 : 0 ≤ (M - pairDiff u1 v1 - pairDiff u2 v2 - pairDiff u3 v3).det) :
    (1 - x ^ 2) * ((u1 ⨯₃ v1) ⬝ᵥ ((M + x • pairDiff u1 v1 + y • pairDiff u2 v2
          + z • pairDiff u3 v3) *ᵥ (u1 ⨯₃ v1)))
        + (1 - y ^ 2) * ((u2 ⨯₃ v2) ⬝ᵥ ((M + x • pairDiff u1 v1 + y • pairDiff u2 v2
          + z • pairDiff u3 v3) *ᵥ (u2 ⨯₃ v2)))
        + (1 - z ^ 2) * ((u3 ⨯₃ v3) ⬝ᵥ ((M + x • pairDiff u1 v1 + y • pairDiff u2 v2
          + z • pairDiff u3 v3) *ᵥ (u3 ⨯₃ v3)))
      ≤ (M + x • pairDiff u1 v1 + y • pairDiff u2 v2 + z • pairDiff u3 v3).det := by
  have hid := cube_identity M u1 v1 u2 v2 u3 v3 x y z
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have wx1 : 0 ≤ (1 + x) / 2 := by linarith
  have wx2 : 0 ≤ (1 - x) / 2 := by linarith
  have wy1 : 0 ≤ (1 + y) / 2 := by linarith
  have wy2 : 0 ≤ (1 - y) / 2 := by linarith
  have wz1 : 0 ≤ (1 + z) / 2 := by linarith
  have wz2 : 0 ≤ (1 - z) / 2 := by linarith
  have hsum := add_nonneg
    (mul_nonneg wx1 (add_nonneg
      (mul_nonneg wy1 (add_nonneg (mul_nonneg wz1 h1) (mul_nonneg wz2 h2)))
      (mul_nonneg wy2 (add_nonneg (mul_nonneg wz1 h3) (mul_nonneg wz2 h4)))))
    (mul_nonneg wx2 (add_nonneg
      (mul_nonneg wy1 (add_nonneg (mul_nonneg wz1 h5) (mul_nonneg wz2 h6)))
      (mul_nonneg wy2 (add_nonneg (mul_nonneg wz1 h7) (mul_nonneg wz2 h8)))))
  linarith

/-- **THE CUBE AT THE CENTER OF A FACE (OC2, (K2') as an inequality, section 9, L14).**  The
determinant of `H ± Δ_p ± Δ_r` is not negative at the four sign choices.  Then
`e_pᵀ H e_p + e_rᵀ H e_r ≤ det H`.  Three uses of the identity of one variable at `x = 0`. -/
theorem face_cube (H : Matrix (Fin 3) (Fin 3) ℝ) (up vp ur vr : Fin 3 → ℝ)
    (hpp : 0 ≤ (H + pairDiff up vp + pairDiff ur vr).det)
    (hpm : 0 ≤ (H + pairDiff up vp - pairDiff ur vr).det)
    (hmp : 0 ≤ (H - pairDiff up vp + pairDiff ur vr).det)
    (hmm : 0 ≤ (H - pairDiff up vp - pairDiff ur vr).det) :
    (up ⨯₃ vp) ⬝ᵥ (H *ᵥ (up ⨯₃ vp)) + (ur ⨯₃ vr) ⬝ᵥ (H *ᵥ (ur ⨯₃ vr)) ≤ H.det := by
  have h0 := det_eq_half H up vp
  have h1 := det_eq_half (H + pairDiff up vp) ur vr
  have h2 := det_eq_half (H - pairDiff up vp) ur vr
  rw [add_mulVec, dotProduct_add] at h1
  rw [sub_mulVec, dotProduct_sub] at h2
  linarith

/-! ## The prune of a face -/

/-- A determinant that is not negative, for an equal matrix. -/
theorem det_nonneg_of_eq {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : 0 ≤ A.det) (e : B = A) :
    0 ≤ B.det := by
  rw [e]
  exact h

/-- A determinant that is not positive, for an equal matrix. -/
theorem det_nonpos_of_eq {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : A.det ≤ 0) (e : B = A) :
    B.det ≤ 0 := by
  rw [e]
  exact h

/-- The product `-(b y)` is at most `|b| G` if `|y| ≤ G`. -/
theorem neg_mul_le_abs_mul {b y G : ℝ} (hy : |y| ≤ G) : -(b * y) ≤ |b| * G :=
  calc -(b * y) ≤ |b * y| := neg_le_abs _
    _ = |b| * |y| := abs_mul b y
    _ ≤ |b| * G := mul_le_mul_of_nonneg_left hy (abs_nonneg b)

/-- **THE PRUNE OF ONE HALF OF A FACE (OC2, steps 3 to 5 and section 9, L9 to L11, L15).**  The
pairs `p` and `r` are orthonormal, and `M = Σ (a Π + b Δ)` on the three pairs.  Put
`H = M + Δ_q`, `e_p = u_p × v_p`, `e_r = u_r × v_r` and `d = e_p × e_r`.  The determinant of
`H ± Δ_p ± Δ_r` is not negative (four transversals), and the determinants of `H + e_p e_pᵀ -
e_r e_rᵀ` and `H - e_p e_pᵀ + e_r e_rᵀ` are not positive (the two full-pair triples of the
face).  Then the face form `e_pᵀ H e_p + e_rᵀ H e_r - dᵀ H d` is not positive.  The conclusion
is this form in the dot products: the terms of `Π_p`, `Π_r` are zero, and the terms of `Δ_p`,
`Δ_r` are `2 e_rᵀ Δ_p e_r` and `2 e_pᵀ Δ_r e_p`. -/
theorem face_bound {up vp ur vr uq vq : Fin 3 → ℝ} {ap bp ar br aq bq : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hpu : up ⬝ᵥ up = 1) (hpv : vp ⬝ᵥ vp = 1) (hp : up ⬝ᵥ vp = 0)
    (hru : ur ⬝ᵥ ur = 1) (hrv : vr ⬝ᵥ vr = 1) (hr : ur ⬝ᵥ vr = 0)
    (hM : M = ap • pairSum up vp + bp • pairDiff up vp + ar • pairSum ur vr
      + br • pairDiff ur vr + aq • pairSum uq vq + bq • pairDiff uq vq)
    (hpp : 0 ≤ (M + pairDiff uq vq + pairDiff up vp + pairDiff ur vr).det)
    (hpm : 0 ≤ (M + pairDiff uq vq + pairDiff up vp - pairDiff ur vr).det)
    (hmp : 0 ≤ (M + pairDiff uq vq - pairDiff up vp + pairDiff ur vr).det)
    (hmm : 0 ≤ (M + pairDiff uq vq - pairDiff up vp - pairDiff ur vr).det)
    (hKr : (M + pairDiff uq vq + pairDiff (up ⨯₃ vp) (ur ⨯₃ vr)).det ≤ 0)
    (hKp : (M + pairDiff uq vq - pairDiff (up ⨯₃ vp) (ur ⨯₃ vr)).det ≤ 0) :
    aq * ((uq ⬝ᵥ (up ⨯₃ vp)) ^ 2 + (vq ⬝ᵥ (up ⨯₃ vp)) ^ 2
          + ((uq ⬝ᵥ (ur ⨯₃ vr)) ^ 2 + (vq ⬝ᵥ (ur ⨯₃ vr)) ^ 2)
          - ((uq ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr))) ^ 2
            + (vq ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr))) ^ 2))
        + (bq + 1) * ((uq ⬝ᵥ (up ⨯₃ vp)) ^ 2 - (vq ⬝ᵥ (up ⨯₃ vp)) ^ 2
          + ((uq ⬝ᵥ (ur ⨯₃ vr)) ^ 2 - (vq ⬝ᵥ (ur ⨯₃ vr)) ^ 2)
          - ((uq ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr))) ^ 2
            - (vq ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr))) ^ 2))
        + 2 * bp * ((up ⬝ᵥ (ur ⨯₃ vr)) ^ 2 - (vp ⬝ᵥ (ur ⨯₃ vr)) ^ 2)
        + 2 * br * ((ur ⬝ᵥ (up ⨯₃ vp)) ^ 2 - (vr ⬝ᵥ (up ⨯₃ vp)) ^ 2) ≤ 0 := by
  have hcube := face_cube (M + pairDiff uq vq) up vp ur vr hpp hpm hmp hmm
  have hhalf := det_eq_half (M + pairDiff uq vq) (up ⨯₃ vp) (ur ⨯₃ vr)
  have hβ : (up ⨯₃ vp) ⬝ᵥ ((M + pairDiff uq vq) *ᵥ (up ⨯₃ vp))
      + (ur ⨯₃ vr) ⬝ᵥ ((M + pairDiff uq vq) *ᵥ (ur ⨯₃ vr))
      - ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr))
        ⬝ᵥ ((M + pairDiff uq vq) *ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr))) ≤ 0 := by
    linarith
  have f1 : up ⬝ᵥ (up ⨯₃ vp) = 0 := dot_self_cross up vp
  have f2 : vp ⬝ᵥ (up ⨯₃ vp) = 0 := dot_cross_self up vp
  have f3 : ur ⬝ᵥ (ur ⨯₃ vr) = 0 := dot_self_cross ur vr
  have f4 : vr ⬝ᵥ (ur ⨯₃ vr) = 0 := dot_cross_self ur vr
  have f5 : up ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr)) = -(vp ⬝ᵥ (ur ⨯₃ vr)) := by
    rw [dot_cross_cross_left, hp, hpu]
    ring
  have f6 : vp ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr)) = up ⬝ᵥ (ur ⨯₃ vr) := by
    rw [dot_cross_cross_right, hp, hpv]
    ring
  have f7 : ur ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr)) = vr ⬝ᵥ (up ⨯₃ vp) := by
    rw [dot_cross_cross_left', hr, hru]
    ring
  have f8 : vr ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr)) = -(ur ⬝ᵥ (up ⨯₃ vp)) := by
    rw [dot_cross_cross_right', hr, hrv]
    ring
  rw [hM] at hβ
  simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    quad_pairSum, quad_pairDiff, f1, f2, f3, f4, f5, f6, f7, f8] at hβ
  linarith

/-- **THE FACE INEQUALITY (OC2, step 7, the prune law (F2), section 9, L18).**  The pairs `p` and
`r` are orthonormal, `|b_q| < 1`, and `M = Σ (a Π + b Δ)`.  The determinant of `M ± Δ_q ± Δ_p ±
Δ_r` is not negative at the eight sign choices, and the four full-pair triples of the face
`q` have a determinant that is not positive.  Then
`a_q (Π_q(e_p) + Π_q(e_r) - Π_q(d)) ≤ 2 (|b_p| + |b_r|) (1 - (e_p ⬝ e_r)²)`, with the quadratic
form `Π_q(n) = (u_q ⬝ n)² + (v_q ⬝ n)²` and `d = e_p × e_r`.

The two halves of the face (`Gtz.OctahedronO.face_bound` for the pair `(u_q, v_q)` and for
the pair `(v_q, u_q)`) have the weights `(1 - b_q) / 2` and `(1 + b_q) / 2`.  The term of `Δ_q`
goes away.  No choice of a sign is necessary. -/
theorem face_ineq {up vp ur vr uq vq : Fin 3 → ℝ} {ap bp ar br aq bq : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hpu : up ⬝ᵥ up = 1) (hpv : vp ⬝ᵥ vp = 1) (hp : up ⬝ᵥ vp = 0)
    (hru : ur ⬝ᵥ ur = 1) (hrv : vr ⬝ᵥ vr = 1) (hr : ur ⬝ᵥ vr = 0) (hbq : |bq| < 1)
    (hM : M = ap • pairSum up vp + bp • pairDiff up vp + ar • pairSum ur vr
      + br • pairDiff ur vr + aq • pairSum uq vq + bq • pairDiff uq vq)
    (h1 : 0 ≤ (M + pairDiff uq vq + pairDiff up vp + pairDiff ur vr).det)
    (h2 : 0 ≤ (M + pairDiff uq vq + pairDiff up vp - pairDiff ur vr).det)
    (h3 : 0 ≤ (M + pairDiff uq vq - pairDiff up vp + pairDiff ur vr).det)
    (h4 : 0 ≤ (M + pairDiff uq vq - pairDiff up vp - pairDiff ur vr).det)
    (h5 : 0 ≤ (M - pairDiff uq vq + pairDiff up vp + pairDiff ur vr).det)
    (h6 : 0 ≤ (M - pairDiff uq vq + pairDiff up vp - pairDiff ur vr).det)
    (h7 : 0 ≤ (M - pairDiff uq vq - pairDiff up vp + pairDiff ur vr).det)
    (h8 : 0 ≤ (M - pairDiff uq vq - pairDiff up vp - pairDiff ur vr).det)
    (k1 : (M + pairDiff uq vq + pairDiff (up ⨯₃ vp) (ur ⨯₃ vr)).det ≤ 0)
    (k2 : (M + pairDiff uq vq - pairDiff (up ⨯₃ vp) (ur ⨯₃ vr)).det ≤ 0)
    (k3 : (M - pairDiff uq vq + pairDiff (up ⨯₃ vp) (ur ⨯₃ vr)).det ≤ 0)
    (k4 : (M - pairDiff uq vq - pairDiff (up ⨯₃ vp) (ur ⨯₃ vr)).det ≤ 0) :
    aq * ((uq ⬝ᵥ (up ⨯₃ vp)) ^ 2 + (vq ⬝ᵥ (up ⨯₃ vp)) ^ 2
          + ((uq ⬝ᵥ (ur ⨯₃ vr)) ^ 2 + (vq ⬝ᵥ (ur ⨯₃ vr)) ^ 2)
          - ((uq ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr))) ^ 2
            + (vq ⬝ᵥ ((up ⨯₃ vp) ⨯₃ (ur ⨯₃ vr))) ^ 2))
      ≤ 2 * (|bp| + |br|) * (1 - ((up ⨯₃ vp) ⬝ᵥ (ur ⨯₃ vr)) ^ 2) := by
  have hplus := face_bound hpu hpv hp hru hrv hr hM h1 h2 h3 h4 k1 k2
  have hM' : M = ap • pairSum up vp + bp • pairDiff up vp + ar • pairSum ur vr
      + br • pairDiff ur vr + aq • pairSum vq uq + (-bq) • pairDiff vq uq := by
    rw [hM]
    simp only [pairSum, pairDiff]
    module
  have hminus := face_bound hpu hpv hp hru hrv hr hM'
    (det_nonneg_of_eq h5 (by simp only [pairDiff]; abel))
    (det_nonneg_of_eq h6 (by simp only [pairDiff]; abel))
    (det_nonneg_of_eq h7 (by simp only [pairDiff]; abel))
    (det_nonneg_of_eq h8 (by simp only [pairDiff]; abel))
    (det_nonpos_of_eq k3 (by simp only [pairDiff]; abel))
    (det_nonpos_of_eq k4 (by simp only [pairDiff]; abel))
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hbq
  have hw1 : 0 ≤ (1 - bq) / 2 := by linarith
  have hw2 : 0 ≤ (1 + bq) / 2 := by linarith
  have c1 := mul_nonneg hw1 (sub_nonneg.mpr hplus)
  have c2 := mul_nonneg hw2 (sub_nonneg.mpr hminus)
  have gp := pair_sq hpu hpv hp (ur ⨯₃ vr)
  have gr := pair_sq hru hrv hr (up ⨯₃ vp)
  rw [cross_dot_self_eq_one hru hrv hr] at gp
  rw [cross_dot_self_eq_one hpu hpv hp, dotProduct_comm (ur ⨯₃ vr) (up ⨯₃ vp)] at gr
  have yp : -(bp * ((up ⬝ᵥ (ur ⨯₃ vr)) ^ 2 - (vp ⬝ᵥ (ur ⨯₃ vr)) ^ 2))
      ≤ |bp| * (1 - ((up ⨯₃ vp) ⬝ᵥ (ur ⨯₃ vr)) ^ 2) :=
    neg_mul_le_abs_mul (abs_le.mpr ⟨by
      linarith [sq_nonneg (up ⬝ᵥ (ur ⨯₃ vr)), sq_nonneg (vp ⬝ᵥ (ur ⨯₃ vr))], by
      linarith [sq_nonneg (up ⬝ᵥ (ur ⨯₃ vr)), sq_nonneg (vp ⬝ᵥ (ur ⨯₃ vr))]⟩)
  have yr : -(br * ((ur ⬝ᵥ (up ⨯₃ vp)) ^ 2 - (vr ⬝ᵥ (up ⨯₃ vp)) ^ 2))
      ≤ |br| * (1 - ((up ⨯₃ vp) ⬝ᵥ (ur ⨯₃ vr)) ^ 2) :=
    neg_mul_le_abs_mul (abs_le.mpr ⟨by
      linarith [sq_nonneg (ur ⬝ᵥ (up ⨯₃ vp)), sq_nonneg (vr ⬝ᵥ (up ⨯₃ vp))], by
      linarith [sq_nonneg (ur ⬝ᵥ (up ⨯₃ vp)), sq_nonneg (vr ⬝ᵥ (up ⨯₃ vp))]⟩)
  linarith

/-- **The face form of the pair `q` in the normals.**  The pair `q` is orthonormal, and `e_p`,
`e_r` are unit vectors.  Then `Π_q(e_p) + Π_q(e_r) - Π_q(e_p × e_r)` is
`(1 - (e_q ⬝ e_p)²) + (1 - (e_q ⬝ e_r)²) - (1 - (e_p ⬝ e_r)²) + (e_q ⬝ (e_p × e_r))²`. -/
theorem face_form {uq vq : Fin 3 → ℝ} (hqu : uq ⬝ᵥ uq = 1) (hqv : vq ⬝ᵥ vq = 1)
    (hq : uq ⬝ᵥ vq = 0) {ep er : Fin 3 → ℝ} (hep : ep ⬝ᵥ ep = 1) (her : er ⬝ᵥ er = 1) :
    (uq ⬝ᵥ ep) ^ 2 + (vq ⬝ᵥ ep) ^ 2 + ((uq ⬝ᵥ er) ^ 2 + (vq ⬝ᵥ er) ^ 2)
        - ((uq ⬝ᵥ (ep ⨯₃ er)) ^ 2 + (vq ⬝ᵥ (ep ⨯₃ er)) ^ 2)
      = (1 - ((uq ⨯₃ vq) ⬝ᵥ ep) ^ 2) + (1 - ((uq ⨯₃ vq) ⬝ᵥ er) ^ 2) - (1 - (ep ⬝ᵥ er) ^ 2)
        + ((uq ⨯₃ vq) ⬝ᵥ (ep ⨯₃ er)) ^ 2 := by
  rw [pair_sq hqu hqv hq ep, pair_sq hqu hqv hq er, pair_sq hqu hqv hq (ep ⨯₃ er),
    cross_dot_cross ep er ep er, hep, her, dotProduct_comm er ep]
  ring

/-! ## The volume inequality -/

/-- **THE VOLUME INEQUALITY (OC2, step 2, (F1) as an inequality, section 9, L7, L8, L16).**  Three
orthonormal pairs, `|bₚ| ≤ 1`, and `M = Σ (a Π + b Δ)`.  The determinant of `M ± Δ₁ ± Δ₂ ± Δ₃`
is not negative at the eight sign choices.  Then the cube inequality at the point `τ = -b`
is `Σₚ (1 - bₚ²) eₚᵀ N eₚ ≤ det N` for `N = Σₚ aₚ Πₚ`, and the two sides have a closed form in
the numbers `1 - (eₚ ⬝ e_q)²` and `det[e₁, e₂, e₃]²`. -/
theorem volume_bound {u1 v1 u2 v2 u3 v3 : Fin 3 → ℝ} {a1 b1 a2 b2 a3 b3 : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h1u : u1 ⬝ᵥ u1 = 1) (h1v : v1 ⬝ᵥ v1 = 1) (h1 : u1 ⬝ᵥ v1 = 0)
    (h2u : u2 ⬝ᵥ u2 = 1) (h2v : v2 ⬝ᵥ v2 = 1) (h2 : u2 ⬝ᵥ v2 = 0)
    (h3u : u3 ⬝ᵥ u3 = 1) (h3v : v3 ⬝ᵥ v3 = 1) (h3 : u3 ⬝ᵥ v3 = 0)
    (hb1 : |b1| ≤ 1) (hb2 : |b2| ≤ 1) (hb3 : |b3| ≤ 1)
    (hM : M = a1 • pairSum u1 v1 + b1 • pairDiff u1 v1 + a2 • pairSum u2 v2
      + b2 • pairDiff u2 v2 + a3 • pairSum u3 v3 + b3 • pairDiff u3 v3)
    (hppp : 0 ≤ (M + pairDiff u1 v1 + pairDiff u2 v2 + pairDiff u3 v3).det)
    (hppm : 0 ≤ (M + pairDiff u1 v1 + pairDiff u2 v2 - pairDiff u3 v3).det)
    (hpmp : 0 ≤ (M + pairDiff u1 v1 - pairDiff u2 v2 + pairDiff u3 v3).det)
    (hpmm : 0 ≤ (M + pairDiff u1 v1 - pairDiff u2 v2 - pairDiff u3 v3).det)
    (hmpp : 0 ≤ (M - pairDiff u1 v1 + pairDiff u2 v2 + pairDiff u3 v3).det)
    (hmpm : 0 ≤ (M - pairDiff u1 v1 + pairDiff u2 v2 - pairDiff u3 v3).det)
    (hmmp : 0 ≤ (M - pairDiff u1 v1 - pairDiff u2 v2 + pairDiff u3 v3).det)
    (hmmm : 0 ≤ (M - pairDiff u1 v1 - pairDiff u2 v2 - pairDiff u3 v3).det) :
    (1 - b1 ^ 2) * (a2 * (1 - ((u1 ⨯₃ v1) ⬝ᵥ (u2 ⨯₃ v2)) ^ 2)
          + a3 * (1 - ((u1 ⨯₃ v1) ⬝ᵥ (u3 ⨯₃ v3)) ^ 2))
        + (1 - b2 ^ 2) * (a1 * (1 - ((u1 ⨯₃ v1) ⬝ᵥ (u2 ⨯₃ v2)) ^ 2)
          + a3 * (1 - ((u2 ⨯₃ v2) ⬝ᵥ (u3 ⨯₃ v3)) ^ 2))
        + (1 - b3 ^ 2) * (a1 * (1 - ((u1 ⨯₃ v1) ⬝ᵥ (u3 ⨯₃ v3)) ^ 2)
          + a2 * (1 - ((u2 ⨯₃ v2) ⬝ᵥ (u3 ⨯₃ v3)) ^ 2))
      ≤ (a1 + a2 + a3) * (a1 * a2 * (1 - ((u1 ⨯₃ v1) ⬝ᵥ (u2 ⨯₃ v2)) ^ 2)
          + a1 * a3 * (1 - ((u1 ⨯₃ v1) ⬝ᵥ (u3 ⨯₃ v3)) ^ 2)
          + a2 * a3 * (1 - ((u2 ⨯₃ v2) ⬝ᵥ (u3 ⨯₃ v3)) ^ 2))
        - a1 * a2 * a3 * ((u1 ⨯₃ v1) ⬝ᵥ ((u2 ⨯₃ v2) ⨯₃ (u3 ⨯₃ v3))) ^ 2 := by
  have hc := cube_nonneg M u1 v1 u2 v2 u3 v3 (x := -b1) (y := -b2) (z := -b3)
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) hppp hppm hpmp hpmm hmpp hmpm
    hmmp hmmm
  have hN : M + (-b1) • pairDiff u1 v1 + (-b2) • pairDiff u2 v2 + (-b3) • pairDiff u3 v3
      = (a1 + a2 + a3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - a1 • atomMatrix (u1 ⨯₃ v1)
        - a2 • atomMatrix (u2 ⨯₃ v2) - a3 • atomMatrix (u3 ⨯₃ v3) := by
    rw [hM, atomMatrix_cross_eq h1u h1v h1, atomMatrix_cross_eq h2u h2v h2,
      atomMatrix_cross_eq h3u h3v h3]
    module
  rw [hN, det_frameCombo] at hc
  simp only [sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, quad_atom] at hc
  rw [cross_dot_self_eq_one h1u h1v h1, cross_dot_self_eq_one h2u h2v h2,
    cross_dot_self_eq_one h3u h3v h3, dotProduct_comm (u2 ⨯₃ v2) (u1 ⨯₃ v1),
    dotProduct_comm (u3 ⨯₃ v3) (u1 ⨯₃ v1), dotProduct_comm (u3 ⨯₃ v3) (u2 ⨯₃ v2)] at hc
  linarith

/-! ## The count -/

/-- **THE COUNT (OC2, step 8, section 9, L13 and L19, with no division).**  Positive numbers
`aₚ`, numbers `Bₚ ≥ 0` with `aₚ + Bₚ < 1`, numbers `Gₚ ≥ 0` and `V² ≥ 0`.  The three face
inequalities `a_q (G_p + G_r - G_q + V²) ≤ 2 (B_p + B_r) G_q` and the volume inequality hold.
Then `G₁ = G₂ = G₃ = 0`.

The proof.  The face inequality of `q` times `a_p a_r`, for the three faces, plus the volume
inequality is `4 a₁ a₂ a₃ V² + Σ_q G_q (a_r ξ_p + a_p ξ_r) ≤ 0` with
`ξ_p = 1 - (a_p + B_p)² > 0`.  Each term is not negative. -/
theorem count {a1 a2 a3 B1 B2 B3 G1 G2 G3 V2 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (h1 : a1 + B1 < 1) (h2 : a2 + B2 < 1)
    (h3 : a3 + B3 < 1) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2) (hG3 : 0 ≤ G3) (hV : 0 ≤ V2)
    (A1 : a1 * (G2 + G3 - G1 + V2) ≤ 2 * (B2 + B3) * G1)
    (A2 : a2 * (G1 + G3 - G2 + V2) ≤ 2 * (B1 + B3) * G2)
    (A3 : a3 * (G1 + G2 - G3 + V2) ≤ 2 * (B1 + B2) * G3)
    (F : (1 - B1 ^ 2) * (a2 * G3 + a3 * G2) + (1 - B2 ^ 2) * (a1 * G3 + a3 * G1)
        + (1 - B3 ^ 2) * (a1 * G2 + a2 * G1)
      ≤ (a1 + a2 + a3) * (a1 * a2 * G3 + a1 * a3 * G2 + a2 * a3 * G1) - a1 * a2 * a3 * V2) :
    G1 = 0 ∧ G2 = 0 ∧ G3 = 0 := by
  have k1 := mul_le_mul_of_nonneg_left A1 (mul_pos ha2 ha3).le
  have k2 := mul_le_mul_of_nonneg_left A2 (mul_pos ha1 ha3).le
  have k3 := mul_le_mul_of_nonneg_left A3 (mul_pos ha1 ha2).le
  have x1 : 0 < 1 - (a1 + B1) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1 + (a1 + B1) by linarith)]
  have x2 : 0 < 1 - (a2 + B2) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h2) (show 0 < 1 + (a2 + B2) by linarith)]
  have x3 : 0 < 1 - (a3 + B3) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h3) (show 0 < 1 + (a3 + B3) by linarith)]
  have c1 : 0 < a2 * (1 - (a3 + B3) ^ 2) + a3 * (1 - (a2 + B2) ^ 2) :=
    add_pos (mul_pos ha2 x3) (mul_pos ha3 x2)
  have c2 : 0 < a1 * (1 - (a3 + B3) ^ 2) + a3 * (1 - (a1 + B1) ^ 2) :=
    add_pos (mul_pos ha1 x3) (mul_pos ha3 x1)
  have c3 : 0 < a1 * (1 - (a2 + B2) ^ 2) + a2 * (1 - (a1 + B1) ^ 2) :=
    add_pos (mul_pos ha1 x2) (mul_pos ha2 x1)
  have t0 : 0 ≤ 4 * (a1 * a2 * a3) * V2 :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_pos (mul_pos ha1 ha2) ha3).le) hV
  have t1 := mul_nonneg hG1 c1.le
  have t2 := mul_nonneg hG2 c2.le
  have t3 := mul_nonneg hG3 c3.le
  have key : 4 * (a1 * a2 * a3) * V2
      + G1 * (a2 * (1 - (a3 + B3) ^ 2) + a3 * (1 - (a2 + B2) ^ 2))
      + G2 * (a1 * (1 - (a3 + B3) ^ 2) + a3 * (1 - (a1 + B1) ^ 2))
      + G3 * (a1 * (1 - (a2 + B2) ^ 2) + a2 * (1 - (a1 + B1) ^ 2)) ≤ 0 := by
    linarith
  have e1 : G1 * (a2 * (1 - (a3 + B3) ^ 2) + a3 * (1 - (a2 + B2) ^ 2)) = 0 :=
    le_antisymm (by linarith) t1
  have e2 : G2 * (a1 * (1 - (a3 + B3) ^ 2) + a3 * (1 - (a1 + B1) ^ 2)) = 0 :=
    le_antisymm (by linarith) t2
  have e3 : G3 * (a1 * (1 - (a2 + B2) ^ 2) + a2 * (1 - (a1 + B1) ^ 2)) = 0 :=
    le_antisymm (by linarith) t3
  exact ⟨(mul_eq_zero.mp e1).resolve_right c1.ne', (mul_eq_zero.mp e2).resolve_right c2.ne',
    (mul_eq_zero.mp e3).resolve_right c3.ne'⟩

/-! ## The normals -/

/-- The number `1 - (e ⬝ n)²` is not negative for the normal `e` of an orthonormal pair and a
unit vector `n`. -/
theorem one_sub_sq_nonneg {u v : Fin 3 → ℝ} (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    0 ≤ 1 - ((u ⨯₃ v) ⬝ᵥ n) ^ 2 := by
  have h := pair_sq huu hvv huv n
  rw [hn] at h
  linarith [sq_nonneg (u ⬝ᵥ n), sq_nonneg (v ⬝ᵥ n)]

/-- A unit vector `n` with `(n ⬝ e)² = 1` for the normal `e` of an orthonormal pair is
orthogonal to the two vectors of the pair. -/
theorem dot_eq_zero_of_normal {u v : Fin 3 → ℝ} (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hG : 1 - (n ⬝ᵥ (u ⨯₃ v)) ^ 2 = 0) : n ⬝ᵥ u = 0 ∧ n ⬝ᵥ v = 0 := by
  have h := pair_sq huu hvv huv n
  rw [hn, dotProduct_comm (u ⨯₃ v) n] at h
  have hu : (u ⬝ᵥ n) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (v ⬝ᵥ n)]) (sq_nonneg _)
  have hv : (v ⬝ᵥ n) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (u ⬝ᵥ n)]) (sq_nonneg _)
  constructor
  · rw [dotProduct_comm]
    exact pow_eq_zero_iff two_ne_zero |>.mp hu
  · rw [dotProduct_comm]
    exact pow_eq_zero_iff two_ne_zero |>.mp hv

/-! ## Theorem O' in the letters `a, b` -/

/-- **THEOREM O' OF OC2, the form with the matrix `M = Σ (a Π + b Δ)`.**  Three orthonormal
pairs, numbers `aₚ > 0` and `bₚ` with `aₚ + |bₚ| < 1`, and the six atoms are not in one plane.
The determinant of `M ± Δ₁ ± Δ₂ ± Δ₃` is not negative at the eight sign choices (the eight
transversals).  The twelve matrices `M ± Δ_q ± (e_p e_pᵀ - e_r e_rᵀ)` (twice the gaps of the
twelve full-pair triples) have a determinant that is not positive.  This is not possible.

The proof.  The three face inequalities (`Gtz.OctahedronO.face_ineq`), the volume inequality
(`Gtz.OctahedronO.volume_bound`) and the count (`Gtz.OctahedronO.count`) make the three
normals parallel.  Then the normal of the first pair is orthogonal to the six atoms. -/
theorem false_of_prune {u1 v1 u2 v2 u3 v3 : Fin 3 → ℝ} {a1 b1 a2 b2 a3 b3 : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h1u : u1 ⬝ᵥ u1 = 1) (h1v : v1 ⬝ᵥ v1 = 1) (h1 : u1 ⬝ᵥ v1 = 0)
    (h2u : u2 ⬝ᵥ u2 = 1) (h2v : v2 ⬝ᵥ v2 = 1) (h2 : u2 ⬝ᵥ v2 = 0)
    (h3u : u3 ⬝ᵥ u3 = 1) (h3v : v3 ⬝ᵥ v3 = 1) (h3 : u3 ⬝ᵥ v3 = 0)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hab1 : a1 + |b1| < 1) (hab2 : a2 + |b2| < 1) (hab3 : a3 + |b3| < 1)
    (hM : M = a1 • pairSum u1 v1 + b1 • pairDiff u1 v1 + a2 • pairSum u2 v2
      + b2 • pairDiff u2 v2 + a3 • pairSum u3 v3 + b3 • pairDiff u3 v3)
    (hspan : ¬ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ n ⬝ᵥ u1 = 0 ∧ n ⬝ᵥ v1 = 0 ∧ n ⬝ᵥ u2 = 0 ∧
      n ⬝ᵥ v2 = 0 ∧ n ⬝ᵥ u3 = 0 ∧ n ⬝ᵥ v3 = 0)
    (hppp : 0 ≤ (M + pairDiff u1 v1 + pairDiff u2 v2 + pairDiff u3 v3).det)
    (hppm : 0 ≤ (M + pairDiff u1 v1 + pairDiff u2 v2 - pairDiff u3 v3).det)
    (hpmp : 0 ≤ (M + pairDiff u1 v1 - pairDiff u2 v2 + pairDiff u3 v3).det)
    (hpmm : 0 ≤ (M + pairDiff u1 v1 - pairDiff u2 v2 - pairDiff u3 v3).det)
    (hmpp : 0 ≤ (M - pairDiff u1 v1 + pairDiff u2 v2 + pairDiff u3 v3).det)
    (hmpm : 0 ≤ (M - pairDiff u1 v1 + pairDiff u2 v2 - pairDiff u3 v3).det)
    (hmmp : 0 ≤ (M - pairDiff u1 v1 - pairDiff u2 v2 + pairDiff u3 v3).det)
    (hmmm : 0 ≤ (M - pairDiff u1 v1 - pairDiff u2 v2 - pairDiff u3 v3).det)
    (k3a : (M + pairDiff u3 v3 + pairDiff (u1 ⨯₃ v1) (u2 ⨯₃ v2)).det ≤ 0)
    (k3b : (M + pairDiff u3 v3 - pairDiff (u1 ⨯₃ v1) (u2 ⨯₃ v2)).det ≤ 0)
    (k3c : (M - pairDiff u3 v3 + pairDiff (u1 ⨯₃ v1) (u2 ⨯₃ v2)).det ≤ 0)
    (k3d : (M - pairDiff u3 v3 - pairDiff (u1 ⨯₃ v1) (u2 ⨯₃ v2)).det ≤ 0)
    (k1a : (M + pairDiff u1 v1 + pairDiff (u2 ⨯₃ v2) (u3 ⨯₃ v3)).det ≤ 0)
    (k1b : (M + pairDiff u1 v1 - pairDiff (u2 ⨯₃ v2) (u3 ⨯₃ v3)).det ≤ 0)
    (k1c : (M - pairDiff u1 v1 + pairDiff (u2 ⨯₃ v2) (u3 ⨯₃ v3)).det ≤ 0)
    (k1d : (M - pairDiff u1 v1 - pairDiff (u2 ⨯₃ v2) (u3 ⨯₃ v3)).det ≤ 0)
    (k2a : (M + pairDiff u2 v2 + pairDiff (u3 ⨯₃ v3) (u1 ⨯₃ v1)).det ≤ 0)
    (k2b : (M + pairDiff u2 v2 - pairDiff (u3 ⨯₃ v3) (u1 ⨯₃ v1)).det ≤ 0)
    (k2c : (M - pairDiff u2 v2 + pairDiff (u3 ⨯₃ v3) (u1 ⨯₃ v1)).det ≤ 0)
    (k2d : (M - pairDiff u2 v2 - pairDiff (u3 ⨯₃ v3) (u1 ⨯₃ v1)).det ≤ 0) : False := by
  have hb1 : |b1| < 1 := by linarith
  have hb2 : |b2| < 1 := by linarith
  have hb3 : |b3| < 1 := by linarith
  have ee1 := cross_dot_self_eq_one h1u h1v h1
  have ee2 := cross_dot_self_eq_one h2u h2v h2
  have ee3 := cross_dot_self_eq_one h3u h3v h3
  -- the face of the pair 3, with p = 1 and r = 2
  have A3 := face_ineq h1u h1v h1 h2u h2v h2 hb3 hM
    (det_nonneg_of_eq hppp (by abel)) (det_nonneg_of_eq hpmp (by abel))
    (det_nonneg_of_eq hmpp (by abel)) (det_nonneg_of_eq hmmp (by abel))
    (det_nonneg_of_eq hppm (by abel)) (det_nonneg_of_eq hpmm (by abel))
    (det_nonneg_of_eq hmpm (by abel)) (det_nonneg_of_eq hmmm (by abel)) k3a k3b k3c k3d
  rw [face_form h3u h3v h3 ee1 ee2, dotProduct_comm (u3 ⨯₃ v3) (u1 ⨯₃ v1),
    dotProduct_comm (u3 ⨯₃ v3) (u2 ⨯₃ v2),
    triple_product_permutation (u3 ⨯₃ v3) (u1 ⨯₃ v1) (u2 ⨯₃ v2)] at A3
  -- the face of the pair 1, with p = 2 and r = 3
  have hM1 : M = a2 • pairSum u2 v2 + b2 • pairDiff u2 v2 + a3 • pairSum u3 v3
      + b3 • pairDiff u3 v3 + a1 • pairSum u1 v1 + b1 • pairDiff u1 v1 := by
    rw [hM]
    abel
  have A1 := face_ineq h2u h2v h2 h3u h3v h3 hb1 hM1 hppp hppm hpmp hpmm hmpp hmpm hmmp hmmm
    k1a k1b k1c k1d
  rw [face_form h1u h1v h1 ee2 ee3] at A1
  -- the face of the pair 2, with p = 3 and r = 1
  have hM2 : M = a3 • pairSum u3 v3 + b3 • pairDiff u3 v3 + a1 • pairSum u1 v1
      + b1 • pairDiff u1 v1 + a2 • pairSum u2 v2 + b2 • pairDiff u2 v2 := by
    rw [hM]
    abel
  have A2 := face_ineq h3u h3v h3 h1u h1v h1 hb2 hM2
    (det_nonneg_of_eq hppp (by abel)) (det_nonneg_of_eq hmpp (by abel))
    (det_nonneg_of_eq hppm (by abel)) (det_nonneg_of_eq hmpm (by abel))
    (det_nonneg_of_eq hpmp (by abel)) (det_nonneg_of_eq hmmp (by abel))
    (det_nonneg_of_eq hpmm (by abel)) (det_nonneg_of_eq hmmm (by abel)) k2a k2b k2c k2d
  rw [face_form h2u h2v h2 ee3 ee1, dotProduct_comm (u2 ⨯₃ v2) (u1 ⨯₃ v1),
    dotProduct_comm (u3 ⨯₃ v3) (u1 ⨯₃ v1),
    ← triple_product_permutation (u1 ⨯₃ v1) (u2 ⨯₃ v2) (u3 ⨯₃ v3)] at A2
  -- the volume inequality
  have F := volume_bound h1u h1v h1 h2u h2v h2 h3u h3v h3 hb1.le hb2.le hb3.le hM hppp hppm
    hpmp hpmm hmpp hmpm hmmp hmmm
  rw [← sq_abs b1, ← sq_abs b2, ← sq_abs b3] at F
  -- the count
  obtain ⟨-, g2, g3⟩ := count (B1 := |b1|) (B2 := |b2|) (B3 := |b3|)
    (G1 := 1 - ((u2 ⨯₃ v2) ⬝ᵥ (u3 ⨯₃ v3)) ^ 2) (G2 := 1 - ((u1 ⨯₃ v1) ⬝ᵥ (u3 ⨯₃ v3)) ^ 2)
    (G3 := 1 - ((u1 ⨯₃ v1) ⬝ᵥ (u2 ⨯₃ v2)) ^ 2)
    (V2 := ((u1 ⨯₃ v1) ⬝ᵥ ((u2 ⨯₃ v2) ⨯₃ (u3 ⨯₃ v3))) ^ 2) ha1 ha2 ha3 (abs_nonneg b1)
    (abs_nonneg b2) (abs_nonneg b3) hab1 hab2 hab3 (one_sub_sq_nonneg h2u h2v h2 ee3)
    (one_sub_sq_nonneg h1u h1v h1 ee3) (one_sub_sq_nonneg h1u h1v h1 ee2) (sq_nonneg _)
    (by linarith) (by linarith) (by linarith) (by linarith)
  -- the normal of the first pair is orthogonal to the six atoms
  refine hspan ⟨u1 ⨯₃ v1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, dotProduct_zero] at ee1
    exact zero_ne_one ee1
  · rw [dotProduct_comm]
    exact dot_self_cross u1 v1
  · rw [dotProduct_comm]
    exact dot_cross_self u1 v1
  · exact (dot_eq_zero_of_normal h2u h2v h2 ee1 g3).1
  · exact (dot_eq_zero_of_normal h2u h2v h2 ee1 g3).2
  · exact (dot_eq_zero_of_normal h3u h3v h3 ee1 g2).1
  · exact (dot_eq_zero_of_normal h3u h3v h3 ee1 g2).2

/-! ## Theorem O' in the weights -/

/-- A determinant that is not negative, for twice a matrix. -/
theorem det_nonneg_of_eq_two_smul {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : 0 ≤ A.det)
    (e : B = (2 : ℝ) • A) : 0 ≤ B.det := by
  rw [e, Matrix.det_smul, Fintype.card_fin]
  exact mul_nonneg (by norm_num) h

/-- A determinant that is not positive, for twice a matrix. -/
theorem det_nonpos_of_eq_two_smul {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : A.det ≤ 0)
    (e : B = (2 : ℝ) • A) : B.det ≤ 0 := by
  rw [e, Matrix.det_smul, Fintype.card_fin]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h

/-- **THEOREM O' OF OC2, THE FORM WITH THE DETERMINANTS.**  Three pairs `(uₚ, vₚ)` of orthonormal
vectors of `ℝ³` have positive weights `sₚ, tₚ` with `sₚ + tₚ < 1`, and
`S = Σₚ (sₚ uₚ uₚᵀ + tₚ vₚ vₚᵀ)`.  The six atoms are not in one plane.  The gap
`x₁ x₁ᵀ + x₂ x₂ᵀ + x₃ x₃ᵀ - S` of each of the eight transversals has a determinant that is not
negative.  Then the gap `uₚ uₚᵀ + vₚ vₚᵀ + x xᵀ - S` of one of the twelve full-pair triples has
a positive determinant.

The hypothesis `S < 1` on the pair planes is not necessary for this form.  No multiplier and
no bound of the weight sum is in the statement.  Real-only as used. -/
theorem exists_fullPair_det_pos {u1 v1 u2 v2 u3 v3 : Fin 3 → ℝ} {s1 t1 s2 t2 s3 t3 : ℝ}
    {S : Matrix (Fin 3) (Fin 3) ℝ}
    (h1u : u1 ⬝ᵥ u1 = 1) (h1v : v1 ⬝ᵥ v1 = 1) (h1 : u1 ⬝ᵥ v1 = 0)
    (h2u : u2 ⬝ᵥ u2 = 1) (h2v : v2 ⬝ᵥ v2 = 1) (h2 : u2 ⬝ᵥ v2 = 0)
    (h3u : u3 ⬝ᵥ u3 = 1) (h3v : v3 ⬝ᵥ v3 = 1) (h3 : u3 ⬝ᵥ v3 = 0)
    (hs1 : 0 < s1) (ht1 : 0 < t1) (hst1 : s1 + t1 < 1)
    (hs2 : 0 < s2) (ht2 : 0 < t2) (hst2 : s2 + t2 < 1)
    (hs3 : 0 < s3) (ht3 : 0 < t3) (hst3 : s3 + t3 < 1)
    (hS : S = s1 • atomMatrix u1 + t1 • atomMatrix v1 + s2 • atomMatrix u2 + t2 • atomMatrix v2
      + s3 • atomMatrix u3 + t3 • atomMatrix v3)
    (hspan : ¬ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ n ⬝ᵥ u1 = 0 ∧ n ⬝ᵥ v1 = 0 ∧ n ⬝ᵥ u2 = 0 ∧
      n ⬝ᵥ v2 = 0 ∧ n ⬝ᵥ u3 = 0 ∧ n ⬝ᵥ v3 = 0)
    (huuu : 0 ≤ (atomMatrix u1 + atomMatrix u2 + atomMatrix u3 - S).det)
    (huuv : 0 ≤ (atomMatrix u1 + atomMatrix u2 + atomMatrix v3 - S).det)
    (huvu : 0 ≤ (atomMatrix u1 + atomMatrix v2 + atomMatrix u3 - S).det)
    (huvv : 0 ≤ (atomMatrix u1 + atomMatrix v2 + atomMatrix v3 - S).det)
    (hvuu : 0 ≤ (atomMatrix v1 + atomMatrix u2 + atomMatrix u3 - S).det)
    (hvuv : 0 ≤ (atomMatrix v1 + atomMatrix u2 + atomMatrix v3 - S).det)
    (hvvu : 0 ≤ (atomMatrix v1 + atomMatrix v2 + atomMatrix u3 - S).det)
    (hvvv : 0 ≤ (atomMatrix v1 + atomMatrix v2 + atomMatrix v3 - S).det) :
    0 < (pairSum u1 v1 + atomMatrix u2 - S).det ∨ 0 < (pairSum u1 v1 + atomMatrix v2 - S).det
      ∨ 0 < (pairSum u1 v1 + atomMatrix u3 - S).det ∨ 0 < (pairSum u1 v1 + atomMatrix v3 - S).det
      ∨ 0 < (pairSum u2 v2 + atomMatrix u1 - S).det ∨ 0 < (pairSum u2 v2 + atomMatrix v1 - S).det
      ∨ 0 < (pairSum u2 v2 + atomMatrix u3 - S).det ∨ 0 < (pairSum u2 v2 + atomMatrix v3 - S).det
      ∨ 0 < (pairSum u3 v3 + atomMatrix u1 - S).det ∨ 0 < (pairSum u3 v3 + atomMatrix v1 - S).det
      ∨ 0 < (pairSum u3 v3 + atomMatrix u2 - S).det
      ∨ 0 < (pairSum u3 v3 + atomMatrix v2 - S).det := by
  by_contra hnot
  simp only [not_or, not_lt] at hnot
  obtain ⟨n12u, n12v, n13u, n13v, n21u, n21v, n23u, n23v, n31u, n31v, n32u, n32v⟩ := hnot
  have hm1 : |t1 - s1| < s1 + t1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hm2 : |t2 - s2| < s2 + t2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hm3 : |t3 - s3| < s3 + t3 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have c1 := atomMatrix_cross_eq h1u h1v h1
  have c2 := atomMatrix_cross_eq h2u h2v h2
  have c3 := atomMatrix_cross_eq h3u h3v h3
  exact false_of_prune (a1 := 1 - s1 - t1) (b1 := t1 - s1) (a2 := 1 - s2 - t2) (b2 := t2 - s2)
    (a3 := 1 - s3 - t3) (b3 := t3 - s3)
    (M := pairSum u1 v1 + pairSum u2 v2 + pairSum u3 v3 - (2 : ℝ) • S)
    h1u h1v h1 h2u h2v h2 h3u h3v h3 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
    (by rw [hS]; simp only [pairSum, pairDiff]; module) hspan
    (det_nonneg_of_eq_two_smul huuu (by simp only [pairSum, pairDiff]; module))
    (det_nonneg_of_eq_two_smul huuv (by simp only [pairSum, pairDiff]; module))
    (det_nonneg_of_eq_two_smul huvu (by simp only [pairSum, pairDiff]; module))
    (det_nonneg_of_eq_two_smul huvv (by simp only [pairSum, pairDiff]; module))
    (det_nonneg_of_eq_two_smul hvuu (by simp only [pairSum, pairDiff]; module))
    (det_nonneg_of_eq_two_smul hvuv (by simp only [pairSum, pairDiff]; module))
    (det_nonneg_of_eq_two_smul hvvu (by simp only [pairSum, pairDiff]; module))
    (det_nonneg_of_eq_two_smul hvvv (by simp only [pairSum, pairDiff]; module))
    (det_nonpos_of_eq_two_smul n23u (by simp only [pairDiff, c1, c2, pairSum]; module))
    (det_nonpos_of_eq_two_smul n13u (by simp only [pairDiff, c1, c2, pairSum]; module))
    (det_nonpos_of_eq_two_smul n23v (by simp only [pairDiff, c1, c2, pairSum]; module))
    (det_nonpos_of_eq_two_smul n13v (by simp only [pairDiff, c1, c2, pairSum]; module))
    (det_nonpos_of_eq_two_smul n31u (by simp only [pairDiff, c2, c3, pairSum]; module))
    (det_nonpos_of_eq_two_smul n21u (by simp only [pairDiff, c2, c3, pairSum]; module))
    (det_nonpos_of_eq_two_smul n31v (by simp only [pairDiff, c2, c3, pairSum]; module))
    (det_nonpos_of_eq_two_smul n21v (by simp only [pairDiff, c2, c3, pairSum]; module))
    (det_nonpos_of_eq_two_smul n12u (by simp only [pairDiff, c3, c1, pairSum]; module))
    (det_nonpos_of_eq_two_smul n32u (by simp only [pairDiff, c3, c1, pairSum]; module))
    (det_nonpos_of_eq_two_smul n12v (by simp only [pairDiff, c3, c1, pairSum]; module))
    (det_nonpos_of_eq_two_smul n32v (by simp only [pairDiff, c3, c1, pairSum]; module))

/-! ## Theorem O' with positive definite gaps -/

/-- The dyad of a vector is symmetric. -/
theorem transpose_atomMatrix (g : Fin 3 → ℝ) : (atomMatrix g)ᵀ = atomMatrix g := by
  rw [atomMatrix, transpose_vecMulVec]

/-- **The gap of a full-pair triple with a positive determinant is positive definite (OC2,
step 6).**  The pair `u, v` is orthonormal, `S` is symmetric, and `nᵀ S n < |n|²` for each
nonzero vector `n` of the plane of the pair.  Then the gap `u uᵀ + v vᵀ + x xᵀ - S` is positive
on this plane, and `Gtz.OctahedronO.posDef_of_plane_of_det_pos` applies. -/
theorem posDef_fullPair {u v x : Fin 3 → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (hS : Sᵀ = S)
    (hplane : ∀ n : Fin 3 → ℝ, n ≠ 0 → n ⬝ᵥ (u ⨯₃ v) = 0 → n ⬝ᵥ (S *ᵥ n) < n ⬝ᵥ n)
    (hdet : 0 < (pairSum u v + atomMatrix x - S).det) :
    (pairSum u v + atomMatrix x - S).PosDef := by
  refine posDef_of_plane_of_det_pos ?_ huu hvv huv (fun n hn hne => ?_) hdet
  · simp only [transpose_sub, transpose_add, pairSum, transpose_atomMatrix, hS]
  · have h := hplane n hn hne
    have hp := pair_sq huu hvv huv n
    rw [dotProduct_comm (u ⨯₃ v) n, hne] at hp
    rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, quad_pairSum, quad_atom]
    linarith [sq_nonneg (x ⬝ᵥ n)]

/-- **THEOREM O' OF OC2 (three orthogonal pairs have a full-pair triple above).**  Three pairs
`(uₚ, vₚ)` of orthonormal vectors of `ℝ³` have positive weights `sₚ, tₚ` with `sₚ + tₚ < 1`, and
`S = Σₚ (sₚ uₚ uₚᵀ + tₚ vₚ vₚᵀ)`.  On the plane of each pair `nᵀ S n < |n|²` for each nonzero
vector `n`.  The six atoms are not in one plane.  The gap of each of the eight transversals
has a determinant that is not negative.  Then the gap `uₚ uₚᵀ + vₚ vₚᵀ + x xᵀ - S` of one of the
twelve full-pair triples is positive definite.  Real-only as used. -/
theorem exists_fullPair_posDef {u1 v1 u2 v2 u3 v3 : Fin 3 → ℝ} {s1 t1 s2 t2 s3 t3 : ℝ}
    {S : Matrix (Fin 3) (Fin 3) ℝ}
    (h1u : u1 ⬝ᵥ u1 = 1) (h1v : v1 ⬝ᵥ v1 = 1) (h1 : u1 ⬝ᵥ v1 = 0)
    (h2u : u2 ⬝ᵥ u2 = 1) (h2v : v2 ⬝ᵥ v2 = 1) (h2 : u2 ⬝ᵥ v2 = 0)
    (h3u : u3 ⬝ᵥ u3 = 1) (h3v : v3 ⬝ᵥ v3 = 1) (h3 : u3 ⬝ᵥ v3 = 0)
    (hs1 : 0 < s1) (ht1 : 0 < t1) (hst1 : s1 + t1 < 1)
    (hs2 : 0 < s2) (ht2 : 0 < t2) (hst2 : s2 + t2 < 1)
    (hs3 : 0 < s3) (ht3 : 0 < t3) (hst3 : s3 + t3 < 1)
    (hS : S = s1 • atomMatrix u1 + t1 • atomMatrix v1 + s2 • atomMatrix u2 + t2 • atomMatrix v2
      + s3 • atomMatrix u3 + t3 • atomMatrix v3)
    (hplane1 : ∀ n : Fin 3 → ℝ, n ≠ 0 → n ⬝ᵥ (u1 ⨯₃ v1) = 0 → n ⬝ᵥ (S *ᵥ n) < n ⬝ᵥ n)
    (hplane2 : ∀ n : Fin 3 → ℝ, n ≠ 0 → n ⬝ᵥ (u2 ⨯₃ v2) = 0 → n ⬝ᵥ (S *ᵥ n) < n ⬝ᵥ n)
    (hplane3 : ∀ n : Fin 3 → ℝ, n ≠ 0 → n ⬝ᵥ (u3 ⨯₃ v3) = 0 → n ⬝ᵥ (S *ᵥ n) < n ⬝ᵥ n)
    (hspan : ¬ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ n ⬝ᵥ u1 = 0 ∧ n ⬝ᵥ v1 = 0 ∧ n ⬝ᵥ u2 = 0 ∧
      n ⬝ᵥ v2 = 0 ∧ n ⬝ᵥ u3 = 0 ∧ n ⬝ᵥ v3 = 0)
    (huuu : 0 ≤ (atomMatrix u1 + atomMatrix u2 + atomMatrix u3 - S).det)
    (huuv : 0 ≤ (atomMatrix u1 + atomMatrix u2 + atomMatrix v3 - S).det)
    (huvu : 0 ≤ (atomMatrix u1 + atomMatrix v2 + atomMatrix u3 - S).det)
    (huvv : 0 ≤ (atomMatrix u1 + atomMatrix v2 + atomMatrix v3 - S).det)
    (hvuu : 0 ≤ (atomMatrix v1 + atomMatrix u2 + atomMatrix u3 - S).det)
    (hvuv : 0 ≤ (atomMatrix v1 + atomMatrix u2 + atomMatrix v3 - S).det)
    (hvvu : 0 ≤ (atomMatrix v1 + atomMatrix v2 + atomMatrix u3 - S).det)
    (hvvv : 0 ≤ (atomMatrix v1 + atomMatrix v2 + atomMatrix v3 - S).det) :
    (pairSum u1 v1 + atomMatrix u2 - S).PosDef ∨ (pairSum u1 v1 + atomMatrix v2 - S).PosDef
      ∨ (pairSum u1 v1 + atomMatrix u3 - S).PosDef ∨ (pairSum u1 v1 + atomMatrix v3 - S).PosDef
      ∨ (pairSum u2 v2 + atomMatrix u1 - S).PosDef ∨ (pairSum u2 v2 + atomMatrix v1 - S).PosDef
      ∨ (pairSum u2 v2 + atomMatrix u3 - S).PosDef ∨ (pairSum u2 v2 + atomMatrix v3 - S).PosDef
      ∨ (pairSum u3 v3 + atomMatrix u1 - S).PosDef ∨ (pairSum u3 v3 + atomMatrix v1 - S).PosDef
      ∨ (pairSum u3 v3 + atomMatrix u2 - S).PosDef
      ∨ (pairSum u3 v3 + atomMatrix v2 - S).PosDef := by
  have hSsym : Sᵀ = S := by
    rw [hS]
    simp only [transpose_add, transpose_smul, transpose_atomMatrix]
  have p1 := fun x : Fin 3 → ℝ => posDef_fullPair (x := x) h1u h1v h1 hSsym hplane1
  have p2 := fun x : Fin 3 → ℝ => posDef_fullPair (x := x) h2u h2v h2 hSsym hplane2
  have p3 := fun x : Fin 3 → ℝ => posDef_fullPair (x := x) h3u h3v h3 hSsym hplane3
  exact (exists_fullPair_det_pos h1u h1v h1 h2u h2v h2 h3u h3v h3 hs1 ht1 hst1 hs2 ht2 hst2
    hs3 ht3 hst3 hS hspan huuu huuv huvu huvv hvuu hvuv hvvu hvvv).imp (p1 u2) <|
    Or.imp (p1 v2) <| Or.imp (p1 u3) <| Or.imp (p1 v3) <| Or.imp (p2 u1) <| Or.imp (p2 v1) <|
    Or.imp (p2 u3) <| Or.imp (p2 v3) <| Or.imp (p3 u1) <| Or.imp (p3 v1) <|
    Or.imp (p3 u2) (p3 v2)

/-! ## Lemma O: a separated pair of labels in a chart datum -/

section LemmaO

variable {size rank : ℕ} {activeIndex : Type*} {projection : Matrix (Fin size) (Fin size) ℝ}
  {weight : Fin size → ℝ} {value : ℝ} {activeSet : Finset activeIndex}
  {activeSubset : activeIndex → Finset (Fin size)} {activeWeight : activeIndex → ℝ}
  {tightDir : activeIndex → (Fin size → ℝ)}

/-- The entries of a matrix times a dyad. -/
theorem mul_atomMatrix_apply (P : Matrix (Fin size) (Fin size) ℝ) (w : Fin size → ℝ)
    (c d : Fin size) : (P * atomMatrix w) c d = (P *ᵥ w) c * w d := by
  simp only [Matrix.mul_apply, atomMatrix, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The entries of a dyad times a symmetric matrix. -/
theorem atomMatrix_mul_apply {P : Matrix (Fin size) (Fin size) ℝ} (hP : Pᵀ = P)
    (w : Fin size → ℝ) (c d : Fin size) : (atomMatrix w * P) c d = w c * (P *ᵥ w) d := by
  simp only [Matrix.mul_apply, atomMatrix, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsym : P e d = P d e := congrFun (congrFun hP d) e
  rw [hsym]
  ring

/-- The entries of a dyad between two copies of a symmetric matrix. -/
theorem mul_atomMatrix_mul_apply {P : Matrix (Fin size) (Fin size) ℝ} (hP : Pᵀ = P)
    (w : Fin size → ℝ) (c d : Fin size) :
    (P * atomMatrix w * P) c d = (P *ᵥ w) c * (P *ᵥ w) d := by
  have h := atomMatrix_conj P w
  rw [hP] at h
  rw [← h, atomMatrix, Matrix.vecMulVec_apply]

/-- **LEMMA O OF HF14 IN THE CHART (oc2, section 9 (b)).**  A chart datum has the chart `P`, the
weights `t`, the value `v` and the assembly `Ξ = Σ μ_D y_D y_Dᵀ`.  Two labels `c, d` are
separated: each active subset holds exactly one of them.  The level weights have
`(t_c + v) + (t_d + v) ≠ 1`.  Then the entry `(c, d)` of `P Ξ P` is zero.

The proof.  Each term of `(P Ξ P)_cd = Σ_D μ_D (P y_D)_c (P y_D)_d` has `(P y_D)_c = (t_c + v)
(y_D)_c` or `(P y_D)_d = (t_d + v) (y_D)_d` by the tightness, and the other coordinate of `y_D`
is zero by the support.  So `(P Ξ P)_cd = (t_c + v) (Ξ P)_cd + (t_d + v) (P Ξ)_cd`, and the
commutation makes the three entries equal. -/
theorem sandwich_apply_eq_zero_of_separated
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) {c d : Fin size}
    (hsep : ∀ D ∈ activeSet, (c ∈ activeSubset D ∧ d ∉ activeSubset D)
      ∨ (c ∉ activeSubset D ∧ d ∈ activeSubset D))
    (hne : weight c + value + (weight d + value) ≠ 1) :
    (projection * chartMultiplierAssembly activeSet activeWeight tightDir * projection) c d
      = 0 := by
  have hP := hdata.isSymmetric
  have hq : ∀ D ∈ activeSet, ∀ a ∈ activeSubset D,
      (projection *ᵥ tightDir D) a = (weight a + value) * tightDir D a := by
    intro D hD a ha
    have h := hdata.tightDir_isTight D hD a ha
    rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal] at h
    linarith
  have e1 : (projection * chartMultiplierAssembly activeSet activeWeight tightDir * projection)
      c d = ∑ D ∈ activeSet, activeWeight D
        * ((projection *ᵥ tightDir D) c * (projection *ᵥ tightDir D) d) := by
    rw [chartMultiplierAssembly, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      mul_atomMatrix_mul_apply hP]
  have e2 : (chartMultiplierAssembly activeSet activeWeight tightDir * projection) c d
      = ∑ D ∈ activeSet, activeWeight D * (tightDir D c * (projection *ᵥ tightDir D) d) := by
    rw [chartMultiplierAssembly, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, atomMatrix_mul_apply hP]
  have e3 : (projection * chartMultiplierAssembly activeSet activeWeight tightDir) c d
      = ∑ D ∈ activeSet, activeWeight D * ((projection *ᵥ tightDir D) c * tightDir D d) := by
    rw [chartMultiplierAssembly, Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_atomMatrix_apply]
  have hterm : ∀ D ∈ activeSet,
      activeWeight D * ((projection *ᵥ tightDir D) c * (projection *ᵥ tightDir D) d)
        = (weight c + value) * (activeWeight D * (tightDir D c * (projection *ᵥ tightDir D) d))
          + (weight d + value)
            * (activeWeight D * ((projection *ᵥ tightDir D) c * tightDir D d)) := by
    intro D hD
    rcases hsep D hD with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [hq D hD c hc, hdata.tightDir_support D hD d hd]
      ring
    · rw [hq D hD d hd, hdata.tightDir_support D hD c hc]
      ring
  have hsum : (projection * chartMultiplierAssembly activeSet activeWeight tightDir * projection)
      c d = (weight c + value)
        * (chartMultiplierAssembly activeSet activeWeight tightDir * projection) c d
      + (weight d + value)
        * (projection * chartMultiplierAssembly activeSet activeWeight tightDir) c d := by
    rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have h1 := projection_mul_multiplier_eq_sandwich_of_isChartStationaryData hdata
  have e4 : (projection * chartMultiplierAssembly activeSet activeWeight tightDir) c d
      = (projection * chartMultiplierAssembly activeSet activeWeight tightDir * projection)
        c d := congrFun (congrFun h1 c) d
  have e5 : (chartMultiplierAssembly activeSet activeWeight tightDir * projection) c d
      = (projection * chartMultiplierAssembly activeSet activeWeight tightDir * projection)
        c d := by
    rw [← hdata.assembly_commutes]
    exact e4
  rw [e4, e5] at hsum
  have hz : (1 - (weight c + value + (weight d + value)))
      * (projection * chartMultiplierAssembly activeSet activeWeight tightDir * projection) c d
      = 0 := by linarith
  rcases mul_eq_zero.mp hz with h | h
  · exact absurd (by linarith) hne
  · exact h

end LemmaO

/-! ## The bridge from a crux to three orthogonal pairs -/

/-- The entry `(i, j)` of a sandwich `A B Aᵀ` is the form of `B` at the rows `i` and `j`. -/
theorem mul_mul_transpose_apply {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) ℝ)
    (B : Matrix (Fin cols) (Fin cols) ℝ) (i j : Fin rows) :
    (A * B * Aᵀ) i j = A i ⬝ᵥ (B *ᵥ A j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The dot product of two images under a matrix `R` is the form of `Rᵀ R`. -/
theorem mulVec_dot_mulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ ((Rᵀ * R) *ᵥ y) :=
  calc (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = (x ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ y) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ y)) := (Matrix.dotProduct_mulVec x Rᵀ (R *ᵥ y)).symm
    _ = x ⬝ᵥ ((Rᵀ * R) *ᵥ y) := by rw [Matrix.mulVec_mulVec]

/-- The gap of three images under a matrix `R`, with `R Rᵀ` in the place of the identity, is
the congruence image of the gap. -/
theorem gap_conj (R : Matrix (Fin 3) (Fin 3) ℝ) (p q r : Fin 3 → ℝ) :
    atomMatrix (R *ᵥ p) + atomMatrix (R *ᵥ q) + atomMatrix (R *ᵥ r) - R * Rᵀ
      = R * lightTripleGap p q r * Rᵀ := by
  rw [lightTripleGap, atomMatrix_conj, atomMatrix_conj, atomMatrix_conj, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_one]

/-- The congruence image of a gap with a determinant that is not negative has a determinant
that is not negative: the factor is `det(R)²`. -/
theorem det_gap_conj_nonneg (R : Matrix (Fin 3) (Fin 3) ℝ) {p q r : Fin 3 → ℝ}
    (h : 0 ≤ (lightTripleGap p q r).det) :
    0 ≤ (atomMatrix (R *ᵥ p) + atomMatrix (R *ᵥ q) + atomMatrix (R *ᵥ r) - R * Rᵀ).det := by
  rw [gap_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hsq := mul_nonneg (mul_self_nonneg R.det) h
  linarith

/-- A positive definite congruence image comes from a positive semidefinite gap. -/
theorem posSemidef_of_posDef_gap_conj {R : Matrix (Fin 3) (Fin 3) ℝ} (hunit : IsUnit R.det)
    {p q r : Fin 3 → ℝ}
    (h : (atomMatrix (R *ᵥ p) + atomMatrix (R *ᵥ q) + atomMatrix (R *ᵥ r) - R * Rᵀ).PosDef) :
    (lightTripleGap p q r).PosSemidef := by
  rw [gap_conj] at h
  have hsym : (lightTripleGap p q r)ᵀ = lightTripleGap p q r := by
    simp only [lightTripleGap, transpose_sub, transpose_add, transpose_atomMatrix, transpose_one]
  have hT : IsUnit (Rᵀ).det := by
    rw [Matrix.det_transpose]
    exact hunit
  exact ((posDef_congr_right hsym hT).mpr (by rw [Matrix.transpose_transpose]; exact h)).posSemidef

/-- **THE RANGE BLOCK OF THE ASSEMBLY OF A CRUX IS POSITIVE DEFINITE.**  The block
`Ω = Vᵀ Ξ V` is positive semidefinite (`Gtz.assemblyRangeBlock_posSemidef`), it reads
`(t_c + v) / 6` at each frame row, and such a matrix is regular
(`Gtz.SixThreeCrux.hasRegularAssemblyQuadric`). -/
theorem assemblyRangeBlock_posDef (crux : SixThreeCrux) {multiplier : Finset (Fin 6) → ℝ}
    {selection : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      (chartArgmaxFamily (chartPointOfDesign crux.design))
      (id : Finset (Fin 6) → Finset (Fin 6)) multiplier selection) :
    (assemblyRangeBlock crux.design (chartArgmaxFamily (chartPointOfDesign crux.design))
      multiplier selection).PosDef := by
  have hpsd := assemblyRangeBlock_posSemidef crux.design hdata
  have hsym := assemblyRangeBlock_transpose crux.design hdata
  have hreg := crux.hasRegularAssemblyQuadric _ hsym (fun c => by
    have ht := crux.design.weight_pos c
    have hinv : crux.design.weight c * (crux.design.weight c)⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    rw [scaledAtomRows_row, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt ht.le,
      dotProduct_assemblyRangeBlock_mulVec crux.design hdata]
    show crux.design.weight c * ((chartObjective (chartPointOfDesign crux.design)
      + crux.design.weight c) / (6 * crux.design.weight c))
      = (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) * 6⁻¹
    linear_combination ((chartObjective (chartPointOfDesign crux.design)
      + crux.design.weight c) * 6⁻¹) * hinv)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun n hn => ?_
  rw [star_trivial]
  rcases (quad_nonneg hpsd n).lt_or_eq with h | h
  · exact h
  · exact absurd (hreg n (mulVec_eq_zero_of_quad hpsd h.symm)) hn

/-- **Two separated labels of a crux are orthogonal in the form of the range block.**  This is
`Gtz.OctahedronO.sandwich_apply_eq_zero_of_separated` in the design atoms: the sandwich `P Ξ P`
is `V Ω Vᵀ`. -/
theorem design_form_eq_zero_of_separated (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ} {selection : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      (chartArgmaxFamily (chartPointOfDesign crux.design))
      (id : Finset (Fin 6) → Finset (Fin 6)) multiplier selection) {c d : Fin 6}
    (hsep : ∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (c ∈ D ∧ d ∉ D) ∨ (c ∉ D ∧ d ∈ D))
    (hne : crux.design.weight c + chartObjective (chartPointOfDesign crux.design)
      + (crux.design.weight d + chartObjective (chartPointOfDesign crux.design)) ≠ 1) :
    crux.design.atom c ⬝ᵥ (assemblyRangeBlock crux.design
      (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier selection
        *ᵥ crux.design.atom d) = 0 := by
  have h := sandwich_apply_eq_zero_of_separated hdata (c := c) (d := d) hsep hne
  have hchart : (chartPointOfDesign crux.design).chart = projectionOfDesign crux.design := rfl
  rw [hchart, projection_mul_assembly_mul_projection crux.design, mul_mul_transpose_apply,
    scaledAtomRows_row, scaledAtomRows_row, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hc := Real.sqrt_pos.mpr (crux.design.weight_pos c)
  have hd := Real.sqrt_pos.mpr (crux.design.weight_pos d)
  have hprod : Real.sqrt (crux.design.weight c) * Real.sqrt (crux.design.weight d)
      * (crux.design.atom c ⬝ᵥ (assemblyRangeBlock crux.design
        (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier selection
          *ᵥ crux.design.atom d)) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hprod).resolve_left (mul_pos hc hd).ne'

/-- The form of a matrix at two scaled atoms of a crux, in the design atoms. -/
theorem cruxScaledAtom_form (crux : SixThreeCrux) (N : Matrix (Fin 3) (Fin 3) ℝ) (c d : Fin 6) :
    cruxScaledAtom crux c ⬝ᵥ (N *ᵥ cruxScaledAtom crux d)
      = Real.sqrt (crux.design.weight c)
          / Real.sqrt (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
        * (Real.sqrt (crux.design.weight d)
          / Real.sqrt (crux.design.weight d + chartObjective (chartPointOfDesign crux.design)))
        * (crux.design.atom c ⬝ᵥ (N *ᵥ crux.design.atom d)) := by
  simp only [cruxScaledAtom, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **Six times the range block reads one at each scaled atom of a crux.**  It is the level
conic `Gtz.IsLevelConic` in the scaled atoms. -/
theorem cruxScaledAtom_levelForm_self (crux : SixThreeCrux) {multiplier : Finset (Fin 6) → ℝ}
    {selection : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      (chartArgmaxFamily (chartPointOfDesign crux.design))
      (id : Finset (Fin 6) → Finset (Fin 6)) multiplier selection) (c : Fin 6) :
    cruxScaledAtom crux c ⬝ᵥ (((6 : ℝ) • assemblyRangeBlock crux.design
      (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier selection)
        *ᵥ cruxScaledAtom crux c) = 1 := by
  have hs := crux.weight_add_value_pos hdata c
  have ht := crux.design.weight_pos c
  have hκ : Real.sqrt (crux.design.weight c)
        / Real.sqrt (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      * (Real.sqrt (crux.design.weight c)
        / Real.sqrt (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
      = crux.design.weight c
        / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt ht.le, Real.mul_self_sqrt hs.le]
  have e1 : crux.design.weight c * (crux.design.weight c)⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have e2 : (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      * (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))⁻¹ = 1 :=
    mul_inv_cancel₀ hs.ne'
  rw [cruxScaledAtom_form, hκ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_assemblyRangeBlock_mulVec crux.design hdata]
  linear_combination ((crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
    * (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))⁻¹) * e1 + e2

/-- A full-pair triple of a separated pair is not in the argmax family of a crux, and its gap
is not positive semidefinite.  So its congruence image is not positive definite. -/
theorem false_of_fullPair (crux : SixThreeCrux) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hunit : IsUnit R.det) {c d x : Fin 6} (hcd : c ≠ d) (hcx : c ≠ x) (hdx : d ≠ x)
    (hsep : ∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (c ∈ D ∧ d ∉ D) ∨ (c ∉ D ∧ d ∈ D))
    (h : (pairSum (R *ᵥ cruxScaledAtom crux c) (R *ᵥ cruxScaledAtom crux d)
      + atomMatrix (R *ᵥ cruxScaledAtom crux x) - R * Rᵀ).PosDef) : False := by
  refine crux.not_posSemidef_cruxScaledGap_of_notMem hcd hcx hdx (fun hmem => ?_)
    (posSemidef_of_posDef_gap_conj hunit h)
  rcases hsep _ hmem with ⟨-, hd⟩ | ⟨hc, -⟩
  · exact hd (by simp)
  · exact hc (by simp)

end OctahedronO

/-! ## The crux form of the octahedron class -/

/-- The argmax family is the octahedron of the pairs `{b₁, b₂}`, `{b₃, b₄}`, `{b₅, b₆}`: six
distinct labels, the eight transversals of the three pairs in the family, and each triple of
the family holds exactly one label of each pair. -/
def IsOctahedronFamily (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧
    {b₁, b₄, b₆} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₅} ∈ family ∧ {b₂, b₄, b₆} ∈ family ∧
    ∀ D ∈ family, ((b₁ ∈ D ∧ b₂ ∉ D) ∨ (b₁ ∉ D ∧ b₂ ∈ D))
      ∧ ((b₃ ∈ D ∧ b₄ ∉ D) ∨ (b₃ ∉ D ∧ b₄ ∈ D)) ∧ ((b₅ ∈ D ∧ b₆ ∉ D) ∨ (b₅ ∉ D ∧ b₆ ∈ D))

open OctahedronO Pivot Light9 LightAtom TightFour in
/-- **THEOREM O' AT A CRUX.**  Six distinct labels are in three pairs `{b₁, b₂}`, `{b₃, b₄}`,
`{b₅, b₆}`.  Each triple of the argmax family of a crux holds exactly one label of each pair.
Then the gaps of the scaled atoms of the eight transversals do not all have a determinant
that is not negative.  The transversals are not in the hypothesis as members of the family.

The proof.  The crux has a chart datum on its argmax family
(`Gtz.SixThreeCrux.exists_multiplier_isChartStationaryData`).  The range block `Ω` of its
assembly is positive definite (`Gtz.OctahedronO.assemblyRangeBlock_posDef`), `6 Ω` reads one at
each scaled atom, and the two scaled atoms of a pair are orthogonal in this form (Lemma O:
`Gtz.OctahedronO.design_form_eq_zero_of_separated`).  With a root `Rᵀ R = 6 Ω` the vectors
`R a_c` are six unit vectors in three orthogonal pairs, with the level weights `t_c + v` and
`S = R Rᵀ`.  The weight sum is `1 + 6 v < 1`, so `S < 1`.  The determinants of the eight
transversals keep their signs under the congruence.  Theorem O'
(`Gtz.OctahedronO.exists_fullPair_posDef`) gives a full-pair triple with a positive definite
gap.  But a full-pair triple is not in the family, and its gap is not positive semidefinite.
Real-only. -/
theorem SixThreeCrux.false_of_separated_pairs (crux : SixThreeCrux) {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hinj : Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆])
    (hsep : ∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ((b₁ ∈ D ∧ b₂ ∉ D) ∨ (b₁ ∉ D ∧ b₂ ∈ D)) ∧ ((b₃ ∈ D ∧ b₄ ∉ D) ∨ (b₃ ∉ D ∧ b₄ ∈ D))
        ∧ ((b₅ ∈ D ∧ b₆ ∉ D) ∨ (b₅ ∉ D ∧ b₆ ∈ D)))
    (m135 : 0 ≤ (lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₃)
      (cruxScaledAtom crux b₅)).det)
    (m136 : 0 ≤ (lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₃)
      (cruxScaledAtom crux b₆)).det)
    (m145 : 0 ≤ (lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₄)
      (cruxScaledAtom crux b₅)).det)
    (m146 : 0 ≤ (lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₄)
      (cruxScaledAtom crux b₆)).det)
    (m235 : 0 ≤ (lightTripleGap (cruxScaledAtom crux b₂) (cruxScaledAtom crux b₃)
      (cruxScaledAtom crux b₅)).det)
    (m236 : 0 ≤ (lightTripleGap (cruxScaledAtom crux b₂) (cruxScaledAtom crux b₃)
      (cruxScaledAtom crux b₆)).det)
    (m245 : 0 ≤ (lightTripleGap (cruxScaledAtom crux b₂) (cruxScaledAtom crux b₄)
      (cruxScaledAtom crux b₅)).det)
    (m246 : 0 ≤ (lightTripleGap (cruxScaledAtom crux b₂) (cruxScaledAtom crux b₄)
      (cruxScaledAtom crux b₆)).det) : False := by
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hvneg := crux.hasNegativeChartValue
  have hW := crux.sum_weight_add_value
  rw [sum_six_labels hinj] at hW
  have hs := crux.weight_add_value_pos hdata
  have sep12 : ∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (b₁ ∈ D ∧ b₂ ∉ D) ∨ (b₁ ∉ D ∧ b₂ ∈ D) := fun D hD => (hsep D hD).1
  have sep34 : ∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (b₃ ∈ D ∧ b₄ ∉ D) ∨ (b₃ ∉ D ∧ b₄ ∈ D) := fun D hD => (hsep D hD).2.1
  have sep56 : ∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (b₅ ∈ D ∧ b₆ ∉ D) ∨ (b₅ ∉ D ∧ b₆ ∈ D) := fun D hD => (hsep D hD).2.2
  -- the root of the level conic
  have hpd := (assemblyRangeBlock_posDef crux hdata).smul (show (0 : ℝ) < 6 by norm_num)
  obtain ⟨R, hunit, hroot⟩ := exists_root_of_posDef hpd
  have hdot : ∀ c d : Fin 6, (R *ᵥ cruxScaledAtom crux c) ⬝ᵥ (R *ᵥ cruxScaledAtom crux d)
      = cruxScaledAtom crux c ⬝ᵥ (((6 : ℝ) • assemblyRangeBlock crux.design
        (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier selection)
          *ᵥ cruxScaledAtom crux d) := fun c d => by
    rw [mulVec_dot_mulVec, hroot]
  have hunitAtom : ∀ c : Fin 6,
      (R *ᵥ cruxScaledAtom crux c) ⬝ᵥ (R *ᵥ cruxScaledAtom crux c) = 1 := fun c => by
    rw [hdot]
    exact cruxScaledAtom_levelForm_self crux hdata c
  have horth : ∀ c d : Fin 6,
      (∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        (c ∈ D ∧ d ∉ D) ∨ (c ∉ D ∧ d ∈ D)) →
      crux.design.weight c + chartObjective (chartPointOfDesign crux.design)
        + (crux.design.weight d + chartObjective (chartPointOfDesign crux.design)) ≠ 1 →
      (R *ᵥ cruxScaledAtom crux c) ⬝ᵥ (R *ᵥ cruxScaledAtom crux d) = 0 := fun c d hcd hne => by
    rw [hdot, cruxScaledAtom_form, Matrix.smul_mulVec, dotProduct_smul,
      design_form_eq_zero_of_separated crux hdata hcd hne, smul_zero, mul_zero]
  have h12 := horth b₁ b₂ sep12 (fun h => by linarith [hs b₃, hs b₄, hs b₅, hs b₆])
  have h34 := horth b₃ b₄ sep34 (fun h => by linarith [hs b₁, hs b₂, hs b₅, hs b₆])
  have h56 := horth b₅ b₆ sep56 (fun h => by linarith [hs b₁, hs b₂, hs b₃, hs b₄])
  -- the frame operator of the unit atoms
  have hfull : (∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      • atomMatrix (R *ᵥ cruxScaledAtom crux c)) = R * Rᵀ := by
    have hstep : (∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
        • atomMatrix (R *ᵥ cruxScaledAtom crux c))
        = R * (∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux c)) * Rᵀ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by
        rw [atomMatrix_conj, Matrix.mul_smul, Matrix.smul_mul]
    rw [hstep, crux.sum_smul_atomMatrix_cruxScaledAtom, Matrix.mul_one]
  rw [sum_six_labels hinj] at hfull
  have hquadS : ∀ n : Fin 3 → ℝ, n ⬝ᵥ ((R * Rᵀ) *ᵥ n)
      = (crux.design.weight b₁ + chartObjective (chartPointOfDesign crux.design))
          * ((R *ᵥ cruxScaledAtom crux b₁) ⬝ᵥ n) ^ 2
        + (crux.design.weight b₂ + chartObjective (chartPointOfDesign crux.design))
          * ((R *ᵥ cruxScaledAtom crux b₂) ⬝ᵥ n) ^ 2
        + (crux.design.weight b₃ + chartObjective (chartPointOfDesign crux.design))
          * ((R *ᵥ cruxScaledAtom crux b₃) ⬝ᵥ n) ^ 2
        + (crux.design.weight b₄ + chartObjective (chartPointOfDesign crux.design))
          * ((R *ᵥ cruxScaledAtom crux b₄) ⬝ᵥ n) ^ 2
        + (crux.design.weight b₅ + chartObjective (chartPointOfDesign crux.design))
          * ((R *ᵥ cruxScaledAtom crux b₅) ⬝ᵥ n) ^ 2
        + (crux.design.weight b₆ + chartObjective (chartPointOfDesign crux.design))
          * ((R *ᵥ cruxScaledAtom crux b₆) ⬝ᵥ n) ^ 2 := fun n => by
    rw [← hfull]
    simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      quad_atom]
  have hcs : ∀ (c : Fin 6) (n : Fin 3 → ℝ), ((R *ᵥ cruxScaledAtom crux c) ⬝ᵥ n) ^ 2 ≤ n ⬝ᵥ n :=
    fun c n => by
      have h := cross_dot_cross (R *ᵥ cruxScaledAtom crux c) n (R *ᵥ cruxScaledAtom crux c) n
      rw [hunitAtom c, dotProduct_comm n (R *ᵥ cruxScaledAtom crux c)] at h
      nlinarith [dot_self_nonneg' ((R *ᵥ cruxScaledAtom crux c) ⨯₃ n)]
  have hplane : ∀ n : Fin 3 → ℝ, n ≠ 0 → n ⬝ᵥ ((R * Rᵀ) *ᵥ n) < n ⬝ᵥ n := fun n hn => by
    rw [hquadS]
    have hnn := dot_self_pos hn
    have hneg := mul_neg_of_neg_of_pos hvneg hnn
    have hWn := congrArg (fun x : ℝ => x * (n ⬝ᵥ n)) hW
    linarith [mul_le_mul_of_nonneg_left (hcs b₁ n) (hs b₁).le,
      mul_le_mul_of_nonneg_left (hcs b₂ n) (hs b₂).le,
      mul_le_mul_of_nonneg_left (hcs b₃ n) (hs b₃).le,
      mul_le_mul_of_nonneg_left (hcs b₄ n) (hs b₄).le,
      mul_le_mul_of_nonneg_left (hcs b₅ n) (hs b₅).le,
      mul_le_mul_of_nonneg_left (hcs b₆ n) (hs b₆).le]
  have hspan : ¬ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ n ⬝ᵥ (R *ᵥ cruxScaledAtom crux b₁) = 0 ∧
      n ⬝ᵥ (R *ᵥ cruxScaledAtom crux b₂) = 0 ∧ n ⬝ᵥ (R *ᵥ cruxScaledAtom crux b₃) = 0 ∧
      n ⬝ᵥ (R *ᵥ cruxScaledAtom crux b₄) = 0 ∧ n ⬝ᵥ (R *ᵥ cruxScaledAtom crux b₅) = 0 ∧
      n ⬝ᵥ (R *ᵥ cruxScaledAtom crux b₆) = 0 := by
    rintro ⟨n, hn, e1, e2, e3, e4, e5, e6⟩
    have hpos := (posDef_normalizedFrame hunit).dotProduct_mulVec_pos hn
    rw [star_trivial, normalizedFrame, hquadS, dotProduct_comm _ n, e1, dotProduct_comm _ n, e2,
      dotProduct_comm _ n, e3, dotProduct_comm _ n, e4, dotProduct_comm _ n, e5,
      dotProduct_comm _ n, e6] at hpos
    norm_num at hpos
  -- Theorem O'
  have hres := exists_fullPair_posDef (S := R * Rᵀ) (hunitAtom b₁) (hunitAtom b₂) h12
    (hunitAtom b₃) (hunitAtom b₄) h34 (hunitAtom b₅) (hunitAtom b₆) h56 (hs b₁) (hs b₂)
    (by linarith [hs b₃, hs b₄, hs b₅, hs b₆]) (hs b₃) (hs b₄)
    (by linarith [hs b₁, hs b₂, hs b₅, hs b₆]) (hs b₅) (hs b₆)
    (by linarith [hs b₁, hs b₂, hs b₃, hs b₄]) hfull.symm (fun n hn _ => hplane n hn)
    (fun n hn _ => hplane n hn) (fun n hn _ => hplane n hn) hspan
    (det_gap_conj_nonneg R m135) (det_gap_conj_nonneg R m136) (det_gap_conj_nonneg R m145)
    (det_gap_conj_nonneg R m146) (det_gap_conj_nonneg R m235) (det_gap_conj_nonneg R m236)
    (det_gap_conj_nonneg R m245) (det_gap_conj_nonneg R m246)
  rcases hres with h | h | h | h | h | h | h | h | h | h | h | h
  · exact false_of_fullPair crux hunit d12 d13 d23 sep12 h
  · exact false_of_fullPair crux hunit d12 d14 d24 sep12 h
  · exact false_of_fullPair crux hunit d12 d15 d25 sep12 h
  · exact false_of_fullPair crux hunit d12 d16 d26 sep12 h
  · exact false_of_fullPair crux hunit d34 d13.symm d14.symm sep34 h
  · exact false_of_fullPair crux hunit d34 d23.symm d24.symm sep34 h
  · exact false_of_fullPair crux hunit d34 d35 d45 sep34 h
  · exact false_of_fullPair crux hunit d34 d36 d46 sep34 h
  · exact false_of_fullPair crux hunit d56 d15.symm d16.symm sep56 h
  · exact false_of_fullPair crux hunit d56 d25.symm d26.symm sep56 h
  · exact false_of_fullPair crux hunit d56 d35.symm d36.symm sep56 h
  · exact false_of_fullPair crux hunit d56 d45.symm d46.symm sep56 h

open Pivot in
/-- **NO CRUX HAS THE OCTAHEDRON AS ITS ARGMAX FAMILY (THEOREM O OF OC2, the crux form).**  The
argmax family of a crux is not the family of the eight transversals of three pairs of labels.
The eight transversals are tight for the scaled atoms
(`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`), so the eight determinants are zero, and
`Gtz.SixThreeCrux.false_of_separated_pairs` applies.  Real-only. -/
theorem SixThreeCrux.false_of_octahedron_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsOctahedronFamily (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246, hsep⟩ := hconfig
  obtain ⟨-, d13, d14, d15, d16, d23, d24, d25, d26, -, d35, d36, d45, d46, -⟩ :=
    distinct_of_injective hinj
  exact crux.false_of_separated_pairs hinj hsep
    (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135).2.ge
    (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136).2.ge
    (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145).2.ge
    (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146).2.ge
    (crux.isTightGap_cruxScaledAtom d23 d25 d35 m235).2.ge
    (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236).2.ge
    (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245).2.ge
    (crux.isTightGap_cruxScaledAtom d24 d26 d46 m246).2.ge

open Pivot in
/-- **THE OCTAHEDRON WITHOUT ONE TRANSVERSAL: THE MISSING TRIPLE IS STRICTLY BELOW (OC2, section
4.3).**  Each triple of the argmax family of a crux holds exactly one label of each of the
pairs `{b₁, b₂}`, `{b₃, b₄}`, `{b₅, b₆}`, and the seven transversals other than `b₂ b₄ b₆` are in
the family.  Then the gap of the scaled atoms of the triple `b₂ b₄ b₆` has a negative
determinant.  This is the case "the missing triple at the level" of the class with the mask
14032: that case is not possible.  The case of a negative determinant stays open. -/
theorem SixThreeCrux.det_lt_zero_of_octahedron_minus_one (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (hinj : Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆])
    (hsep : ∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ((b₁ ∈ D ∧ b₂ ∉ D) ∨ (b₁ ∉ D ∧ b₂ ∈ D)) ∧ ((b₃ ∈ D ∧ b₄ ∉ D) ∨ (b₃ ∉ D ∧ b₄ ∈ D))
        ∧ ((b₅ ∈ D ∧ b₆ ∉ D) ∨ (b₅ ∉ D ∧ b₆ ∈ D)))
    (m135 : {b₁, b₃, b₅} ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m136 : {b₁, b₃, b₆} ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m145 : {b₁, b₄, b₅} ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m146 : {b₁, b₄, b₆} ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m235 : {b₂, b₃, b₅} ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m236 : {b₂, b₃, b₆} ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m245 : {b₂, b₄, b₅} ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (lightTripleGap (cruxScaledAtom crux b₂) (cruxScaledAtom crux b₄)
      (cruxScaledAtom crux b₆)).det < 0 := by
  obtain ⟨-, d13, d14, d15, d16, d23, d24, d25, d26, -, d35, d36, d45, d46, -⟩ :=
    distinct_of_injective hinj
  by_contra hnot
  rw [not_lt] at hnot
  exact crux.false_of_separated_pairs hinj hsep
    (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135).2.ge
    (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136).2.ge
    (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145).2.ge
    (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146).2.ge
    (crux.isTightGap_cruxScaledAtom d23 d25 d35 m235).2.ge
    (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236).2.ge
    (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245).2.ge hnot

namespace OctahedronO

/-- A triple `{x, y, z}` holds its three labels, and it does not hold three labels `x', y', z'`
that are distinct from them. -/
theorem sep_of_transversal {x x' y y' z z' : Fin 6} (h1 : x' ≠ x) (h2 : x' ≠ y) (h3 : x' ≠ z)
    (h4 : y' ≠ x) (h5 : y' ≠ y) (h6 : y' ≠ z) (h7 : z' ≠ x) (h8 : z' ≠ y) (h9 : z' ≠ z) :
    (x ∈ ({x, y, z} : Finset (Fin 6)) ∧ x' ∉ ({x, y, z} : Finset (Fin 6)))
      ∧ (y ∈ ({x, y, z} : Finset (Fin 6)) ∧ y' ∉ ({x, y, z} : Finset (Fin 6)))
      ∧ (z ∈ ({x, y, z} : Finset (Fin 6)) ∧ z' ∉ ({x, y, z} : Finset (Fin 6))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨⟨Or.inl trivial, h1, h2, h3⟩, ⟨Or.inr (Or.inl trivial), h4, h5, h6⟩,
    ⟨Or.inr (Or.inr trivial), h7, h8, h9⟩⟩

end OctahedronO

/-- The class with the mask 31200 as a family of triples of `Fin 6`, in the labels of the list
of the classes: six distinct labels `b₁, …, b₆`, and the family is the set of the eight
triples `135 136 145 146 235 236 245 246` of the labels. -/
def IsClass31200Family (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    family = {{b₁, b₃, b₅}, {b₁, b₃, b₆}, {b₁, b₄, b₅}, {b₁, b₄, b₆}, {b₂, b₃, b₅},
      {b₂, b₃, b₆}, {b₂, b₄, b₅}, {b₂, b₄, b₆}}

open OctahedronO Pivot in
/-- The family of the class 31200 is the octahedron of the pairs `{b₁, b₂}`, `{b₃, b₄}`,
`{b₅, b₆}`. -/
theorem IsClass31200Family.isOctahedronFamily {family : Finset (Finset (Fin 6))}
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (h : IsClass31200Family family b₁ b₂ b₃ b₄ b₅ b₆) :
    IsOctahedronFamily family b₁ b₂ b₃ b₄ b₅ b₆ := by
  obtain ⟨hinj, hfam⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨hinj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun D hD => ?_⟩
  · rw [hfam]; simp
  · rw [hfam]; simp
  · rw [hfam]; simp
  · rw [hfam]; simp
  · rw [hfam]; simp
  · rw [hfam]; simp
  · rw [hfam]; simp
  · rw [hfam]; simp
  · rw [hfam] at hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := sep_of_transversal d12.symm d23 d25 d14.symm
        d34.symm d45 d16.symm d36.symm d56.symm
      exact ⟨Or.inl ⟨a1, a2⟩, Or.inl ⟨a3, a4⟩, Or.inl ⟨a5, a6⟩⟩
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := sep_of_transversal d12.symm d23 d26 d14.symm
        d34.symm d46 d15.symm d35.symm d56
      exact ⟨Or.inl ⟨a1, a2⟩, Or.inl ⟨a3, a4⟩, Or.inr ⟨a6, a5⟩⟩
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := sep_of_transversal d12.symm d24 d25 d13.symm
        d34 d35 d16.symm d46.symm d56.symm
      exact ⟨Or.inl ⟨a1, a2⟩, Or.inr ⟨a4, a3⟩, Or.inl ⟨a5, a6⟩⟩
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := sep_of_transversal d12.symm d24 d26 d13.symm
        d34 d36 d15.symm d45.symm d56
      exact ⟨Or.inl ⟨a1, a2⟩, Or.inr ⟨a4, a3⟩, Or.inr ⟨a6, a5⟩⟩
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := sep_of_transversal d12 d13 d15 d24.symm
        d34.symm d45 d26.symm d36.symm d56.symm
      exact ⟨Or.inr ⟨a2, a1⟩, Or.inl ⟨a3, a4⟩, Or.inl ⟨a5, a6⟩⟩
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := sep_of_transversal d12 d13 d16 d24.symm
        d34.symm d46 d25.symm d35.symm d56
      exact ⟨Or.inr ⟨a2, a1⟩, Or.inl ⟨a3, a4⟩, Or.inr ⟨a6, a5⟩⟩
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := sep_of_transversal d12 d14 d15 d23.symm
        d34 d35 d26.symm d46.symm d56.symm
      exact ⟨Or.inr ⟨a2, a1⟩, Or.inr ⟨a4, a3⟩, Or.inl ⟨a5, a6⟩⟩
    · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := sep_of_transversal d12 d14 d16 d23.symm
        d34 d36 d25.symm d45.symm d56
      exact ⟨Or.inr ⟨a2, a1⟩, Or.inr ⟨a4, a3⟩, Or.inr ⟨a6, a5⟩⟩

/-- **NO CRUX HAS THE CLASS 31200 AS ITS ARGMAX FAMILY (the corollary of Theorem O of OC2, the
crux form).**  Six distinct labels do not have the set of the eight triples
`135 136 145 146 235 236 245 246` as the argmax family of a crux.  The hypothesis is an
equality of families: the proof uses that each triple of the family is a transversal of the
three pairs (Lemma O), and that each transversal is in the family (Theorem O'). -/
theorem SixThreeCrux.false_of_class31200_eq_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsClass31200Family (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_octahedron_chartArgmaxFamily hconfig.isOctahedronFamily

end Gtz
