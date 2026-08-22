/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerComplementReading
import Gtz.Wave.CoReadingDowndate
import Gtz.Quantitative.GeneralPositionWindow
import Gtz.Quantitative.DesignQuadraticFloors
import Gtz.Reduction.RealVolumeFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The axis dichotomy at a corner

At a corner the background splits as `P = Q + lam·u uᵀ` with `Q` the complement
gap.  For a probe orthogonal to the axis the rank-one term reads zero, so `Q`
reads exactly as `P` on the whole plane orthogonal to `u`.  The background is
positive definite at a primitive tie.  So `Q` is positive definite on that
plane, and so is `Q` plus any atom.

ONE scalar decides a symmetric invertible matrix that is positive definite on
the plane orthogonal to an axis.  The matrix is positive definite exactly when
the axis reading of its inverse is positive.  The proof is basis free.  In the
negative case the witness is the vector `M⁻¹ u` itself.  In the positive case
every probe splits into a plane part plus a multiple of `M⁻¹ u`, and the cross
term is zero.

The results at a corner:

* The complement gap and every one-inside four-set gap are positive definite on
  the plane, with no hypothesis on the gap scale and no tie
* A one-inside four-set dominates strictly exactly when the axis reading of its
  gap inverse is positive
* The strict four-set of the squeeze omits an atom of the corner, so the
  omitted pair of the squeeze meets the corner
* At a tie with an invertible complement gap, the axis reading of the gap
  inverse is zero or less.

One inertia result is important.  On the plane the complement gap is positive
definite, so it has at most one nonpositive eigenvalue, and the tie supplies
exactly one.  A corner argument that assumes two negative directions of the
complement gap examines an empty set.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the dichotomy, basis free, at every dimension -/

/-- The reading of a symmetric matrix swaps its two probes. -/
theorem dotProduct_mulVec_symm_swap {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hsym : Mᵀ = M) (x y : Fin k → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]

/-- **A NONPOSITIVE AXIS READING OF THE INVERSE REFUTES.**  The witness is the
vector `M⁻¹ u`.  No plane hypothesis is necessary in this direction. -/
theorem not_posDef_of_inv_axisReading_nonpos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {u : Fin k → ℝ} (hu : u ≠ 0)
    (hread : u ⬝ᵥ (M⁻¹ *ᵥ u) ≤ 0) : ¬ M.PosDef := by
  intro hpd
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd.inv).2 hu
  rw [star_trivial] at hpos
  linarith

/-- **A POSITIVE AXIS READING OF THE INVERSE CERTIFIES, ON THE PLANE.**  If the
matrix is positive definite on the plane orthogonal to the axis, and the axis
reading of the inverse is positive, the matrix is positive definite.  Every
probe splits as a plane part plus a multiple of `M⁻¹ u`, with no cross term. -/
theorem posDef_of_axisPerp_posDef_of_pos_inv_axisReading {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hsym : Mᵀ = M) (hdet : IsUnit M.det)
    {u : Fin k → ℝ}
    (hplane : ∀ w : Fin k → ℝ, u ⬝ᵥ w = 0 → w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w))
    (hread : 0 < u ⬝ᵥ (M⁻¹ *ᵥ u)) : M.PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq hsym, ?_⟩
  intro x hx
  rw [star_trivial]
  set r : ℝ := u ⬝ᵥ (M⁻¹ *ᵥ u) with hr
  have hrne : r ≠ 0 := ne_of_gt hread
  set v : Fin k → ℝ := M⁻¹ *ᵥ u with hv
  have hMv : M *ᵥ v = u := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  set c : ℝ := (u ⬝ᵥ x) / r with hc
  set p : Fin k → ℝ := x - c • v with hp
  have huv : u ⬝ᵥ v = r := hr.symm
  have hup : u ⬝ᵥ p = 0 := by
    rw [hp, dotProduct_sub, dotProduct_smul, smul_eq_mul, huv, hc]
    field_simp
    ring
  have hxeq : x = p + c • v := by rw [hp]; abel
  have hcross : v ⬝ᵥ (M *ᵥ p) = 0 := by
    rw [dotProduct_mulVec_symm_swap hsym v p, hMv, dotProduct_comm, hup]
  have hvu : v ⬝ᵥ u = r := by rw [dotProduct_comm, hv, hr]
  have hsplit : x ⬝ᵥ (M *ᵥ x) = p ⬝ᵥ (M *ᵥ p) + c ^ 2 * r := by
    calc x ⬝ᵥ (M *ᵥ x)
        = (p + c • v) ⬝ᵥ (M *ᵥ p + c • (M *ᵥ v)) := by
          rw [← hxeq]
          congr 1
          rw [hxeq, Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = p ⬝ᵥ (M *ᵥ p) + c * (p ⬝ᵥ u)
            + (c * (v ⬝ᵥ (M *ᵥ p)) + c * (c * (v ⬝ᵥ u))) := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, hMv]
          ring
      _ = p ⬝ᵥ (M *ᵥ p) + c ^ 2 * r := by
          rw [hcross, hvu, dotProduct_comm p u, hup]
          ring
  rw [hsplit]
  by_cases hpzero : p = 0
  · have hcne : c ≠ 0 := by
      intro hczero
      apply hx
      rw [hxeq, hpzero, hczero, zero_smul, add_zero]
    have hcsq : 0 < c ^ 2 * r := by positivity
    rw [hpzero]
    simpa using hcsq
  · have hplanePos := hplane p hup hpzero
    have hnonneg : 0 ≤ c ^ 2 * r := by positivity
    linarith

/-- **THE AXIS DICHOTOMY.**  A symmetric invertible matrix that is positive
definite on the plane orthogonal to a nonzero axis is positive definite exactly
when the axis reading of its inverse is positive. -/
theorem posDef_iff_pos_inv_axisReading_of_axisPerp_posDef {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hsym : Mᵀ = M) (hdet : IsUnit M.det)
    {u : Fin k → ℝ} (hu : u ≠ 0)
    (hplane : ∀ w : Fin k → ℝ, u ⬝ᵥ w = 0 → w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w)) :
    M.PosDef ↔ 0 < u ⬝ᵥ (M⁻¹ *ᵥ u) := by
  constructor
  · intro hpd
    by_contra hle
    exact not_posDef_of_inv_axisReading_nonpos hu (le_of_not_gt hle) hpd
  · exact posDef_of_axisPerp_posDef_of_pos_inv_axisReading hsym hdet hplane

/-! ## Part 2 — the plane positivity at a corner -/

/-- **THE COMPLEMENT GAP IS POSITIVE DEFINITE ON THE PLANE.**  On a probe
orthogonal to the axis the rank-one term of the corner split reads zero, so the
complement gap reads exactly as the background.  No hypothesis on the gap scale
is necessary, and no tie is necessary. -/
theorem corner_axisPerp_posDef_compl_gap (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∀ w : Fin 3 → ℝ, u ⬝ᵥ w = 0 → w ≠ 0 →
      0 < w ⬝ᵥ ((subsetSum D Cᶜ - 1) *ᵥ w) := by
  intro w hw hwne
  rw [subsetSum_compl_sub_one_eq_cornerBackground_sub D C hgap,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_atomMatrix_mulVec, hw]
  have hbgread := (Matrix.posDef_iff_dotProduct_mulVec.mp hbg).2 hwne
  rw [star_trivial] at hbgread
  nlinarith

/-- **A ONE-INSIDE FOUR-SET GAP IS POSITIVE DEFINITE ON THE PLANE.**  The gap of
the complement plus one atom reads at least as the complement gap, and the added
atom reads a square. -/
theorem corner_axisPerp_posDef_insert_gap (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {added : Fin m} (hadded : added ∉ Cᶜ) :
    ∀ w : Fin 3 → ℝ, u ⬝ᵥ w = 0 → w ≠ 0 →
      0 < w ⬝ᵥ ((subsetSum D (insert added Cᶜ) - 1) *ᵥ w) := by
  intro w hw hwne
  rw [subsetSum_insert_sub_one D hadded, Matrix.add_mulVec, dotProduct_add,
    dotProduct_atomMatrix_mulVec]
  have hbase := corner_axisPerp_posDef_compl_gap D C hbg hgap w hw hwne
  nlinarith [sq_nonneg (D.atom added ⬝ᵥ w)]

/-! ## Part 3 — the one-inside four-set criterion -/

/-- **A ONE-INSIDE FOUR-SET IS DECIDED BY ITS AXIS READING.**  At a corner with
positive definite background, a one-inside four-set dominates strictly exactly
when the axis reading of its gap inverse is positive.  The plane carries no
information: the corner split makes the gap positive definite there with no more input. -/
theorem corner_insert_posDef_iff_pos_inv_axisReading (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hu : u ≠ 0) {added : Fin m} (hadded : added ∉ Cᶜ)
    (hdet : IsUnit (subsetSum D (insert added Cᶜ) - 1).det) :
    (subsetSum D (insert added Cᶜ) - 1).PosDef
      ↔ 0 < u ⬝ᵥ ((subsetSum D (insert added Cᶜ) - 1)⁻¹ *ᵥ u) :=
  posDef_iff_pos_inv_axisReading_of_axisPerp_posDef
    (transpose_subsetSum_sub_one D (insert added Cᶜ)) hdet hu
    (corner_axisPerp_posDef_insert_gap D C hbg hgap hadded)

/-! ## Part 4 — the squeeze meets the corner -/

/-- **THE OMITTED PAIR OF THE SQUEEZE MEETS THE CORNER.**  A primitive tie has a
strictly dominating four-set, and no four-set through the corner dominates
strictly.  So the omitted pair of some strict four-set contains an atom of the
corner. -/
theorem corner_exists_strict_fourSet_pair_meets (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (C : Finset (Fin 6)) (hcard : C.card = 3)
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∃ leftLabel rightLabel : Fin 6, leftLabel ≠ rightLabel
      ∧ (leftLabel ∈ C ∨ rightLabel ∈ C)
      ∧ (subsetSum D ({leftLabel, rightLabel} : Finset (Fin 6))ᶜ - 1).PosDef := by
  classical
  obtain ⟨leftLabel, rightLabel, hne, hstrict⟩ :=
    exists_posDef_gap_erase_pair_of_isPrimitiveDesign_of_isTie D hprimitive htie
  refine ⟨leftLabel, rightLabel, hne, ?_, hstrict⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨hleft, hright⟩ := hcon
  have hsub : C ⊆ ({leftLabel, rightLabel} : Finset (Fin 6))ᶜ := by
    intro x hx
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hleft hx
    · exact hright hx
  have hpairCard : ({leftLabel, rightLabel} : Finset (Fin 6)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
  have hcardCompl : (({leftLabel, rightLabel} : Finset (Fin 6))ᶜ).card = C.card + 1 := by
    rw [Finset.card_compl, hpairCard, hcard]
    rfl
  exact strict_superset_of_corner_not_subset D C hgap
    (({leftLabel, rightLabel} : Finset (Fin 6))ᶜ) hcardCompl hstrict hsub

/-! ## Part 5 — the tie side of the axis -/

/-- **THE TIE SIDE OF THE AXIS.**  At a tie the complement of a corner refuses.
The complement gap is positive definite on the plane.  If the complement gap is
invertible, the axis reading of the inverse is zero or less. -/
theorem corner_tie_inv_axisReading_nonpos (D : WeightedDesign m 3) (htie : IsTie D)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : IsUnit (subsetSum D Cᶜ - 1).det) :
    u ⬝ᵥ ((subsetSum D Cᶜ - 1)⁻¹ *ᵥ u) ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  have hu : u ≠ 0 := by
    rintro rfl
    simp only [zero_dotProduct, lt_self_iff_false] at hcon
  exact htie.2 Cᶜ hcompl
    ((posDef_iff_pos_inv_axisReading_of_axisPerp_posDef
      (transpose_subsetSum_sub_one D Cᶜ) hdet hu
      (corner_axisPerp_posDef_compl_gap D C hbg hgap)).mpr hcon)

end Gtz
