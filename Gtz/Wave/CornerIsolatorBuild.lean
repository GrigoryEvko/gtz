/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.QuadricPrescription
import Gtz.Wave.CornerComplementReading

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The corner isolating functional exists

`Gtz.corner_coweight_isolate`, `Gtz.corner_gapScale_ceiling` and
`Gtz.corner_gapScale_exact` all take an isolating pair functional as an argument.
Nothing constructed one, so the whole corner ceiling apparatus was conditional on
a hypothesis with no producer.  This module builds it.

The construction has two halves and both are landed.
`Gtz.exists_quadric_with_prescribed_readings` prescribes a symmetric form with
any six readings at the six atoms, because the symmetric forms of rank three are
six-dimensional and an off-conic design makes the reading map injective.  The
present module converts such a form into the pair-indexed data that
`Gtz.cornerPairForm` consumes.

The conversion rests on one expansion.  The adjugate of the outside moment sends
any vector to a combination of the three outside atoms, with the outside
coordinates as its coefficients and the determinant as its scale.  That is
`Gtz.det_smul_eq_sum_outsideCoord_smul`, and it needs no invertibility.  Read
through it, the corner pair functional of `Gtz.isolatingPairForm` is the
quadratic form of the prescribed matrix, at every probe.

The chain consumes the off-conic clause, so it is real-only by construction.  A
primitive all-heavy complex corner tie exists, so a corner argument that survives
complexification is wrong.

The invertibility of the outside moment stays a hypothesis.  A primitive tie
permits three coplanar atoms, and a rank-two outside moment sends every outside
coordinate to zero.  That branch is a separate gap.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ### Part 1 — the outside expansion -/

/-- **THE OUTSIDE EXPANSION.**  The determinant of the outside moment scales any
vector into the span of the outside atoms, with the outside coordinates as the
coefficients.

The proof is one adjugate identity: the outside moment applied to the adjugate
image of the vector is the determinant times the vector, and the outside moment
is the sum of the outside atom matrices. -/
theorem det_smul_eq_sum_outsideCoord_smul (D : WeightedDesign m 3) (C : Finset (Fin m))
    (v : Fin 3 → ℝ) :
    (subsetSum D Cᶜ).det • v = ∑ d ∈ Cᶜ, outsideCoord D C d v • D.atom d := by
  classical
  have hmul : subsetSum D Cᶜ * (subsetSum D Cᶜ).adjugate
      = (subsetSum D Cᶜ).det • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    Matrix.mul_adjugate _
  have hleft : (subsetSum D Cᶜ) *ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ v)
      = (subsetSum D Cᶜ).det • v := by
    rw [mulVec_mulVec, hmul, smul_mulVec, Matrix.one_mulVec]
  have hterms : ∀ d ∈ Cᶜ, atomMatrix (D.atom d) *ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ v)
      = outsideCoord D C d v • D.atom d := by
    intro d _
    rw [atomMatrix_mulVec, outsideCoord]
  have hright : (subsetSum D Cᶜ) *ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ v)
      = ∑ d ∈ Cᶜ, outsideCoord D C d v • D.atom d := by
    rw [← Finset.sum_congr rfl hterms, ← sum_mulVec]
    rfl
  rw [← hleft, hright]

/-! ### Part 2 — the pair data of a prescribed form -/

/-- **THE PAIR DATA OF A SYMMETRIC FORM.**  The outside atoms read the form
pairwise, and the square of the outside determinant normalizes the reading.

`Gtz.outside_leverage_adj` makes the outside dual vectors an orthogonal system of
scale `det`, so this is the coordinate expression of the form in that system. -/
noncomputable def isolatingPairForm (D : WeightedDesign m 3) (C : Finset (Fin m))
    (form : Matrix (Fin 3) (Fin 3) ℝ) : Fin m → Fin m → ℝ :=
  fun d e => (D.atom d ⬝ᵥ (form *ᵥ D.atom e)) / (subsetSum D Cᶜ).det ^ 2

/-- The pair data on the diagonal is the outside reading, normalized. -/
theorem isolatingPairForm_diag (D : WeightedDesign m 3) (C : Finset (Fin m))
    (form : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin m) :
    isolatingPairForm D C form d d
      = (D.atom d ⬝ᵥ (form *ᵥ D.atom d)) / (subsetSum D Cᶜ).det ^ 2 := rfl

/-- **THE CONVERSION.**  The corner pair functional of the pair data is the
quadratic form of the matrix, at every probe.

Both sides are bilinear in the outside expansion of the probe, and the expansion
carries a factor of the determinant on each side.  The square in the
normalization cancels the two factors exactly. -/
theorem cornerPairForm_isolatingPairForm (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hdet : (subsetSum D Cᶜ).det ≠ 0) (form : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) :
    cornerPairForm D C (isolatingPairForm D C form) v = v ⬝ᵥ (form *ᵥ v) := by
  classical
  set detOut : ℝ := (subsetSum D Cᶜ).det with hdetOut
  have hexpand : detOut • v = ∑ d ∈ Cᶜ, outsideCoord D C d v • D.atom d :=
    det_smul_eq_sum_outsideCoord_smul D C v
  have hbilinear : (detOut • v) ⬝ᵥ (form *ᵥ (detOut • v))
      = ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ,
          outsideCoord D C d v * outsideCoord D C e v
            * (D.atom d ⬝ᵥ (form *ᵥ D.atom e)) := by
    rw [hexpand, mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hscale : (detOut • v) ⬝ᵥ (form *ᵥ (detOut • v)) = detOut ^ 2 * (v ⬝ᵥ (form *ᵥ v)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hsq : detOut ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  rw [cornerPairForm]
  have hterm : ∀ d ∈ Cᶜ, ∀ e ∈ Cᶜ,
      isolatingPairForm D C form d e
          * (outsideCoord D C d v * outsideCoord D C e v)
        = (outsideCoord D C d v * outsideCoord D C e v
            * (D.atom d ⬝ᵥ (form *ᵥ D.atom e))) / detOut ^ 2 := by
    intro d _ e _
    simp only [isolatingPairForm]
    ring
  calc ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, isolatingPairForm D C form d e
        * (outsideCoord D C d v * outsideCoord D C e v)
      = ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, (outsideCoord D C d v * outsideCoord D C e v
          * (D.atom d ⬝ᵥ (form *ᵥ D.atom e))) / detOut ^ 2 := by
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
        exact hterm d hd e he
    _ = (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, outsideCoord D C d v * outsideCoord D C e v
          * (D.atom d ⬝ᵥ (form *ᵥ D.atom e))) / detOut ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun d _ => (Finset.sum_div _ _ _).symm
    _ = v ⬝ᵥ (form *ᵥ v) := by
        rw [← hbilinear, hscale]
        field_simp

/-! ### Part 3 — the isolating functional -/

/-- **THE ISOLATING FUNCTIONAL EXISTS.**  At an off-conic design with an
invertible outside moment there is pair data that vanishes on the outside
diagonal and reads one at a designated inside atom and zero at the others.

The prescribed target is the same function at every label.  An outside label is
distinct from the designated inside atom, so the outside prescription is zero and
the diagonal condition holds without a separate argument. -/
theorem exists_isolating_pairForm (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (hquad : HasNoCommonQuadric D.atom) (hdet : (subsetSum D Cᶜ).det ≠ 0)
    {a₀ : Fin 6} (ha₀ : a₀ ∈ C) :
    ∃ y : Fin 6 → Fin 6 → ℝ, (∀ d ∈ Cᶜ, y d d = 0)
      ∧ ∀ a ∈ C, cornerPairForm D C y (D.atom a) = if a = a₀ then 1 else 0 := by
  classical
  obtain ⟨form, _, hread⟩ :=
    exists_quadric_with_prescribed_readings D.atom hquad
      (fun index => if index = a₀ then 1 else 0)
  refine ⟨isolatingPairForm D C form, ?_, ?_⟩
  · intro d hd
    have hne : d ≠ a₀ := by
      intro hcontra
      rw [hcontra] at hd
      exact (Finset.mem_compl.mp hd) ha₀
    rw [isolatingPairForm_diag, hread d]
    simp [hne]
  · intro a _
    rw [cornerPairForm_isolatingPairForm D C hdet form (D.atom a), hread a]

/-- The isolating functional at a primitive tie, with the conic hypothesis
discharged by `Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`. -/
theorem exists_isolating_pairForm_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hdet : (subsetSum D Cᶜ).det ≠ 0) {a₀ : Fin 6} (ha₀ : a₀ ∈ C) :
    ∃ y : Fin 6 → Fin 6 → ℝ, (∀ d ∈ Cᶜ, y d d = 0)
      ∧ ∀ a ∈ C, cornerPairForm D C y (D.atom a) = if a = a₀ then 1 else 0 :=
  exists_isolating_pairForm D C
    (hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie D hprimitive htie) hdet ha₀

/-- **THE WHOLE FAMILY EXISTS.**  One isolating functional for each inside atom,
which is the shape `Gtz.corner_gapScale_exact` and `Gtz.corner_lamFree_positivity`
consume. -/
theorem exists_isolating_pairForm_family (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (hquad : HasNoCommonQuadric D.atom) (hdet : (subsetSum D Cᶜ).det ≠ 0) :
    ∃ Y : Fin 6 → Fin 6 → Fin 6 → ℝ, (∀ a ∈ C, ∀ d ∈ Cᶜ, Y a d d = 0)
      ∧ ∀ a ∈ C, ∀ b ∈ C, cornerPairForm D C (Y a) (D.atom b) = if b = a then 1 else 0 := by
  classical
  refine ⟨fun a => if ha : a ∈ C then
      Classical.choose (exists_isolating_pairForm D C hquad hdet ha) else 0, ?_, ?_⟩
  · intro a ha d hd
    simp only [ha, dite_true, dite_eq_ite, if_true]
    exact (Classical.choose_spec (exists_isolating_pairForm D C hquad hdet ha)).1 d hd
  · intro a ha b hb
    simp only [ha, dite_true, dite_eq_ite, if_true]
    exact (Classical.choose_spec (exists_isolating_pairForm D C hquad hdet ha)).2 b hb

/-- The family at a primitive tie. -/
theorem exists_isolating_pairForm_family_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hdet : (subsetSum D Cᶜ).det ≠ 0) :
    ∃ Y : Fin 6 → Fin 6 → Fin 6 → ℝ, (∀ a ∈ C, ∀ d ∈ Cᶜ, Y a d d = 0)
      ∧ ∀ a ∈ C, ∀ b ∈ C, cornerPairForm D C (Y a) (D.atom b) = if b = a then 1 else 0 :=
  exists_isolating_pairForm_family D C
    (hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie D hprimitive htie) hdet

/-! ### Part 4 — the ceiling apparatus without its hypothesis -/

/-- **THE CO-WEIGHT SOLVE, UNCONDITIONAL.**  At a primitive tie with an invertible
outside moment the co-weight of an inside atom is the gap scale times a reading of
the axis, with no functional supplied from outside. -/
theorem exists_corner_coweight_isolate_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcompl : (Cᶜ : Finset (Fin 6)).card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : (subsetSum D Cᶜ).det ≠ 0) {a₀ : Fin 6} (ha₀ : a₀ ∈ C) :
    ∃ y : Fin 6 → Fin 6 → ℝ, (∀ d ∈ Cᶜ, y d d = 0)
      ∧ 1 - D.weight a₀ = lam * cornerPairForm D C y u := by
  obtain ⟨y, hdiag, hiso⟩ :=
    exists_isolating_pairForm_of_isPrimitiveDesign_of_isTie D hprimitive htie C hdet ha₀
  exact ⟨y, hdiag, corner_coweight_isolate D C hcompl hgap y hdiag ha₀ hiso⟩

/-- **THE CEILING, UNCONDITIONAL.**  The isolated axis quantity times the gap
scale lies in the open unit interval, and the functional is produced rather than
assumed. -/
theorem exists_corner_gapScale_window_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcompl : (Cᶜ : Finset (Fin 6)).card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : (subsetSum D Cᶜ).det ≠ 0) {a₀ : Fin 6} (ha₀ : a₀ ∈ C) :
    ∃ y : Fin 6 → Fin 6 → ℝ, (∀ d ∈ Cᶜ, y d d = 0)
      ∧ 0 < lam * cornerPairForm D C y u ∧ lam * cornerPairForm D C y u < 1 := by
  obtain ⟨y, hdiag, hiso⟩ :=
    exists_isolating_pairForm_of_isPrimitiveDesign_of_isTie D hprimitive htie C hdet ha₀
  exact ⟨y, hdiag,
    corner_gapScale_ceiling_pos D (by norm_num) C hcompl hgap y hdiag ha₀ hiso,
    corner_gapScale_ceiling D C hcompl hgap y hdiag ha₀ hiso⟩

/-- **THE EXACT GAP SCALE, UNCONDITIONAL.**  The determination of the gap scale
holds at a primitive tie with an invertible outside moment, with the isolating
family produced rather than assumed. -/
theorem exists_corner_gapScale_exact_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) (hcompl : (Cᶜ : Finset (Fin 6)).card = 3) {lam : ℝ}
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : (subsetSum D Cᶜ).det ≠ 0) :
    ∃ Y : Fin 6 → Fin 6 → Fin 6 → ℝ, (∀ a ∈ C, ∀ d ∈ Cᶜ, Y a d d = 0)
      ∧ lam * ((∑ a ∈ C, cornerPairForm D C (Y a) u
            * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a)))
          - u ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ u))
        = (subsetSum D Cᶜ).det * ∑ d ∈ Cᶜ, D.weight d := by
  obtain ⟨Y, hdiag, hiso⟩ :=
    exists_isolating_pairForm_family_of_isPrimitiveDesign_of_isTie D hprimitive htie C hdet
  exact ⟨Y, hdiag, corner_gapScale_exact D C hcard hcompl hgap hdet Y hdiag hiso⟩

/-- **THE GAP SCALE LEAVES THE SYSTEM, UNCONDITIONALLY.**  The outside positivity
inequality holds at a primitive tie with the family produced. -/
theorem exists_corner_lamFree_positivity_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcompl : (Cᶜ : Finset (Fin 6)).card = 3) {lam : ℝ} (hlam : 0 < lam)
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : (subsetSum D Cᶜ).det ≠ 0) :
    ∃ Y : Fin 6 → Fin 6 → Fin 6 → ℝ, (∀ a ∈ C, ∀ d ∈ Cᶜ, Y a d d = 0)
      ∧ ∀ d ∈ Cᶜ, (outsideCoord D C d u) ^ 2
        < ∑ a ∈ C, cornerPairForm D C (Y a) u * (outsideCoord D C d (D.atom a)) ^ 2 := by
  obtain ⟨Y, hdiag, hiso⟩ :=
    exists_isolating_pairForm_family_of_isPrimitiveDesign_of_isTie D hprimitive htie C hdet
  exact ⟨Y, hdiag, fun d hd =>
    corner_lamFree_positivity D C hcompl hlam hgap Y hdiag hiso hdet hd⟩

end Gtz
