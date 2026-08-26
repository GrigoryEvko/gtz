/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerAxisDichotomy
import Gtz.Wave.KOneWedgeCeiling
import Gtz.Wave.QuadricPrescription
import Gtz.Design.StressFreeNormalizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The corner in determinant form

At a corner the complement gap is a rank-one downdate of the background,
`Q = P - lam • atomMatrix u`, and the matrix determinant lemma prices that
downdate with no inverse:

  `det Q = det P - lam * (u . adj(P) u)` .

The landed background law says `1 <= lam * (u . P⁻¹ u)` at a tie.  Multiplied by
the positive background determinant that reads `det P <= lam * (u . adj(P) u)`.
So

  **`det (subsetSum D Cᶜ - 1) <= 0`  at every corner of every primitive tie.**

The sign decides the complement, because the complement gap is positive definite
on the plane orthogonal to the axis (`Gtz.corner_axisPerp_posDef_compl_gap`) and
its axis adjugate reading is positive.  A rank-one update along the axis does not
move that reading, so the reading at the complement gap IS the reading at the
background, and the background is positive definite.  Such a form is positive
definite exactly when its determinant is positive, and positive semidefinite of
corank one when its determinant is zero.

Two consequences at a corner of a primitive tie.

* The equality branch is a REDUCTION, not a kill.  At `det Q = 0` the complement
  triple DOMINATES, weakly, with a gap of corank one.
* One inside atom joined to the complement dominates strictly exactly when its
  four-set gap determinant is positive.  Every one-inside four-set question at a
  corner is one polynomial sign.

## The gap scale against the normalizer quadric

The last part carries a second law, which the determinant framing exposed.  The
normalizer form `W` reads one at every atom (`Gtz.IsNormalizerForm`).  It exists
at a primitive tie through the landed off-conic prescription, and the landed
`Gtz.trace_gap_mul_normalizerForm` pairs it with every gap to that gap's
cardinality less one.  At a corner the gap is a scaled atom, so the pairing
collapses to one scalar:

  **`lam * (u . W u) = 2`**   at every corner of every design.

That law needs no positivity, no tie and no primitivity.  It makes `2 < lam`
EQUIVALENT to `u . W u < 1` at every representative of the corner equation, and
the unit representative is the one where the value two is the campaign's wall.
This file names that clause `Gtz.CornerNormalizerAxisBelowOne`.

The chain through `W` consumes the off-conic clause, so it is real-only: over the
complex numbers a common quadric always exists and the normalizer form is not
available.  Everything before Part 6 is field-blind and is not claimed otherwise.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — three determinant identities at rank three

All three hold at every matrix and every pair of vectors.  No positivity, no
invertibility, no design. -/

/-- **THE RANK-ONE DOWNDATE WITH A SCALE.**  Subtracting a scaled atom lowers a
three-by-three determinant by the scaled adjugate reading. -/
theorem det_sub_smul_atomMatrix (form : Matrix (Fin 3) (Fin 3) ℝ) (scale : ℝ)
    (axis : Fin 3 → ℝ) :
    (form - scale • atomMatrix axis).det
      = form.det - scale * (axis ⬝ᵥ (form.adjugate *ᵥ axis)) := by
  simp only [Matrix.det_fin_three, Matrix.adjugate_fin_three, Matrix.sub_apply,
    Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.of_apply]
  ring

/-- **THE AXIS ADJUGATE READING IGNORES AN AXIS UPDATE.**  An update along the
axis leaves the adjugate reading at that same axis where it was. -/
theorem dotProduct_adjugate_sub_smul_atomMatrix_self
    (form : Matrix (Fin 3) (Fin 3) ℝ) (scale : ℝ) (axis : Fin 3 → ℝ) :
    axis ⬝ᵥ ((form - scale • atomMatrix axis).adjugate *ᵥ axis)
      = axis ⬝ᵥ (form.adjugate *ᵥ axis) := by
  simp only [Matrix.adjugate_fin_three, Matrix.sub_apply, Matrix.smul_apply,
    atomMatrix, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.of_apply]
  ring

/-- **AN OFF-AXIS UPDATE RAISES THE AXIS ADJUGATE READING BY A NORMAL READING.**
The added atom enters the axis adjugate reading only through the form at the
normal of the axis and the added vector. -/
theorem dotProduct_adjugate_add_atomMatrix_self
    (form : Matrix (Fin 3) (Fin 3) ℝ) (axis added : Fin 3 → ℝ) :
    axis ⬝ᵥ ((form + atomMatrix added).adjugate *ᵥ axis)
      = axis ⬝ᵥ (form.adjugate *ᵥ axis)
        + bracketNormal axis added ⬝ᵥ (form *ᵥ bracketNormal axis added) := by
  simp only [Matrix.adjugate_fin_three, Matrix.add_apply, atomMatrix,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    bracketNormal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.of_apply]
  ring

/-! ## Part 2 — the determinant decides a plane-positive form -/

/-- **THE AXIS ADJUGATE READING OF A POSITIVE DEFINITE FORM IS POSITIVE.**  The
adjugate is the determinant times the inverse, and both factors are positive. -/
theorem dotProduct_adjugate_mulVec_pos_of_posDef {k : ℕ}
    {form : Matrix (Fin k) (Fin k) ℝ} (hpd : form.PosDef) {axis : Fin k → ℝ}
    (haxis : axis ≠ 0) :
    0 < axis ⬝ᵥ (form.adjugate *ᵥ axis) := by
  have hdet : 0 < form.det := hpd.det_pos
  have hinv : 0 < axis ⬝ᵥ (form⁻¹ *ᵥ axis) := by
    have hread := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd.inv).2 haxis
    rw [star_trivial] at hread
    exact hread
  have hshape : axis ⬝ᵥ (form.adjugate *ᵥ axis)
      = form.det * (axis ⬝ᵥ (form⁻¹ *ᵥ axis)) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hdet), one_mul]
  rw [hshape]
  exact mul_pos hdet hinv

/-- **A PLANE-POSITIVE FORM WITH A ZERO DETERMINANT IS POSITIVE SEMIDEFINITE.**
The kernel direction is off the plane, so every probe splits into a kernel part
and a plane part.  The kernel part reads zero and so does the cross term, and
what is left is the plane reading. -/
theorem posSemidef_of_axisPerp_posDef_of_det_eq_zero
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form) (hdet : form.det = 0)
    {axis : Fin 3 → ℝ}
    (hplane : ∀ probe : Fin 3 → ℝ, axis ⬝ᵥ probe = 0 → probe ≠ 0 →
      0 < probe ⬝ᵥ (form *ᵥ probe)) :
    form.PosSemidef := by
  classical
  obtain ⟨null, hnull, hker⟩ := exists_kernel_of_det_eq_zero hdet
  have haxisNull : axis ⬝ᵥ null ≠ 0 := by
    intro hzero
    have hpos := hplane null hzero hnull
    rw [hker, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hherm : form.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun probe => ?_⟩
  rw [star_trivial]
  set coeff : ℝ := (axis ⬝ᵥ probe) / (axis ⬝ᵥ null) with hcoeff
  set plane : Fin 3 → ℝ := probe - coeff • null with hplaneDef
  have haxisPlane : axis ⬝ᵥ plane = 0 := by
    rw [hplaneDef, dotProduct_sub, dotProduct_smul, smul_eq_mul, hcoeff]
    field_simp
    ring
  have hsplit : probe = plane + coeff • null := by
    rw [hplaneDef]; abel
  have hmulNull : form *ᵥ (coeff • null) = 0 := by
    rw [Matrix.mulVec_smul, hker, smul_zero]
  have hcross : null ⬝ᵥ (form *ᵥ plane) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
      dotProduct_comm, hker, dotProduct_zero]
  have hvalue : probe ⬝ᵥ (form *ᵥ probe) = plane ⬝ᵥ (form *ᵥ plane) := by
    conv_lhs => rw [hsplit]
    rw [Matrix.mulVec_add, hmulNull, add_zero, add_dotProduct, smul_dotProduct,
      smul_eq_mul, hcross, mul_zero, add_zero]
  rw [hvalue]
  by_cases hzero : plane = 0
  · rw [hzero]; simp
  · exact le_of_lt (hplane plane haxisPlane hzero)

/-- **THE DETERMINANT DECIDES A PLANE-POSITIVE FORM.**  A symmetric form that is
positive definite on the plane orthogonal to an axis, and whose axis adjugate
reading is positive, is positive definite exactly when its determinant is
positive.  Invertibility is not assumed on either side. -/
theorem posDef_iff_det_pos_of_axisPerp_posDef_of_adjugate_pos
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form) {axis : Fin 3 → ℝ}
    (hadj : 0 < axis ⬝ᵥ (form.adjugate *ᵥ axis))
    (hplane : ∀ probe : Fin 3 → ℝ, axis ⬝ᵥ probe = 0 → probe ≠ 0 →
      0 < probe ⬝ᵥ (form *ᵥ probe)) :
    form.PosDef ↔ 0 < form.det := by
  constructor
  · intro hpd
    exact hpd.det_pos
  · intro hdetpos
    have haxis : axis ≠ 0 := by
      rintro rfl
      simp only [zero_dotProduct, lt_self_iff_false] at hadj
    have hunit : IsUnit form.det := isUnit_iff_ne_zero.mpr (ne_of_gt hdetpos)
    rw [posDef_iff_pos_inv_axisReading_of_axisPerp_posDef hsym hunit haxis hplane]
    have hshape : axis ⬝ᵥ (form⁻¹ *ᵥ axis)
        = (form.det)⁻¹ * (axis ⬝ᵥ (form.adjugate *ᵥ axis)) := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    rw [hshape]
    exact mul_pos (inv_pos.mpr hdetpos) hadj

/-! ## Part 3 — the two side conditions of a corner tie are free

A tie with a positive definite background forces the axis to be nonzero and the
gap scale to be nonnegative.  Neither is a hypothesis anywhere after this. -/

/-- **A CORNER TIE HAS A NONNEGATIVE GAP SCALE.**  A negative scale turns the
rank-one downdate into a rank-one update of a positive definite background, and
then the complement triple dominates strictly. -/
theorem corner_gapScale_nonneg_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    0 ≤ lam := by
  rcases le_or_gt 0 lam with hok | hcon
  · exact hok
  exfalso
  have hpos : (0 : ℝ) ≤ -lam := by linarith
  have hshape : subsetSum D Cᶜ - 1
      = cornerBackground D + atomMatrix (Real.sqrt (-lam) • u) := by
    rw [subsetSum_compl_sub_one_eq_cornerBackground_sub D C hgap]
    have hatom : atomMatrix (Real.sqrt (-lam) • u) = (-lam) • atomMatrix u :=
      (smul_atomMatrix_eq_vecMulVec hpos u).symm
    rw [hatom]
    module
  refine htie.2 Cᶜ hcompl ?_
  rw [hshape]
  exact hbg.add_posSemidef (posSemidef_atomMatrix (Real.sqrt (-lam) • u))

/-- **A CORNER TIE HAS A NONZERO AXIS.**  A zero axis leaves the complement gap
equal to the background, which is positive definite. -/
theorem corner_axis_ne_zero_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    u ≠ 0 := by
  rintro rfl
  refine htie.2 Cᶜ hcompl ?_
  have hshape : subsetSum D Cᶜ - 1 = cornerBackground D := by
    rw [subsetSum_compl_sub_one_eq_cornerBackground_sub D C hgap]
    simp [atomMatrix]
  rw [hshape]
  exact hbg

/-! ## Part 4 — the corner sign theorem -/

/-- **THE COMPLEMENT DETERMINANT OF A CORNER, WITH NO INVERSE.**  The complement
gap is a rank-one downdate of the background, so its determinant is the
background determinant less the scaled axis adjugate reading.  The corner
equation is the only input. -/
theorem corner_det_compl_eq_background (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ - 1).det
      = (cornerBackground D).det
        - lam * (u ⬝ᵥ ((cornerBackground D).adjugate *ᵥ u)) := by
  rw [subsetSum_compl_sub_one_eq_cornerBackground_sub D C hgap,
    det_sub_smul_atomMatrix]

/-- **THE AXIS ADJUGATE READING OF A CORNER IS POSITIVE.**  The complement gap
differs from the background by a term along the axis, and that term does not move
the axis adjugate reading. -/
theorem corner_dotProduct_adjugate_compl_pos (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    0 < u ⬝ᵥ ((subsetSum D Cᶜ - 1).adjugate *ᵥ u) := by
  rw [subsetSum_compl_sub_one_eq_cornerBackground_sub D C hgap,
    dotProduct_adjugate_sub_smul_atomMatrix_self]
  exact dotProduct_adjugate_mulVec_pos_of_posDef hbg hu

/-- **THE BACKGROUND LAW IN ADJUGATE FORM.**  Multiplying the landed background
law by the positive background determinant clears the inverse. -/
theorem corner_backgroundLaw_adjugate_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (cornerBackground D).det
      ≤ lam * (u ⬝ᵥ ((cornerBackground D).adjugate *ᵥ u)) := by
  have hlam := corner_gapScale_nonneg_of_isTie D htie C hcompl hbg hgap
  have hlaw := corner_backgroundLaw_of_isTie D htie C hcompl hbg hlam hgap
  have hdet : 0 < (cornerBackground D).det := hbg.det_pos
  have hshape : u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)
      = ((cornerBackground D).det)⁻¹
        * (u ⬝ᵥ ((cornerBackground D).adjugate *ᵥ u)) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [hshape] at hlaw
  have hscaled := mul_le_mul_of_nonneg_left hlaw (le_of_lt hdet)
  rw [mul_one] at hscaled
  have hclear : (cornerBackground D).det
      * (lam * (((cornerBackground D).det)⁻¹
          * (u ⬝ᵥ ((cornerBackground D).adjugate *ᵥ u))))
      = lam * (u ⬝ᵥ ((cornerBackground D).adjugate *ᵥ u)) := by
    field_simp
  rw [hclear] at hscaled
  exact hscaled

/-- **THE CORNER SIGN THEOREM.**  At every corner of every tie with a positive
definite background the complement gap determinant is zero or less.

The proof is the background law times the background determinant, read through
the rank-one downdate.  No eigenvalue, no inverse, no weight, and no side
condition on the axis or on the gap scale. -/
theorem corner_det_compl_nonpos_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ - 1).det ≤ 0 := by
  rw [corner_det_compl_eq_background D C hgap]
  have hlaw := corner_backgroundLaw_adjugate_of_isTie D htie C hcompl hbg hgap
  linarith

/-- **THE CORNER SIGN THEOREM AT `(6,3)`.**  A primitive tie makes the background
positive definite, so the sign theorem holds with the corner equation as its only
extra input. -/
theorem corner_det_compl_nonpos_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ - 1).det ≤ 0 := by
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  have hbg : (cornerBackground D).PosDef :=
    posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  exact corner_det_compl_nonpos_of_isTie D htie C hcompl hbg hgap

/-- **THE COMPLEMENT DETERMINANT DECIDES THE COMPLEMENT.**  At a corner with a
positive definite background and a nonzero axis, the complement triple dominates
strictly exactly when its gap determinant is positive. -/
theorem corner_compl_posDef_iff_det_pos (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ - 1).PosDef ↔ 0 < (subsetSum D Cᶜ - 1).det :=
  posDef_iff_det_pos_of_axisPerp_posDef_of_adjugate_pos
    (transpose_subsetSum_sub_one D Cᶜ)
    (corner_dotProduct_adjugate_compl_pos D C hbg hu hgap)
    (corner_axisPerp_posDef_compl_gap D C hbg hgap)

/-! ## Part 5 — the equality branch is a corank-one weak dominator -/

/-- **AT A ZERO COMPLEMENT DETERMINANT THE COMPLEMENT DOMINATES.**  The
complement gap is positive definite on the plane, so a zero determinant leaves it
positive semidefinite of corank one.  Domination is weak, never strict. -/
theorem corner_dominates_compl_of_det_eq_zero (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : (subsetSum D Cᶜ - 1).det = 0) :
    Dominates D Cᶜ :=
  posSemidef_of_axisPerp_posDef_of_det_eq_zero
    (transpose_subsetSum_sub_one D Cᶜ) hdet
    (corner_axisPerp_posDef_compl_gap D C hbg hgap)

/-- **THE CORNER DICHOTOMY AT A PRIMITIVE `(6,3)` TIE.**  At every corner the
complement gap determinant is negative, or the complement triple is itself a weak
dominator whose gap is singular.

The second branch hands the equality case of the background law to the corank-one
campaign: there the complement gap is positive semidefinite and singular, so its
rank is two. -/
theorem corner_det_compl_neg_or_dominates_compl (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ - 1).det < 0
      ∨ (Dominates D Cᶜ ∧ (subsetSum D Cᶜ - 1).det = 0) := by
  have hnonpos := corner_det_compl_nonpos_of_isPrimitiveDesign_of_isTie D hprimitive
    htie C hcard hgap
  have hbg : (cornerBackground D).PosDef :=
    posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  rcases lt_or_eq_of_le hnonpos with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨corner_dominates_compl_of_det_eq_zero D C hbg hgap heq, heq⟩

/-! ## Part 6 — the one-inside four-set in determinant form -/

/-- **THE ONE-INSIDE FOUR-SET DETERMINANT.**  Joining one inside atom to the
complement raises the complement determinant by the adjugate reading of that
atom. -/
theorem corner_det_insert_eq_adjugate_reading (D : WeightedDesign m 3)
    (C : Finset (Fin m)) {added : Fin m} (hadded : added ∉ Cᶜ) :
    (subsetSum D (insert added Cᶜ) - 1).det
      = (subsetSum D Cᶜ - 1).det
        + D.atom added ⬝ᵥ ((subsetSum D Cᶜ - 1).adjugate *ᵥ D.atom added) := by
  rw [subsetSum_insert_sub_one D hadded, det_add_atomMatrix_adjugate]

/-- **THE AXIS ADJUGATE READING OF A ONE-INSIDE FOUR-SET IS POSITIVE.**  The
added atom raises the reading by the complement gap at the normal of the axis and
that atom, and the normal lies in the plane where the complement gap is positive
definite. -/
theorem corner_dotProduct_adjugate_insert_pos (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {added : Fin m} (hadded : added ∉ Cᶜ) :
    0 < u ⬝ᵥ ((subsetSum D (insert added Cᶜ) - 1).adjugate *ᵥ u) := by
  rw [subsetSum_insert_sub_one D hadded, dotProduct_adjugate_add_atomMatrix_self]
  have hbase := corner_dotProduct_adjugate_compl_pos D C hbg hu hgap
  have hnormal : 0 ≤ bracketNormal u (D.atom added)
      ⬝ᵥ ((subsetSum D Cᶜ - 1) *ᵥ bracketNormal u (D.atom added)) := by
    by_cases hzero : bracketNormal u (D.atom added) = 0
    · rw [hzero, Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (corner_axisPerp_posDef_compl_gap D C hbg hgap _
        (dotProduct_bracketNormal_left u (D.atom added)) hzero)
  linarith

/-- **THE ONE-INSIDE FOUR-SET IS DECIDED BY ONE DETERMINANT.**  At a corner with
a positive definite background and a nonzero axis, the four-set of the complement
plus one inside atom dominates strictly exactly when its gap determinant is
positive.  The plane carries no information. -/
theorem corner_insert_posDef_iff_det_pos (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {added : Fin m} (hadded : added ∉ Cᶜ) :
    (subsetSum D (insert added Cᶜ) - 1).PosDef
      ↔ 0 < (subsetSum D (insert added Cᶜ) - 1).det :=
  posDef_iff_det_pos_of_axisPerp_posDef_of_adjugate_pos
    (transpose_subsetSum_sub_one D (insert added Cᶜ))
    (corner_dotProduct_adjugate_insert_pos D C hbg hu hgap hadded)
    (corner_axisPerp_posDef_insert_gap D C hbg hgap hadded)

/-- **A ONE-INSIDE FOUR-SET DOMINATES STRICTLY EXACTLY WHEN ITS INSIDE ATOM
CLEARS THE COMPLEMENT DEFICIT.**  The complement determinant is zero or less at a
tie, so the adjugate reading of the inside atom has to pay the whole deficit and
more. -/
theorem corner_insert_posDef_iff_adjugate_reading_gt_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {added : Fin m} (hadded : added ∉ Cᶜ) :
    (subsetSum D (insert added Cᶜ) - 1).PosDef
      ↔ -((subsetSum D Cᶜ - 1).det)
          < D.atom added ⬝ᵥ ((subsetSum D Cᶜ - 1).adjugate *ᵥ D.atom added) := by
  have hu := corner_axis_ne_zero_of_isTie D htie C hcompl hbg hgap
  rw [corner_insert_posDef_iff_det_pos D C hbg hu hgap hadded,
    corner_det_insert_eq_adjugate_reading D C hadded]
  constructor <;> intro h <;> linarith

/-! ## Part 7 — the gap scale against the normalizer quadric -/

/-- **THE NORMALIZER FORM EXISTS AT A PRIMITIVE TIE.**  The landed off-conic
prescription with the constant target one is exactly a normalizer form. -/
theorem exists_isNormalizerForm_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ∃ normalizer : Matrix (Fin 3) (Fin 3) ℝ, IsNormalizerForm D normalizer := by
  obtain ⟨form, hsym, hreads⟩ :=
    exists_quadric_with_prescribed_readings_of_isPrimitiveDesign_of_isTie D
      hprimitive htie (fun _ => 1)
  exact ⟨form, hsym, hreads⟩

/-- **THE GAP SCALE AND THE NORMALIZER AXIS READING MULTIPLY TO TWO.**  Every
triple pairs with the normalizer form to its cardinality less one, which is two.
At a corner the gap is a scaled atom, so that pairing is one scalar:

  `lam * (u . W u) = 2` .

The corner equation and the normalizer readings are the whole input.  No
positivity, no tie, no primitivity, no size. -/
theorem corner_gapScale_mul_normalizerAxisReading (D : WeightedDesign m 3)
    {normalizer : Matrix (Fin 3) (Fin 3) ℝ} (hnorm : IsNormalizerForm D normalizer)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    lam * (u ⬝ᵥ (normalizer *ᵥ u)) = 2 := by
  have hpair := trace_gap_mul_normalizerForm D hnorm C
  rw [hgap, hcard] at hpair
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm,
    trace_mul_atomMatrix, smul_eq_mul] at hpair
  rw [hpair]
  norm_num

/-- **THE TRACE FORM OF THE SAME LAW.**  The normalizer trace is one at every
design, so the corner law splits three between the trace and the scaled axis
reading. -/
theorem corner_trace_add_gapScale_normalizerAxisReading (D : WeightedDesign m 3)
    {normalizer : Matrix (Fin 3) (Fin 3) ℝ} (hnorm : IsNormalizerForm D normalizer)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    Matrix.trace normalizer + lam * (u ⬝ᵥ (normalizer *ᵥ u)) = 3 := by
  rw [trace_eq_one_of_isNormalizerForm D hnorm,
    corner_gapScale_mul_normalizerAxisReading D hnorm C hcard hgap]
  norm_num

/-- **THE NORMALIZER AXIS READING OF A CORNER IS POSITIVE.**  The product with
the gap scale is two, and the gap scale is nonnegative at a tie. -/
theorem corner_normalizerAxisReading_pos_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) {normalizer : Matrix (Fin 3) (Fin 3) ℝ}
    (hnorm : IsNormalizerForm D normalizer) (C : Finset (Fin m))
    (hcard : C.card = 3) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    0 < u ⬝ᵥ (normalizer *ᵥ u) := by
  have hlam := corner_gapScale_nonneg_of_isTie D htie C hcompl hbg hgap
  have hprod := corner_gapScale_mul_normalizerAxisReading D hnorm C hcard hgap
  rcases lt_trichotomy (u ⬝ᵥ (normalizer *ᵥ u)) 0 with hlt | heq | hgt
  · nlinarith
  · rw [heq, mul_zero] at hprod; norm_num at hprod
  · exact hgt

/-- **THE GAP SCALE CLEARS TWO EXACTLY WHEN THE AXIS READING FALLS BELOW ONE.**
The two multiply to two, so each crosses its own threshold with the other.  This
turns `2 < lam` into one scalar reading of one landed quadric. -/
theorem two_lt_gapScale_iff_normalizerAxisReading_lt_one (D : WeightedDesign m 3)
    (htie : IsTie D) {normalizer : Matrix (Fin 3) (Fin 3) ℝ}
    (hnorm : IsNormalizerForm D normalizer) (C : Finset (Fin m))
    (hcard : C.card = 3) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    2 < lam ↔ u ⬝ᵥ (normalizer *ᵥ u) < 1 := by
  have hprod := corner_gapScale_mul_normalizerAxisReading D hnorm C hcard hgap
  have hread := corner_normalizerAxisReading_pos_of_isTie D htie hnorm C hcard
    hcompl hbg hgap
  constructor
  · intro htwo; nlinarith
  · intro hone; nlinarith

/-- **THE NAMED RESIDUAL.**  The normalizer form reads every UNIT corner axis of
the design below one.  At a tie this is exactly `2 < lam` at every corner.

The unit clause is mandatory.  A corner equation holds for a whole family of
pairs, because `(lam, u)` and `(lam / s ^ 2, s • u)` describe the same gap, and
the reading scales by `s ^ 2` while the gap scale scales by its inverse.  Only
the product `lam * (u . W u)` is free of that choice, and the value two is what
the landed law fixes.  The threshold one and the threshold two both belong to the
unit representative.

**THIS PREDICATE IS FALSE AS WRITTEN.**  It carries no boundary hypothesis and no
primitivity hypothesis.  The landed law
`Gtz.corner_gapScale_mul_normalizerAxisReading` (:463) fixes
`lam * (u . W u) = 2` at every corner, with no tie and no primitivity.  A design
with one unit corner of scale in the range `0 < lam` and `lam <= 2` reads the
axis at `2 / lam`, and that value is at least one.  The predicate fails at such a
design.  `Gtz.not_cornerNormalizerAxisBelowOne_of_corner_gapScale_le_two`
(Gtz/Wave/CornerResidualRestated.lean) is that refutation law.  A measurement
outside the kernel found such corners at approximately 53 percent of the sampled
positive-weight corner designs.

The consumer below stays CORRECT, because it takes primitivity and the tie as
SEPARATE hypotheses.  Only the conditional form is a correct target, and
`Gtz.CornerNormalizerAxisBelowOneAtBoundary` names it. -/
def CornerNormalizerAxisBelowOne (D : WeightedDesign m 3) : Prop :=
  ∀ normalizer : Matrix (Fin 3) (Fin 3) ℝ, IsNormalizerForm D normalizer →
    ∀ C : Finset (Fin m), C.card = 3 → ∀ (lam : ℝ) (u : Fin 3 → ℝ),
      u ⬝ᵥ u = 1 → subsetSum D C - 1 = lam • atomMatrix u →
        u ⬝ᵥ (normalizer *ᵥ u) < 1

/-- **THE RESIDUAL DELIVERS THE GAP SCALE AT A PRIMITIVE `(6,3)` TIE.**  The
residual is the one open scalar between the landed corner apparatus and the wall
value two. -/
theorem two_lt_gapScale_of_cornerNormalizerAxisBelowOne (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hresidual : CornerNormalizerAxisBelowOne D)
    {normalizer : Matrix (Fin 3) (Fin 3) ℝ} (hnorm : IsNormalizerForm D normalizer)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hunit : u ⬝ᵥ u = 1) (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    2 < lam := by
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  have hbg : (cornerBackground D).PosDef :=
    posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  exact (two_lt_gapScale_iff_normalizerAxisReading_lt_one D htie hnorm C hcard
    hcompl hbg hgap).mpr (hresidual normalizer hnorm C hcard lam u hunit hgap)

/-- **THE GAP SCALE AND THE AXIS READING AT A PRIMITIVE `(6,3)` TIE.**  The
packaged form of the threshold law: primitivity, the tie and the corner equation
are the whole input. -/
theorem two_lt_gapScale_iff_normalizerAxisReading_lt_one_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {normalizer : Matrix (Fin 3) (Fin 3) ℝ} (hnorm : IsNormalizerForm D normalizer)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    2 < lam ↔ u ⬝ᵥ (normalizer *ᵥ u) < 1 := by
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  have hbg : (cornerBackground D).PosDef :=
    posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  exact two_lt_gapScale_iff_normalizerAxisReading_lt_one D htie hnorm C hcard
    hcompl hbg hgap

/-! ## Part 8 — the corner determinant package at `(6,3)` -/

/-- **THE CORNER DETERMINANT PACKAGE.**  Everything this file proves about a
corner of a primitive `(6,3)` tie, with no hypothesis beyond primitivity, the tie
and the corner equation.

The five clauses are the nonnegative gap scale, the nonzero axis, the sign
theorem, the equality reduction to a weak dominator, and the determinant reading
of every one-inside four-set. -/
theorem sixThree_corner_determinant_package (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    0 ≤ lam
      ∧ u ≠ 0
      ∧ (subsetSum D Cᶜ - 1).det ≤ 0
      ∧ ((subsetSum D Cᶜ - 1).det = 0 → Dominates D Cᶜ)
      ∧ ((subsetSum D Cᶜ - 1).PosDef ↔ 0 < (subsetSum D Cᶜ - 1).det)
      ∧ (∀ added ∈ C, (subsetSum D (insert added Cᶜ) - 1).PosDef
            ↔ 0 < (subsetSum D (insert added Cᶜ) - 1).det) := by
  classical
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  have hbg : (cornerBackground D).PosDef :=
    posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  have hu := corner_axis_ne_zero_of_isTie D htie C hcompl hbg hgap
  refine ⟨corner_gapScale_nonneg_of_isTie D htie C hcompl hbg hgap, hu,
    corner_det_compl_nonpos_of_isTie D htie C hcompl hbg hgap,
    fun hzero => corner_dominates_compl_of_det_eq_zero D C hbg hgap hzero,
    corner_compl_posDef_iff_det_pos D C hbg hu hgap, fun added hadded => ?_⟩
  have hout : added ∉ (Cᶜ : Finset (Fin 6)) := by
    simpa [Finset.mem_compl] using hadded
  exact corner_insert_posDef_iff_det_pos D C hbg hu hgap hout

/-- **THE PACKAGED CORNER LAW AT `(6,3)`.**  A primitive tie carries a normalizer
form of trace one, and at every corner the gap scale and the axis reading of that
form multiply to two. -/
theorem exists_normalizerForm_corner_gapScale_law_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ∃ normalizer : Matrix (Fin 3) (Fin 3) ℝ, IsNormalizerForm D normalizer
      ∧ Matrix.trace normalizer = 1
      ∧ ∀ C : Finset (Fin 6), C.card = 3 → ∀ (lam : ℝ) (u : Fin 3 → ℝ),
          subsetSum D C - 1 = lam • atomMatrix u →
            lam * (u ⬝ᵥ (normalizer *ᵥ u)) = 2 := by
  obtain ⟨normalizer, hnorm⟩ :=
    exists_isNormalizerForm_of_isPrimitiveDesign_of_isTie D hprimitive htie
  exact ⟨normalizer, hnorm, trace_eq_one_of_isNormalizerForm D hnorm,
    fun C hcard lam u hgap =>
      corner_gapScale_mul_normalizerAxisReading D hnorm C hcard hgap⟩

end Gtz
