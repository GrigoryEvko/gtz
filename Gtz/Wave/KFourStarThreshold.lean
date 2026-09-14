import Gtz.Wave.KFourSignedTreeLaplacian
import Gtz.Wave.FourSetPsdLayer
import Gtz.Design.PlaneBranchNormalForm
import Gtz.Design.KFourBandAtlas
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The K4 star at general conductances: the Y-Delta form and the threshold criterion

The chart gap of a vertex star of `K4` is congruent to a loaded triangle `D - L`. The
diagonal `D` carries the heavy mass `m_e (1 - w_e) / w_e` of each star edge. `L` is the
Laplacian of the opposite triangle. Its edge weights are the three off-star masses. The
tree has this normal form at every star (`Gtz.kFourStarGap`, `Gtz.kFourGaugeStarGap`).

## The Y-Delta form

The star-delta transform writes the triangle Laplacian as a diagonal matrix minus one
rank-one term. So the loaded triangle is a diagonal matrix plus one rank-one term. Write
`p01, p02, p12` for the three triangle masses and `Q = p01 p02 + p01 p12 + p02 p12`. Then

  `(p01 p02 p12) * (D - L) = diag (p01 p02 D0, p01 p12 D1, p02 p12 D2) + axis axisᵀ`,

  `axis = (p01 p02, p01 p12, p02 p12)`, and the three threshold defects are

  `D0 = (h0 - p01 - p02) p12 - p01 p02`,
  `D1 = (h1 - p01 - p12) p02 - p01 p12`,
  `D2 = (h2 - p02 - p12) p01 - p02 p12`.

The corank-two gauge wall of the tree (`Gtz.KFourGaugeWallEquations`) is exactly
`D0 = D1 = D2 = 0`. So the wall form `Gtz.smul_kFourGaugeStarGap_of_wall` is the case of
this identity with a vanishing diagonal. No division and no square root occur.

## The threshold reading

`D_i >= 0` says that the weight of the star edge at slot `i` is at most its threshold.
The threshold is `m_e p_opp / (m_e p_opp + Q)`, where `p_opp` is the mass of the triangle
edge that does not meet slot `i` (`Gtz.threshold_defect_nonneg_iff`). The strict defect is
the strict threshold.

## The exact criterion

Take a diagonal-plus-atom form with a nonzero axis (`Gtz.posSemidef_diagAtomForm_iff`,
`Gtz.posDef_diagAtomForm_iff`).

* PSD holds iff every diagonal entry is nonnegative, or some slot has the two other
  diagonal entries positive and the determinant nonnegative.
* PD holds iff some slot has the two other diagonal entries positive and the determinant
  positive.

So a star dominates when all three weights are at or below their thresholds. It ALSO
dominates when exactly one weight is above its threshold, the two others are strictly
below, and the gap determinant is nonnegative. The second case is not empty. At random
rational chart points about sixteen percent of the dominating stars have one heavy edge.
The sufficient clause of SD7 is the first case. The exact criterion is the disjunction.

The criterion lands at all four stars. The gauge star `{3, 4, 5}` and the canonical star
`{0, 1, 3}` come through the landed normal forms. The stars `{0, 2, 4}` and `{1, 2, 5}`
come through two new unimodular congruences.
-/

namespace Gtz

open Matrix

/-! ## 1. The diagonal-plus-atom form on three slots -/

/-- The form `diag d + scale * axis axisᵀ` on three slots. -/
noncomputable def diagAtomForm (diag axis : Fin 3 → ℝ) (scale : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal diag + scale • atomMatrix axis

theorem diagAtomForm_apply (diag axis : Fin 3 → ℝ) (scale : ℝ) (row col : Fin 3) :
    diagAtomForm diag axis scale row col
      = (if row = col then diag row else 0) + scale * (axis row * axis col) := by
  simp only [diagAtomForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]

theorem diagAtomForm_transpose (diag axis : Fin 3 → ℝ) (scale : ℝ) :
    (diagAtomForm diag axis scale)ᵀ = diagAtomForm diag axis scale := by
  ext row col
  rw [Matrix.transpose_apply, diagAtomForm_apply, diagAtomForm_apply]
  by_cases h : row = col
  · subst h; ring
  · simp only [h, Ne.symm h, ↓reduceIte]; ring

/-- The quadratic form: the weighted squares plus the scaled square of the axis reading. -/
theorem quadForm_diagAtomForm (diag axis : Fin 3 → ℝ) (scale : ℝ) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (diagAtomForm diag axis scale *ᵥ probe)
      = diag 0 * probe 0 ^ 2 + diag 1 * probe 1 ^ 2 + diag 2 * probe 2 ^ 2
        + scale * (axis 0 * probe 0 + axis 1 * probe 1 + axis 2 * probe 2) ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagAtomForm_apply]
  simp
  ring

/-- The determinant: the product of the diagonal plus the scaled axis squares against the
complementary diagonal products. -/
theorem det_diagAtomForm (diag axis : Fin 3 → ℝ) (scale : ℝ) :
    (diagAtomForm diag axis scale).det
      = diag 0 * diag 1 * diag 2
        + scale * (axis 0 ^ 2 * (diag 1 * diag 2) + axis 1 ^ 2 * (diag 0 * diag 2)
          + axis 2 ^ 2 * (diag 0 * diag 1)) := by
  rw [Matrix.det_fin_three]
  simp only [diagAtomForm_apply]
  simp
  ring

/-- The test vector that reads zero on the axis and lives on two slots. -/
noncomputable def diagAtomProbe (axis : Fin 3 → ℝ) (first second : Fin 3) : Fin 3 → ℝ :=
  fun slot => if slot = first then axis second else if slot = second then -(axis first) else 0

/-- The probe reads the two diagonal entries against the swapped axis squares, and nothing
from the axis term. -/
theorem quadForm_diagAtomProbe (diag axis : Fin 3 → ℝ) (scale : ℝ) {first second : Fin 3}
    (hne : first ≠ second) :
    diagAtomProbe axis first second
        ⬝ᵥ (diagAtomForm diag axis scale *ᵥ diagAtomProbe axis first second)
      = diag first * axis second ^ 2 + diag second * axis first ^ 2 := by
  rw [quadForm_diagAtomForm]
  fin_cases first <;> fin_cases second <;> simp [diagAtomProbe] at hne ⊢ <;>
    first
      | ring1
      | exact Or.inr (by ring)

/-- **Two nonpositive diagonal entries, one negative: not PSD.** The probe on the two slots
reads zero on the axis and negative on the diagonal. -/
theorem not_posSemidef_diagAtomForm_of_neg_of_nonpos (diag axis : Fin 3 → ℝ) (scale : ℝ)
    (haxis : ∀ slot, axis slot ≠ 0) {first second : Fin 3} (hne : first ≠ second)
    (hfirst : diag first < 0) (hsecond : diag second ≤ 0) :
    ¬ (diagAtomForm diag axis scale).PosSemidef := by
  intro hpsd
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
    (diagAtomProbe axis first second)
  rw [star_trivial, quadForm_diagAtomProbe diag axis scale hne] at hquad
  have hsecondNe := haxis second
  have hfirstSq : 0 < axis second ^ 2 := by positivity
  have hneg : diag first * axis second ^ 2 < 0 := mul_neg_of_neg_of_pos hfirst hfirstSq
  have hnonpos : diag second * axis first ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hsecond (sq_nonneg _)
  linarith

/-- **Two zero diagonal entries: not PD.** -/
theorem not_posDef_diagAtomForm_of_zero_of_zero (diag axis : Fin 3 → ℝ) (scale : ℝ)
    (haxis : ∀ slot, axis slot ≠ 0) {first second : Fin 3} (hne : first ≠ second)
    (hfirst : diag first = 0) (hsecond : diag second = 0) :
    ¬ (diagAtomForm diag axis scale).PosDef := by
  intro hpd
  have hprobeNe : diagAtomProbe axis first second ≠ 0 := by
    intro hzero
    have hentry := congrFun hzero first
    simp [diagAtomProbe] at hentry
    exact haxis second hentry
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hprobeNe
  rw [star_trivial, quadForm_diagAtomProbe diag axis scale hne, hfirst, hsecond] at hquad
  simp at hquad

/-- The reindexed form of a three-by-three matrix is positive semidefinite exactly when
the matrix is. -/
theorem posSemidef_submatrix_equiv_iff (form : Matrix (Fin 3) (Fin 3) ℝ)
    (reindex : Fin 3 ≃ Fin 3) :
    (form.submatrix reindex reindex).PosSemidef ↔ form.PosSemidef := by
  constructor
  · intro hsub
    have hback := hsub.submatrix reindex.symm
    rw [Matrix.submatrix_submatrix] at hback
    simpa using hback
  · intro hform
    exact hform.submatrix reindex

/-- **Sylvester with a weak last minor, after a permutation of the slots.** -/
theorem posSemidef_finThree_of_reindexed_leadingTwo_pos_of_det_nonneg
    (form : Matrix (Fin 3) (Fin 3) ℝ) (hsymm : formᵀ = form) (reindex : Fin 3 ≃ Fin 3)
    (hcorner : 0 < form (reindex 0) (reindex 0))
    (hminor : 0 < form (reindex 0) (reindex 0) * form (reindex 1) (reindex 1)
      - form (reindex 0) (reindex 1) ^ 2)
    (hdet : 0 ≤ form.det) : form.PosSemidef := by
  rw [← posSemidef_submatrix_equiv_iff form reindex]
  have hsubSymm : (form.submatrix reindex reindex)ᵀ = form.submatrix reindex reindex := by
    ext row col
    have hentry := congrFun (congrFun hsymm (reindex col)) (reindex row)
    simpa only [Matrix.transpose_apply, Matrix.submatrix_apply] using hentry.symm
  refine posSemidef_finThree_of_leadingTwo_pos_of_det_nonneg hsubSymm hcorner hminor ?_
  rwa [Matrix.det_submatrix_equiv_self]

/-- The permutation that sends the special slot last: the swap of the slot with slot `2`. -/
def slotLast (slot : Fin 3) : Fin 3 ≃ Fin 3 := Equiv.swap slot 2

/-- The two front slots of the permutation are not the special slot. -/
theorem slotLast_ne_of_ne_two (slot other : Fin 3) (hother : other ≠ 2) :
    slotLast slot other ≠ slot := by
  fin_cases slot <;> fin_cases other <;> simp [slotLast, Equiv.swap_apply_def] at hother ⊢

/-- The entries of the form at two front slots of the permutation. -/
theorem diagAtomForm_front_entries (diag axis : Fin 3 → ℝ) (scale : ℝ) (slot : Fin 3) :
    diagAtomForm diag axis scale (slotLast slot 0) (slotLast slot 0)
        = diag (slotLast slot 0) + scale * (axis (slotLast slot 0) * axis (slotLast slot 0))
      ∧ diagAtomForm diag axis scale (slotLast slot 1) (slotLast slot 1)
        = diag (slotLast slot 1) + scale * (axis (slotLast slot 1) * axis (slotLast slot 1))
      ∧ diagAtomForm diag axis scale (slotLast slot 0) (slotLast slot 1)
        = scale * (axis (slotLast slot 0) * axis (slotLast slot 1)) := by
  have hne01 : slotLast slot 0 ≠ slotLast slot 1 := (slotLast slot).injective.ne (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [diagAtomForm_apply]; simp
  · rw [diagAtomForm_apply]; simp
  · rw [diagAtomForm_apply]; simp [hne01]

/-- The leading two-by-two minor at the two front slots is positive when the two front
diagonal entries are. -/
theorem diagAtomForm_front_minor_pos (diag axis : Fin 3 → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (slot : Fin 3) (hothers : ∀ other, other ≠ slot → 0 < diag other) :
    0 < diagAtomForm diag axis scale (slotLast slot 0) (slotLast slot 0)
        ∧ 0 < diagAtomForm diag axis scale (slotLast slot 0) (slotLast slot 0)
            * diagAtomForm diag axis scale (slotLast slot 1) (slotLast slot 1)
          - diagAtomForm diag axis scale (slotLast slot 0) (slotLast slot 1) ^ 2 := by
  obtain ⟨h00, h11, h01⟩ := diagAtomForm_front_entries diag axis scale slot
  have hpos0 : 0 < diag (slotLast slot 0) :=
    hothers _ (slotLast_ne_of_ne_two slot 0 (by decide))
  have hpos1 : 0 < diag (slotLast slot 1) :=
    hothers _ (slotLast_ne_of_ne_two slot 1 (by decide))
  have hsq0 : 0 ≤ scale * (axis (slotLast slot 0) * axis (slotLast slot 0)) :=
    mul_nonneg hscale.le (mul_self_nonneg _)
  have hsq1 : 0 ≤ scale * (axis (slotLast slot 1) * axis (slotLast slot 1)) :=
    mul_nonneg hscale.le (mul_self_nonneg _)
  rw [h00, h11, h01]
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_pos hpos0 hpos1, mul_nonneg hpos0.le hsq1, mul_nonneg hpos1.le hsq0]

/-- **THE PSD HALF, SPECIAL SLOT.** Two positive diagonal entries and a nonnegative
determinant make the form positive semidefinite, whatever the third diagonal entry. -/
theorem posSemidef_diagAtomForm_of_slot (diag axis : Fin 3 → ℝ) (scale : ℝ)
    (hscale : 0 < scale) (slot : Fin 3)
    (hothers : ∀ other, other ≠ slot → 0 < diag other)
    (hdet : 0 ≤ (diagAtomForm diag axis scale).det) :
    (diagAtomForm diag axis scale).PosSemidef := by
  obtain ⟨hcorner, hminor⟩ := diagAtomForm_front_minor_pos diag axis scale hscale slot hothers
  exact posSemidef_finThree_of_reindexed_leadingTwo_pos_of_det_nonneg _
    (diagAtomForm_transpose diag axis scale) (slotLast slot) hcorner hminor hdet

/-- **THE PD HALF, SPECIAL SLOT.** Two positive diagonal entries and a positive determinant
make the form positive definite, whatever the third diagonal entry. -/
theorem posDef_diagAtomForm_of_slot (diag axis : Fin 3 → ℝ) (scale : ℝ)
    (hscale : 0 < scale) (slot : Fin 3)
    (hothers : ∀ other, other ≠ slot → 0 < diag other)
    (hdet : 0 < (diagAtomForm diag axis scale).det) :
    (diagAtomForm diag axis scale).PosDef := by
  obtain ⟨hcorner, hminor⟩ := diagAtomForm_front_minor_pos diag axis scale hscale slot hothers
  rw [posDef_finThree_iff_reindexedLeadingMinors _ (diagAtomForm_transpose diag axis scale)
    (slotLast slot)]
  refine ⟨hcorner, hminor, ?_⟩
  have hsubSymm : ((diagAtomForm diag axis scale).submatrix (slotLast slot) (slotLast slot))ᵀ
      = (diagAtomForm diag axis scale).submatrix (slotLast slot) (slotLast slot) := by
    ext row col
    have hentry := congrFun (congrFun (diagAtomForm_transpose diag axis scale)
      (slotLast slot col)) (slotLast slot row)
    simpa only [Matrix.transpose_apply, Matrix.submatrix_apply] using hentry.symm
  have hdetSub := det_symThree hsubSymm
  rw [Matrix.det_submatrix_equiv_self] at hdetSub
  simp only [Matrix.submatrix_apply] at hdetSub
  rw [hdetSub] at hdet
  convert hdet using 1
  ring

/-- **THE EXACT PSD CRITERION.** The axis is nonzero and the scale is positive. Then the
form is positive semidefinite exactly in two cases. Every diagonal entry is nonnegative,
or some slot has the two other diagonal entries positive and the determinant nonnegative. -/
theorem posSemidef_diagAtomForm_iff (diag axis : Fin 3 → ℝ) (scale : ℝ)
    (hscale : 0 < scale) (haxis : ∀ slot, axis slot ≠ 0) :
    (diagAtomForm diag axis scale).PosSemidef
      ↔ (∀ slot, 0 ≤ diag slot)
        ∨ ∃ slot, (∀ other, other ≠ slot → 0 < diag other)
            ∧ 0 ≤ (diagAtomForm diag axis scale).det := by
  constructor
  · intro hpsd
    by_cases hall : ∀ slot, 0 ≤ diag slot
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨slot, hslot⟩ := hall
      refine Or.inr ⟨slot, fun other hne => ?_, hpsd.det_nonneg⟩
      by_contra hnonpos
      push Not at hnonpos
      exact not_posSemidef_diagAtomForm_of_neg_of_nonpos diag axis scale haxis hne.symm hslot
        hnonpos hpsd
  · rintro (hall | ⟨slot, hothers, hdet⟩)
    · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨isHermitian_of_transpose_eq (diagAtomForm_transpose diag axis scale), fun probe => ?_⟩
      rw [star_trivial, quadForm_diagAtomForm]
      have h0 := hall 0
      have h1 := hall 1
      have h2 := hall 2
      positivity
    · exact posSemidef_diagAtomForm_of_slot diag axis scale hscale slot hothers hdet

/-- **THE EXACT PD CRITERION.** The axis is nonzero and the scale is positive. Then the
form is positive definite exactly when some slot has the two other diagonal entries
positive and the determinant positive. -/
theorem posDef_diagAtomForm_iff (diag axis : Fin 3 → ℝ) (scale : ℝ)
    (hscale : 0 < scale) (haxis : ∀ slot, axis slot ≠ 0) :
    (diagAtomForm diag axis scale).PosDef
      ↔ ∃ slot, (∀ other, other ≠ slot → 0 < diag other)
          ∧ 0 < (diagAtomForm diag axis scale).det := by
  constructor
  · intro hpd
    have hdet := hpd.det_pos
    rcases (posSemidef_diagAtomForm_iff diag axis scale hscale haxis).mp hpd.posSemidef with
      hall | ⟨slot, hothers, -⟩
    · -- all nonnegative: at most one diagonal entry vanishes
      by_cases hzero : ∃ slot, diag slot = 0
      · obtain ⟨slot, hslot⟩ := hzero
        refine ⟨slot, fun other hne => ?_, hdet⟩
        rcases (hall other).lt_or_eq with hlt | heq
        · exact hlt
        · exact absurd hpd (not_posDef_diagAtomForm_of_zero_of_zero diag axis scale haxis hne
            heq.symm hslot)
      · push Not at hzero
        exact ⟨0, fun other _ => lt_of_le_of_ne (hall other) (hzero other).symm, hdet⟩
    · exact ⟨slot, hothers, hdet⟩
  · rintro ⟨slot, hothers, hdet⟩
    exact posDef_diagAtomForm_of_slot diag axis scale hscale slot hothers hdet

/-! ## 2. The loaded triangle and its Y-Delta form -/

/-- The loaded triangle `D - L`: the heavy mass `heavy i` at slot `i` against the Laplacian
of the triangle with the edge masses `p01, p02, p12`. Slot `i` is the star edge to the
triangle vertex `i`. The mass `p_ij` sits on the triangle edge between the vertices `i`
and `j`. -/
noncomputable def loadedTriangle (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![heavy 0 - p01 - p02, p01, p02;
     p01, heavy 1 - p01 - p12, p12;
     p02, p12, heavy 2 - p02 - p12]

theorem loadedTriangle_transpose (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) :
    (loadedTriangle heavy p01 p02 p12)ᵀ = loadedTriangle heavy p01 p02 p12 := by
  ext row col
  fin_cases row <;> fin_cases col <;> rfl

/-- The three threshold defects. Slot `i` reads the heavy mass of its star edge against
the triangle mass that does not meet it. -/
noncomputable def thresholdDefect (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) : Fin 3 → ℝ :=
  ![(heavy 0 - p01 - p02) * p12 - p01 * p02,
    (heavy 1 - p01 - p12) * p02 - p01 * p12,
    (heavy 2 - p02 - p12) * p01 - p02 * p12]

/-- The Y-Delta axis of the triangle: the products of the two triangle masses at each
vertex. -/
def triangleAxis (p01 p02 p12 : ℝ) : Fin 3 → ℝ := ![p01 * p02, p01 * p12, p02 * p12]

/-- The diagonal of the scaled Y-Delta form: each defect times the axis entry of its slot. -/
noncomputable def triangleDiag (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) : Fin 3 → ℝ :=
  ![p01 * p02 * thresholdDefect heavy p01 p02 p12 0,
    p01 * p12 * thresholdDefect heavy p01 p02 p12 1,
    p02 * p12 * thresholdDefect heavy p01 p02 p12 2]

/-- **THE Y-DELTA FORM.** The loaded triangle times the product of the triangle masses is
a diagonal matrix plus the atom of the axis. No division, no square root. -/
theorem smul_loadedTriangle_eq_diagAtomForm (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) :
    (p01 * p02 * p12) • loadedTriangle heavy p01 p02 p12
      = diagAtomForm (triangleDiag heavy p01 p02 p12) (triangleAxis p01 p02 p12) 1 := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [loadedTriangle, diagAtomForm_apply, triangleDiag, triangleAxis, thresholdDefect] <;>
    ring

theorem triangleAxis_ne_zero (p01 p02 p12 : ℝ) (h01 : 0 < p01) (h02 : 0 < p02) (h12 : 0 < p12)
    (slot : Fin 3) : triangleAxis p01 p02 p12 slot ≠ 0 := by
  fin_cases slot <;> simp only [triangleAxis, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one, Fin.reduceFinMk] <;>
    positivity

theorem triangleDiag_nonneg_iff (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) (h01 : 0 < p01)
    (h02 : 0 < p02) (h12 : 0 < p12) (slot : Fin 3) :
    0 ≤ triangleDiag heavy p01 p02 p12 slot ↔ 0 ≤ thresholdDefect heavy p01 p02 p12 slot := by
  fin_cases slot <;> simp only [triangleDiag, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one, Fin.reduceFinMk] <;>
    exact mul_nonneg_iff_of_pos_left (by positivity)

theorem triangleDiag_pos_iff (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) (h01 : 0 < p01)
    (h02 : 0 < p02) (h12 : 0 < p12) (slot : Fin 3) :
    0 < triangleDiag heavy p01 p02 p12 slot ↔ 0 < thresholdDefect heavy p01 p02 p12 slot := by
  fin_cases slot <;> simp only [triangleDiag, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one, Fin.reduceFinMk] <;>
    exact mul_pos_iff_of_pos_left (by positivity)

/-- The determinant of the scaled form is the cube of the mass product times the
determinant of the loaded triangle. -/
theorem det_diagAtomForm_triangle (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) :
    (diagAtomForm (triangleDiag heavy p01 p02 p12) (triangleAxis p01 p02 p12) 1).det
      = (p01 * p02 * p12) ^ 3 * (loadedTriangle heavy p01 p02 p12).det := by
  rw [← smul_loadedTriangle_eq_diagAtomForm, Matrix.det_smul, Fintype.card_fin]

/-- **THE EXACT PSD CRITERION OF THE LOADED TRIANGLE.** The triangle masses are positive.
Then the loaded triangle is positive semidefinite exactly in two cases. Every threshold
defect is nonnegative, or some slot has the two other defects positive and the
determinant nonnegative. -/
theorem posSemidef_loadedTriangle_iff (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) (h01 : 0 < p01)
    (h02 : 0 < p02) (h12 : 0 < p12) :
    (loadedTriangle heavy p01 p02 p12).PosSemidef
      ↔ (∀ slot, 0 ≤ thresholdDefect heavy p01 p02 p12 slot)
        ∨ ∃ slot, (∀ other, other ≠ slot → 0 < thresholdDefect heavy p01 p02 p12 other)
            ∧ 0 ≤ (loadedTriangle heavy p01 p02 p12).det := by
  have hprod : 0 < p01 * p02 * p12 := by positivity
  rw [← posSemidef_smul_iff_pos_factor hprod, smul_loadedTriangle_eq_diagAtomForm,
    posSemidef_diagAtomForm_iff _ _ _ one_pos (triangleAxis_ne_zero p01 p02 p12 h01 h02 h12),
    det_diagAtomForm_triangle]
  simp only [triangleDiag_nonneg_iff heavy p01 p02 p12 h01 h02 h12,
    triangleDiag_pos_iff heavy p01 p02 p12 h01 h02 h12,
    mul_nonneg_iff_of_pos_left (pow_pos hprod 3)]

/-- **THE EXACT PD CRITERION OF THE LOADED TRIANGLE.** The triangle masses are positive.
Then the loaded triangle is positive definite exactly when some slot has the two other
defects positive and the determinant positive. -/
theorem posDef_loadedTriangle_iff (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ) (h01 : 0 < p01)
    (h02 : 0 < p02) (h12 : 0 < p12) :
    (loadedTriangle heavy p01 p02 p12).PosDef
      ↔ ∃ slot, (∀ other, other ≠ slot → 0 < thresholdDefect heavy p01 p02 p12 other)
          ∧ 0 < (loadedTriangle heavy p01 p02 p12).det := by
  have hprod : 0 < p01 * p02 * p12 := by positivity
  rw [← posDef_smul_iff_pos_factor hprod, smul_loadedTriangle_eq_diagAtomForm,
    posDef_diagAtomForm_iff _ _ _ one_pos (triangleAxis_ne_zero p01 p02 p12 h01 h02 h12),
    det_diagAtomForm_triangle]
  simp only [triangleDiag_pos_iff heavy p01 p02 p12 h01 h02 h12,
    mul_pos_iff_of_pos_left (pow_pos hprod 3)]

/-- All three defects nonnegative: the loaded triangle is positive semidefinite. This is the
sufficient clause of the record (every star weight at or below its threshold). -/
theorem posSemidef_loadedTriangle_of_defects_nonneg (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ)
    (h01 : 0 < p01) (h02 : 0 < p02) (h12 : 0 < p12)
    (hdefect : ∀ slot, 0 ≤ thresholdDefect heavy p01 p02 p12 slot) :
    (loadedTriangle heavy p01 p02 p12).PosSemidef :=
  (posSemidef_loadedTriangle_iff heavy p01 p02 p12 h01 h02 h12).mpr (Or.inl hdefect)

/-! ## 3. The threshold reading of a defect -/

/-- The threshold of a star edge of mass `mass`: `mass p_opp / (mass p_opp + Q)`. Here
`p_opp` is the triangle mass that does not meet the edge. `Q` is the sum of the three
pairwise products of the triangle masses. -/
noncomputable def edgeThreshold (mass pMeetA pMeetB pOpp : ℝ) : ℝ :=
  mass * pOpp / (mass * pOpp + (pMeetA * pMeetB + pMeetA * pOpp + pMeetB * pOpp))

/-- **THE THRESHOLD READING.** With the heavy mass `mass (1 - weight) / weight`, the defect
is nonnegative exactly when the weight is at most the threshold. -/
theorem threshold_defect_nonneg_iff (mass weight pMeetA pMeetB pOpp : ℝ) (hweight : 0 < weight)
    (hmass : 0 < mass) (hA : 0 < pMeetA) (hB : 0 < pMeetB) (hOpp : 0 < pOpp) :
    0 ≤ (mass * (1 - weight) / weight - pMeetA - pMeetB) * pOpp - pMeetA * pMeetB
      ↔ weight ≤ edgeThreshold mass pMeetA pMeetB pOpp := by
  have hkey : (mass * (1 - weight) / weight - pMeetA - pMeetB) * pOpp - pMeetA * pMeetB
      = (mass * pOpp - weight * (mass * pOpp
          + (pMeetA * pMeetB + pMeetA * pOpp + pMeetB * pOpp))) / weight := by
    field_simp
    ring
  have hdenom : 0 < mass * pOpp + (pMeetA * pMeetB + pMeetA * pOpp + pMeetB * pOpp) := by
    positivity
  rw [hkey, edgeThreshold, le_div_iff₀ hweight, le_div_iff₀ hdenom, zero_mul]
  constructor <;> intro h <;> linarith

/-- The strict threshold reading. -/
theorem threshold_defect_pos_iff (mass weight pMeetA pMeetB pOpp : ℝ) (hweight : 0 < weight)
    (hmass : 0 < mass) (hA : 0 < pMeetA) (hB : 0 < pMeetB) (hOpp : 0 < pOpp) :
    0 < (mass * (1 - weight) / weight - pMeetA - pMeetB) * pOpp - pMeetA * pMeetB
      ↔ weight < edgeThreshold mass pMeetA pMeetB pOpp := by
  have hkey : (mass * (1 - weight) / weight - pMeetA - pMeetB) * pOpp - pMeetA * pMeetB
      = (mass * pOpp - weight * (mass * pOpp
          + (pMeetA * pMeetB + pMeetA * pOpp + pMeetB * pOpp))) / weight := by
    field_simp
    ring
  have hdenom : 0 < mass * pOpp + (pMeetA * pMeetB + pMeetA * pOpp + pMeetB * pOpp) := by
    positivity
  rw [hkey, edgeThreshold, lt_div_iff₀ hweight, lt_div_iff₀ hdenom, zero_mul]
  constructor <;> intro h <;> linarith

/-- The threshold of the star edge at each slot. The arguments are the mass of the star
edge, the two triangle masses that meet it, and the one that does not. -/
noncomputable def starThreshold (mass : Fin 3 → ℝ) (p01 p02 p12 : ℝ) : Fin 3 → ℝ :=
  ![edgeThreshold (mass 0) p01 p02 p12, edgeThreshold (mass 1) p01 p12 p02,
    edgeThreshold (mass 2) p02 p12 p01]

/-- **THE DEFECTS OF A STAR READ AS THRESHOLDS.** The heavy masses are
`mass i (1 - weight i) / weight i`. Then the defect at a slot is nonnegative exactly when
the weight at that slot is at most its threshold. It is positive exactly when the weight
is below the threshold. -/
theorem thresholdDefect_iff_starThreshold (mass weight : Fin 3 → ℝ) (p01 p02 p12 : ℝ)
    (hmass : ∀ slot, 0 < mass slot) (hweight : ∀ slot, 0 < weight slot)
    (h01 : 0 < p01) (h02 : 0 < p02) (h12 : 0 < p12) (slot : Fin 3) :
    (0 ≤ thresholdDefect (fun i => mass i * (1 - weight i) / weight i) p01 p02 p12 slot
        ↔ weight slot ≤ starThreshold mass p01 p02 p12 slot)
      ∧ (0 < thresholdDefect (fun i => mass i * (1 - weight i) / weight i) p01 p02 p12 slot
        ↔ weight slot < starThreshold mass p01 p02 p12 slot) := by
  fin_cases slot
  · exact ⟨threshold_defect_nonneg_iff _ _ _ _ _ (hweight 0) (hmass 0) h01 h02 h12,
      threshold_defect_pos_iff _ _ _ _ _ (hweight 0) (hmass 0) h01 h02 h12⟩
  · exact ⟨threshold_defect_nonneg_iff _ _ _ _ _ (hweight 1) (hmass 1) h01 h12 h02,
      threshold_defect_pos_iff _ _ _ _ _ (hweight 1) (hmass 1) h01 h12 h02⟩
  · exact ⟨threshold_defect_nonneg_iff _ _ _ _ _ (hweight 2) (hmass 2) h02 h12 h01,
      threshold_defect_pos_iff _ _ _ _ _ (hweight 2) (hmass 2) h02 h12 h01⟩

/-! ## 4. The criterion through a congruence -/

/-- Positive semidefiniteness transports across a congruence by a basis of nonzero
determinant. -/
theorem posSemidef_basis_congr_iff (basis form : Matrix (Fin 3) (Fin 3) ℝ)
    (hform : formᵀ = form) (hdet : basis.det ≠ 0) :
    (basis * form * basisᵀ).PosSemidef ↔ form.PosSemidef := by
  have hunit : IsUnit basisᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have := posSemidef_congr_right (X := form) (P := basisᵀ) hform hunit
  rw [Matrix.transpose_transpose] at this
  exact this.symm

/-- Positive definiteness transports across a congruence by a basis of nonzero
determinant. -/
theorem posDef_basis_congr_iff (basis form : Matrix (Fin 3) (Fin 3) ℝ)
    (hform : formᵀ = form) (hdet : basis.det ≠ 0) :
    (basis * form * basisᵀ).PosDef ↔ form.PosDef := by
  have hunit : IsUnit basisᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have := posDef_congr_right (X := form) (P := basisᵀ) hform hunit
  rw [Matrix.transpose_transpose] at this
  exact this.symm

/-- **THE PSD CRITERION OF A GAP CONGRUENT TO A LOADED TRIANGLE.** -/
theorem posSemidef_of_congr_loadedTriangle_iff (gap basis : Matrix (Fin 3) (Fin 3) ℝ)
    (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ)
    (hcongr : gap = basis * loadedTriangle heavy p01 p02 p12 * basisᵀ) (hdet : basis.det ≠ 0)
    (h01 : 0 < p01) (h02 : 0 < p02) (h12 : 0 < p12) :
    gap.PosSemidef
      ↔ (∀ slot, 0 ≤ thresholdDefect heavy p01 p02 p12 slot)
        ∨ ∃ slot, (∀ other, other ≠ slot → 0 < thresholdDefect heavy p01 p02 p12 other)
            ∧ 0 ≤ (loadedTriangle heavy p01 p02 p12).det := by
  rw [hcongr, posSemidef_basis_congr_iff _ _ (loadedTriangle_transpose heavy p01 p02 p12) hdet,
    posSemidef_loadedTriangle_iff heavy p01 p02 p12 h01 h02 h12]

/-- **THE PD CRITERION OF A GAP CONGRUENT TO A LOADED TRIANGLE.** -/
theorem posDef_of_congr_loadedTriangle_iff (gap basis : Matrix (Fin 3) (Fin 3) ℝ)
    (heavy : Fin 3 → ℝ) (p01 p02 p12 : ℝ)
    (hcongr : gap = basis * loadedTriangle heavy p01 p02 p12 * basisᵀ) (hdet : basis.det ≠ 0)
    (h01 : 0 < p01) (h02 : 0 < p02) (h12 : 0 < p12) :
    gap.PosDef
      ↔ ∃ slot, (∀ other, other ≠ slot → 0 < thresholdDefect heavy p01 p02 p12 other)
          ∧ 0 < (loadedTriangle heavy p01 p02 p12).det := by
  rw [hcongr, posDef_basis_congr_iff _ _ (loadedTriangle_transpose heavy p01 p02 p12) hdet,
    posDef_loadedTriangle_iff heavy p01 p02 p12 h01 h02 h12]

/-! ## 5. The four stars of the K4 chart

Labels: `0 = ab`, `1 = ac`, `2 = bc`, `3 = ad`, `4 = bd`, `5 = cd`. The stars are `{0, 1, 3}`
at `a`, `{0, 2, 4}` at `b`, `{1, 2, 5}` at `c` and `{3, 4, 5}` at `d`. At each star the
slots are the three star edges in increasing label order. The triangle masses are the
three off-star masses. The mass `p01` joins the vertices of the first two slots, and so
on. -/

/-- The heavy masses of a star: the star edges in increasing label order. -/
noncomputable def kFourStarHeavy (mass weight : Fin 6 → ℝ) (edgeA edgeB edgeC : Fin 6) :
    Fin 3 → ℝ :=
  ![kFourHeavyMass mass weight edgeA, kFourHeavyMass mass weight edgeB,
    kFourHeavyMass mass weight edgeC]

/-- The heavy masses of a star are the heavy-mass form of its masses and weights. -/
theorem kFourStarHeavy_eq (mass weight : Fin 6 → ℝ) (edgeA edgeB edgeC : Fin 6) :
    kFourStarHeavy mass weight edgeA edgeB edgeC
      = fun slot => ![mass edgeA, mass edgeB, mass edgeC] slot
          * (1 - ![weight edgeA, weight edgeB, weight edgeC] slot)
          / ![weight edgeA, weight edgeB, weight edgeC] slot := by
  funext slot
  fin_cases slot <;> rfl

/-- **THE DEFECTS OF A STAR ARE ITS THRESHOLDS.** At a chart point, the defect at a slot is
nonnegative exactly when the weight of that star edge is at most its threshold. The defect
is positive exactly when the weight is below the threshold. -/
theorem kFourStar_defect_iff_threshold (point : DirectionChartPoint 6)
    (edgeA edgeB edgeC : Fin 6) (p01 p02 p12 : ℝ) (h01 : 0 < p01) (h02 : 0 < p02)
    (h12 : 0 < p12) (slot : Fin 3) :
    (0 ≤ thresholdDefect (kFourStarHeavy point.mass point.weight edgeA edgeB edgeC)
          p01 p02 p12 slot
        ↔ ![point.weight edgeA, point.weight edgeB, point.weight edgeC] slot
          ≤ starThreshold ![point.mass edgeA, point.mass edgeB, point.mass edgeC]
              p01 p02 p12 slot)
      ∧ (0 < thresholdDefect (kFourStarHeavy point.mass point.weight edgeA edgeB edgeC)
          p01 p02 p12 slot
        ↔ ![point.weight edgeA, point.weight edgeB, point.weight edgeC] slot
          < starThreshold ![point.mass edgeA, point.mass edgeB, point.mass edgeC]
              p01 p02 p12 slot) := by
  rw [kFourStarHeavy_eq]
  refine thresholdDefect_iff_starThreshold _ _ p01 p02 p12 ?_ ?_ h01 h02 h12 slot
  · intro i; fin_cases i <;> simp [point.mass_pos]
  · intro i; fin_cases i <;> simp [point.weight_pos]

/-- The gauge star `{3, 4, 5}` at `d` is the loaded triangle of the star heavy masses
against the triangle `{0, 1, 2}`. -/
theorem kFourGaugeStarGap_eq_loadedTriangle (mass weight : Fin 6 → ℝ) :
    kFourGaugeStarGap mass weight
      = loadedTriangle (kFourStarHeavy mass weight 3 4 5) (mass 0) (mass 1) (mass 2) := by
  ext row col
  fin_cases row <;> fin_cases col <;> rfl

/-- The canonical star `{0, 1, 3}` at `a` in tree coordinates is the loaded triangle of the
star heavy masses against the triangle `{2, 4, 5}`. -/
theorem kFourStarGap_eq_loadedTriangle (mass weight : Fin 6 → ℝ) :
    kFourStarGap mass weight
      = loadedTriangle (kFourStarHeavy mass weight 0 1 3) (mass 2) (mass 4) (mass 5) := by
  ext row col
  fin_cases row <;> fin_cases col <;> rfl

/-- The tree basis of the star `{0, 2, 4}` at `b`: the columns are the edge vectors `ab`,
`cb`, `db`, all oriented into `b`. Determinant one. -/
def kFourStarBBasis : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![-1, -1, -1], ![0, 1, 0]]

theorem det_kFourStarBBasis : kFourStarBBasis.det = 1 := by
  simp [kFourStarBBasis, Matrix.det_fin_three]

/-- The tree basis of the star `{1, 2, 5}` at `c`: the columns are the edge vectors `ac`,
`bc`, `dc`, all oriented into `c`. Determinant minus one. -/
def kFourStarCBasis : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, -1, -1]]

theorem det_kFourStarCBasis : kFourStarCBasis.det = -1 := by
  simp [kFourStarCBasis, Matrix.det_fin_three]

/-- **THE STAR AT `b` IS A LOADED TRIANGLE.** The chart gap of `{0, 2, 4}` is the loaded
triangle of its heavy masses against the triangle `{1, 3, 5}`. A unimodular basis carries
the congruence. -/
theorem directionChartGap_starB_eq (mass weight : Fin 6 → ℝ)
    (h0 : weight 0 ≠ 0) (h2 : weight 2 ≠ 0) (h4 : weight 4 ≠ 0) :
    directionChartGap kFourDirection mass weight {0, 2, 4}
      = kFourStarBBasis
          * loadedTriangle (kFourStarHeavy mass weight 0 2 4) (mass 1) (mass 3) (mass 5)
          * kFourStarBBasisᵀ := by
  simp only [directionChartGap]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Fin.sum_univ_six]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [kFourStarBBasis, loadedTriangle, kFourStarHeavy, kFourHeavyMass, kFourDirection,
      atomMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply] <;>
    field_simp <;> ring

/-- **THE STAR AT `c` IS A LOADED TRIANGLE.** The chart gap of `{1, 2, 5}` is the loaded
triangle of its heavy masses against the triangle `{0, 3, 4}`. A unimodular basis carries
the congruence. -/
theorem directionChartGap_starC_eq (mass weight : Fin 6 → ℝ)
    (h1 : weight 1 ≠ 0) (h2 : weight 2 ≠ 0) (h5 : weight 5 ≠ 0) :
    directionChartGap kFourDirection mass weight {1, 2, 5}
      = kFourStarCBasis
          * loadedTriangle (kFourStarHeavy mass weight 1 2 5) (mass 0) (mass 3) (mass 4)
          * kFourStarCBasisᵀ := by
  simp only [directionChartGap]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Fin.sum_univ_six]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [kFourStarCBasis, loadedTriangle, kFourStarHeavy, kFourHeavyMass, kFourDirection,
      atomMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply] <;>
    field_simp <;> ring

/-- The gauge star `{3, 4, 5}` as a congruence with the identity basis. -/
theorem directionChartGap_gaugeStar_eq_congr (point : DirectionChartPoint 6) :
    directionChartGap kFourDirection point.mass point.weight {3, 4, 5}
      = (1 : Matrix (Fin 3) (Fin 3) ℝ)
          * loadedTriangle (kFourStarHeavy point.mass point.weight 3 4 5)
              (point.mass 0) (point.mass 1) (point.mass 2)
          * (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  rw [directionChartGap_gaugeStar_eq _ _ (point.weight_pos 3).ne' (point.weight_pos 4).ne'
    (point.weight_pos 5).ne', kFourGaugeStarGap_eq_loadedTriangle, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- The canonical star `{0, 1, 3}` as a congruence with the tree's star basis. -/
theorem directionChartGap_starA_eq_congr (point : DirectionChartPoint 6) :
    directionChartGap kFourDirection point.mass point.weight {0, 1, 3}
      = kFourStarBasis
          * loadedTriangle (kFourStarHeavy point.mass point.weight 0 1 3)
              (point.mass 2) (point.mass 4) (point.mass 5)
          * kFourStarBasisᵀ := by
  rw [directionChartGap_star_eq _ _ (point.weight_pos 0).ne' (point.weight_pos 1).ne'
    (point.weight_pos 3).ne', kFourStarGap_eq_loadedTriangle]

/-! ### The exact criteria at the four stars -/

/-- **THE GAUGE STAR `{3, 4, 5}`, PSD.** -/
theorem posSemidef_directionChartGap_gaugeStar_iff (point : DirectionChartPoint 6) :
    (directionChartGap kFourDirection point.mass point.weight {3, 4, 5}).PosSemidef
      ↔ (∀ slot, 0 ≤ thresholdDefect (kFourStarHeavy point.mass point.weight 3 4 5)
            (point.mass 0) (point.mass 1) (point.mass 2) slot)
        ∨ ∃ slot, (∀ other, other ≠ slot →
              0 < thresholdDefect (kFourStarHeavy point.mass point.weight 3 4 5)
                (point.mass 0) (point.mass 1) (point.mass 2) other)
            ∧ 0 ≤ (loadedTriangle (kFourStarHeavy point.mass point.weight 3 4 5)
                (point.mass 0) (point.mass 1) (point.mass 2)).det :=
  posSemidef_of_congr_loadedTriangle_iff _ _ _ _ _ _ (directionChartGap_gaugeStar_eq_congr point)
    (by simp) (point.mass_pos 0) (point.mass_pos 1) (point.mass_pos 2)

/-- **THE GAUGE STAR `{3, 4, 5}`, PD.** -/
theorem posDef_directionChartGap_gaugeStar_iff (point : DirectionChartPoint 6) :
    (directionChartGap kFourDirection point.mass point.weight {3, 4, 5}).PosDef
      ↔ ∃ slot, (∀ other, other ≠ slot →
            0 < thresholdDefect (kFourStarHeavy point.mass point.weight 3 4 5)
              (point.mass 0) (point.mass 1) (point.mass 2) other)
          ∧ 0 < (loadedTriangle (kFourStarHeavy point.mass point.weight 3 4 5)
              (point.mass 0) (point.mass 1) (point.mass 2)).det :=
  posDef_of_congr_loadedTriangle_iff _ _ _ _ _ _ (directionChartGap_gaugeStar_eq_congr point)
    (by simp) (point.mass_pos 0) (point.mass_pos 1) (point.mass_pos 2)

/-- **THE CANONICAL STAR `{0, 1, 3}`, PSD.** -/
theorem posSemidef_directionChartGap_starA_iff (point : DirectionChartPoint 6) :
    (directionChartGap kFourDirection point.mass point.weight {0, 1, 3}).PosSemidef
      ↔ (∀ slot, 0 ≤ thresholdDefect (kFourStarHeavy point.mass point.weight 0 1 3)
            (point.mass 2) (point.mass 4) (point.mass 5) slot)
        ∨ ∃ slot, (∀ other, other ≠ slot →
              0 < thresholdDefect (kFourStarHeavy point.mass point.weight 0 1 3)
                (point.mass 2) (point.mass 4) (point.mass 5) other)
            ∧ 0 ≤ (loadedTriangle (kFourStarHeavy point.mass point.weight 0 1 3)
                (point.mass 2) (point.mass 4) (point.mass 5)).det :=
  posSemidef_of_congr_loadedTriangle_iff _ _ _ _ _ _ (directionChartGap_starA_eq_congr point)
    (by rw [det_kFourStarBasis]; exact one_ne_zero) (point.mass_pos 2) (point.mass_pos 4)
    (point.mass_pos 5)

/-- **THE CANONICAL STAR `{0, 1, 3}`, PD.** -/
theorem posDef_directionChartGap_starA_iff (point : DirectionChartPoint 6) :
    (directionChartGap kFourDirection point.mass point.weight {0, 1, 3}).PosDef
      ↔ ∃ slot, (∀ other, other ≠ slot →
            0 < thresholdDefect (kFourStarHeavy point.mass point.weight 0 1 3)
              (point.mass 2) (point.mass 4) (point.mass 5) other)
          ∧ 0 < (loadedTriangle (kFourStarHeavy point.mass point.weight 0 1 3)
              (point.mass 2) (point.mass 4) (point.mass 5)).det :=
  posDef_of_congr_loadedTriangle_iff _ _ _ _ _ _ (directionChartGap_starA_eq_congr point)
    (by rw [det_kFourStarBasis]; exact one_ne_zero) (point.mass_pos 2) (point.mass_pos 4)
    (point.mass_pos 5)

/-- **THE STAR `{0, 2, 4}` AT `b`, PSD.** -/
theorem posSemidef_directionChartGap_starB_iff (point : DirectionChartPoint 6) :
    (directionChartGap kFourDirection point.mass point.weight {0, 2, 4}).PosSemidef
      ↔ (∀ slot, 0 ≤ thresholdDefect (kFourStarHeavy point.mass point.weight 0 2 4)
            (point.mass 1) (point.mass 3) (point.mass 5) slot)
        ∨ ∃ slot, (∀ other, other ≠ slot →
              0 < thresholdDefect (kFourStarHeavy point.mass point.weight 0 2 4)
                (point.mass 1) (point.mass 3) (point.mass 5) other)
            ∧ 0 ≤ (loadedTriangle (kFourStarHeavy point.mass point.weight 0 2 4)
                (point.mass 1) (point.mass 3) (point.mass 5)).det :=
  posSemidef_of_congr_loadedTriangle_iff _ _ _ _ _ _
    (directionChartGap_starB_eq _ _ (point.weight_pos 0).ne' (point.weight_pos 2).ne'
      (point.weight_pos 4).ne')
    (by rw [det_kFourStarBBasis]; exact one_ne_zero) (point.mass_pos 1) (point.mass_pos 3)
    (point.mass_pos 5)

/-- **THE STAR `{0, 2, 4}` AT `b`, PD.** -/
theorem posDef_directionChartGap_starB_iff (point : DirectionChartPoint 6) :
    (directionChartGap kFourDirection point.mass point.weight {0, 2, 4}).PosDef
      ↔ ∃ slot, (∀ other, other ≠ slot →
            0 < thresholdDefect (kFourStarHeavy point.mass point.weight 0 2 4)
              (point.mass 1) (point.mass 3) (point.mass 5) other)
          ∧ 0 < (loadedTriangle (kFourStarHeavy point.mass point.weight 0 2 4)
              (point.mass 1) (point.mass 3) (point.mass 5)).det :=
  posDef_of_congr_loadedTriangle_iff _ _ _ _ _ _
    (directionChartGap_starB_eq _ _ (point.weight_pos 0).ne' (point.weight_pos 2).ne'
      (point.weight_pos 4).ne')
    (by rw [det_kFourStarBBasis]; exact one_ne_zero) (point.mass_pos 1) (point.mass_pos 3)
    (point.mass_pos 5)

/-- **THE STAR `{1, 2, 5}` AT `c`, PSD.** -/
theorem posSemidef_directionChartGap_starC_iff (point : DirectionChartPoint 6) :
    (directionChartGap kFourDirection point.mass point.weight {1, 2, 5}).PosSemidef
      ↔ (∀ slot, 0 ≤ thresholdDefect (kFourStarHeavy point.mass point.weight 1 2 5)
            (point.mass 0) (point.mass 3) (point.mass 4) slot)
        ∨ ∃ slot, (∀ other, other ≠ slot →
              0 < thresholdDefect (kFourStarHeavy point.mass point.weight 1 2 5)
                (point.mass 0) (point.mass 3) (point.mass 4) other)
            ∧ 0 ≤ (loadedTriangle (kFourStarHeavy point.mass point.weight 1 2 5)
                (point.mass 0) (point.mass 3) (point.mass 4)).det :=
  posSemidef_of_congr_loadedTriangle_iff _ _ _ _ _ _
    (directionChartGap_starC_eq _ _ (point.weight_pos 1).ne' (point.weight_pos 2).ne'
      (point.weight_pos 5).ne')
    (by rw [det_kFourStarCBasis]; norm_num) (point.mass_pos 0) (point.mass_pos 3)
    (point.mass_pos 4)

/-- **THE STAR `{1, 2, 5}` AT `c`, PD.** -/
theorem posDef_directionChartGap_starC_iff (point : DirectionChartPoint 6) :
    (directionChartGap kFourDirection point.mass point.weight {1, 2, 5}).PosDef
      ↔ ∃ slot, (∀ other, other ≠ slot →
            0 < thresholdDefect (kFourStarHeavy point.mass point.weight 1 2 5)
              (point.mass 0) (point.mass 3) (point.mass 4) other)
          ∧ 0 < (loadedTriangle (kFourStarHeavy point.mass point.weight 1 2 5)
              (point.mass 0) (point.mass 3) (point.mass 4)).det :=
  posDef_of_congr_loadedTriangle_iff _ _ _ _ _ _
    (directionChartGap_starC_eq _ _ (point.weight_pos 1).ne' (point.weight_pos 2).ne'
      (point.weight_pos 5).ne')
    (by rw [det_kFourStarCBasis]; norm_num) (point.mass_pos 0) (point.mass_pos 3)
    (point.mass_pos 4)

/-! ### The sufficient clause of the record, at every star -/

/-- **THE STAR LEMMA IN THRESHOLD FORM, GAUGE STAR.** When each of the three weights is at
most its threshold, the star dominates weakly. The thresholds read edge `3 = ad` against
`bc = 2`, edge `4 = bd` against `ac = 1`, and edge `5 = cd` against `ab = 0`. Each uses the
triangle sum `Q = m0 m1 + m0 m2 + m1 m2`. -/
theorem posSemidef_directionChartGap_gaugeStar_of_thresholds (point : DirectionChartPoint 6)
    (h3 : point.weight 3 ≤ edgeThreshold (point.mass 3) (point.mass 0) (point.mass 1)
      (point.mass 2))
    (h4 : point.weight 4 ≤ edgeThreshold (point.mass 4) (point.mass 0) (point.mass 2)
      (point.mass 1))
    (h5 : point.weight 5 ≤ edgeThreshold (point.mass 5) (point.mass 1) (point.mass 2)
      (point.mass 0)) :
    (directionChartGap kFourDirection point.mass point.weight {3, 4, 5}).PosSemidef := by
  rw [posSemidef_directionChartGap_gaugeStar_iff]
  refine Or.inl fun slot => ?_
  have hread := (kFourStar_defect_iff_threshold point 3 4 5 (point.mass 0) (point.mass 1)
    (point.mass 2) (point.mass_pos 0) (point.mass_pos 1) (point.mass_pos 2) slot).1
  rw [hread]
  fin_cases slot <;> simpa [starThreshold] using ‹_›

end Gtz
