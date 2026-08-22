import Gtz.Wave.KFourGaugeWallPencil
import Gtz.Wave.KFourTreeLaplacian
import Gtz.Design.OneDeterminantReduction
import Gtz.Design.GaugeWallAtlasEquivalence
import Gtz.Design.KFourTightLocus
import Gtz.Certificates.ResidueDissolution
import Gtz.Reduction.Naimark

/-!
# The K4 chart point is a weighted design

`Gtz.realizationDirectionChartPoint` sends a design to a chart point.  This module
builds the CONVERSE for the `K4` direction, and reads the gauge wall through it.

## What is new here

**A chart point carries a design.**  `Gtz.kFourChartDesign` whitens the mass
moment and returns a `Gtz.WeightedDesign 6 3` whose weights ARE the chart weights.
The mass moment is positive definite at every chart point
(`Gtz.posDef_massMoment_kFourDirection`), so the whitener of
`Gtz.exists_congruence_to_one` always exists.  The atom of a label is the
whitened direction scaled by the square root of the conductance.

**The chart gap and the design gap are congruent.**
`Gtz.subsetSum_kFourChartDesign_sub_one` writes `S_C - 1` as `Rᵀ G R` with `G` the
chart gap and `R` the whitener.  Congruence by an invertible matrix preserves both
cones, so `Gtz.dominates_kFourChartDesign_iff` and
`Gtz.posDef_subsetSum_kFourChartDesign_sub_one_iff` turn every chart statement
into a design statement with no inequality spent.

**The chart design is primitive.**  Two `K4` edge directions are never parallel,
and an invertible map preserves that, so `Gtz.isPrimitiveDesign_kFourChartDesign`
holds at EVERY chart point, with no hypothesis on the masses or the weights.

**On the gauge wall the star is a weak dominator whose gap has rank one.**
`Gtz.dominates_kFourChartDesign_gaugeStar_of_wall` supplies the weak dominator.
The wall is exactly the corank-two corner of this cell.

**The consequence, which decides the method for this leg.**
`Gtz.kFourEveryPointHasStrictTree_of_no_chartDesign_tie` derives a strict tree at
EVERY chart point from the single statement that no chart design is a tie, and
`Gtz.isTie_kFourChartDesign_of_weak_of_no_strict` supplies the converse reading:
a chart point with a weak dominator and no strict one IS a tie of a primitive
design.  So the nine-tree hypothesis of
`Gtz.kFourGaugeStarCorankWallClosure_of_nineTrees` asks for the refutation of a
primitive rank-three tie, and nothing weaker.

## What this module does NOT do

It does not close the wall.  It identifies what the wall asks for.  A sign-only
case split over the nine trees cannot avoid that, because such a split would prove
the rank-three hinge on this stratum.
-/

namespace Gtz

open scoped BigOperators
open Finset Matrix

/-! ## 1. The whitener of a chart point -/

theorem posDef_kFourMassMoment (point : DirectionChartPoint 6) :
    (kFourMassMoment point.mass).PosDef :=
  posDef_massMoment_kFourDirection point

/-- Every chart point admits a whitener of its mass moment. -/
theorem exists_kFourWhitener (point : DirectionChartPoint 6) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, IsUnit R.det ∧
      Rᵀ * kFourMassMoment point.mass * R = 1 :=
  exists_congruence_to_one (posDef_kFourMassMoment point)

/-- Conjugation moves through a coefficient-weighted atom sum, term by term. -/
theorem transpose_mul_kFourAtomSum_mul (R : Matrix (Fin 3) (Fin 3) ℝ)
    (coeff : Fin 6 → ℝ) (selected : Finset (Fin 6)) :
    Rᵀ * (∑ label ∈ selected, coeff label • atomMatrix (kFourDirection label)) * R
      = ∑ label ∈ selected, coeff label • atomMatrix (Rᵀ *ᵥ kFourDirection label) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun label _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, transpose_mul_atomMatrix_mul]

/-! ## 2. The design attached to a chart point -/

theorem kFourConductance_pos (point : DirectionChartPoint 6) (label : Fin 6) :
    0 < point.mass label / point.weight label :=
  div_pos (point.mass_pos label) (point.weight_pos label)

/-- The atom of the chart design: the whitened direction scaled by the square root
of the conductance. -/
noncomputable def kFourChartAtom (point : DirectionChartPoint 6)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (label : Fin 6) : Fin 3 → ℝ :=
  Real.sqrt (point.mass label / point.weight label) • (Rᵀ *ᵥ kFourDirection label)

/-- The atom matrix of a chart atom carries the conductance as a plain factor. -/
theorem atomMatrix_kFourChartAtom (point : DirectionChartPoint 6)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (label : Fin 6) :
    atomMatrix (kFourChartAtom point R label)
      = (point.mass label / point.weight label)
          • atomMatrix (Rᵀ *ᵥ kFourDirection label) := by
  rw [kFourChartAtom, atomMatrix_smul,
    Real.sq_sqrt (kFourConductance_pos point label).le]

/-- **THE CHART POINT IS A DESIGN.**  Its weights are the chart weights and its
atoms whiten the mass moment.  No hypothesis beyond the chart point itself. -/
noncomputable def kFourChartDesign (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * kFourMassMoment point.mass * R = 1) : WeightedDesign 6 3 where
  atom := kFourChartAtom point R
  weight := point.weight
  weight_pos := point.weight_pos
  weight_sum_one := point.weight_sum_one
  isParseval := by
    have hterm : ∀ label : Fin 6,
        point.weight label • atomMatrix (kFourChartAtom point R label)
          = point.mass label • atomMatrix (Rᵀ *ᵥ kFourDirection label) := by
      intro label
      rw [atomMatrix_kFourChartAtom, smul_smul,
        mul_div_cancel₀ _ (ne_of_gt (point.weight_pos label))]
    calc ∑ label, point.weight label • atomMatrix (kFourChartAtom point R label)
        = ∑ label, point.mass label • atomMatrix (Rᵀ *ᵥ kFourDirection label) :=
          Finset.sum_congr rfl fun label _ => hterm label
      _ = Rᵀ * kFourMassMoment point.mass * R := by
          rw [kFourMassMoment, transpose_mul_kFourAtomSum_mul]
      _ = 1 := hR

@[simp] theorem kFourChartDesign_weight (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (label : Fin 6) :
    (kFourChartDesign point hR).weight label = point.weight label := rfl

@[simp] theorem kFourChartDesign_atom (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (label : Fin 6) :
    (kFourChartDesign point hR).atom label = kFourChartAtom point R label := rfl

/-! ## 3. The chart gap and the design gap are congruent -/

/-- The subset sum of the chart design is the conjugated selected moment. -/
theorem subsetSum_kFourChartDesign (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (selected : Finset (Fin 6)) :
    subsetSum (kFourChartDesign point hR) selected
      = Rᵀ * kFourSelectedMoment point.mass point.weight selected * R := by
  rw [kFourSelectedMoment, transpose_mul_kFourAtomSum_mul, subsetSum]
  exact Finset.sum_congr rfl fun label _ => atomMatrix_kFourChartAtom point R label

/-- **THE GAP CONGRUENCE.**  The design gap of a selection is the chart gap of the
same selection, conjugated by the whitener.  No inequality is spent. -/
theorem subsetSum_kFourChartDesign_sub_one (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (selected : Finset (Fin 6)) :
    subsetSum (kFourChartDesign point hR) selected - 1
      = Rᵀ * directionChartGap kFourDirection point.mass point.weight selected * R := by
  rw [directionChartGap_kFour_eq, Matrix.mul_sub, Matrix.sub_mul, hR,
    subsetSum_kFourChartDesign point hR selected]

/-- The chart gap is symmetric, which the congruence transports need. -/
theorem transpose_directionChartGap_kFour (point : DirectionChartPoint 6)
    (selected : Finset (Fin 6)) :
    (directionChartGap kFourDirection point.mass point.weight selected)ᵀ
      = directionChartGap kFourDirection point.mass point.weight selected :=
  directionChartGap_transpose kFourDirection point.mass point.weight selected

/-- **WEAK DOMINATION TRANSPORTS.** -/
theorem dominates_kFourChartDesign_iff (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (hunit : IsUnit R.det) (selected : Finset (Fin 6)) :
    Dominates (kFourChartDesign point hR) selected
      ↔ (directionChartGap kFourDirection point.mass point.weight selected).PosSemidef := by
  rw [Dominates, subsetSum_kFourChartDesign_sub_one point hR selected]
  exact (posSemidef_congr_right (transpose_directionChartGap_kFour point selected) hunit).symm

/-- **STRICT DOMINATION TRANSPORTS.** -/
theorem posDef_subsetSum_kFourChartDesign_sub_one_iff (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (hunit : IsUnit R.det) (selected : Finset (Fin 6)) :
    (subsetSum (kFourChartDesign point hR) selected - 1).PosDef
      ↔ (directionChartGap kFourDirection point.mass point.weight selected).PosDef := by
  rw [subsetSum_kFourChartDesign_sub_one point hR selected]
  exact (posDef_congr_right (transpose_directionChartGap_kFour point selected) hunit).symm

/-! ## 4. The chart design is primitive

Two `K4` edge directions are never parallel.  The whitener is invertible and the
atom scale is positive, so the chart design carries no parallel pair at ANY chart
point, with no hypothesis on the masses or the weights.
-/

set_option maxRecDepth 8000 in
/-- **NO TWO `K4` DIRECTIONS ARE PARALLEL.**  Decided on the six explicit
vectors. -/
theorem kFourDirection_ne_smul (keptLabel dropLabel : Fin 6)
    (hne : keptLabel ≠ dropLabel) (ratio : ℝ) :
    kFourDirection dropLabel ≠ ratio • kFourDirection keptLabel := by
  intro hcontra
  have h0 := congrFun hcontra 0
  have h1 := congrFun hcontra 1
  have h2 := congrFun hcontra 2
  revert hne
  fin_cases keptLabel <;> fin_cases dropLabel <;>
    simp only [kFourDirection, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      Matrix.cons_val] at h0 h1 h2 <;>
    intro hne <;>
    first
      | exact hne rfl
      | linarith

/-- **THE CHART DESIGN IS PRIMITIVE.**  True at every chart point. -/
theorem isPrimitiveDesign_kFourChartDesign (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (hunit : IsUnit R.det) : IsPrimitiveDesign (kFourChartDesign point hR) := by
  intro keptLabel dropLabel ratio hne hparallel
  have hunitT : IsUnit (Rᵀ : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]; exact hunit
  have hinj : Function.Injective (Rᵀ : Matrix (Fin 3) (Fin 3) ℝ).mulVec :=
    Matrix.mulVec_injective_of_isUnit hunitT
  have hdropPos : 0 < Real.sqrt (point.mass dropLabel / point.weight dropLabel) :=
    Real.sqrt_pos.mpr (kFourConductance_pos point dropLabel)
  rw [kFourChartDesign_atom, kFourChartDesign_atom, kFourChartAtom, kFourChartAtom,
    smul_smul] at hparallel
  refine kFourDirection_ne_smul keptLabel dropLabel hne
    (ratio * Real.sqrt (point.mass keptLabel / point.weight keptLabel)
      / Real.sqrt (point.mass dropLabel / point.weight dropLabel)) (hinj ?_)
  rw [Matrix.mulVec_smul, div_eq_inv_mul, ← smul_smul, ← hparallel, smul_smul,
    inv_mul_cancel₀ hdropPos.ne', one_smul]

/-! ## 5. On the gauge wall the star is a weak dominator

The wall makes the star gap one outer product, which is positive semidefinite, so
the star weakly dominates the chart design.  Its gap has rank one, which is the
corank-two corner of this cell.
-/

/-- **THE STAR GAP IS POSITIVE SEMIDEFINITE ON THE WALL.** -/
theorem posSemidef_directionChartGap_gaugeStar_of_wall (point : DirectionChartPoint 6)
    (hwall : KFourGaugeWallEquations point.mass point.weight) :
    (directionChartGap kFourDirection point.mass point.weight
      ({3, 4, 5} : Finset (Fin 6))).PosSemidef := by
  have hscale : 0 ≤ (point.mass 0 * point.mass 1 * point.mass 2)⁻¹ :=
    le_of_lt (inv_pos.mpr (mul_pos (mul_pos (point.mass_pos 0) (point.mass_pos 1))
      (point.mass_pos 2)))
  rw [directionChartGap_gaugeStar_eq point.mass point.weight
      (ne_of_gt (point.weight_pos 3)) (ne_of_gt (point.weight_pos 4))
      (ne_of_gt (point.weight_pos 5)),
    kFourGaugeStarGap_eq_smul_atomMatrix_of_wall point.mass point.weight
      point.mass_pos hwall]
  exact posSemidef_smul_atomMatrix hscale _

/-- **THE STAR WEAKLY DOMINATES THE CHART DESIGN ON THE WALL.** -/
theorem dominates_kFourChartDesign_gaugeStar_of_wall (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (hunit : IsUnit R.det) (hwall : KFourGaugeWallEquations point.mass point.weight) :
    Dominates (kFourChartDesign point hR) ({3, 4, 5} : Finset (Fin 6)) :=
  (dominates_kFourChartDesign_iff point hR hunit _).mpr
    (posSemidef_directionChartGap_gaugeStar_of_wall point hwall)

/-! ## 6. What the wall asks for

A chart point with a weak dominator and no strict one IS a tie of its chart
design, and that design is primitive.  So the nine-tree hypothesis asks for the
refutation of a primitive rank-three tie, and nothing weaker.
-/

/-- **THE CHART POINT IS A TIE WHEN NOTHING DOMINATES STRICTLY.** -/
theorem isTie_kFourChartDesign_of_weak_of_no_strict (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (hunit : IsUnit R.det) {weakSet : Finset (Fin 6)} (hcard : weakSet.card = 3)
    (hweak : (directionChartGap kFourDirection point.mass point.weight weakSet).PosSemidef)
    (hnoStrict : ∀ selected : Finset (Fin 6), selected.card = 3 →
      ¬ (directionChartGap kFourDirection point.mass point.weight selected).PosDef) :
    IsTie (kFourChartDesign point hR) := by
  refine ⟨⟨weakSet, hcard, (dominates_kFourChartDesign_iff point hR hunit weakSet).mpr hweak⟩,
    fun selected hselected hposDef => ?_⟩
  exact hnoStrict selected hselected
    ((posDef_subsetSum_kFourChartDesign_sub_one_iff point hR hunit selected).mp hposDef)

/-- **THE BRIDGE, STATED AS THE CHART OBLIGATION.**  If no chart design is a tie,
then the `K4` chart is tie free. -/
theorem directionChartIsTieFree_kFour_of_no_chartDesign_tie
    (hno : ∀ (point : DirectionChartPoint 6) (R : Matrix (Fin 3) (Fin 3) ℝ)
      (_hunit : IsUnit R.det) (hR : Rᵀ * kFourMassMoment point.mass * R = 1),
      ¬ IsTie (kFourChartDesign point hR)) :
    DirectionChartIsTieFree kFourDirection := by
  rintro point ⟨weakSet, hcard, hweak⟩
  obtain ⟨R, hunit, hR⟩ := exists_kFourWhitener point
  by_contra hcon
  push_neg at hcon
  refine hno point R hunit hR
    (isTie_kFourChartDesign_of_weak_of_no_strict point hR hunit hcard hweak ?_)
  intro selected hselected hposDef
  exact hcon selected hselected hposDef

/-- **EVERY CHART POINT HAS A STRICT TREE, FROM TIE FREENESS OF THE CHART
DESIGNS.**  This subsumes the gauge wall, because the wall is one locus of chart
points and the conclusion carries no wall hypothesis. -/
theorem kFourEveryPointHasStrictTree_of_no_chartDesign_tie
    (hno : ∀ (point : DirectionChartPoint 6) (R : Matrix (Fin 3) (Fin 3) ℝ)
      (_hunit : IsUnit R.det) (hR : Rᵀ * kFourMassMoment point.mass * R = 1),
      ¬ IsTie (kFourChartDesign point hR)) :
    KFourEveryPointHasStrictTree :=
  everyPointHasStrictTree_of_directionChartIsTieFree_kFour
    (directionChartIsTieFree_kFour_of_no_chartDesign_tie hno)

end Gtz
