import Gtz.Reduction.K4RegularSliceCover
import Gtz.Design.ChartDesignWhitening
import Gtz.Design.KFourBandAtlas
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The regular slice in the vocabulary of the K4 chart program

`Gtz.k4Slice_exists_dominating_tree` speaks about the regular `K4` chart with equal
conductances. Some spanning tree dominates at every weight. It speaks the vocabulary of
`Gtz.kFourEdgeVector` (the six edges of a regular tetrahedron) and of designs. The K4 chart
program of the tree speaks a different vocabulary. It uses `Gtz.kFourDirection` (the
grounded incidence vectors of `K4`), `Gtz.DirectionChartPoint 6` (six masses and six
weights) and `Gtz.directionChartGap`. This module is the dictionary and the transported
theorem.

## The dictionary

The two edge families are the same matroid in two labellings and two bases. The
relabelling `Gtz.kFourToEdgeLabel` sends `ab, ac, bc, ad, bd, cd` to `AB, AC, BC, AD, BD, CD`.
The basis `Gtz.kFourToTetraBasis` holds the positions of the vertices `a, b, c` of a regular
tetrahedron, with `d` at the origin. It sends each incidence vector to the tetrahedron
edge, up to a sign. The atom matrix does not see the sign
(`Gtz.atomMatrix_kFourToTetraBasis_mulVec`).

The mass of a chart point is the conductance. The regular slice is the set of chart points
with EQUAL masses, at any common value. At such a point the chart gap of every selection
is congruent to a positive multiple of the slice gap at the relabelled selection
(`Gtz.conj_directionChartGap_equalMass`).

## The transported theorem

`Gtz.kFourEqualMass_exists_posSemidef_tree`: every chart point with equal masses has a
spanning tree with a positive semidefinite chart gap. The normals exclude the triangles
(`Gtz.kFourTriangle_gap_not_posSemidef`). So the selection is on
`Gtz.kFourSpanningTreeList`.

## What the K4 program asks, and what is missing

`Gtz.KFourEveryPointHasStrictTree` asks a positive DEFINITE tree gap at every chart point,
with six FREE masses. Two things separate the slice theorem from it. The first is the five
mass ratios, because the slice is one point of the mass simplex. The second is the step
from a positive semidefinite gap to a positive definite one, the tie-freeness of the
slice. Neither follows from the slice theorem. The slice theorem does give a scaling
bridge at the level of the design. Below level one the dominating tree is strict
(`Gtz.k4Slice_exists_posDef_of_level_lt_one`).
-/

namespace Gtz

open Matrix

/-! ## 1. The two labellings of the six edges -/

/-- From the incidence labels (`0 = ab, 1 = ac, 2 = bc, 3 = ad, 4 = bd, 5 = cd`) to the
tetrahedron labels of `Gtz.kFourEdgeVector` (`0 = AB, 1 = CD, 2 = AC, 3 = BD, 4 = AD,
5 = BC`). -/
def kFourToEdgeLabel : Fin 6 → Fin 6 := ![0, 2, 5, 4, 3, 1]

/-- The inverse relabelling. -/
def kFourFromEdgeLabel : Fin 6 → Fin 6 := ![0, 5, 1, 4, 3, 2]

theorem kFourFromEdgeLabel_toEdgeLabel (label : Fin 6) :
    kFourFromEdgeLabel (kFourToEdgeLabel label) = label := by
  fin_cases label <;> rfl

theorem kFourToEdgeLabel_fromEdgeLabel (label : Fin 6) :
    kFourToEdgeLabel (kFourFromEdgeLabel label) = label := by
  fin_cases label <;> rfl

/-- The relabelling as a bijection. -/
def kFourLabelEquiv : Fin 6 ≃ Fin 6 :=
  ⟨kFourToEdgeLabel, kFourFromEdgeLabel, kFourFromEdgeLabel_toEdgeLabel,
    kFourToEdgeLabel_fromEdgeLabel⟩

theorem kFourToEdgeLabel_injective : Function.Injective kFourToEdgeLabel :=
  kFourLabelEquiv.injective

theorem kFourFromEdgeLabel_injective : Function.Injective kFourFromEdgeLabel :=
  kFourLabelEquiv.symm.injective

/-! ## 2. The change of basis -/

/-- The basis that sends the incidence vectors to the tetrahedron edges. Its columns are
the positions of the vertices `a = (0, 1, 1)`, `b = (-1, 0, 1)`, `c = (-1, 1, 0)`. The vertex
`d` is at the origin. -/
def kFourToTetraBasis : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, -1], ![1, 0, 1], ![1, 1, 0]]

theorem det_kFourToTetraBasis : kFourToTetraBasis.det = -2 := by
  simp [kFourToTetraBasis, Matrix.det_fin_three]
  norm_num

/-- **The dictionary of the atoms.** The basis sends each incidence vector to plus or minus
the tetrahedron edge of the relabelled slot. The atom matrix does not see the sign. -/
theorem atomMatrix_kFourToTetraBasis_mulVec (label : Fin 6) :
    atomMatrix (kFourToTetraBasis *ᵥ kFourDirection label)
      = atomMatrix (kFourEdgeVector (kFourToEdgeLabel label)) := by
  fin_cases label <;> ext row col <;> fin_cases row <;> fin_cases col <;>
    simp [kFourToTetraBasis, kFourDirection, kFourEdgeVector, kFourToEdgeLabel, atomMatrix,
      Matrix.vecMulVec_apply]

/-- Conjugation of an atom matrix by a basis is the atom matrix of the moved vector. -/
theorem basis_mul_atomMatrix_mul_transpose (basis : Matrix (Fin 3) (Fin 3) ℝ)
    (vec : Fin 3 → ℝ) :
    basis * atomMatrix vec * basisᵀ = atomMatrix (basis *ᵥ vec) := by
  have := atomMatrix_transpose_mulVec basisᵀ vec
  rw [Matrix.transpose_transpose] at this
  exact this.symm

/-- The atom matrix of a slice atom: the edge dyad over four times the weight. -/
theorem atomMatrix_k4SliceAtom (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (edge : Fin 6) :
    atomMatrix (k4SliceAtom weight edge)
      = (1 / (4 * weight edge)) • atomMatrix (kFourEdgeVector edge) := by
  rw [k4SliceAtom, atomMatrix_smul, k4SliceScale_sq weight hpos]

/-! ## 3. The chart gap at equal masses is the slice gap -/

/-- The relabelled weights are positive. -/
theorem relabelWeight_pos (weight : Fin 6 → ℝ) (hpos : ∀ label, 0 < weight label)
    (edge : Fin 6) : 0 < weight (kFourFromEdgeLabel edge) :=
  hpos _

/-- The relabelled weights sum to one. -/
theorem relabelWeight_sum (weight : Fin 6 → ℝ) (hsum : ∑ label, weight label = 1) :
    ∑ edge, weight (kFourFromEdgeLabel edge) = 1 := by
  rw [← hsum]
  exact kFourLabelEquiv.symm.sum_comp weight

/-- **THE CHART GAP AT EQUAL MASSES.** Take masses all equal to `common`. Conjugate the
chart gap of a selection by the tetrahedron basis. The result is `4 common` times the
slice design's gap at the relabelled selection and the relabelled weights. -/
theorem conj_directionChartGap_equalMass (common : ℝ) (weight : Fin 6 → ℝ)
    (hpos : ∀ label, 0 < weight label) (hsum : ∑ label, weight label = 1)
    (C : Finset (Fin 6)) :
    kFourToTetraBasis * directionChartGap kFourDirection (fun _ => common) weight C
        * kFourToTetraBasisᵀ
      = (4 * common) • (subsetSum (k4SliceDesign (fun edge => weight (kFourFromEdgeLabel edge))
          (relabelWeight_pos weight hpos) (relabelWeight_sum weight hsum))
          (C.image kFourToEdgeLabel) - 1) := by
  have hconj : ∀ label, kFourToTetraBasis * atomMatrix (kFourDirection label)
      * kFourToTetraBasisᵀ = atomMatrix (kFourEdgeVector (kFourToEdgeLabel label)) := by
    intro label
    rw [basis_mul_atomMatrix_mul_transpose, atomMatrix_kFourToTetraBasis_mulVec]
  have hleft : kFourToTetraBasis * directionChartGap kFourDirection (fun _ => common) weight C
      * kFourToTetraBasisᵀ
      = (∑ label ∈ C, (common / weight label)
          • atomMatrix (kFourEdgeVector (kFourToEdgeLabel label)))
        - (4 * common) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [directionChartGap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun label _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul, hconj]
    · have hreindex : ∑ label, atomMatrix (kFourEdgeVector (kFourToEdgeLabel label))
          = ∑ edge, atomMatrix (kFourEdgeVector edge) :=
        kFourLabelEquiv.sum_comp fun edge => atomMatrix (kFourEdgeVector edge)
      calc ∑ label, kFourToTetraBasis * (common • atomMatrix (kFourDirection label))
            * kFourToTetraBasisᵀ
          = ∑ label, common • atomMatrix (kFourEdgeVector (kFourToEdgeLabel label)) :=
            Finset.sum_congr rfl fun label _ => by rw [Matrix.mul_smul, Matrix.smul_mul, hconj]
        _ = common • ∑ edge, atomMatrix (kFourEdgeVector edge) := by
            rw [← Finset.smul_sum, hreindex]
        _ = (4 * common) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
            rw [k4Slice_sum_atomMatrix_edgeVector, smul_smul, mul_comm]
  have hright : subsetSum (k4SliceDesign (fun edge => weight (kFourFromEdgeLabel edge))
        (relabelWeight_pos weight hpos) (relabelWeight_sum weight hsum))
        (C.image kFourToEdgeLabel)
      = ∑ label ∈ C, (1 / (4 * weight label))
          • atomMatrix (kFourEdgeVector (kFourToEdgeLabel label)) := by
    rw [subsetSum, Finset.sum_image (fun left _ right _ h => kFourToEdgeLabel_injective h)]
    refine Finset.sum_congr rfl fun label _ => ?_
    show atomMatrix (k4SliceAtom (fun edge => weight (kFourFromEdgeLabel edge))
      (kFourToEdgeLabel label)) = _
    rw [atomMatrix_k4SliceAtom _ (relabelWeight_pos weight hpos), kFourFromEdgeLabel_toEdgeLabel]
  rw [hleft, hright, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun label _ => ?_
  rw [smul_smul]
  congr 1
  field_simp

/-! ## 4. The triangles are never weakly dominating -/

/-- The chart gap of a selection inside a plane is negative on the plane normal. One label
outside the plane must read a unit against the normal. -/
theorem kFourTriangle_gap_not_posSemidef_of_normal (point : DirectionChartPoint 6)
    (C : Finset (Fin 6)) (normal : Fin 3 → ℝ) (outLabel : Fin 6)
    (hinside : ∀ label ∈ C, kFourDirection label ⬝ᵥ normal = 0)
    (houtside : (kFourDirection outLabel ⬝ᵥ normal) ^ 2 = 1) :
    ¬ (directionChartGap kFourDirection point.mass point.weight C).PosSemidef := by
  intro hpsd
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 normal
  rw [star_trivial, dotProduct_directionChartGap_mulVec_eq] at hform
  have hinsideSum : (∑ label ∈ C,
      point.mass label / point.weight label * (kFourDirection label ⬝ᵥ normal) ^ 2) = 0 :=
    Finset.sum_eq_zero fun label hmem => by rw [hinside label hmem]; ring
  have houtBound : point.mass outLabel
      ≤ ∑ label, point.mass label * (kFourDirection label ⬝ᵥ normal) ^ 2 := by
    have hterm : point.mass outLabel * (kFourDirection outLabel ⬝ᵥ normal) ^ 2
        = point.mass outLabel := by rw [houtside, mul_one]
    calc point.mass outLabel
        = point.mass outLabel * (kFourDirection outLabel ⬝ᵥ normal) ^ 2 := hterm.symm
      _ ≤ ∑ label, point.mass label * (kFourDirection label ⬝ᵥ normal) ^ 2 :=
          Finset.single_le_sum
            (f := fun label => point.mass label * (kFourDirection label ⬝ᵥ normal) ^ 2)
            (fun label _ => mul_nonneg (point.mass_pos label).le (sq_nonneg _))
            (Finset.mem_univ outLabel)
  rw [hinsideSum] at hform
  linarith [point.mass_pos outLabel]

/-- **The four triangles never dominate weakly.** -/
theorem kFourTriangle_gap_not_posSemidef (point : DirectionChartPoint 6)
    (C : Finset (Fin 6))
    (htriangle : C = {0, 1, 2} ∨ C = {0, 3, 4} ∨ C = {1, 3, 5} ∨ C = {2, 4, 5}) :
    ¬ (directionChartGap kFourDirection point.mass point.weight C).PosSemidef := by
  rcases htriangle with h | h | h | h <;> subst h
  · refine kFourTriangle_gap_not_posSemidef_of_normal point _ ![1, 1, 1] 3 ?_ ?_
    · intro label hmem
      fin_cases hmem <;> simp [kFourDirection, dotProduct, Fin.sum_univ_three]
    · simp [kFourDirection, dotProduct, Fin.sum_univ_three]
  · refine kFourTriangle_gap_not_posSemidef_of_normal point _ ![0, 0, 1] 5 ?_ ?_
    · intro label hmem
      fin_cases hmem <;> simp [kFourDirection, dotProduct, Fin.sum_univ_three]
    · simp [kFourDirection, dotProduct, Fin.sum_univ_three]
  · refine kFourTriangle_gap_not_posSemidef_of_normal point _ ![0, 1, 0] 4 ?_ ?_
    · intro label hmem
      fin_cases hmem <;> simp [kFourDirection, dotProduct, Fin.sum_univ_three]
    · simp [kFourDirection, dotProduct, Fin.sum_univ_three]
  · refine kFourTriangle_gap_not_posSemidef_of_normal point _ ![1, 0, 0] 3 ?_ ?_
    · intro label hmem
      fin_cases hmem <;> simp [kFourDirection, dotProduct, Fin.sum_univ_three]
    · simp [kFourDirection, dotProduct, Fin.sum_univ_three]

/-! ## 5. The transported theorem -/

/-- **THE REGULAR SLICE IN CHART FORM.** Take a chart point of the K4 program with six equal
masses. It has a spanning tree with a positive semidefinite chart gap. -/
theorem kFourEqualMass_exists_posSemidef_tree (point : DirectionChartPoint 6)
    (hequal : ∀ label, point.mass label = point.mass 0) :
    ∃ tree ∈ kFourSpanningTreeList,
      (directionChartGap kFourDirection point.mass point.weight tree).PosSemidef := by
  classical
  have hmass : point.mass = fun _ => point.mass 0 := funext hequal
  obtain ⟨selected, hcard, hdom⟩ := k4Slice_exists_dominating_tree
    (fun edge => point.weight (kFourFromEdgeLabel edge))
    (relabelWeight_pos point.weight point.weight_pos)
    (relabelWeight_sum point.weight point.weight_sum_one)
  set C : Finset (Fin 6) := selected.image kFourFromEdgeLabel with hC
  have himage : C.image kFourToEdgeLabel = selected := by
    rw [hC, Finset.image_image]
    convert Finset.image_id (s := selected) using 2
    funext edge
    exact kFourToEdgeLabel_fromEdgeLabel edge
  have hCcard : C.card = 3 := by
    rw [hC, Finset.card_image_of_injective _ kFourFromEdgeLabel_injective, hcard]
  have hgap : (directionChartGap kFourDirection point.mass point.weight C).PosSemidef := by
    have hunit : IsUnit kFourToTetraBasisᵀ.det := by
      rw [Matrix.det_transpose, det_kFourToTetraBasis]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    rw [posSemidef_congr_right (directionChartGap_transpose kFourDirection point.mass
      point.weight C) hunit, Matrix.transpose_transpose, hmass,
      conj_directionChartGap_equalMass (point.mass 0) point.weight point.weight_pos
        point.weight_sum_one C, himage,
      posSemidef_smul_iff_pos_factor (by linarith [point.mass_pos 0])]
    exact hdom
  refine ⟨C, mem_kFourSpanningTreeList_of_card_three C hCcard ?_, hgap⟩
  intro htriangle
  exact kFourTriangle_gap_not_posSemidef point C htriangle hgap

/-- **THE STRICT SELECTION, AT ANY LEVEL BELOW ONE.** At every weight, the regular slice has
a triple whose gap at a level below one is positive definite. This is the scaling bridge.
The gap is the positive semidefinite gap at level one plus a positive multiple of the
identity. -/
theorem k4Slice_exists_posDef_of_level_lt_one (weight : Fin 6 → ℝ)
    (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (level : ℝ) (hlevel : level < 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      (subsetSum (k4SliceDesign weight hpos hsum) selected
        - level • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  obtain ⟨selected, hcard, hdom⟩ := k4Slice_exists_dominating_tree weight hpos hsum
  refine ⟨selected, hcard, ?_⟩
  have hsplit : subsetSum (k4SliceDesign weight hpos hsum) selected
      - level • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = (subsetSum (k4SliceDesign weight hpos hsum) selected - 1)
        + (1 - level) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [sub_smul, one_smul]
    abel
  rw [hsplit]
  exact Matrix.PosDef.posSemidef_add hdom (Matrix.PosDef.one.smul (by linarith))

end Gtz
