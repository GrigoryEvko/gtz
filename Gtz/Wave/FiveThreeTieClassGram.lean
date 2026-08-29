/-
# The Gram laws of the `(2,2,1)` sharp classes

The class-pattern module identifies two pair classes and one singleton in the
sharp rank-two dual of a primitive five-three tie.  This module supplies the
coordinate-free Gram data behind the class-adapted chart:

* members of one tie class have the same leverage and the same atom matrix
  (their vectors may differ only by sign);
* a cross-class pairing has squared value
  `(ell_A - 1) * (ell_B - 1)`;
* Parseval is the sum of the three class blocks, each block collapsing to its
  class weight times one representative atom matrix.
-/
import Gtz.Wave.FiveThreeTieClassPattern

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

theorem leverage_eq_of_mem_tieClass {size : ℕ} (design : WeightedDesign size 2)
    (htie : IsTie design) {pivot member : Fin size}
    (hmember : member ∈ tieClass design pivot) :
    leverageOf (design.atom member) = leverageOf (design.atom pivot) := by
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hmemberLaw := two_leverage_sub_one_mul_classWeight
    design hheavy hnostrict pivot hmember
  have hpivotLaw := two_leverage_sub_one_mul_classWeight
    design hheavy hnostrict pivot (self_mem_tieClass design hheavy pivot)
  have hweight := classWeight_pos design hheavy pivot
  nlinarith

/-- Class members differ at most by sign, hence have exactly the same rank-one
atom matrix. -/
theorem atomMatrix_eq_of_mem_tieClass {size : ℕ} (design : WeightedDesign size 2)
    (htie : IsTie design) {pivot member : Fin size}
    (hmember : member ∈ tieClass design pivot) :
    atomMatrix (design.atom member) = atomMatrix (design.atom pivot) := by
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hwedge : planeWedge (design.atom pivot) (design.atom member) = 0 :=
    (mem_tieClass_iff_planeWedge_eq_zero design hheavy hnostrict pivot member).mp hmember
  obtain ⟨scale, hscale⟩ := exists_smul_of_planeWedge_eq_zero
    (atom_ne_zero_of_heavy design hheavy pivot) hwedge
  have hleverage := leverage_eq_of_mem_tieClass design htie hmember
  have hscaleLeverage := congrArg leverageOf hscale
  rw [leverageOf_smul] at hscaleLeverage
  have hpivotPositive : 0 < leverageOf (design.atom pivot) := by
    linarith [hheavy pivot]
  have hscaleSq : scale ^ 2 = 1 := by
    nlinarith
  rw [hscale, atomMatrix_smul, hscaleSq, one_smul]

/-- A whole class collapses to its total weight times one representative atom
matrix. -/
theorem sum_weight_smul_atomMatrix_tieClass_eq {size : ℕ}
    (design : WeightedDesign size 2) (htie : IsTie design) (pivot : Fin size) :
    ∑ member ∈ tieClass design pivot,
        design.weight member • atomMatrix (design.atom member)
      = (∑ member ∈ tieClass design pivot, design.weight member)
          • atomMatrix (design.atom pivot) := by
  rw [Finset.sum_congr rfl fun member hmember => by
      rw [atomMatrix_eq_of_mem_tieClass design htie hmember],
    Finset.sum_smul]

/-- The squared pairing of different classes is fixed by their two leverages. -/
theorem sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass {size : ℕ}
    (design : WeightedDesign size 2) (htie : IsTie design)
    (pivot other : Fin size) (houtside : other ∉ tieClass design pivot) :
    (design.atom pivot ⬝ᵥ design.atom other) ^ 2
      = (leverageOf (design.atom pivot) - 1)
          * (leverageOf (design.atom other) - 1) := by
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hne : pivot ≠ other := by
    intro heq
    subst other
    exact houtside (self_mem_tieClass design hheavy pivot)
  have hwedge : planeWedge (design.atom pivot) (design.atom other) ≠ 0 := by
    intro hzero
    exact houtside
      ((mem_tieClass_iff_planeWedge_eq_zero design hheavy hnostrict pivot other).mpr hzero)
  have hbracket : pairBracket design pivot other ≠ 0 := by
    simpa [pairBracket, planeWedge] using hwedge
  have hflat := pairGapForm_eq_zero_of_isTie_of_pairBracket_ne_zero
    design (rank_le_of_design design) htie hbracket
  rw [pairGapForm] at hflat
  linarith

/-- Parseval regrouped by the three tie classes. -/
theorem sum_tieClass_atomMatrix_blocks_eq_one {size : ℕ}
    (design : WeightedDesign size 2) (htie : IsTie design) :
    ∑ classSet ∈ Finset.univ.image (tieClass design),
        ∑ member ∈ classSet, design.weight member • atomMatrix (design.atom member)
      = 1 := by
  classical
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin size)))
    (t := Finset.univ.image (tieClass design))
    (g := tieClass design)
    (f := fun member => design.weight member • atomMatrix (design.atom member))
    (fun member _ => Finset.mem_image_of_mem _ (Finset.mem_univ member))
  rw [design.isParseval] at hfiber
  rw [← hfiber]
  refine Finset.sum_congr rfl fun classSet hclass => ?_
  obtain ⟨pivot, -, hpivot⟩ := Finset.mem_image.mp hclass
  subst hpivot
  rw [filter_tieClass_eq design hheavy hnostrict pivot]

end Gtz
