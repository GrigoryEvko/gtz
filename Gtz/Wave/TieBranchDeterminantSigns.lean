/-
# Determinant signs through a tie-branch pole

At a tie-branch pole the planar design is a rank-two tie, where a pair
dominates exactly when its atoms are not parallel in the plane, that is,
not coplanar with the pole.  Every independent triple through the pole is
then the lift of a dominating planar pair, and its gap determinant is
nonpositive at a tie.

If every atom of a primitive `(6,3)` tie is a tie-branch pole, which is the
`K_4` pattern of four dependent triples, then every independent triple has
nonpositive gap determinant.
-/
import Gtz.Wave.PolarSylvester

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-- **INDEPENDENT TRIPLES THROUGH A TIE-BRANCH POLE.**  At a tie, every
triple through a pole whose planar design is a rank-two tie, and that is
independent, has nonpositive gap determinant. -/
theorem gapDet_nonpos_of_tieBranch_pole_of_bracket_ne_zero (D : WeightedDesign (m + 1) 3)
    (hm : 2 ≤ m) (htie : IsTie D) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) {x y : Fin m}
    (hxy : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove y))
      ≠ 0) :
    (subsetSum D {pole, pole.succAbove x, pole.succAbove y} - 1).det ≤ 0 := by
  have hne : x ≠ y := fun h => hxy (by
    subst h
    rw [tripleBracket_eq]
    ring)
  have hnot : y ∉ rankTwoParallelClass (polarPlanarDesignAt D hlong) x := fun hmem =>
    hxy ((mem_parallelClass_polarPlanarDesignAt_iff D hlong x y).mp hmem)
  have hdom : Dominates (polarPlanarDesignAt D hlong) {x, y} := by
    refine (dominates_pair_iff_pairBracket_ne_zero _ hm htieE hne).mpr ?_
    intro h0
    exact hnot ((mem_parallelClass_iff _ x y).mpr h0)
  exact crossLift_gapDet_nonpos_of_isTie D htie hlong hne hdom

/-- **THE `K_4` PATTERN: EVERY INDEPENDENT TRIPLE HAS NONPOSITIVE GAP
DETERMINANT.**  At a primitive `(6,3)` tie in which every atom is a
tie-branch pole, every independent triple has nonpositive gap determinant. -/
theorem gapDet_nonpos_of_allTieBranch (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D)
    (hall : ∀ pole : Fin 6, IsTie (polarPlanarDesignAt D
      (one_lt_selfDotProduct_of_isPrimitiveDesign_of_isTie D hprim htie pole)))
    {i j k : Fin 6} (hijk : tripleBracket (D.atom i) (D.atom j) (D.atom k) ≠ 0) :
    (subsetSum D {i, j, k} - 1).det ≤ 0 := by
  have hij : i ≠ j := fun h => hijk (by
    subst h
    rw [tripleBracket_eq]
    ring)
  have hik : i ≠ k := fun h => hijk (by
    subst h
    rw [tripleBracket_eq]
    ring)
  obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hik.symm
  have hlong := one_lt_selfDotProduct_of_isPrimitiveDesign_of_isTie D hprim htie i
  have hxy : tripleBracket (D.atom i) (D.atom (i.succAbove x)) (D.atom (i.succAbove y)) ≠ 0 := by
    rw [hx, hy]
    exact hijk
  have h := gapDet_nonpos_of_tieBranch_pole_of_bracket_ne_zero D (by norm_num) htie hlong
    (hall i) hxy
  rw [hx, hy] at h
  exact h

end Gtz
