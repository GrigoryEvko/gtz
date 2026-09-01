/-
# Cross flatness at a tie-branch pole

At a rank-two tie every pair from two different parallel classes has a
vanishing pair gap form (`Gtz.pairGapForm_eq_zero_of_isTie_of_pairBracket_ne_zero`).
Read at a tie-branch pole through the bracket transport, this is an exact
relation between the bracket of the pole with a pair not coplanar with it and
the two cross norms:

  `(1 - t_e)^2 [g_e, g_x, g_y]^2 = (1 - t_e) (crossNormSq(x, e) + crossNormSq(y, e)) - l_e`.

With the class weight law of `Gtz.polarPlanarDesignAt_isTie_structure` this
pins the whole tie branch to the class weights.
-/
import Gtz.Wave.PolarPlanarTieStructure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-- The leverage of a planar atom in the coordinates of the design. -/
theorem leverage_polarPlanarDesignAt (D : WeightedDesign (m + 1) 3) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (a : Fin m) :
    leverageOf ((polarPlanarDesignAt D hlong).atom a)
      = (1 - D.weight pole)
        * ((D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 0) ^ 2
          + (D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 1) ^ 2) := by
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hsq : Real.sqrt (1 - D.weight pole) ^ 2 = 1 - D.weight pole := Real.sq_sqrt hslack.le
  simp only [polarPlanarDesignAt, polarPlanarDesign, leverageOf, Fin.sum_univ_two]
  linear_combination ((D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 0) ^ 2
    + (D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 1) ^ 2) * hsq

/-- The squared bracket of the pole with two other atoms, through the frame. -/
theorem sq_tripleBracket_polarPlanarDesignAt (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (x y : Fin m) :
    tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove y)) ^ 2
      = leverageOf (D.atom pole)
        * planeFrameDet (poleFrame D pole) (D.atom (pole.succAbove x))
            (D.atom (pole.succAbove y)) ^ 2 := by
  have hbr := sq_tripleBracket_eq_sq_normalReading_mul_sq_planeFrameDet
    (poleUnitNormal D pole) (poleFrame D pole) (D.atom pole) (D.atom (pole.succAbove x))
    (D.atom (pole.succAbove y)) (poleUnitNormal_unit D hlong)
    (fun j => by
      rw [dotProduct_comm]
      exact householderFrame_dotProduct_normal (rank := 3) (by norm_num)
        (poleUnitNormal_unit D hlong) j)
    (poleFrame_orthonormal D pole)
    (fun j => by rw [dotProduct_comm]; exact poleFrame_flat D hlong j)
  rw [sq_poleUnitNormal_dotProduct D hlong] at hbr
  exact hbr

/-- **CROSS FLATNESS AT A TIE-BRANCH POLE.**  Two other atoms that are not
coplanar with the pole obey the exact relation between their bracket with the
pole and their cross norms with the pole. -/
theorem crossFlat_of_polarPlanarDesignAt_isTie (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (hm : 2 ≤ m)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) {x y : Fin m}
    (hbr : tripleBracket (D.atom pole) (D.atom (pole.succAbove x))
      (D.atom (pole.succAbove y)) ≠ 0) :
    (1 - D.weight pole) ^ 2
        * tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove y)) ^ 2
      = (1 - D.weight pole)
          * (crossNormSq (D.atom (pole.succAbove x)) (D.atom pole)
            + crossNormSq (D.atom (pole.succAbove y)) (D.atom pole))
        - leverageOf (D.atom pole) := by
  set E := polarPlanarDesignAt D hlong with hE
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hpb := pairBracket_polarPlanarDesignAt D hlong x y
  have hB := sq_tripleBracket_polarPlanarDesignAt D hlong x y
  have hlpos : 0 < leverageOf (D.atom pole) := by
    rw [← dotProduct_self_eq_leverage]; linarith
  -- the planar pair is not parallel
  have hpbNe : pairBracket E x y ≠ 0 := by
    intro hzero
    rw [hpb] at hzero
    have hdet : planeFrameDet (poleFrame D pole) (D.atom (pole.succAbove x))
        (D.atom (pole.succAbove y)) = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · linarith
      · exact h
    rw [hdet] at hB
    exact hbr (pow_eq_zero_iff two_ne_zero |>.mp (by rw [hB]; ring))
  have hflat := pairGapForm_eq_zero_of_isTie_of_pairBracket_ne_zero E hm htieE hpbNe
  rw [pairGapForm_eq_pairBracket_sq_sub, hpb, leverage_polarPlanarDesignAt,
    leverage_polarPlanarDesignAt] at hflat
  have hcx := sum_sq_frame_reading_mul_leverage_eq_crossNormSq (poleFrame D pole)
    (D.atom pole) (poleFrame_orthonormal D pole) (poleFrame_flat D hlong)
    (poleFrame_span D hlong) (D.atom (pole.succAbove x))
  have hcy := sum_sq_frame_reading_mul_leverage_eq_crossNormSq (poleFrame D pole)
    (D.atom pole) (poleFrame_orthonormal D pole) (poleFrame_flat D hlong)
    (poleFrame_span D hlong) (D.atom (pole.succAbove y))
  rw [dotProduct_self_eq_leverage] at hcx hcy
  linear_combination leverageOf (D.atom pole) * hflat + (1 - D.weight pole) ^ 2 * hB
    + (1 - D.weight pole) * hcx + (1 - D.weight pole) * hcy

end Gtz
