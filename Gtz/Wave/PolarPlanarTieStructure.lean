/-
# The tie branch at a pole: parallel classes are coplanar triples

When the planar design at a long pole is a rank-two tie, the landed rank-two
rigidity describes it: exactly three parallel classes, each with the class
weight law `2 l T = 1 + T`.  This module reads that description back in the
coordinates of the original design.

## The dictionary

The frame matrix `Gtz.frameMatrix` has the unit normal and the two frame
vectors as its columns, so it is orthogonal.  A triple bracket transports
through it with the determinant `± 1`, and the pole reads as
`(sqrt l_e, 0, 0)`.  So the squared bracket of the pole with two other atoms is
`l_e` times the squared two-by-two frame determinant of the two atoms
(`Gtz.sq_tripleBracket_eq_leverage_mul_sq_planeFrameDet`), and that determinant is
the pair bracket of the planar design up to the factor `1 - t_e`
(`Gtz.pairBracket_polarPlanarDesignAt`).  Two other atoms are in the same
parallel class of the planar design exactly when they are coplanar with the
pole (`Gtz.mem_parallelClass_polarPlanarDesignAt_iff`).

## The structure

`Gtz.polarPlanarDesignAt_isTie_structure`: at a long pole whose planar design
is a rank-two tie, the other atoms split into exactly three classes, each class
is coplanar with the pole, and each atom `a` obeys the weight law

  `2 crossNormSq(g_a, g_e) (1 - t_e) W = l_e (1 - t_e + W)`

with `W` the weight of its class.  Five atoms in three classes force a class of
size at least two, so such a pole lies on a coplanar triple
(`Gtz.exists_coplanar_of_polarPlanarDesignAt_isTie`).  A pole on no coplanar
triple therefore has a STRICT planar dominating pair
(`Gtz.exists_posDef_pair_of_polarPlanarDesignAt_of_noCoplanar`).
-/
import Gtz.Wave.PolarPlanarDesign
import Gtz.Wave.PivotFourDominatingTriples
import Gtz.Design.LineBranchLineFreeCoordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. The frame matrix -/

/-- The matrix whose columns are the unit normal and the two frame vectors. -/
def frameMatrix (normal : Fin 3 → ℝ) (frame : Fin 2 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (![normal, frame 0, frame 1] : Fin 3 → Fin 3 → ℝ) j i

/-- The transpose of the frame matrix reads a vector in frame coordinates. -/
theorem frameMatrix_transpose_mulVec (normal : Fin 3 → ℝ) (frame : Fin 2 → Fin 3 → ℝ)
    (g : Fin 3 → ℝ) :
    (frameMatrix normal frame)ᵀ *ᵥ g = ![normal ⬝ᵥ g, frame 0 ⬝ᵥ g, frame 1 ⬝ᵥ g] := by
  ext j
  fin_cases j <;> simp [frameMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- The frame matrix is orthogonal. -/
theorem frameMatrix_transpose_mul_self (normal : Fin 3 → ℝ) (frame : Fin 2 → Fin 3 → ℝ)
    (hunit : normal ⬝ᵥ normal = 1) (hflat : ∀ j, normal ⬝ᵥ frame j = 0)
    (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0) :
    (frameMatrix normal frame)ᵀ * frameMatrix normal frame = 1 := by
  have h00 := horthonormal 0 0
  have h01 := horthonormal 0 1
  have h10 := horthonormal 1 0
  have h11 := horthonormal 1 1
  simp only [Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte,
    Fin.one_eq_zero_iff] at h00 h01 h10 h11
  have hf0 := hflat 0
  have hf1 := hflat 1
  have hf0' : frame 0 ⬝ᵥ normal = 0 := by rw [dotProduct_comm]; exact hf0
  have hf1' : frame 1 ⬝ᵥ normal = 0 := by rw [dotProduct_comm]; exact hf1
  ext j j'
  have hentry : ((frameMatrix normal frame)ᵀ * frameMatrix normal frame) j j'
      = (![normal, frame 0, frame 1] : Fin 3 → Fin 3 → ℝ) j
        ⬝ᵥ (![normal, frame 0, frame 1] : Fin 3 → Fin 3 → ℝ) j' := by
    simp [Matrix.mul_apply, frameMatrix, dotProduct, Matrix.transpose_apply]
  rw [hentry, Matrix.one_apply]
  fin_cases j <;> fin_cases j' <;> simp [hunit, hf0, hf1, hf0', hf1', h00, h01, h10, h11]

/-- The determinant of an orthogonal frame matrix squares to one. -/
theorem sq_det_frameMatrix (normal : Fin 3 → ℝ) (frame : Fin 2 → Fin 3 → ℝ)
    (hunit : normal ⬝ᵥ normal = 1) (hflat : ∀ j, normal ⬝ᵥ frame j = 0)
    (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0) :
    (frameMatrix normal frame).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (frameMatrix_transpose_mul_self normal frame hunit hflat horthonormal)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [sq]
  exact h

/-! ## 2. The bracket transport -/

/-- The two-by-two frame determinant of two vectors. -/
def planeFrameDet (frame : Fin 2 → Fin 3 → ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  (frame 0 ⬝ᵥ u) * (frame 1 ⬝ᵥ v) - (frame 1 ⬝ᵥ u) * (frame 0 ⬝ᵥ v)

/-- **THE BRACKET THROUGH THE FRAME.**  The bracket of the pole with two vectors,
times the frame determinant, is the normal reading of the pole times the
two-by-two frame determinant of the two vectors. -/
theorem tripleBracket_mul_det_frameMatrix (normal : Fin 3 → ℝ) (frame : Fin 2 → Fin 3 → ℝ)
    (pole u v : Fin 3 → ℝ) (hpoleFlat : ∀ j, frame j ⬝ᵥ pole = 0) :
    tripleBracket pole u v * (frameMatrix normal frame).det
      = (normal ⬝ᵥ pole) * planeFrameDet frame u v := by
  have h := tripleBracket_transpose_mulVec (frameMatrix normal frame) pole u v
  rw [frameMatrix_transpose_mulVec, frameMatrix_transpose_mulVec, frameMatrix_transpose_mulVec,
    hpoleFlat 0, hpoleFlat 1] at h
  rw [← h, planeFrameDet]
  simp [tripleBracket, Matrix.det_fin_three]
  ring

/-- **THE SQUARED BRACKET IS THE LEVERAGE TIMES THE SQUARED FRAME DETERMINANT.** -/
theorem sq_tripleBracket_eq_sq_normalReading_mul_sq_planeFrameDet (normal : Fin 3 → ℝ)
    (frame : Fin 2 → Fin 3 → ℝ) (pole u v : Fin 3 → ℝ)
    (hunit : normal ⬝ᵥ normal = 1) (hflat : ∀ j, normal ⬝ᵥ frame j = 0)
    (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0)
    (hpoleFlat : ∀ j, frame j ⬝ᵥ pole = 0) :
    tripleBracket pole u v ^ 2 = (normal ⬝ᵥ pole) ^ 2 * planeFrameDet frame u v ^ 2 := by
  have h := tripleBracket_mul_det_frameMatrix normal frame pole u v hpoleFlat
  have hdet := sq_det_frameMatrix normal frame hunit hflat horthonormal
  have hsq : (tripleBracket pole u v * (frameMatrix normal frame).det) ^ 2
      = ((normal ⬝ᵥ pole) * planeFrameDet frame u v) ^ 2 := by rw [h]
  rw [mul_pow, hdet, mul_one, mul_pow] at hsq
  exact hsq

/-! ## 3. The dictionary at a pole -/

/-- The pair bracket of the planar design is the frame determinant scaled by `1 - t_e`. -/
theorem pairBracket_polarPlanarDesignAt (D : WeightedDesign (m + 1) 3) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (a b : Fin m) :
    pairBracket (polarPlanarDesignAt D hlong) a b
      = (1 - D.weight pole)
        * planeFrameDet (poleFrame D pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) := by
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hsq : Real.sqrt (1 - D.weight pole) ^ 2 = 1 - D.weight pole := Real.sq_sqrt hslack.le
  simp only [pairBracket, polarPlanarDesignAt, polarPlanarDesign, planeFrameDet,
    dotProduct_comm (D.atom (pole.succAbove a)), dotProduct_comm (D.atom (pole.succAbove b))]
  linear_combination ((poleFrame D pole 0 ⬝ᵥ D.atom (pole.succAbove a))
      * (poleFrame D pole 1 ⬝ᵥ D.atom (pole.succAbove b))
    - (poleFrame D pole 1 ⬝ᵥ D.atom (pole.succAbove a))
      * (poleFrame D pole 0 ⬝ᵥ D.atom (pole.succAbove b))) * hsq

/-- The unit normal reads the pole as the square root of its leverage. -/
theorem sq_poleUnitNormal_dotProduct (D : WeightedDesign (m + 1) 3) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) :
    (poleUnitNormal D pole ⬝ᵥ D.atom pole) ^ 2 = leverageOf (D.atom pole) := by
  have hpos : 0 < D.atom pole ⬝ᵥ D.atom pole := by linarith
  have hroot : Real.sqrt (D.atom pole ⬝ᵥ D.atom pole) ^ 2 = D.atom pole ⬝ᵥ D.atom pole :=
    Real.sq_sqrt hpos.le
  have hrootPos : 0 < Real.sqrt (D.atom pole ⬝ᵥ D.atom pole) := Real.sqrt_pos.mpr hpos
  rw [poleUnitNormal, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, hroot,
    dotProduct_self_eq_leverage]
  field_simp

/-- **COPLANAR WITH THE POLE MEANS PARALLEL IN THE PLANE.** -/
theorem mem_parallelClass_polarPlanarDesignAt_iff (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (a b : Fin m) :
    b ∈ rankTwoParallelClass (polarPlanarDesignAt D hlong) a
      ↔ tripleBracket (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) = 0 := by
  rw [mem_parallelClass_iff, pairBracket_polarPlanarDesignAt]
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hpoleFlat' : ∀ j, poleFrame D pole j ⬝ᵥ D.atom pole = 0 := fun j => by
    rw [dotProduct_comm]; exact poleFrame_flat D hlong j
  have hbr := sq_tripleBracket_eq_sq_normalReading_mul_sq_planeFrameDet (poleUnitNormal D pole)
    (poleFrame D pole) (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b))
    (poleUnitNormal_unit D hlong)
    (fun j => by
      rw [dotProduct_comm]
      exact householderFrame_dotProduct_normal (rank := 3) (by norm_num)
        (poleUnitNormal_unit D hlong) j)
    (poleFrame_orthonormal D pole) hpoleFlat'
  rw [sq_poleUnitNormal_dotProduct D hlong] at hbr
  have hlpos : 0 < leverageOf (D.atom pole) := by
    rw [← dotProduct_self_eq_leverage]; linarith
  constructor
  · intro hzero
    have hdet : planeFrameDet (poleFrame D pole) (D.atom (pole.succAbove a))
        (D.atom (pole.succAbove b)) = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · linarith
      · exact h
    rw [hdet] at hbr
    have hsq0 : tripleBracket (D.atom pole) (D.atom (pole.succAbove a))
        (D.atom (pole.succAbove b)) ^ 2 = 0 := by
      rw [hbr]; ring
    exact pow_eq_zero_iff two_ne_zero |>.mp hsq0
  · intro hzero
    rw [hzero] at hbr
    have h0 : leverageOf (D.atom pole) * planeFrameDet (poleFrame D pole)
        (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) ^ 2 = 0 := by
      rw [← hbr]; ring
    have hdet2 : planeFrameDet (poleFrame D pole) (D.atom (pole.succAbove a))
        (D.atom (pole.succAbove b)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · exact h
    rw [pow_eq_zero_iff two_ne_zero |>.mp hdet2, mul_zero]

/-! ## 4. The structure of the tie branch -/

/-- **THE TIE BRANCH AT A POLE, READ IN THE DESIGN.**  Exactly three classes,
each coplanar with the pole, and the class weight law at every atom. -/
theorem polarPlanarDesignAt_isTie_structure (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (hm : 2 ≤ m)
    (htie : IsTie (polarPlanarDesignAt D hlong)) :
    (parallelClasses (polarPlanarDesignAt D hlong)).card = 3
      ∧ (∀ a b : Fin m, b ∈ rankTwoParallelClass (polarPlanarDesignAt D hlong) a →
          tripleBracket (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) = 0)
      ∧ ∀ a : Fin m,
          2 * crossNormSq (D.atom (pole.succAbove a)) (D.atom pole)
              * ((1 - D.weight pole)
                * classWeight (polarPlanarDesignAt D hlong)
                    (rankTwoParallelClass (polarPlanarDesignAt D hlong) a))
            = leverageOf (D.atom pole)
              * (1 + classWeight (polarPlanarDesignAt D hlong)
                    (rankTwoParallelClass (polarPlanarDesignAt D hlong) a)) := by
  refine ⟨(card_parallelClasses_eq_three_and_classDefect_eq_zero _ hm htie).1,
    fun a b hmem => (mem_parallelClass_polarPlanarDesignAt_iff D hlong a b).mp hmem,
    fun a => ?_⟩
  have hlaw := leverage_mul_classWeight_of_isTie_rankTwo _ hm htie a
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hsq : Real.sqrt (1 - D.weight pole) ^ 2 = 1 - D.weight pole := Real.sq_sqrt hslack.le
  have hlev : leverageOf ((polarPlanarDesignAt D hlong).atom a)
      = (1 - D.weight pole)
        * ((D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 0) ^ 2
          + (D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 1) ^ 2) := by
    simp only [polarPlanarDesignAt, polarPlanarDesign, leverageOf, Fin.sum_univ_two]
    linear_combination ((D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 0) ^ 2
      + (D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 1) ^ 2) * hsq
  have hcross := sum_sq_frame_reading_mul_leverage_eq_crossNormSq (poleFrame D pole)
    (D.atom pole) (poleFrame_orthonormal D pole) (poleFrame_flat D hlong)
    (poleFrame_span D hlong) (D.atom (pole.succAbove a))
  rw [dotProduct_self_eq_leverage] at hcross
  rw [hlev] at hlaw
  set W := classWeight (polarPlanarDesignAt D hlong)
    (rankTwoParallelClass (polarPlanarDesignAt D hlong) a)
  set S := (D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 0) ^ 2
    + (D.atom (pole.succAbove a) ⬝ᵥ poleFrame D pole 1) ^ 2
  -- hlaw : 2 * ((1 - t) * S) * W = 1 + W ; hcross : l * S = crossNormSq
  linear_combination (2 * (1 - D.weight pole) * W) * hcross.symm
    + leverageOf (D.atom pole) * hlaw

/-- **A TIE-BRANCH POLE LIES ON A COPLANAR TRIPLE.**  Five atoms in three
classes force a class of size at least two. -/
theorem exists_coplanar_of_polarPlanarDesignAt_isTie (D : WeightedDesign 6 3)
    {pole : Fin 6} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htie : IsTie (polarPlanarDesignAt D hlong)) :
    ∃ a b : Fin 5, a ≠ b
      ∧ tripleBracket (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) = 0 := by
  classical
  obtain ⟨hcard, -, -⟩ := polarPlanarDesignAt_isTie_structure D hlong (by norm_num) htie
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin 5)),
      rankTwoParallelClass (polarPlanarDesignAt D hlong) a
        ∈ parallelClasses (polarPlanarDesignAt D hlong) :=
    fun a _ => parallelClass_mem_parallelClasses _ a
  have hlt : (parallelClasses (polarPlanarDesignAt D hlong)).card
      < (Finset.univ : Finset (Fin 5)).card := by
    rw [hcard, Finset.card_univ, Fintype.card_fin]; norm_num
  obtain ⟨a, -, b, -, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  refine ⟨a, b, hab, ?_⟩
  have hmem : b ∈ rankTwoParallelClass (polarPlanarDesignAt D hlong) a := by
    rw [heq]; exact self_mem_parallelClass _ b
  exact (mem_parallelClass_polarPlanarDesignAt_iff D hlong a b).mp hmem

/-- **A POLE ON NO COPLANAR TRIPLE HAS A STRICT PLANAR PAIR.** -/
theorem exists_posDef_pair_of_polarPlanarDesignAt_of_noCoplanar (D : WeightedDesign 6 3)
    {pole : Fin 6} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (hfree : ∀ a b : Fin 5, a ≠ b →
      tripleBracket (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) ≠ 0) :
    ∃ C : Finset (Fin 5), C.card = 2 ∧ (subsetSum (polarPlanarDesignAt D hlong) C - 1).PosDef := by
  rcases polarPlanarDesignAt_isTie_or_exists_posDef D hlong with htie | hstrict
  · obtain ⟨a, b, hab, hzero⟩ := exists_coplanar_of_polarPlanarDesignAt_isTie D hlong htie
    exact absurd hzero (hfree a b hab)
  · exact hstrict

end Gtz
