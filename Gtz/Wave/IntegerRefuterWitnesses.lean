import Gtz.Wave.AtomBlockedDefect
import Gtz.Wave.ChargeDeflationBridge
import Gtz.Wave.VolumeFloorSizeSix
import Gtz.Wave.SignFreeTripleGate
import Gtz.Wave.HeavyPivotFoil
import Gtz.Quantitative.SectorMagnitudes
import Gtz.Design.TripleGramSylvester

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The two integer refuters of the sector program as kernel witnesses

The sector program of 2026-09-12 produced two exact refuters and landed neither.  Each one is
six integer directions in `Z^3`.  The weights that make the directions a tight frame are the
unique rational solution of six linear equations.  This module lands both as `WeightedDesign`
objects, and it lands their square-root frames in the atom vocabulary of the pivot residue.

## The square-root frame

An integer direction family `h` with rational weights `w` and `sum w_c h_c h_c^T = I` gives the
atom frame `a_c = sqrt(w_c) h_c`.  Every quantity of the pivot residue at that frame is a
polynomial of even degree in the square roots.  Layer 0 states the dictionary once, for any
family: the shifted diagonal, the pivot minor, the square of the deflated cross entry and the
charge sign of the frame are rational expressions in `w`, in the scales and in the integer
Gram of `h`.  The frame law of the square-root frame is the weighted Parseval identity of the
directions, and that identity is one `ring` call at each refuter.

The design form uses the same dictionary with one constant weight.  With `S = sum w_c` the
design atoms are `g_c = sqrt(S) h_c` and the design weights are `t_c = w_c / S`.  The
leverage of `g_c` is `S |h_c|^2`, and a pairing is `S` times an integer.

## The class-185 refuter

Directions `(11,132,24)`, `(-42,300,29)`, `(-225,2,18)`, `(0,-32,0)`, `(13,5,-34)` and
`(-209,-6,-217)`.  The weight total is `S = 749912986704518043 / 835287298543677340672`.

* The link word is `185` at base `0`, so the design lies in the class of the representative
  `185`, and all fifteen pairings are nonzero.
* The design is BLOCKED at mass one: `3 s_c <= 2 + t_c` at every atom.
* Atom `3` is light, with leverage `749912986704518043 / 815710252484059903`, below one.
* Exactly two of the twenty triples dominate, `{0, 2, 5}` and `{1, 2, 5}`, and each one
  dominates strictly.  Each one is COHERENT.
* At pivot `2` the pair `{1, 5}` extends, and at pivot `5` the pair `{0, 2}` extends.  The
  charge sign of each of the two pairs is negative, so each pair is obtuse in the gauge of its
  pivot.

So the design is a blocked datum at mass one whose only dominators are coherent.  A dominator
family named by the sector alone fails inside the blocked stratum at this point.

## The class-21 refuter

Directions `(-8,-55,77)`, `(9,-12,3)`, `(-10,0,5)`, `(9,4,4)`, `(-5,68,49)` and
`(-17,-19,-35)`.  The weight total is `S = 1394370957568 / 125407351945575`.

* The link word is `21` at base `0`.  The design is all-heavy and no pairing vanishes.
* The spike budget fires at atom `0`, whose share is `134409622680 / 185788669549`.  The
  budget value `3 s_0 - 2 - t_0` is `10566206784397200439639 / 64764581266080963174208`.
* The three dominators are `{0, 1, 5}`, `{0, 2, 5}` and `{0, 4, 5}`.  Every one is coherent,
  and every one contains the edge `{0, 5}`, through which all four triangles are coherent.
* At pivot `0` the pairs `{1, 5}` and `{2, 5}` extend and are obtuse, and the pair `{4, 5}`
  extends and is acute.  At pivot `5` the pair `{0, 4}` extends and is obtuse.

So the rule "some dominator avoids every fully coherent pair" fails at this design, because
every dominator contains the fully coherent edge `{0, 5}`.

## What is landed

* `Gtz.sqrtFrame` and its dictionary, layer 0.
* `Gtz.not_dominates_of_leverage_lt_one` — the light-atom refutation of domination.  The
  determinant refutation is the tree's `Gtz.not_dominates_of_tripleGapDet_neg`.
* `Gtz.class185Design`, `Gtz.class185Frame` and their laws, layer 1.
* `Gtz.class21Design`, `Gtz.class21Frame` and their laws, layer 2.

## What is NOT claimed

The scale total of each square-root frame is exactly one, so neither frame satisfies the
hypothesis `sum scale < 1` of `Gtz.AtomPivotPairClosed`.  The conclusions of that residue
hold at each frame, and this module proves them as such.  No statement here is a theorem about
the residue itself.
-/

namespace Gtz

open Matrix

/- Mathlib stops its `Matrix.cons_val_*` family at four, and the `Matrix.cons_val` simproc
is not in the simp set of `norm_num`.  The numeric proofs of this module read six-entry
tables at index five, through the tree's `Gtz.foilCons6_5`. -/
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  foilCons6_5

/-! ## Layer 0 — the square-root frame -/

/-- The SQUARE-ROOT FRAME of a direction family under a weight family: each direction, scaled
by the square root of its own weight. -/
noncomputable def sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) : Fin slotCount → (Fin rank → ℝ) :=
  fun slot => Real.sqrt (weight slot) • ray slot

/-- A reading of the square-root frame against a probe. -/
theorem sqrtFrame_dotProduct {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (slot : Fin slotCount) (probe : Fin rank → ℝ) :
    sqrtFrame weight ray slot ⬝ᵥ probe = Real.sqrt (weight slot) * (ray slot ⬝ᵥ probe) := by
  simp only [sqrtFrame, smul_dotProduct, smul_eq_mul]

/-- The pairing of two slots of the square-root frame. -/
theorem sqrtFrame_dotProduct_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (slotOne slotTwo : Fin slotCount) :
    sqrtFrame weight ray slotOne ⬝ᵥ sqrtFrame weight ray slotTwo
      = Real.sqrt (weight slotOne) * Real.sqrt (weight slotTwo)
        * (ray slotOne ⬝ᵥ ray slotTwo) := by
  simp only [sqrtFrame, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The leverage of a slot of the square-root frame is its weight against the leverage of
the direction. -/
theorem leverageOf_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (slot : Fin slotCount) (hweight : 0 ≤ weight slot) :
    leverageOf (sqrtFrame weight ray slot) = weight slot * leverageOf (ray slot) := by
  rw [sqrtFrame, leverageOf_smul, Real.sq_sqrt hweight]

/-- The atom of a slot of the square-root frame is its weight against the atom of the
direction. -/
theorem atomMatrix_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (slot : Fin slotCount) (hweight : 0 ≤ weight slot) :
    atomMatrix (sqrtFrame weight ray slot) = weight slot • atomMatrix (ray slot) := by
  rw [sqrtFrame, atomMatrix_smul, Real.sq_sqrt hweight]

/-- The Gram of the square-root frame. -/
theorem atomGram_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (slotOne slotTwo : Fin slotCount) :
    atomGram (sqrtFrame weight ray) slotOne slotTwo
      = Real.sqrt (weight slotOne) * Real.sqrt (weight slotTwo)
        * (ray slotOne ⬝ᵥ ray slotTwo) :=
  sqrtFrame_dotProduct_sqrtFrame weight ray slotOne slotTwo

/-- The diagonal of the Gram of the square-root frame is rational in the weight. -/
theorem atomGram_sqrtFrame_self {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (slot : Fin slotCount) (hweight : 0 ≤ weight slot) :
    atomGram (sqrtFrame weight ray) slot slot = weight slot * (ray slot ⬝ᵥ ray slot) := by
  rw [atomGram_sqrtFrame, Real.mul_self_sqrt hweight]

/-- The shifted diagonal of the square-root frame. -/
theorem atomShiftedDiag_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ) (slot : Fin slotCount)
    (hweight : 0 ≤ weight slot) :
    atomShiftedDiag (sqrtFrame weight ray) scale slot
      = weight slot * (ray slot ⬝ᵥ ray slot) - scale slot := by
  rw [atomShiftedDiag, atomGram_sqrtFrame_self weight ray slot hweight]

/-- **THE PIVOT MINOR OF THE SQUARE-ROOT FRAME IS RATIONAL.**  Every square root enters the
minor with an even degree. -/
theorem atomPairMinor_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot slot : Fin slotCount) (hpivot : 0 ≤ weight pivot) (hslot : 0 ≤ weight slot) :
    atomPairMinor (sqrtFrame weight ray) scale pivot slot
      = (weight pivot * (ray pivot ⬝ᵥ ray pivot) - scale pivot)
          * (weight slot * (ray slot ⬝ᵥ ray slot) - scale slot)
        - weight pivot * weight slot * (ray pivot ⬝ᵥ ray slot) ^ 2 := by
  rw [atomPairMinor, atomShiftedDiag_sqrtFrame weight ray scale pivot hpivot,
    atomShiftedDiag_sqrtFrame weight ray scale slot hslot, atomGram_sqrtFrame, mul_pow, mul_pow,
    Real.sq_sqrt hpivot, Real.sq_sqrt hslot]

/-- **THE DEFLATED CROSS ENTRY OF THE SQUARE-ROOT FRAME.**  It carries the two square roots
of the pair as a common factor against a rational expression. -/
theorem atomPivotCross_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot slotOne slotTwo : Fin slotCount) (hpivot : 0 ≤ weight pivot) :
    atomPivotCross (sqrtFrame weight ray) scale pivot slotOne slotTwo
      = Real.sqrt (weight slotOne) * Real.sqrt (weight slotTwo)
        * ((weight pivot * (ray pivot ⬝ᵥ ray pivot) - scale pivot) * (ray slotOne ⬝ᵥ ray slotTwo)
          - weight pivot * (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)) := by
  have hroot : Real.sqrt (weight pivot) * Real.sqrt (weight pivot) = weight pivot :=
    Real.mul_self_sqrt hpivot
  simp only [atomPivotCross, atomShiftedDiag_sqrtFrame weight ray scale pivot hpivot,
    atomGram_sqrtFrame]
  linear_combination (-(Real.sqrt (weight slotOne) * Real.sqrt (weight slotTwo)
    * (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo))) * hroot

/-- **THE SQUARE OF THE DEFLATED CROSS ENTRY IS RATIONAL.** -/
theorem sq_atomPivotCross_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot slotOne slotTwo : Fin slotCount) (hpivot : 0 ≤ weight pivot)
    (hone : 0 ≤ weight slotOne) (htwo : 0 ≤ weight slotTwo) :
    atomPivotCross (sqrtFrame weight ray) scale pivot slotOne slotTwo ^ 2
      = weight slotOne * weight slotTwo
        * ((weight pivot * (ray pivot ⬝ᵥ ray pivot) - scale pivot) * (ray slotOne ⬝ᵥ ray slotTwo)
          - weight pivot * (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)) ^ 2 := by
  rw [atomPivotCross_sqrtFrame weight ray scale pivot slotOne slotTwo hpivot, mul_pow, mul_pow,
    Real.sq_sqrt hone, Real.sq_sqrt htwo]

/-- **THE CHARGE SIGN OF THE SQUARE-ROOT FRAME IS RATIONAL.**  Its sign is the sign of the
integer `H_pc H_pd (H_pp H_cd - H_pc H_pd)`, because the weights are positive. -/
theorem atomChargeSign_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (pivot slotOne slotTwo : Fin slotCount)
    (hpivot : 0 ≤ weight pivot) (hone : 0 ≤ weight slotOne) (htwo : 0 ≤ weight slotTwo) :
    atomChargeSign (sqrtFrame weight ray) pivot slotOne slotTwo
      = weight pivot ^ 2 * (weight slotOne * weight slotTwo)
        * ((ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)
          * ((ray pivot ⬝ᵥ ray pivot) * (ray slotOne ⬝ᵥ ray slotTwo)
            - (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo))) := by
  have hrootPivot : Real.sqrt (weight pivot) * Real.sqrt (weight pivot) = weight pivot :=
    Real.mul_self_sqrt hpivot
  have hrootOne : Real.sqrt (weight slotOne) * Real.sqrt (weight slotOne) = weight slotOne :=
    Real.mul_self_sqrt hone
  have hrootTwo : Real.sqrt (weight slotTwo) * Real.sqrt (weight slotTwo) = weight slotTwo :=
    Real.mul_self_sqrt htwo
  rw [atomChargeSign_eq_chargeProduct_mul_pivotGap]
  simp only [atomGram_sqrtFrame]
  linear_combination
    ((Real.sqrt (weight pivot) * Real.sqrt (weight pivot) + weight pivot)
        * (Real.sqrt (weight slotOne) * Real.sqrt (weight slotOne))
        * (Real.sqrt (weight slotTwo) * Real.sqrt (weight slotTwo))
        * ((ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)
          * ((ray pivot ⬝ᵥ ray pivot) * (ray slotOne ⬝ᵥ ray slotTwo)
            - (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)))) * hrootPivot
    + (weight pivot ^ 2 * (Real.sqrt (weight slotTwo) * Real.sqrt (weight slotTwo))
        * ((ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)
          * ((ray pivot ⬝ᵥ ray pivot) * (ray slotOne ⬝ᵥ ray slotTwo)
            - (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)))) * hrootOne
    + (weight pivot ^ 2 * weight slotOne
        * ((ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)
          * ((ray pivot ⬝ᵥ ray pivot) * (ray slotOne ⬝ᵥ ray slotTwo)
            - (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)))) * hrootTwo

/-- **THE FRAME LAW OF THE SQUARE-ROOT FRAME.**  The weighted Parseval identity of the
directions is the frame law of the frame. -/
theorem sqrtFrame_frame_of_parseval {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (hweight : ∀ slot, 0 ≤ weight slot)
    (hparseval : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, weight slot * ((ray slot ⬝ᵥ probe) * (ray slot ⬝ᵥ direction)))
        = probe ⬝ᵥ direction) :
    ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (sqrtFrame weight ray slot ⬝ᵥ probe) * (sqrtFrame weight ray slot ⬝ᵥ direction))
        = probe ⬝ᵥ direction := by
  intro probe direction
  rw [← hparseval probe direction]
  refine Finset.sum_congr rfl fun slot _ => ?_
  rw [sqrtFrame_dotProduct, sqrtFrame_dotProduct]
  have hroot := Real.mul_self_sqrt (hweight slot)
  linear_combination ((ray slot ⬝ᵥ probe) * (ray slot ⬝ᵥ direction)) * hroot

/-- A light atom refutes domination of every triple through it.  The determinant reading is
the tree's `Gtz.not_dominates_of_tripleGapDet_neg`. -/
theorem not_dominates_of_leverage_lt_one {m : ℕ} (D : WeightedDesign m 3) (x y z : Fin m)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hlight : leverageOf (D.atom x) < 1) :
    ¬ Dominates D ({x, y, z} : Finset (Fin m)) :=
  fun hdom =>
    absurd (one_le_leverage_of_dominates_triple D x y z hxy hxz hyz hdom) (not_le.mpr hlight)

/-! ## Layer 1 — the class-185 refuter -/

/-- The six integer directions of the class-185 refuter. -/
noncomputable def class185Ray : Fin 6 → (Fin 3 → ℝ) :=
  ![![11, 132, 24], ![-42, 300, 29], ![-225, 2, 18], ![0, -32, 0], ![13, 5, -34],
    ![-209, -6, -217]]

/-- The frame weights of the class-185 refuter: the unique solution of the six linear
equations `sum w_c h_c h_c^T = I`. -/
noncomputable def class185Weight : Fin 6 → ℝ :=
  ![11902673941639 / 815710252484059903, 4001150225257 / 815710252484059903,
    9640565642322 / 815710252484059903, 236212735958756251 / 835287298543677340672,
    470630288787492 / 815710252484059903, 5485722522198 / 815710252484059903]

/-- The total of the class-185 frame weights. -/
noncomputable def class185Total : ℝ := 749912986704518043 / 835287298543677340672

/-- The design weights of the class-185 refuter: the frame weights over their total. -/
noncomputable def class185Scale : Fin 6 → ℝ :=
  ![12188338116238336 / 749912986704518043, 4097177830663168 / 749912986704518043,
    3290646405912576 / 249970995568172681, 236212735958756251 / 749912986704518043,
    160641805239463936 / 249970995568172681, 1872459954243584 / 249970995568172681]

/-- The fifteen pairing signs of the class-185 refuter, `true` where the integer pairing
is negative. -/
def class185Neg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, true, true, true, true],
    ![false, false, false, true, true, false],
    ![true, false, false, true, true, false],
    ![true, true, true, false, true, false],
    ![true, true, true, true, false, false],
    ![true, false, false, false, false, false]]

/-- Every class-185 frame weight is positive. -/
theorem class185Weight_pos : ∀ slot, 0 < class185Weight slot := by
  intro slot
  fin_cases slot <;> norm_num [class185Weight]

/-- The class-185 frame weights are nonnegative. -/
theorem class185Weight_nonneg : ∀ slot, 0 ≤ class185Weight slot :=
  fun slot => (class185Weight_pos slot).le

/-- The class-185 weight total is positive. -/
theorem class185Total_pos : 0 < class185Total := by
  norm_num [class185Total]

/-- The class-185 frame weights add up to their total. -/
theorem class185Weight_sum : (∑ slot, class185Weight slot) = class185Total := by
  simp [class185Weight, class185Total, Fin.sum_univ_six]
  norm_num

/-- Each class-185 design weight is the frame weight over the total. -/
theorem class185Scale_eq (slot : Fin 6) :
    class185Scale slot = class185Weight slot / class185Total := by
  fin_cases slot <;> norm_num [class185Scale, class185Weight, class185Total]

/-- Every class-185 design weight is positive. -/
theorem class185Scale_pos : ∀ slot, 0 < class185Scale slot := by
  intro slot
  fin_cases slot <;> norm_num [class185Scale]

/-- The class-185 design weights add up to one: the datum sits at mass one. -/
theorem class185Scale_sum : (∑ slot, class185Scale slot) = 1 := by
  simp [class185Scale, Fin.sum_univ_six]
  norm_num

/-- **THE FRAME IDENTITY OF THE CLASS-185 REFUTER**, in matrix form. -/
theorem class185_parseval :
    (∑ slot, class185Weight slot • atomMatrix (class185Ray slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class185Ray, class185Weight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE FRAME IDENTITY OF THE CLASS-185 REFUTER**, in bilinear form. -/
theorem class185_bilinear : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, class185Weight slot * ((class185Ray slot ⬝ᵥ probe) * (class185Ray slot ⬝ᵥ direction)))
      = probe ⬝ᵥ direction := by
  intro probe direction
  simp only [class185Weight, class185Ray, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons, Fin.isValue]
  ring

/-- **THE CLASS-185 REFUTER AS A WEIGHTED DESIGN.**  The atoms are the directions scaled by
the square root of the weight total, and the weights are the frame weights over that total. -/
noncomputable def class185Design : WeightedDesign 6 3 where
  atom := sqrtFrame (fun _ => class185Total) class185Ray
  weight := class185Scale
  weight_pos := class185Scale_pos
  weight_sum_one := class185Scale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame (fun _ => class185Total) class185Ray slot)
        = class185Total • atomMatrix (class185Ray slot) :=
      fun slot => atomMatrix_sqrtFrame (fun _ => class185Total) class185Ray slot
        class185Total_pos.le
    have hcancel : ∀ slot, class185Weight slot / class185Total * class185Total
        = class185Weight slot :=
      fun slot => div_mul_cancel₀ _ class185Total_pos.ne'
    simp only [hatom, smul_smul, class185Scale_eq, hcancel]
    exact class185_parseval

/-- The atoms of the class-185 design. -/
theorem class185Design_atom (slot : Fin 6) :
    class185Design.atom slot = Real.sqrt class185Total • class185Ray slot := rfl

/-- The weights of the class-185 design. -/
theorem class185Design_weight (slot : Fin 6) : class185Design.weight slot = class185Scale slot :=
  rfl

/-- The leverage of a class-185 atom is the weight total against the integer leverage. -/
theorem class185Design_leverage (slot : Fin 6) :
    leverageOf (class185Design.atom slot) = class185Total * leverageOf (class185Ray slot) :=
  leverageOf_sqrtFrame (fun _ => class185Total) class185Ray slot class185Total_pos.le

/-- A pairing of two class-185 atoms is the weight total against the integer pairing. -/
theorem class185Design_dot (slotOne slotTwo : Fin 6) :
    class185Design.atom slotOne ⬝ᵥ class185Design.atom slotTwo
      = class185Total * (class185Ray slotOne ⬝ᵥ class185Ray slotTwo) := by
  show sqrtFrame (fun _ => class185Total) class185Ray slotOne
    ⬝ᵥ sqrtFrame (fun _ => class185Total) class185Ray slotTwo = _
  rw [sqrtFrame_dotProduct_sqrtFrame, Real.mul_self_sqrt class185Total_pos.le]

/-- The atom pairing of the class-185 design, in the vocabulary of the sector. -/
theorem class185Design_atomPairing (slotOne slotTwo : Fin 6) :
    atomPairing class185Design slotOne slotTwo
      = class185Total * (class185Ray slotOne ⬝ᵥ class185Ray slotTwo) :=
  class185Design_dot slotOne slotTwo

/-- The share of a class-185 atom is its frame weight against its integer leverage. -/
theorem class185Design_atomShare (slot : Fin 6) :
    atomShare class185Design slot = class185Weight slot * leverageOf (class185Ray slot) := by
  rw [atomShare, class185Design_leverage, class185Design_weight, class185Scale_eq,
    div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ class185Total_pos.ne']

/-- **THE CLASS-185 DESIGN IS BLOCKED AT MASS ONE.**  Every atom has `3 s_c <= 2 + t_c`. -/
theorem class185Design_blocked (slot : Fin 6) :
    3 * atomShare class185Design slot ≤ 2 + class185Design.weight slot := by
  rw [class185Design_atomShare, class185Design_weight]
  fin_cases slot <;>
    norm_num [class185Weight, class185Scale, class185Ray, leverageOf, Fin.sum_univ_three]

/-- The leverage of the third class-185 atom is `749912986704518043 / 815710252484059903`. -/
theorem class185Design_leverage_three :
    leverageOf (class185Design.atom 3) = 749912986704518043 / 815710252484059903 := by
  rw [class185Design_leverage]
  norm_num [class185Total, class185Ray, leverageOf, Fin.sum_univ_three]

/-- **ATOM `3` OF THE CLASS-185 DESIGN IS LIGHT.** -/
theorem class185Design_light_three : leverageOf (class185Design.atom 3) < 1 := by
  rw [class185Design_leverage_three]
  norm_num

/-- The class-185 design is not all-heavy. -/
theorem class185Design_not_allHeavy : ¬ AllHeavy class185Design :=
  fun hheavy => absurd (hheavy 3) (not_lt.mpr class185Design_light_three.le)

/-- The fifteen edge signs of the class-185 design read the integer pairing table. -/
theorem class185Design_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class185Design slotOne slotTwo = if class185Neg slotOne slotTwo then -1 else 1 := by
  rw [edgeSign, class185Design_atomPairing]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    norm_num [class185Total, class185Ray, class185Neg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE CLASS-185 DESIGN IS `185`.** -/
theorem class185Design_linkWordOf : linkWordOf class185Design = 185 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class185Design class185Neg class185Design_edgeSign]
  decide

/-- No pairing of the class-185 design vanishes. -/
theorem class185Design_atomPairing_ne_zero (slotOne slotTwo : Fin 6) (hne : slotOne ≠ slotTwo) :
    atomPairing class185Design slotOne slotTwo ≠ 0 := by
  rw [class185Design_atomPairing]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class185Total, class185Ray, dotProduct, Fin.sum_univ_three]

/-- The link word of the class-185 design survives every proved sign lever. -/
theorem class185Design_linkWordOf_mem_residualSectors :
    linkWordOf class185Design ∈ residualSectors :=
  linkWordOf_mem_residualSectors class185Design class185Design_atomPairing_ne_zero

/-- The triple `{0, 2, 5}` of the class-185 design dominates strictly. -/
theorem class185Design_posDef_025 : (subsetSum class185Design {0, 2, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class185Design 0 2 5 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class185Design_leverage]
    norm_num [class185Total, class185Ray, leverageOf, Fin.sum_univ_three]
  · rw [pairGapMinor, class185Design_leverage, class185Design_leverage, class185Design_dot]
    norm_num [class185Total, class185Ray, leverageOf, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [class185Design_leverage, class185Design_dot]
    norm_num [class185Total, class185Ray, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{1, 2, 5}` of the class-185 design dominates strictly. -/
theorem class185Design_posDef_125 : (subsetSum class185Design {1, 2, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class185Design 1 2 5 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class185Design_leverage]
    norm_num [class185Total, class185Ray, leverageOf, Fin.sum_univ_three]
  · rw [pairGapMinor, class185Design_leverage, class185Design_leverage, class185Design_dot]
    norm_num [class185Total, class185Ray, leverageOf, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [class185Design_leverage, class185Design_dot]
    norm_num [class185Total, class185Ray, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 2, 5}` of the class-185 design dominates. -/
theorem class185Design_dominates_025 : Dominates class185Design {0, 2, 5} :=
  class185Design_posDef_025.posSemidef

/-- The triple `{1, 2, 5}` of the class-185 design dominates. -/
theorem class185Design_dominates_125 : Dominates class185Design {1, 2, 5} :=
  class185Design_posDef_125.posSemidef

/-- The triple `{0, 1, 3}` of the class-185 design does not dominate, because atom `3` is
light.  Its gap determinant is positive, so this is the one triple that the determinant
alone does not refute. -/
theorem class185Design_not_dominates_013 : ¬ Dominates class185Design {0, 1, 3} := by
  have hset : ({0, 1, 3} : Finset (Fin 6)) = {3, 0, 1} := by decide
  rw [hset]
  exact not_dominates_of_leverage_lt_one class185Design 3 0 1 (by decide) (by decide) (by decide)
    class185Design_light_three

/-- **THE TWO DOMINATORS OF THE CLASS-185 DESIGN.**  Of the twenty triples exactly `{0, 2, 5}`
and `{1, 2, 5}` dominate.  Seventeen of the others have a negative gap determinant, and the
last one holds the light atom. -/
theorem class185Design_dominates_iff (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third) :
    Dominates class185Design {first, second, third}
      ↔ (first = 0 ∧ second = 2 ∧ third = 5) ∨ (first = 1 ∧ second = 2 ∧ third = 5) := by
  fin_cases first <;> fin_cases second <;> fin_cases third <;>
    first
      | exact absurd hfirstSecond (by decide)
      | exact absurd hsecondThird (by decide)
      | exact iff_of_true class185Design_dominates_025 (by decide)
      | exact iff_of_true class185Design_dominates_125 (by decide)
      | exact iff_of_false class185Design_not_dominates_013 (by decide)
      | exact iff_of_false (not_dominates_of_tripleGapDet_neg class185Design _ _ _ (by decide)
          (by decide) (by decide) (by
            rw [tripleGapDet]
            simp only [class185Design_leverage, class185Design_dot]
            norm_num [class185Total, class185Ray, leverageOf, dotProduct, Fin.sum_univ_three]))
          (by decide)

/-- The dominator `{0, 2, 5}` of the class-185 design is coherent. -/
theorem class185Design_tripleParity_025 : tripleParity class185Design 0 2 5 = 1 := by
  simp only [tripleParity, class185Design_edgeSign]
  norm_num [class185Neg]

/-- The dominator `{1, 2, 5}` of the class-185 design is coherent. -/
theorem class185Design_tripleParity_125 : tripleParity class185Design 1 2 5 = 1 := by
  simp only [tripleParity, class185Design_edgeSign]
  norm_num [class185Neg]

/-- **EVERY DOMINATOR OF THE CLASS-185 DESIGN IS COHERENT.** -/
theorem class185Design_tripleParity_of_dominates (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third)
    (hdom : Dominates class185Design {first, second, third}) :
    tripleParity class185Design first second third = 1 := by
  rcases (class185Design_dominates_iff first second third hfirstSecond hsecondThird).mp hdom with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact class185Design_tripleParity_025
  · exact class185Design_tripleParity_125

/-- Every dominator of the class-185 design reads as coherent in its own sector. -/
theorem class185Design_sectorIncoherent_of_dominates (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third)
    (hdom : Dominates class185Design {first, second, third}) :
    sectorIncoherent (linkWordOf class185Design) first second third = false := by
  rw [sectorIncoherent_linkWordOf,
    class185Design_tripleParity_of_dominates first second third hfirstSecond hsecondThird hdom]
  norm_num

/-- **A BLOCKED DATUM AT MASS ONE WHOSE ONLY DOMINATORS ARE COHERENT.**  The class-185 design
fails the spike budget at every atom, and each of its dominators is a coherent triangle.  So
no dominator family named by the sector alone survives inside the blocked stratum. -/
theorem class185Design_blocked_and_coherent :
    (∀ slot, 3 * atomShare class185Design slot ≤ 2 + class185Design.weight slot)
      ∧ ∀ first second third : Fin 6, first < second → second < third →
          Dominates class185Design {first, second, third} →
            tripleParity class185Design first second third = 1 :=
  ⟨class185Design_blocked, class185Design_tripleParity_of_dominates⟩

/-- **THE SQUARE-ROOT FRAME OF THE CLASS-185 REFUTER**: the atom form of the pivot residue. -/
noncomputable def class185Frame : Fin 6 → (Fin 3 → ℝ) := sqrtFrame class185Weight class185Ray

/-- The class-185 frame is a tight frame. -/
theorem class185Frame_frame : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, (class185Frame slot ⬝ᵥ probe) * (class185Frame slot ⬝ᵥ direction))
      = probe ⬝ᵥ direction :=
  sqrtFrame_frame_of_parseval class185Weight class185Ray class185Weight_nonneg class185_bilinear

/-- The Gram diagonal of the class-185 frame. -/
theorem class185Frame_gram_self (slot : Fin 6) :
    atomGram class185Frame slot slot = class185Weight slot * (class185Ray slot ⬝ᵥ class185Ray slot) :=
  atomGram_sqrtFrame_self class185Weight class185Ray slot (class185Weight_nonneg slot)

/-- The shifted diagonal of the class-185 frame. -/
theorem class185Frame_shiftedDiag (slot : Fin 6) :
    atomShiftedDiag class185Frame class185Scale slot
      = class185Weight slot * (class185Ray slot ⬝ᵥ class185Ray slot) - class185Scale slot :=
  atomShiftedDiag_sqrtFrame class185Weight class185Ray class185Scale slot
    (class185Weight_nonneg slot)

/-- The pivot minor of the class-185 frame. -/
theorem class185Frame_pairMinor (pivot slot : Fin 6) :
    atomPairMinor class185Frame class185Scale pivot slot
      = (class185Weight pivot * (class185Ray pivot ⬝ᵥ class185Ray pivot) - class185Scale pivot)
          * (class185Weight slot * (class185Ray slot ⬝ᵥ class185Ray slot) - class185Scale slot)
        - class185Weight pivot * class185Weight slot
          * (class185Ray pivot ⬝ᵥ class185Ray slot) ^ 2 :=
  atomPairMinor_sqrtFrame class185Weight class185Ray class185Scale pivot slot
    (class185Weight_nonneg pivot) (class185Weight_nonneg slot)

/-- The square of the deflated cross entry of the class-185 frame. -/
theorem class185Frame_sq_pivotCross (pivot slotOne slotTwo : Fin 6) :
    atomPivotCross class185Frame class185Scale pivot slotOne slotTwo ^ 2
      = class185Weight slotOne * class185Weight slotTwo
        * ((class185Weight pivot * (class185Ray pivot ⬝ᵥ class185Ray pivot) - class185Scale pivot)
              * (class185Ray slotOne ⬝ᵥ class185Ray slotTwo)
            - class185Weight pivot * (class185Ray pivot ⬝ᵥ class185Ray slotOne)
              * (class185Ray pivot ⬝ᵥ class185Ray slotTwo)) ^ 2 :=
  sq_atomPivotCross_sqrtFrame class185Weight class185Ray class185Scale pivot slotOne slotTwo
    (class185Weight_nonneg pivot) (class185Weight_nonneg slotOne) (class185Weight_nonneg slotTwo)

/-- The charge sign of the class-185 frame. -/
theorem class185Frame_chargeSign (pivot slotOne slotTwo : Fin 6) :
    atomChargeSign class185Frame pivot slotOne slotTwo
      = class185Weight pivot ^ 2 * (class185Weight slotOne * class185Weight slotTwo)
        * ((class185Ray pivot ⬝ᵥ class185Ray slotOne) * (class185Ray pivot ⬝ᵥ class185Ray slotTwo)
          * ((class185Ray pivot ⬝ᵥ class185Ray pivot) * (class185Ray slotOne ⬝ᵥ class185Ray slotTwo)
            - (class185Ray pivot ⬝ᵥ class185Ray slotOne)
              * (class185Ray pivot ⬝ᵥ class185Ray slotTwo))) :=
  atomChargeSign_sqrtFrame class185Weight class185Ray pivot slotOne slotTwo
    (class185Weight_nonneg pivot) (class185Weight_nonneg slotOne) (class185Weight_nonneg slotTwo)

/-- **THE CLASS-185 FRAME IS BLOCKED**, in the form that the blocked residue consumes: every
pivot of positive shifted diagonal fails the spike budget. -/
theorem class185Frame_blocked : ∀ pivot : Fin 6,
    0 < atomShiftedDiag class185Frame class185Scale pivot →
      atomShiftedDiag class185Frame class185Scale pivot
        ≤ ((∑ slot, class185Scale slot) - class185Scale pivot)
            * atomShiftedDiag class185Frame class185Scale pivot
          + 2 * class185Scale pivot * (1 - atomGram class185Frame pivot pivot) := by
  intro pivot _
  rw [class185Scale_sum, class185Frame_shiftedDiag, class185Frame_gram_self]
  fin_cases pivot <;>
    norm_num [class185Weight, class185Scale, class185Ray, dotProduct, Fin.sum_univ_three]

/-- **THE PAIR `{1, 5}` EXTENDS PIVOT `2` OF THE CLASS-185 FRAME.** -/
theorem class185Frame_extends_two_one_five :
    0 < atomShiftedDiag class185Frame class185Scale 2
      ∧ 0 < atomPairMinor class185Frame class185Scale 2 1
      ∧ 0 < atomPairMinor class185Frame class185Scale 2 5
      ∧ atomPivotCross class185Frame class185Scale 2 1 5 ^ 2
          < atomPairMinor class185Frame class185Scale 2 1
            * atomPairMinor class185Frame class185Scale 2 5 := by
  simp only [class185Frame_shiftedDiag, class185Frame_pairMinor, class185Frame_sq_pivotCross]
  norm_num [class185Weight, class185Scale, class185Ray, dotProduct, Fin.sum_univ_three]

/-- **THE PAIR `{0, 2}` EXTENDS PIVOT `5` OF THE CLASS-185 FRAME.** -/
theorem class185Frame_extends_five_zero_two :
    0 < atomShiftedDiag class185Frame class185Scale 5
      ∧ 0 < atomPairMinor class185Frame class185Scale 5 0
      ∧ 0 < atomPairMinor class185Frame class185Scale 5 2
      ∧ atomPivotCross class185Frame class185Scale 5 0 2 ^ 2
          < atomPairMinor class185Frame class185Scale 5 0
            * atomPairMinor class185Frame class185Scale 5 2 := by
  simp only [class185Frame_shiftedDiag, class185Frame_pairMinor, class185Frame_sq_pivotCross]
  norm_num [class185Weight, class185Scale, class185Ray, dotProduct, Fin.sum_univ_three]

/-- The pair `{1, 5}` is OBTUSE at pivot `2`: its charge sign is negative, so its projected
Gram entry is negative in the gauge of the pivot. -/
theorem class185Frame_obtuse_two_one_five : atomChargeSign class185Frame 2 1 5 < 0 := by
  rw [class185Frame_chargeSign]
  norm_num [class185Weight, class185Ray, dotProduct, Fin.sum_univ_three]

/-- The pair `{0, 2}` is OBTUSE at pivot `5`. -/
theorem class185Frame_obtuse_five_zero_two : atomChargeSign class185Frame 5 0 2 < 0 := by
  rw [class185Frame_chargeSign]
  norm_num [class185Weight, class185Ray, dotProduct, Fin.sum_univ_three]

/-- **THE CONCLUSION OF THE PIVOT PAIR RESIDUE HOLDS AT THE CLASS-185 FRAME.**  The frame has
scale total one, so it is outside the hypothesis of `Gtz.AtomPivotPairClosed`, and the
conclusion holds there all the same. -/
theorem class185Frame_pivotPair :
    ∃ pivot slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < atomShiftedDiag class185Frame class185Scale pivot
        ∧ 0 < atomPairMinor class185Frame class185Scale pivot slotOne
        ∧ atomPivotCross class185Frame class185Scale pivot slotOne slotTwo ^ 2
            < atomPairMinor class185Frame class185Scale pivot slotOne
              * atomPairMinor class185Frame class185Scale pivot slotTwo :=
  ⟨2, 1, 5, by decide, by decide, by decide, class185Frame_extends_two_one_five.1,
    class185Frame_extends_two_one_five.2.1, class185Frame_extends_two_one_five.2.2.2⟩

/-! ## Layer 2 — the class-21 refuter -/

/-- The six integer directions of the class-21 refuter. -/
noncomputable def class21Ray : Fin 6 → (Fin 3 → ℝ) :=
  ![![-8, -55, 77], ![9, -12, 3], ![-10, 0, 5], ![9, 4, 4], ![-5, 68, 49], ![-17, -19, -35]]

/-- The frame weights of the class-21 refuter. -/
noncomputable def class21Weight : Fin 6 → ℝ :=
  ![44713780 / 557366008647, 1592194319 / 818986788216, 8582755786 / 1990592888025,
    365667724 / 79623715521, 3155407385 / 40130352622584, 11432387 / 102373348527]

/-- The total of the class-21 frame weights. -/
noncomputable def class21Total : ℝ := 1394370957568 / 125407351945575

/-- The design weights of the class-21 refuter. -/
noncomputable def class21Scale : Fin 6 → ℝ :=
  ![2515150125 / 348592739392, 1950438040775 / 11154967660544, 270356807259 / 697185478784,
    143981666325 / 348592739392, 78885184625 / 11154967660544, 14004674075 / 1394370957568]

/-- The fifteen pairing signs of the class-21 refuter, `true` where the integer pairing is
negative. -/
def class21Neg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, false, false, true],
    ![false, false, true, false, true, true],
    ![false, true, false, true, false, true],
    ![false, false, true, false, false, true],
    ![false, true, false, false, false, true],
    ![true, true, true, true, true, false]]

/-- Every class-21 frame weight is positive. -/
theorem class21Weight_pos : ∀ slot, 0 < class21Weight slot := by
  intro slot
  fin_cases slot <;> norm_num [class21Weight]

/-- The class-21 frame weights are nonnegative. -/
theorem class21Weight_nonneg : ∀ slot, 0 ≤ class21Weight slot :=
  fun slot => (class21Weight_pos slot).le

/-- The class-21 weight total is positive. -/
theorem class21Total_pos : 0 < class21Total := by
  norm_num [class21Total]

/-- The class-21 frame weights add up to their total. -/
theorem class21Weight_sum : (∑ slot, class21Weight slot) = class21Total := by
  simp [class21Weight, class21Total, Fin.sum_univ_six]
  norm_num

/-- Each class-21 design weight is the frame weight over the total. -/
theorem class21Scale_eq (slot : Fin 6) :
    class21Scale slot = class21Weight slot / class21Total := by
  fin_cases slot <;> norm_num [class21Scale, class21Weight, class21Total]

/-- Every class-21 design weight is positive. -/
theorem class21Scale_pos : ∀ slot, 0 < class21Scale slot := by
  intro slot
  fin_cases slot <;> norm_num [class21Scale]

/-- The class-21 design weights add up to one. -/
theorem class21Scale_sum : (∑ slot, class21Scale slot) = 1 := by
  simp [class21Scale, Fin.sum_univ_six]
  norm_num

/-- **THE FRAME IDENTITY OF THE CLASS-21 REFUTER**, in matrix form. -/
theorem class21_parseval :
    (∑ slot, class21Weight slot • atomMatrix (class21Ray slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class21Ray, class21Weight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE FRAME IDENTITY OF THE CLASS-21 REFUTER**, in bilinear form. -/
theorem class21_bilinear : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, class21Weight slot * ((class21Ray slot ⬝ᵥ probe) * (class21Ray slot ⬝ᵥ direction)))
      = probe ⬝ᵥ direction := by
  intro probe direction
  simp only [class21Weight, class21Ray, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons, Fin.isValue]
  ring

/-- **THE CLASS-21 REFUTER AS A WEIGHTED DESIGN.** -/
noncomputable def class21Design : WeightedDesign 6 3 where
  atom := sqrtFrame (fun _ => class21Total) class21Ray
  weight := class21Scale
  weight_pos := class21Scale_pos
  weight_sum_one := class21Scale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame (fun _ => class21Total) class21Ray slot)
        = class21Total • atomMatrix (class21Ray slot) :=
      fun slot => atomMatrix_sqrtFrame (fun _ => class21Total) class21Ray slot
        class21Total_pos.le
    have hcancel : ∀ slot, class21Weight slot / class21Total * class21Total
        = class21Weight slot :=
      fun slot => div_mul_cancel₀ _ class21Total_pos.ne'
    simp only [hatom, smul_smul, class21Scale_eq, hcancel]
    exact class21_parseval

/-- The atoms of the class-21 design. -/
theorem class21Design_atom (slot : Fin 6) :
    class21Design.atom slot = Real.sqrt class21Total • class21Ray slot := rfl

/-- The weights of the class-21 design. -/
theorem class21Design_weight (slot : Fin 6) : class21Design.weight slot = class21Scale slot :=
  rfl

/-- The leverage of a class-21 atom. -/
theorem class21Design_leverage (slot : Fin 6) :
    leverageOf (class21Design.atom slot) = class21Total * leverageOf (class21Ray slot) :=
  leverageOf_sqrtFrame (fun _ => class21Total) class21Ray slot class21Total_pos.le

/-- A pairing of two class-21 atoms. -/
theorem class21Design_dot (slotOne slotTwo : Fin 6) :
    class21Design.atom slotOne ⬝ᵥ class21Design.atom slotTwo
      = class21Total * (class21Ray slotOne ⬝ᵥ class21Ray slotTwo) := by
  show sqrtFrame (fun _ => class21Total) class21Ray slotOne
    ⬝ᵥ sqrtFrame (fun _ => class21Total) class21Ray slotTwo = _
  rw [sqrtFrame_dotProduct_sqrtFrame, Real.mul_self_sqrt class21Total_pos.le]

/-- The atom pairing of the class-21 design. -/
theorem class21Design_atomPairing (slotOne slotTwo : Fin 6) :
    atomPairing class21Design slotOne slotTwo
      = class21Total * (class21Ray slotOne ⬝ᵥ class21Ray slotTwo) :=
  class21Design_dot slotOne slotTwo

/-- The share of a class-21 atom. -/
theorem class21Design_atomShare (slot : Fin 6) :
    atomShare class21Design slot = class21Weight slot * leverageOf (class21Ray slot) := by
  rw [atomShare, class21Design_leverage, class21Design_weight, class21Scale_eq,
    div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ class21Total_pos.ne']

/-- **THE CLASS-21 DESIGN IS ALL-HEAVY.**  The least leverage is `157563918205184 /
125407351945575`, at atom `3`. -/
theorem class21Design_allHeavy : AllHeavy class21Design := by
  intro slot
  rw [class21Design_leverage]
  fin_cases slot <;> norm_num [class21Total, class21Ray, leverageOf, Fin.sum_univ_three]

/-- **THE SPIKE BUDGET FIRES AT ATOM `0` OF THE CLASS-21 DESIGN.**  The budget value
`3 s_0 - 2 - t_0` is `10566206784397200439639 / 64764581266080963174208`. -/
theorem class21Design_budget_zero :
    3 * atomShare class21Design 0 - 2 - class21Design.weight 0
      = 10566206784397200439639 / 64764581266080963174208 := by
  rw [class21Design_atomShare, class21Design_weight]
  norm_num [class21Weight, class21Scale, class21Ray, leverageOf, Fin.sum_univ_three]

/-- Atom `0` of the class-21 design is a budget atom. -/
theorem class21Design_budget_fires : 2 + class21Design.weight 0 < 3 * atomShare class21Design 0 := by
  have hvalue := class21Design_budget_zero
  linarith [hvalue, show (0 : ℝ) < 10566206784397200439639 / 64764581266080963174208 by norm_num]

/-- The fifteen edge signs of the class-21 design read the integer pairing table. -/
theorem class21Design_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class21Design slotOne slotTwo = if class21Neg slotOne slotTwo then -1 else 1 := by
  rw [edgeSign, class21Design_atomPairing]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    norm_num [class21Total, class21Ray, class21Neg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE CLASS-21 DESIGN IS `21`.** -/
theorem class21Design_linkWordOf : linkWordOf class21Design = 21 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class21Design class21Neg class21Design_edgeSign]
  decide

/-- No pairing of the class-21 design vanishes. -/
theorem class21Design_atomPairing_ne_zero (slotOne slotTwo : Fin 6) (hne : slotOne ≠ slotTwo) :
    atomPairing class21Design slotOne slotTwo ≠ 0 := by
  rw [class21Design_atomPairing]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class21Total, class21Ray, dotProduct, Fin.sum_univ_three]

/-- The link word of the class-21 design survives every proved sign lever. -/
theorem class21Design_linkWordOf_mem_residualSectors :
    linkWordOf class21Design ∈ residualSectors :=
  linkWordOf_mem_residualSectors class21Design class21Design_atomPairing_ne_zero

/-- The triple `{0, 1, 5}` of the class-21 design dominates strictly. -/
theorem class21Design_posDef_015 : (subsetSum class21Design {0, 1, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21Design 0 1 5 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21Design_leverage]
    norm_num [class21Total, class21Ray, leverageOf, Fin.sum_univ_three]
  · rw [pairGapMinor, class21Design_leverage, class21Design_leverage, class21Design_dot]
    norm_num [class21Total, class21Ray, leverageOf, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [class21Design_leverage, class21Design_dot]
    norm_num [class21Total, class21Ray, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 2, 5}` of the class-21 design dominates strictly. -/
theorem class21Design_posDef_025 : (subsetSum class21Design {0, 2, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21Design 0 2 5 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21Design_leverage]
    norm_num [class21Total, class21Ray, leverageOf, Fin.sum_univ_three]
  · rw [pairGapMinor, class21Design_leverage, class21Design_leverage, class21Design_dot]
    norm_num [class21Total, class21Ray, leverageOf, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [class21Design_leverage, class21Design_dot]
    norm_num [class21Total, class21Ray, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 4, 5}` of the class-21 design dominates strictly. -/
theorem class21Design_posDef_045 : (subsetSum class21Design {0, 4, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21Design 0 4 5 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21Design_leverage]
    norm_num [class21Total, class21Ray, leverageOf, Fin.sum_univ_three]
  · rw [pairGapMinor, class21Design_leverage, class21Design_leverage, class21Design_dot]
    norm_num [class21Total, class21Ray, leverageOf, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [class21Design_leverage, class21Design_dot]
    norm_num [class21Total, class21Ray, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 1, 5}` of the class-21 design dominates. -/
theorem class21Design_dominates_015 : Dominates class21Design {0, 1, 5} :=
  class21Design_posDef_015.posSemidef

/-- The triple `{0, 2, 5}` of the class-21 design dominates. -/
theorem class21Design_dominates_025 : Dominates class21Design {0, 2, 5} :=
  class21Design_posDef_025.posSemidef

/-- The triple `{0, 4, 5}` of the class-21 design dominates. -/
theorem class21Design_dominates_045 : Dominates class21Design {0, 4, 5} :=
  class21Design_posDef_045.posSemidef

/-- **THE THREE DOMINATORS OF THE CLASS-21 DESIGN.**  Of the twenty triples exactly
`{0, 1, 5}`, `{0, 2, 5}` and `{0, 4, 5}` dominate.  Each of the seventeen others has a
negative gap determinant. -/
theorem class21Design_dominates_iff (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third) :
    Dominates class21Design {first, second, third}
      ↔ (first = 0 ∧ second = 1 ∧ third = 5) ∨ (first = 0 ∧ second = 2 ∧ third = 5)
        ∨ (first = 0 ∧ second = 4 ∧ third = 5) := by
  fin_cases first <;> fin_cases second <;> fin_cases third <;>
    first
      | exact absurd hfirstSecond (by decide)
      | exact absurd hsecondThird (by decide)
      | exact iff_of_true class21Design_dominates_015 (by decide)
      | exact iff_of_true class21Design_dominates_025 (by decide)
      | exact iff_of_true class21Design_dominates_045 (by decide)
      | exact iff_of_false (not_dominates_of_tripleGapDet_neg class21Design _ _ _ (by decide)
          (by decide) (by decide) (by
            rw [tripleGapDet]
            simp only [class21Design_leverage, class21Design_dot]
            norm_num [class21Total, class21Ray, leverageOf, dotProduct, Fin.sum_univ_three]))
          (by decide)

/-- **THE EDGE `{0, 5}` OF THE CLASS-21 DESIGN IS FULLY COHERENT.**  All four triangles
through it are coherent. -/
theorem class21Design_edge_zero_five_coherent :
    tripleParity class21Design 0 5 1 = 1 ∧ tripleParity class21Design 0 5 2 = 1
      ∧ tripleParity class21Design 0 5 3 = 1 ∧ tripleParity class21Design 0 5 4 = 1 := by
  simp only [tripleParity, class21Design_edgeSign]
  norm_num [class21Neg]

/-- Every dominator of the class-21 design is coherent. -/
theorem class21Design_tripleParity_of_dominates (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third)
    (hdom : Dominates class21Design {first, second, third}) :
    tripleParity class21Design first second third = 1 := by
  rcases (class21Design_dominates_iff first second third hfirstSecond hsecondThird).mp hdom with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [tripleParity, class21Design_edgeSign] <;> norm_num [class21Neg]

/-- **EVERY DOMINATOR OF THE CLASS-21 DESIGN CONTAINS THE FULLY COHERENT EDGE `{0, 5}`.**  So
the rule "some dominator avoids every fully coherent pair" is false at this design. -/
theorem class21Design_dominator_contains_edge (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third)
    (hdom : Dominates class21Design {first, second, third}) :
    first = 0 ∧ third = 5 := by
  rcases (class21Design_dominates_iff first second third hfirstSecond hsecondThird).mp hdom with
    ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **THE SQUARE-ROOT FRAME OF THE CLASS-21 REFUTER.** -/
noncomputable def class21Frame : Fin 6 → (Fin 3 → ℝ) := sqrtFrame class21Weight class21Ray

/-- The class-21 frame is a tight frame. -/
theorem class21Frame_frame : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, (class21Frame slot ⬝ᵥ probe) * (class21Frame slot ⬝ᵥ direction))
      = probe ⬝ᵥ direction :=
  sqrtFrame_frame_of_parseval class21Weight class21Ray class21Weight_nonneg class21_bilinear

/-- The Gram diagonal of the class-21 frame. -/
theorem class21Frame_gram_self (slot : Fin 6) :
    atomGram class21Frame slot slot = class21Weight slot * (class21Ray slot ⬝ᵥ class21Ray slot) :=
  atomGram_sqrtFrame_self class21Weight class21Ray slot (class21Weight_nonneg slot)

/-- The shifted diagonal of the class-21 frame. -/
theorem class21Frame_shiftedDiag (slot : Fin 6) :
    atomShiftedDiag class21Frame class21Scale slot
      = class21Weight slot * (class21Ray slot ⬝ᵥ class21Ray slot) - class21Scale slot :=
  atomShiftedDiag_sqrtFrame class21Weight class21Ray class21Scale slot (class21Weight_nonneg slot)

/-- The pivot minor of the class-21 frame. -/
theorem class21Frame_pairMinor (pivot slot : Fin 6) :
    atomPairMinor class21Frame class21Scale pivot slot
      = (class21Weight pivot * (class21Ray pivot ⬝ᵥ class21Ray pivot) - class21Scale pivot)
          * (class21Weight slot * (class21Ray slot ⬝ᵥ class21Ray slot) - class21Scale slot)
        - class21Weight pivot * class21Weight slot * (class21Ray pivot ⬝ᵥ class21Ray slot) ^ 2 :=
  atomPairMinor_sqrtFrame class21Weight class21Ray class21Scale pivot slot
    (class21Weight_nonneg pivot) (class21Weight_nonneg slot)

/-- The square of the deflated cross entry of the class-21 frame. -/
theorem class21Frame_sq_pivotCross (pivot slotOne slotTwo : Fin 6) :
    atomPivotCross class21Frame class21Scale pivot slotOne slotTwo ^ 2
      = class21Weight slotOne * class21Weight slotTwo
        * ((class21Weight pivot * (class21Ray pivot ⬝ᵥ class21Ray pivot) - class21Scale pivot)
              * (class21Ray slotOne ⬝ᵥ class21Ray slotTwo)
            - class21Weight pivot * (class21Ray pivot ⬝ᵥ class21Ray slotOne)
              * (class21Ray pivot ⬝ᵥ class21Ray slotTwo)) ^ 2 :=
  sq_atomPivotCross_sqrtFrame class21Weight class21Ray class21Scale pivot slotOne slotTwo
    (class21Weight_nonneg pivot) (class21Weight_nonneg slotOne) (class21Weight_nonneg slotTwo)

/-- The charge sign of the class-21 frame. -/
theorem class21Frame_chargeSign (pivot slotOne slotTwo : Fin 6) :
    atomChargeSign class21Frame pivot slotOne slotTwo
      = class21Weight pivot ^ 2 * (class21Weight slotOne * class21Weight slotTwo)
        * ((class21Ray pivot ⬝ᵥ class21Ray slotOne) * (class21Ray pivot ⬝ᵥ class21Ray slotTwo)
          * ((class21Ray pivot ⬝ᵥ class21Ray pivot) * (class21Ray slotOne ⬝ᵥ class21Ray slotTwo)
            - (class21Ray pivot ⬝ᵥ class21Ray slotOne)
              * (class21Ray pivot ⬝ᵥ class21Ray slotTwo))) :=
  atomChargeSign_sqrtFrame class21Weight class21Ray pivot slotOne slotTwo
    (class21Weight_nonneg pivot) (class21Weight_nonneg slotOne) (class21Weight_nonneg slotTwo)

/-- Pivot `0` of the class-21 frame has a positive shifted diagonal. -/
theorem class21Frame_shiftedDiag_zero_pos : 0 < atomShiftedDiag class21Frame class21Scale 0 := by
  rw [class21Frame_shiftedDiag]
  norm_num [class21Weight, class21Scale, class21Ray, dotProduct, Fin.sum_univ_three]

/-- **THE SPIKE BUDGET OF PIVOT `0` HOLDS AT THE CLASS-21 FRAME**, in the division-free form
that the landed engine `Gtz.exists_deflated_pair_of_pivot_budget` consumes. -/
theorem class21Frame_budget_zero :
    ((∑ slot, class21Scale slot) - class21Scale 0) * atomShiftedDiag class21Frame class21Scale 0
        + 2 * class21Scale 0 * (1 - atomGram class21Frame 0 0)
      < atomShiftedDiag class21Frame class21Scale 0 := by
  rw [class21Scale_sum, class21Frame_shiftedDiag, class21Frame_gram_self]
  norm_num [class21Weight, class21Scale, class21Ray, dotProduct, Fin.sum_univ_three]

/-- **THE LANDED ENGINE FIRES AT THE CLASS-21 FRAME.**  The budget pivot `0` supplies a
deflated pair through `Gtz.exists_deflated_pair_of_pivot_budget`, with no reference to the
explicit pairs below. -/
theorem class21Frame_exists_deflated_pair :
    ∃ slotOne slotTwo : Fin 6,
      (0 : Fin 6) ≠ slotOne ∧ (0 : Fin 6) ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < atomPairMinor class21Frame class21Scale 0 slotOne
        ∧ 0 < atomPairMinor class21Frame class21Scale 0 slotTwo
        ∧ atomPivotCross class21Frame class21Scale 0 slotOne slotTwo ^ 2
            < atomPairMinor class21Frame class21Scale 0 slotOne
              * atomPairMinor class21Frame class21Scale 0 slotTwo :=
  exists_deflated_pair_of_pivot_budget class21Frame_frame (fun slot => (class21Scale_pos slot).le)
    class21Frame_shiftedDiag_zero_pos class21Frame_budget_zero

/-- **THE PAIR `{1, 5}` EXTENDS PIVOT `0` OF THE CLASS-21 FRAME.** -/
theorem class21Frame_extends_zero_one_five :
    0 < atomPairMinor class21Frame class21Scale 0 1
      ∧ 0 < atomPairMinor class21Frame class21Scale 0 5
      ∧ atomPivotCross class21Frame class21Scale 0 1 5 ^ 2
          < atomPairMinor class21Frame class21Scale 0 1
            * atomPairMinor class21Frame class21Scale 0 5 := by
  simp only [class21Frame_pairMinor, class21Frame_sq_pivotCross]
  norm_num [class21Weight, class21Scale, class21Ray, dotProduct, Fin.sum_univ_three]

/-- **THE PAIR `{2, 5}` EXTENDS PIVOT `0` OF THE CLASS-21 FRAME.** -/
theorem class21Frame_extends_zero_two_five :
    0 < atomPairMinor class21Frame class21Scale 0 2
      ∧ 0 < atomPairMinor class21Frame class21Scale 0 5
      ∧ atomPivotCross class21Frame class21Scale 0 2 5 ^ 2
          < atomPairMinor class21Frame class21Scale 0 2
            * atomPairMinor class21Frame class21Scale 0 5 := by
  simp only [class21Frame_pairMinor, class21Frame_sq_pivotCross]
  norm_num [class21Weight, class21Scale, class21Ray, dotProduct, Fin.sum_univ_three]

/-- **THE PAIR `{4, 5}` EXTENDS PIVOT `0` OF THE CLASS-21 FRAME.** -/
theorem class21Frame_extends_zero_four_five :
    0 < atomPairMinor class21Frame class21Scale 0 4
      ∧ 0 < atomPairMinor class21Frame class21Scale 0 5
      ∧ atomPivotCross class21Frame class21Scale 0 4 5 ^ 2
          < atomPairMinor class21Frame class21Scale 0 4
            * atomPairMinor class21Frame class21Scale 0 5 := by
  simp only [class21Frame_pairMinor, class21Frame_sq_pivotCross]
  norm_num [class21Weight, class21Scale, class21Ray, dotProduct, Fin.sum_univ_three]

/-- **THE PAIR `{0, 4}` EXTENDS PIVOT `5` OF THE CLASS-21 FRAME.** -/
theorem class21Frame_extends_five_zero_four :
    0 < atomShiftedDiag class21Frame class21Scale 5
      ∧ 0 < atomPairMinor class21Frame class21Scale 5 0
      ∧ 0 < atomPairMinor class21Frame class21Scale 5 4
      ∧ atomPivotCross class21Frame class21Scale 5 0 4 ^ 2
          < atomPairMinor class21Frame class21Scale 5 0
            * atomPairMinor class21Frame class21Scale 5 4 := by
  simp only [class21Frame_shiftedDiag, class21Frame_pairMinor, class21Frame_sq_pivotCross]
  norm_num [class21Weight, class21Scale, class21Ray, dotProduct, Fin.sum_univ_three]

/-- The pair `{1, 5}` is OBTUSE at pivot `0` of the class-21 frame. -/
theorem class21Frame_obtuse_zero_one_five : atomChargeSign class21Frame 0 1 5 < 0 := by
  rw [class21Frame_chargeSign]
  norm_num [class21Weight, class21Ray, dotProduct, Fin.sum_univ_three]

/-- The pair `{2, 5}` is OBTUSE at pivot `0` of the class-21 frame. -/
theorem class21Frame_obtuse_zero_two_five : atomChargeSign class21Frame 0 2 5 < 0 := by
  rw [class21Frame_chargeSign]
  norm_num [class21Weight, class21Ray, dotProduct, Fin.sum_univ_three]

/-- The pair `{4, 5}` is ACUTE at pivot `0` of the class-21 frame. -/
theorem class21Frame_acute_zero_four_five : 0 < atomChargeSign class21Frame 0 4 5 := by
  rw [class21Frame_chargeSign]
  norm_num [class21Weight, class21Ray, dotProduct, Fin.sum_univ_three]

/-- The pair `{0, 4}` is OBTUSE at pivot `5` of the class-21 frame. -/
theorem class21Frame_obtuse_five_zero_four : atomChargeSign class21Frame 5 0 4 < 0 := by
  rw [class21Frame_chargeSign]
  norm_num [class21Weight, class21Ray, dotProduct, Fin.sum_univ_three]

/-- **THE CONCLUSION OF THE PIVOT PAIR RESIDUE HOLDS AT THE CLASS-21 FRAME**, at the budget
pivot and at an obtuse pair. -/
theorem class21Frame_pivotPair :
    ∃ pivot slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < atomShiftedDiag class21Frame class21Scale pivot
        ∧ 0 < atomPairMinor class21Frame class21Scale pivot slotOne
        ∧ atomPivotCross class21Frame class21Scale pivot slotOne slotTwo ^ 2
            < atomPairMinor class21Frame class21Scale pivot slotOne
              * atomPairMinor class21Frame class21Scale pivot slotTwo :=
  ⟨0, 1, 5, by decide, by decide, by decide, class21Frame_shiftedDiag_zero_pos,
    class21Frame_extends_zero_one_five.1, class21Frame_extends_zero_one_five.2.2⟩

end Gtz
