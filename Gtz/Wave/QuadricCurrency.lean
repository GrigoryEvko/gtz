/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.QuadricPrescription
import Gtz.Wave.CornerAxisPairAdjugateLaw
import Gtz.Wave.GenericStratumAttack

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The common quadric does not separate the weight boundary from the target

`Gtz.GenericStratumClosedSixThree` has two dead currencies.  This module measures
the third one, the common quadric, and reports that it is dead as well.  The
death is a kernel witness, not an opinion.

## The clause

`Gtz.HasNoCommonQuadric` says no nonzero symmetric form annihilates every atom.
At a primitive tie it is FREE: `Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`
derives it from primitivity through stress-freeness.  A proof that manufactured a
common quadric from the remaining hypotheses would close the target.

## Why it cannot

`Gtz.cornerFloor_obstruction` is the weight-boundary witness.  It carries four
generic dominators, twenty refusals, no parallel pair, all-heavy leverages, and
producer equality at all six pairs of those dominators (MEASURED at all six,
landed at two: `Gtz.cornerFloor_pairProducer_tight_threeFour` and
`Gtz.cornerFloor_pairProducer_tight_zeroThree`).  Only its weights fail: labels
`1` and `2` carry zero.

`Gtz.cornerFloor_hasNoCommonQuadric` shows that this witness carries NO common
quadric.  So the clause holds at the weight boundary and at a primitive tie
alike, and it cannot tell the two apart.  Producer equality does not manufacture
a quadric at size six.

MEASURED.  The six-by-six reading map of the witness has determinant
`4992·√10/125 - 2304·√30/125 = 25.3324988371...`, and its smallest singular value
is `0.0997280650...`.  Both are far from zero at forty digits, so the witness is
not a near miss.  The corresponding determinants are `0` at
`Gtz.uniformTieDesign`, which is on-conic because it has a parallel pair, and
`-1152` at `Gtz.icosaDesign`, which never attains producer equality.  Producer
equality and the quadric determinant do not track.

## The other fence

At size five the clause is empty for a second reason.  Five atoms never span the
six-dimensional symmetric forms, so a common quadric always exists
(`Gtz.exists_commonQuadric_five`).  At `Gtz.uniformTieParentDesign` that quadric
is the degenerate pair of planes `y z = 0`, of rank two.  The two triples that
lie in those planes are exactly the two whose gap determinant does NOT vanish.
The other eight triples are singular.  The quadric there
is forced by the count, not by the tie, so size five carries no evidence.

Off-conic is a size-six statement, free at a primitive tie.  It is the
primitivity hypothesis renamed.

## What the currency IS worth

The working instrument is not the common quadric but the PAIR ADJUGATE, and the
tree already ships it: `Gtz.adjugate_pairGapMatrix_reading` prices the third
Sylvester minor as one adjugate reading, `Gtz.trace_adjugate_pairGapMatrix` gives
its trace, and `Gtz.crossNormSq_mul_tripleGapDet_le` gives the pair-normal
ceiling.  Feeding the trace to Parseval reproduces
`Gtz.sum_offPair_weight_mul_tripleGapDet`.  The producer is Parseval read at one
quadric, which is why it carries nothing beyond the pointwise sign it sums.
-/

namespace Gtz

open Matrix Finset

/-! ## Part 1 — the reading of a symmetric form at an explicit vector -/

/-- The quadric reading of a symmetric form at an explicit vector of `ℝ³`. -/
private theorem quadReading_expand (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hsymmetric : formᵀ = form) (x y z : ℝ) :
    (![x, y, z] : Fin 3 → ℝ) ⬝ᵥ (form *ᵥ ![x, y, z])
      = form 0 0 * (x * x) + form 1 1 * (y * y) + form 2 2 * (z * z)
        + 2 * form 0 1 * (x * y) + 2 * form 0 2 * (x * z)
        + 2 * form 1 2 * (y * z) := by
  have hten : form 1 0 = form 0 1 := by
    have h := congrFun (congrFun hsymmetric 0) 1
    simpa [Matrix.transpose_apply] using h
  have htwenty : form 2 0 = form 0 2 := by
    have h := congrFun (congrFun hsymmetric 0) 2
    simpa [Matrix.transpose_apply] using h
  have htwentyone : form 2 1 = form 1 2 := by
    have h := congrFun (congrFun hsymmetric 1) 2
    simpa [Matrix.transpose_apply] using h
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    hten, htwenty, htwentyone]
  ring

/-! ## Part 2 — the weight boundary carries no common quadric -/

/-- **THE WEIGHT-BOUNDARY WITNESS IS OFF-CONIC.**  The six atoms of
`Gtz.cornerFloor_obstruction` lie on NO conic.

This closes the common-quadric currency.  The witness attains producer equality
at all six pairs of its four generic dominators, and it still admits no common
quadric.  A primitive tie admits none either
(`Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`).  The clause holds on
both sides of the weight boundary, so it cannot separate them, and producer
equality does not manufacture it.

The elimination is a linear system over `ℚ(√3, √10)`.  The axis atom kills the
third diagonal entry, the three rim atoms tie the remaining five entries to two
free parameters, and the two zero-weight atoms close those two.  The last step
needs `Gtz.rootThree_lt_two`, so the witness misses a common quadric by the same
margin that separates `√3` from `2`. -/
theorem cornerFloor_hasNoCommonQuadric : HasNoCommonQuadric cornerFloorAtom := by
  intro form hsymmetric hreads
  have hthree := rootThree_mul_self
  have hten := rootTen_mul_self
  have hfifteen := rootFifteen_mul_self
  have hzero : cornerFloorAtom 0 = ![0, 0, rootFifteen / 3] := rfl
  have hone : cornerFloorAtom 1 = ![6 * rootTen / 25, 4 / 5, 3 * rootTen / 25] := rfl
  have htwo : cornerFloorAtom 2 = ![-(8 * rootTen) / 25, 3 / 5, -(4 * rootTen) / 25] := rfl
  have hthreeAtom : cornerFloorAtom 3 = ![2, 0, -rootThree / 3] := rfl
  have hfour : cornerFloorAtom 4 = ![-1, rootThree, -rootThree / 3] := rfl
  have hfive : cornerFloorAtom 5 = ![-1, -rootThree, -rootThree / 3] := rfl
  have e0 := hreads 0
  have e1 := hreads 1
  have e2 := hreads 2
  have e3 := hreads 3
  have e4 := hreads 4
  have e5 := hreads 5
  rw [hzero, quadReading_expand form hsymmetric] at e0
  rw [hone, quadReading_expand form hsymmetric] at e1
  rw [htwo, quadReading_expand form hsymmetric] at e2
  rw [hthreeAtom, quadReading_expand form hsymmetric] at e3
  rw [hfour, quadReading_expand form hsymmetric] at e4
  rw [hfive, quadReading_expand form hsymmetric] at e5
  -- the axis atom kills the third diagonal entry
  have hrr : form 2 2 = 0 := by
    linear_combination (3 / 5) * e0 - (form 2 2 / 15) * hfifteen
  rw [hrr] at e1 e2 e3 e4 e5
  -- the first rim atom ties the mixed entry to the first diagonal entry
  have huu : form 0 2 = rootThree * form 0 0 := by
    linear_combination (-rootThree / 4) * e3 - (form 0 2 / 3) * hthree
  rw [huu] at e1 e2 e4 e5
  -- the second and third rim atoms tie the remaining two entries
  have hqq : form 1 1 = -form 0 0 := by
    linear_combination (1 / 6) * e4 + (1 / 6) * e5
      - (form 1 1 / 3 + 2 * form 0 0 / 9) * hthree
  have hvv : form 1 2 = -(rootThree * form 0 1) := by
    linear_combination (1 / 4) * e5 - (1 / 4) * e4 - (form 1 2 / 3) * hthree
  rw [hqq, hvv] at e1 e2
  -- the two zero-weight atoms close the last two parameters
  have hg1 : -form 0 0 + 9 * rootThree * form 0 0
      + 3 * rootTen * form 0 1 * (2 - rootThree) = 0 := by
    linear_combination (125 / 8) * e1 - (9 / 10) * form 0 0 * (1 + rootThree) * hten
  have hg2 : 415 * form 0 0 + 640 * rootThree * form 0 0
      - 120 * rootTen * form 0 1 * (2 - rootThree) = 0 := by
    linear_combination 625 * e2 - 64 * form 0 0 * (1 + rootThree) * hten
  have hsum : form 0 0 * (375 + 1000 * rootThree) = 0 := by
    linear_combination 40 * hg1 + hg2
  have hpp : form 0 0 = 0 := by
    have hpos : 0 < 375 + 1000 * rootThree := by
      have := rootThree_pos; linarith
    rcases mul_eq_zero.mp hsum with h | h
    · exact h
    · exact absurd h (ne_of_gt hpos)
  have hss : form 0 1 * (3 * rootTen * (2 - rootThree)) = 0 := by
    linear_combination hg1 - (9 * rootThree - 1) * hpp
  have hs : form 0 1 = 0 := by
    have hpos : 0 < 3 * rootTen * (2 - rootThree) := by
      have h1 := rootTen_pos
      have h2 := rootThree_lt_two
      nlinarith
    rcases mul_eq_zero.mp hss with h | h
    · exact h
    · exact absurd h (ne_of_gt hpos)
  -- every entry is zero
  have hqz : form 1 1 = 0 := by rw [hqq, hpp]; ring
  have huz : form 0 2 = 0 := by rw [huu, hpp]; ring
  have hvz : form 1 2 = 0 := by rw [hvv, hs]; ring
  have hten' : form 1 0 = form 0 1 := by
    have h := congrFun (congrFun hsymmetric 0) 1
    simpa [Matrix.transpose_apply] using h
  have htwenty' : form 2 0 = form 0 2 := by
    have h := congrFun (congrFun hsymmetric 0) 2
    simpa [Matrix.transpose_apply] using h
  have htwentyone' : form 2 1 = form 1 2 := by
    have h := congrFun (congrFun hsymmetric 1) 2
    simpa [Matrix.transpose_apply] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply] <;>
    first
      | exact hpp
      | exact hs
      | exact hqz
      | exact huz
      | exact hvz
      | exact hrr
      | exact hten'.trans hs
      | exact htwenty'.trans huz
      | exact htwentyone'.trans hvz

/-! ## Part 3 — the verdict -/

/-- **THE COMMON QUADRIC DOES NOT SEPARATE THE WEIGHT BOUNDARY FROM THE TARGET.**
One statement carrying the death of the currency.

The weight-boundary witness attains the producer bound with EQUALITY at a rim
pair and at a mixed pair of its generic dominators, and it carries no common
quadric.  A primitive tie carries no common quadric either.  So the clause takes
the same value on both objects, and a proof of
`Gtz.GenericStratumClosedSixThree` that reaches a contradiction through a common
quadric must fail at the witness.

The three dead currencies fail for one shared reason.  The squared area is
Parseval read at one unit vector, the off-pair moment is Parseval read at one
adjugate quadric (`Gtz.trace_adjugate_pairGapMatrix`), and the common quadric is
primitivity renamed.  None of them is independent of the hypotheses. -/
theorem quadricCurrency_does_not_separate :
    (2 * (cornerFloorWeight 3 + cornerFloorWeight 4)
          * pairGapMinor (cornerFloorAtom 3) (cornerFloorAtom 4)
        + cornerFloorWeight 3 * (leverageOf (cornerFloorAtom 4) - 1)
        + cornerFloorWeight 4 * (leverageOf (cornerFloorAtom 3) - 1)
      = (leverageOf (cornerFloorAtom 3) - 1) + (leverageOf (cornerFloorAtom 4) - 1))
    ∧ (2 * (cornerFloorWeight 0 + cornerFloorWeight 3)
          * pairGapMinor (cornerFloorAtom 0) (cornerFloorAtom 3)
        + cornerFloorWeight 0 * (leverageOf (cornerFloorAtom 3) - 1)
        + cornerFloorWeight 3 * (leverageOf (cornerFloorAtom 0) - 1)
      = (leverageOf (cornerFloorAtom 0) - 1) + (leverageOf (cornerFloorAtom 3) - 1))
    ∧ HasNoCommonQuadric cornerFloorAtom
    ∧ (∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
        HasNoCommonQuadric D.atom) :=
  ⟨cornerFloor_pairProducer_tight_threeFour, cornerFloor_pairProducer_tight_zeroThree,
    cornerFloor_hasNoCommonQuadric, hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie⟩

end Gtz
