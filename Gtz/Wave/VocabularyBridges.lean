import Gtz.Wave.KernelChartLaws
import Gtz.Wave.InsertionDowndateLedger
import Gtz.Wave.CoReadingDowndate
import Gtz.Wave.GhostBlockCore
import Gtz.Wave.ResolventProjectionLaw
import Gtz.Wave.AbundantCoveringLaw
import Gtz.Wave.DeflationConeCensus
import Gtz.Wave.FourSetCoweightCap
import Gtz.Design.PivotGramIdempotent
import Gtz.Design.RankTwoTieCriterion
import Gtz.Design.LeverageCapDecision
import Gtz.Design.GeneralRankAveraging
import Gtz.Quantitative.GoodTripleGraph
import Gtz.Quantitative.PairRungRow
import Gtz.Wave.ElliptopeGapBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# One object, many names: the pair minor and the resolvent reading

This module joins clusters of the tree that name the same scalar and never cite
each other.  Every bridge here is `rfl`.  A bridge costs nothing to check and it
lets a theorem proved in one vocabulary feed a lane that speaks another.

## 1. The pair minor has six names

The scalar is the two by two principal minor of `Gram - 1` at a pair of atoms:

  `(l_a - 1) * (l_b - 1) - <g_a, g_b>^2` .

Six definitions in this tree carry it.  Three of the six are stated at any rank
and three are stated at rank three only:

- `Gtz.excessPairMinor`, at any rank, in `Gtz/Wave/KernelChartLaws.lean`
- `Gtz.pairGapForm`, at any rank, in `Gtz/Design/RankTwoTieCriterion.lean`
- `Gtz.pairGapExcessOf`, at any rank, in `Gtz/Design/GeneralRankAveraging.lean`
- `Gtz.pairGapMinor`, on two vectors of `Fin 3`, in `Gtz/Design/TripleGramSylvester.lean`
- `Gtz.pairMinor`, at rank three, in `Gtz/Quantitative/GoodTripleGraph.lean`
- `Gtz.pairMinorOffPivot`, at rank three, in `Gtz/Design/LeverageCapDecision.lean`.

One bridge of the fifteen was landed before this module,
`Gtz.pairGapForm_eq_pairGapMinor` in `Gtz/Wave/PlaneShadowPairBridge.lean`.

Three OTHER pair scalars of the tree are NOT this one, and this module states no
bridge to them.  `Gtz.coPairMinor` is the whitened four-set decision.
`Gtz.pairCapSlack` is the weighted complement determinant.  `Gtz.coPairing` is a
resolvent reading.  The three have different zero sets.

## 2. The row law of the pair minor is landed four times

The weighted row total of the pair minor against a fixed atom is a function of
that atom's leverage and of the rank alone.  Four modules prove it, in four
vocabularies, by three different routes, and no module cites two of them:

- `Gtz.sum_weight_mul_excessPairMinor`, any rank, by Parseval read twice
- `Gtz.sum_weight_mul_pairGapForm`, any rank, by Parseval read twice
- `Gtz.sum_weight_mul_pairMinor_row`, rank three, by the excess budget
- `Gtz.sum_weight_mul_pairGapMinor`, rank three, by the determinant insertion law.

The two rank-three right sides read `l_c - 2`.  The two general-rank right sides
read `(k - 1) * (l_c - 1) - l_c` and `(k - 2) * l_c - (k - 1)`.  The four agree.
Part 2 records that agreement and closes the two vocabularies that had no row
law of their own, `Gtz.pairMinorOffPivot` and `Gtz.pairGapExcessOf`.

## 3. The resolvent reading has four names, and the four clusters never meet

Write `W = subsetSum D univ - 1`.  The scalar is `g_a . (W⁻¹ *ᵥ g_b)`.  Four
definitions carry it, in 34 files, and NO file of the tree mentions two of the
four names:

- `Gtz.coPairing`, any rank, 9 files, the co-reading chart
- `Gtz.sixSetPivot`, rank three, 16 files, the corner and ghost-block cluster
- `Gtz.fullPivotGram`, any rank, 4 files, the idempotent cluster
- `Gtz.resolventReading`, any rank, 5 files, the projection law.

`Gtz.coPairing` reads the inverse through `Gtz.totalGap`, which is a definition
for `subsetSum D univ - 1`.  The other three inline that matrix.

Two consequences of the third part are larger than the bridges themselves.
First, the diagonal of the reading is the campaign's `Gtz.pivot` at the full
selection, and no module of the tree names both.  Second, the projection law of
the reading is landed twice, in two modules that never cite each other.

## 4. The gap quadratic form is landed three times

`Gtz.gap_quadForm` states the expansion at any rank.  Two rank-three copies of
the same statement exist under different names.  Part 4 shows that each rank-three
copy is the instance of the general law, so a future lane can use the general one.
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the six names of the pair minor -/

section PairMinorBridges

/-- The kernel chart minor and the rank-two criterion form are one definition at
every rank. -/
theorem excessPairMinor_eq_pairGapForm (D : WeightedDesign m k) (c d : Fin m) :
    excessPairMinor D c d = pairGapForm D c d := rfl

/-- The kernel chart minor and the general-rank averaging minor are one
definition at every rank. -/
theorem excessPairMinor_eq_pairGapExcessOf (D : WeightedDesign m k) (c d : Fin m) :
    excessPairMinor D c d = pairGapExcessOf D c d := rfl

/-- The rank-two criterion form and the general-rank averaging minor are one
definition at every rank. -/
theorem pairGapForm_eq_pairGapExcessOf (D : WeightedDesign m k) (c d : Fin m) :
    pairGapForm D c d = pairGapExcessOf D c d := rfl

/-- **THE ORPHAN JOINS THE STRATUM VOCABULARY.**  `Gtz.excessPairMinor` occurs in
one module of the tree.  At rank three it is the minor that the stratum
trichotomy speaks. -/
theorem excessPairMinor_eq_pairGapMinor (D : WeightedDesign m 3) (c d : Fin m) :
    excessPairMinor D c d = pairGapMinor (D.atom c) (D.atom d) := rfl

/-- The good-triple graph minor is the stratum minor. -/
theorem pairMinor_eq_pairGapMinor (D : WeightedDesign m 3) (c d : Fin m) :
    pairMinor D c d = pairGapMinor (D.atom c) (D.atom d) := rfl

/-- The leverage-cap minor and the good-triple graph minor share a body. -/
theorem pairMinorOffPivot_eq_pairMinor (D : WeightedDesign m 3) (c d : Fin m) :
    pairMinorOffPivot D c d = pairMinor D c d := rfl

/-- **THE SECOND ORPHAN JOINS.**  `Gtz.pairMinorOffPivot` occurs in one module of
the tree, and it is the stratum minor. -/
theorem pairMinorOffPivot_eq_pairGapMinor (D : WeightedDesign m 3) (c d : Fin m) :
    pairMinorOffPivot D c d = pairGapMinor (D.atom c) (D.atom d) := rfl

/-- The kernel chart minor and the good-triple graph minor agree at rank three. -/
theorem excessPairMinor_eq_pairMinor (D : WeightedDesign m 3) (c d : Fin m) :
    excessPairMinor D c d = pairMinor D c d := rfl

/-- The kernel chart minor and the leverage-cap minor agree at rank three. -/
theorem excessPairMinor_eq_pairMinorOffPivot (D : WeightedDesign m 3) (c d : Fin m) :
    excessPairMinor D c d = pairMinorOffPivot D c d := rfl

/-- The rank-two criterion form is the good-triple graph minor at rank three. -/
theorem pairGapForm_eq_pairMinor (D : WeightedDesign m 3) (c d : Fin m) :
    pairGapForm D c d = pairMinor D c d := rfl

/-- **THE ELLIPTOPE HELPER CARRIES THE PAIR MINOR.**  `Gtz.pairMinorForm` takes the
two excesses and the pairing as three loose scalars.  Fed the design's own
excesses and pairing, it is the pair minor.  The atom-level bridges
`Gtz.gapExcessOf_eq_heavyExcess` and `Gtz.gapPairingOf_eq_atomPairing` are
landed, but the assembled minor had no bridge. -/
theorem excessPairMinor_eq_pairMinorForm (D : WeightedDesign m k) (c d : Fin m) :
    excessPairMinor D c d
      = pairMinorForm (gapExcessOf D c) (gapExcessOf D d) (gapPairingOf D c d) := rfl

end PairMinorBridges

/-! ## Part 2 — the row law is one law -/

section RowLaw

/-- The general-rank row law, with the right side written as an affine function
of the leverage.  This is the shape that `Gtz.sum_weight_mul_pairGapForm` gives,
and it makes the agreement of the two general-rank laws visible. -/
theorem sum_weight_mul_excessPairMinor_affine (D : WeightedDesign m k) (c : Fin m) :
    ∑ d, D.weight d * excessPairMinor D c d
      = ((k : ℝ) - 2) * leverageOf (D.atom c) - ((k : ℝ) - 1) := by
  rw [sum_weight_mul_excessPairMinor]
  ring

/-- **THE TWO GENERAL-RANK ROW LAWS ARE ONE LAW.**  Two modules prove the row
total by two readings of Parseval, and no module cites the other.  The two
statements agree at every size and every rank. -/
theorem sum_weight_mul_excessPairMinor_eq_sum_weight_mul_pairGapForm
    (D : WeightedDesign m k) (c : Fin m) :
    ∑ d, D.weight d * excessPairMinor D c d
      = ∑ d, D.weight d * pairGapForm D c d := by
  simp only [excessPairMinor_eq_pairGapForm]

/-- **THE ROW LAW IN THE GENERAL-RANK AVERAGING VOCABULARY.**  That vocabulary
carried no row law of its own. -/
theorem sum_weight_mul_pairGapExcessOf (D : WeightedDesign m k) (c : Fin m) :
    ∑ d, D.weight d * pairGapExcessOf D c d
      = ((k : ℝ) - 2) * leverageOf (D.atom c) - ((k : ℝ) - 1) := by
  simp only [← excessPairMinor_eq_pairGapExcessOf]
  exact sum_weight_mul_excessPairMinor_affine D c

/-- The general-rank row law at rank three reads the rank-three law back. -/
theorem sum_weight_mul_excessPairMinor_rank_three (D : WeightedDesign m 3) (c : Fin m) :
    ∑ d, D.weight d * excessPairMinor D c d = leverageOf (D.atom c) - 2 := by
  rw [sum_weight_mul_excessPairMinor_affine]
  push_cast
  ring

/-- **THE ROW LAW IN THE LEVERAGE-CAP VOCABULARY.**  That vocabulary carried no
row law of its own.  It is the last of the six that had none. -/
theorem sum_weight_mul_pairMinorOffPivot (D : WeightedDesign m 3) (c : Fin m) :
    ∑ d, D.weight d * pairMinorOffPivot D c d = leverageOf (D.atom c) - 2 := by
  simp only [pairMinorOffPivot_eq_pairMinor]
  exact sum_weight_mul_pairMinor_row D c

/-- **THE TWO RANK-THREE ROW LAWS ARE ONE LAW.**  One module proves the row total
by the excess budget and the other by the determinant insertion law.  Neither
cites the other. -/
theorem sum_weight_mul_pairMinor_row_eq_sum_weight_mul_pairGapMinor
    (D : WeightedDesign m 3) (c : Fin m) :
    ∑ d, D.weight d * pairMinor D c d
      = ∑ d, D.weight d * pairGapMinor (D.atom c) (D.atom d) := by
  simp only [pairMinor_eq_pairGapMinor]

/-- **THE DIAGONAL TERM IS THE HEAVY OBSTRUCTION.**  The row law splits into the
atom's own term and the row off the diagonal.  At a heavy atom the leverage
passes one, so the diagonal term is strictly negative, and the off-diagonal
terms carry the whole balance.

Two modules already carry this split in the `Gtz.pairGapMinor` vocabulary:
`Gtz.sum_erase_weight_mul_pairGapMinor` in `Gtz/Wave/PlaneShadowPairBridge.lean`
and `Gtz.atomPairMinor_offDiag_mass` in `Gtz/Wave/AtomWedgeMass.lean`.  Do not
derive the split a fourth time.  Use one of the three, and a bridge above. -/
theorem sum_erase_weight_mul_excessPairMinor (D : WeightedDesign m 3) (c : Fin m) :
    ∑ d ∈ Finset.univ.erase c, D.weight d * excessPairMinor D c d
      = (leverageOf (D.atom c) - 2)
        - D.weight c * (1 - 2 * leverageOf (D.atom c)) := by
  have hrow := sum_weight_mul_excessPairMinor_rank_three D c
  have hsplit : ∑ d, D.weight d * excessPairMinor D c d
      = D.weight c * excessPairMinor D c c
        + ∑ d ∈ Finset.univ.erase c, D.weight d * excessPairMinor D c d :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ c)).symm
  rw [hsplit, excessPairMinor_self] at hrow
  linarith

end RowLaw

/-! ## Part 3 — the four names of the resolvent reading -/

section ResolventBridges

/-- The co-reading chart and the projection law read the same resolvent. -/
theorem coPairing_eq_resolventReading (D : WeightedDesign m k) (a b : Fin m) :
    coPairing D a b = resolventReading D a b := rfl

/-- The idempotent cluster and the projection law read the same resolvent. -/
theorem fullPivotGram_eq_resolventReading (D : WeightedDesign m k) (a b : Fin m) :
    fullPivotGram D a b = resolventReading D a b := rfl

/-- The co-reading chart and the idempotent cluster read the same resolvent. -/
theorem coPairing_eq_fullPivotGram (D : WeightedDesign m k) (a b : Fin m) :
    coPairing D a b = fullPivotGram D a b := rfl

/-- **THE CORNER CLUSTER JOINS THE PROJECTION LAW.**  `Gtz.sixSetPivot` carries
the corner refusal census, the outside frame laws and the refusal direction
selector.  It is the resolvent reading at rank three. -/
theorem sixSetPivot_eq_resolventReading (D : WeightedDesign m 3) (a b : Fin m) :
    sixSetPivot D a b = resolventReading D a b := rfl

/-- **THE CORNER CLUSTER JOINS THE WHITENED CHART.**  The two lanes that speak the
two halves of this vocabulary meet here. -/
theorem sixSetPivot_eq_coPairing (D : WeightedDesign m 3) (a b : Fin m) :
    sixSetPivot D a b = coPairing D a b := rfl

/-- The corner cluster and the idempotent cluster read the same resolvent. -/
theorem sixSetPivot_eq_fullPivotGram (D : WeightedDesign m 3) (a b : Fin m) :
    sixSetPivot D a b = fullPivotGram D a b := rfl

/-- The diagonal of the co-reading chart is the total gap reading. -/
theorem coPairing_self_eq_totalGapReading (D : WeightedDesign m k) (c : Fin m) :
    coPairing D c c = totalGapReading D c := rfl

/-- **THE CO-READING DIAGONAL IS THE PIVOT.**  `Gtz.totalGapReading` occurs in 18
modules of the tree and `Gtz.pivot D Finset.univ` occurs in 17, and no module
mentions the two.  The domination criterion `Gtz.erase_dominates_iff_pivot_le_one`
speaks the pivot.  The transport theorem
`Gtz.totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree` speaks the
reading.  This bridge lets the second feed the first. -/
theorem totalGapReading_eq_pivot_univ (D : WeightedDesign m k) (c : Fin m) :
    totalGapReading D c = pivot D Finset.univ c := by
  rw [totalGapReading, totalGap, pivot_eq_dot]

/-- The diagonal of the co-reading chart is the pivot at the full selection. -/
theorem coPairing_self_eq_pivot_univ (D : WeightedDesign m k) (c : Fin m) :
    coPairing D c c = pivot D Finset.univ c := by
  rw [coPairing_self_eq_totalGapReading, totalGapReading_eq_pivot_univ]

/-- **THE PROJECTION LAW IS LANDED TWICE.**  `Gtz.sum_coweight_mul_fullPivotGram_mul`
and `Gtz.sum_coWeight_mul_resolventReading_mul` are one statement at every size and
rank, with the same hypothesis, proved by two routes in two modules that never
cite each other.  This theorem derives the idempotent cluster's form from the
projection law's form, and the bridge above carries it. -/
theorem sum_coWeight_mul_fullPivotGram_mul_flat (D : WeightedDesign m k) (hm : 2 ≤ m)
    (a b : Fin m) :
    ∑ c, (1 - D.weight c) * fullPivotGram D a c * fullPivotGram D c b
      = fullPivotGram D a b := by
  simp only [fullPivotGram_eq_resolventReading]
  exact sum_coWeight_mul_resolventReading_mul D hm a b

end ResolventBridges

/-! ## Part 4 — the gap quadratic form is one law -/

section QuadFormBridges

/-- The deflation census expansion is the instance of the general-rank law. -/
theorem quadForm_subsetSum_gap_eq_gap_quadForm (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe)
      = (∑ c ∈ C, (D.atom c ⬝ᵥ probe) ^ 2) - probe ⬝ᵥ probe :=
  gap_quadForm D C probe

/-- **THE FOUR-SET CAP COPY IS THE INSTANCE TOO.**  `Gtz.quadForm_subsetSum_gap`
and `Gtz.quadForm_subsetSum_sub_one` are the SAME statement, letter for letter,
under two names in two modules.  There is nothing to bridge between the two.
Both are the rank-three instance of `Gtz.gap_quadForm`, which holds at every
rank.  A future lane must use the general law, and a maintainer can delete the
two rank-three copies. -/
theorem quadForm_subsetSum_sub_one_eq_gap_quadForm (D : WeightedDesign m 3)
    (F : Finset (Fin m)) (zv : Fin 3 → ℝ) :
    zv ⬝ᵥ ((subsetSum D F - 1) *ᵥ zv)
      = (∑ a ∈ F, (D.atom a ⬝ᵥ zv) ^ 2) - zv ⬝ᵥ zv :=
  gap_quadForm D F zv

end QuadFormBridges

end Gtz
