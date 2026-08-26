import Gtz.Wave.NoPairCircuit
import Gtz.Wave.SharedPrivateComplementEigen
import Gtz.Wave.SharedPrivateIdenticalAttack

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The two split residues, with the singular mixed triples supplied

The pair branch of the shared-private circuit road survives in one shape
only.  Two basis slots carry supports `{A, B, X}` and `{A, B, Y}` with
four distinct atoms, and the circuit label lives on the two slots.  The
branch splits again on the wedge of the two columns at the shared pair.

`Gtz/Wave/NoPairCircuit.lean` proves that both mixed triples of the union
carry a singular shifted gap block.  The law is unconditional.  It reads
no budget, no wedge and no chart value.  This module spends it.

The live-wedge residue carries the two foreign rows as hypotheses, so the
two determinant laws apply to it word for word.  The dead-wedge residue
does not carry them, but the foreign tightness of a pair circuit supplies
them at the datum.

The dead-wedge residue also carries the singular pair minor on the two
private atoms.  A singular pair minor turns each mixed triple determinant
into a perfect square, and a square that vanishes gives a LINEAR law.
The `X` column and the `Y` column of the shifted gap agree, up to one
ratio, at every atom of the union.

## What this module changes

Each singular residue below is the old residue with the new equations
appended.  A proof of the singular residue is a proof of the old one, so
each open residue becomes strictly weaker.  The cell assembly runs on the
two weakened residues and the wide residue.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.column_eq_of_saturated_tripleDet` — **THE COLUMN LAW**: a singular
  pair minor plus a singular mixed triple give `d_Y * g_AX = g_XY * g_AY`.
* `Gtz.column_eq_of_saturated_tripleDet'` — the same law at the other
  private atom.
* `Gtz.SharedPrivateData.splitPair_foreign_row` — the foreign row of a
  pair circuit is dead, not merely proportional.
* `Gtz.SharedPrivateData.splitPair_saturated_column_eq` — the column law
  at the datum, at one shared atom.
* `Gtz.gapBlock_rankOne_core` and
  `Gtz.SharedPrivateData.splitPair_saturated_gapBlockRankOne` — **THE
  CORNER DICHOTOMY**: three of the six minors of the mixed triple already
  vanish, so one more vanishing minor makes the whole block a rank-one
  square.
* `Gtz.SharedPrivateData.splitPair_saturated_triple_ratio_budget` and
  `Gtz.SharedPrivateData.splitPair_saturated_triple_shifted_sum_le_one` —
  the three-term budgets of that branch.  The residue pays a two-term
  budget only.
* `Gtz.SharedPrivateCircuitSplitWedgeImpureSingularClosed` and
  `Gtz.sharedPrivateCircuitSplitWedgeImpureClosed_of_singular` — the
  live-wedge residue with the two singular mixed triples supplied.
* `Gtz.SharedPrivateCircuitSplitPairSaturatedSingularClosed` and
  `Gtz.sharedPrivateCircuitSplitPairSaturatedClosed_of_singular` — the
  dead-wedge residue with the four column laws supplied.
* `Gtz.cellAssembly_sixThree_of_singularSplitResidues` — the deciding
  cell on the two weakened residues and the wide residue.

## Vacuity

Every datum statement quantifies over shared-private data, and no such
datum exists if `Gtz.GtzWeighted 6 3` holds.  The assembly theorem is
conditional on its hypotheses and carries no vacuity.
-/

namespace Gtz

open Matrix

/-! ## Layer 1 — a singular pair minor turns a singular triple linear -/

/-- **THE COLUMN LAW.**  A symmetric three-block whose lower pair minor
vanishes has a determinant that is a perfect square, up to the positive
factor `diagY`.  A vanishing determinant then gives one linear law.

The identity behind the proof is
`(diagY * crossAX - crossXY * crossAY) ^ 2
  = (diagX * diagY - crossXY ^ 2) * (diagA * diagY - crossAY ^ 2)
    - diagY * det`.
The first product dies on the pair minor and the second dies on the
determinant. -/
theorem column_eq_of_saturated_tripleDet
    {diagA diagX diagY crossAX crossAY crossXY : ℝ}
    (hminor : crossXY * crossXY = diagX * diagY)
    (hdet : diagA * (diagX * diagY - crossXY * crossXY)
        - crossAX * (crossAX * diagY - crossXY * crossAY)
        + crossAY * (crossAX * crossXY - diagX * crossAY) = 0) :
    diagY * crossAX = crossXY * crossAY := by
  have hsq : (diagY * crossAX - crossXY * crossAY) ^ 2 = 0 := by
    linear_combination (crossAY * crossAY - diagA * diagY) * hminor - diagY * hdet
  linear_combination sq_eq_zero_iff.mp hsq

/-- **THE COLUMN LAW AT THE OTHER PRIVATE ATOM.**  The same block read
from the other corner of the singular pair. -/
theorem column_eq_of_saturated_tripleDet'
    {diagA diagX diagY crossAX crossAY crossXY : ℝ}
    (hminor : crossXY * crossXY = diagX * diagY)
    (hdet : diagA * (diagX * diagY - crossXY * crossXY)
        - crossAX * (crossAX * diagY - crossXY * crossAY)
        + crossAY * (crossAX * crossXY - diagX * crossAY) = 0) :
    diagX * crossAY = crossXY * crossAX := by
  have hsq : (diagX * crossAY - crossXY * crossAX) ^ 2 = 0 := by
    linear_combination (crossAX * crossAX - diagA * diagX) * hminor - diagX * hdet
  linear_combination sq_eq_zero_iff.mp hsq

/-- **THE RANK-ONE COMPLETION.**  A symmetric three-block with a live
first diagonal, two vanishing minors at that corner and one column law
carries the two remaining minors of a rank-one square.  The block is
therefore a rank-one square, and it pays the triple budget. -/
theorem gapBlock_rankOne_core
    {diagX diagY diagB crossXY crossXB crossYB : ℝ} (hposX : 0 < diagX)
    (hminor : crossXY * crossXY = diagX * diagY)
    (hcorner : crossXB * crossXB = diagX * diagB)
    (hcolumn : diagX * crossYB = crossXY * crossXB) :
    crossYB * crossYB = diagY * diagB
      ∧ diagB * crossXY = crossXB * crossYB := by
  have hne : diagX ≠ 0 := ne_of_gt hposX
  refine ⟨?_, ?_⟩
  · refine mul_left_cancel₀ (mul_ne_zero hne hne) ?_
    linear_combination (diagX * crossYB + crossXY * crossXB) * hcolumn
      + crossXB * crossXB * hminor + diagX * diagY * hcorner
  · refine mul_left_cancel₀ hne ?_
    linear_combination -crossXB * hcolumn - crossXY * hcorner

/-! ## Layer 2 — the foreign rows and the column law at the datum -/

namespace SharedPrivateData

variable {crux : SixThreeCrux}

/-- **THE DEAD FOREIGN ROW.**  At an atom that one support carries and
the other misses, the missing column of a pair circuit is tight, and the
missing column is dead there.  The tight row is therefore zero, which is
the shape that the mixed triple law reads. -/
theorem splitPair_foreign_row (data : SharedPrivateData crux)
    {label : data.activeIndex} (hmem : label ∈ data.activeSet)
    (hpos : 0 < data.reducedWeight label)
    {slotOne slotTwo : Fin data.basisCount} (hne : slotOne ≠ slotTwo)
    (hcoeffOne : data.labelCoeff label slotOne ≠ 0)
    (hcoeffTwo : data.labelCoeff label slotTwo ≠ 0)
    (hpair : ∀ slot, slot ≠ slotOne → slot ≠ slotTwo →
      data.labelCoeff label slot = 0)
    {atomIndex : Fin 6}
    (hin : atomIndex ∈ datumTightSupport data.tightDir (data.basisLabel slotOne))
    (hout : atomIndex ∉ datumTightSupport data.tightDir (data.basisLabel slotTwo)) :
    (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotTwo)) atomIndex = 0 := by
  rw [data.pairCircuit_tight_at_foreign hmem hpos hne hcoeffOne hcoeffTwo hpair
    hin hout, data.basis_dead_of_notMem_support hout, mul_zero]

/-- **THE COLUMN LAW AT THE DATUM.**  A split pair circuit whose private
pair carries a singular minor makes the `X` column and the `Y` column of
the shifted gap proportional at the first shared atom. -/
theorem splitPair_saturated_column_eq (data : SharedPrivateData crux)
    {slotOne slotTwo : Fin data.basisCount}
    {atomA atomB atomX atomY : Fin 6}
    (hAB : atomA ≠ atomB) (hAX : atomA ≠ atomX) (hAY : atomA ≠ atomY)
    (hBX : atomB ≠ atomX) (hBY : atomB ≠ atomY)
    (hsupportOne : datumTightSupport data.tightDir (data.basisLabel slotOne)
      = {atomA, atomB, atomX})
    (hsupportTwo : datumTightSupport data.tightDir (data.basisLabel slotTwo)
      = {atomA, atomB, atomY})
    (hforeignX : (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotTwo)) atomX = 0)
    (hforeignY : (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotOne)) atomY = 0)
    (hminor : chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomY
        * chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomY
      = (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomX atomX
          - chartObjective (chartPointOfDesign crux.design))
        * (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomY atomY
          - chartObjective (chartPointOfDesign crux.design))) :
    shiftedGapDiag (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) atomY
      * chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomB atomX
    = chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomX atomY
      * chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomB atomY := by
  have hdet := data.splitPair_sharedTriple_det_eq_zero hAB hAX hAY hBX hBY
    hsupportOne hsupportTwo hforeignX hforeignY
  simp only [shiftedGapTripleDet] at hdet
  have hminor' : chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomX atomY
      * chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomX atomY
      = shiftedGapDiag (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) atomX
        * shiftedGapDiag (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) atomY := hminor
  exact column_eq_of_saturated_tripleDet hminor' hdet

/-- **THE MIXED TRIPLE GOES RANK ONE AT A VANISHING CORNER MINOR.**  Three
of the six minors of the mixed triple `{X, Y, B}` already vanish on a
saturated split pair: the private pair minor is the hypothesis, and the
two column laws are the mixed cross equations.  One more vanishing minor,
the mixed pair minor at the shared atom, closes the remaining two. -/
theorem splitPair_saturated_gapBlockRankOne (data : SharedPrivateData crux)
    {slotOne slotTwo : Fin data.basisCount}
    {atomA atomB atomX atomY : Fin 6}
    (hAB : atomA ≠ atomB) (hAX : atomA ≠ atomX) (hAY : atomA ≠ atomY)
    (hBX : atomB ≠ atomX) (hBY : atomB ≠ atomY)
    (hsupportOne : datumTightSupport data.tightDir (data.basisLabel slotOne)
      = {atomA, atomB, atomX})
    (hsupportTwo : datumTightSupport data.tightDir (data.basisLabel slotTwo)
      = {atomA, atomB, atomY})
    (hforeignX : (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotTwo)) atomX = 0)
    (hforeignY : (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotOne)) atomY = 0)
    (hminor : chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomY
        * chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomY
      = (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomX atomX
          - chartObjective (chartPointOfDesign crux.design))
        * (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomY atomY
          - chartObjective (chartPointOfDesign crux.design)))
    (hcorner : chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomB
        * chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomB
      = (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomX atomX
          - chartObjective (chartPointOfDesign crux.design))
        * (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomB atomB
          - chartObjective (chartPointOfDesign crux.design))) :
    GapBlockRankOne (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design)) atomX atomY atomB := by
  have hdet := data.splitPair_sharedTriple_det_eq_zero hAB hAX hAY hBX hBY
    hsupportOne hsupportTwo hforeignX hforeignY
  simp only [shiftedGapTripleDet] at hdet
  have hminor' : chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomX atomY
      * chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomX atomY
      = shiftedGapDiag (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) atomX
        * shiftedGapDiag (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) atomY := hminor
  have hcolumnFive := column_eq_of_saturated_tripleDet hminor' hdet
  have hcolumnFour := column_eq_of_saturated_tripleDet' hminor' hdet
  rw [chartStationaryGap_entry_symm data.hdata atomB atomX,
    chartStationaryGap_entry_symm data.hdata atomB atomY] at hcolumnFive hcolumnFour
  obtain ⟨hthree, hsix⟩ := gapBlock_rankOne_core (data.shiftedGapDiag_pos atomX)
    hminor' (by exact hcorner) hcolumnFour
  exact ⟨hminor, hcorner, hthree, hcolumnFour, hcolumnFive, hsix⟩

/-- **THE MIXED TRIPLE RATIO BUDGET.**  A saturated split pair whose mixed
pair minor vanishes at a shared atom pays the three-term ratio budget on
the mixed triple.  The residue pays a two-term budget only. -/
theorem splitPair_saturated_triple_ratio_budget (data : SharedPrivateData crux)
    {slotOne slotTwo : Fin data.basisCount}
    {atomA atomB atomX atomY : Fin 6}
    (hAB : atomA ≠ atomB) (hAX : atomA ≠ atomX) (hAY : atomA ≠ atomY)
    (hBX : atomB ≠ atomX) (hBY : atomB ≠ atomY) (hXY : atomX ≠ atomY)
    (hsupportOne : datumTightSupport data.tightDir (data.basisLabel slotOne)
      = {atomA, atomB, atomX})
    (hsupportTwo : datumTightSupport data.tightDir (data.basisLabel slotTwo)
      = {atomA, atomB, atomY})
    (hforeignX : (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotTwo)) atomX = 0)
    (hforeignY : (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotOne)) atomY = 0)
    (hminor : chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomY
        * chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomY
      = (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomX atomX
          - chartObjective (chartPointOfDesign crux.design))
        * (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomY atomY
          - chartObjective (chartPointOfDesign crux.design)))
    (hcorner : chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomB
        * chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomB
      = (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomX atomX
          - chartObjective (chartPointOfDesign crux.design))
        * (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomB atomB
          - chartObjective (chartPointOfDesign crux.design))) :
    shiftedGapDiag (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) atomX
      / (1 - (chartObjective (chartPointOfDesign crux.design)
        + (chartPointOfDesign crux.design).weight atomX))
    + shiftedGapDiag (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) atomY
      / (1 - (chartObjective (chartPointOfDesign crux.design)
        + (chartPointOfDesign crux.design).weight atomY))
    + shiftedGapDiag (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) atomB
      / (1 - (chartObjective (chartPointOfDesign crux.design)
        + (chartPointOfDesign crux.design).weight atomB))
      ≤ 1 :=
  gapBlockRankOne_saturation data.hdata.isSymmetric data.hdata.isIdempotent hXY
    (Ne.symm hBX) (Ne.symm hBY) (data.captureDiag_lt_one atomX)
    (data.captureDiag_lt_one atomY) (data.captureDiag_lt_one atomB)
    (data.shiftedGapDiag_pos atomX) (data.shiftedGapDiag_pos atomY)
    (data.shiftedGapDiag_pos atomB)
    (data.splitPair_saturated_gapBlockRankOne hAB hAX hAY hBX hBY hsupportOne
      hsupportTwo hforeignX hforeignY hminor hcorner)

/-- **THE MIXED TRIPLE PLAIN BUDGET.**  The same triple, read without the
captured denominators. -/
theorem splitPair_saturated_triple_shifted_sum_le_one (data : SharedPrivateData crux)
    {slotOne slotTwo : Fin data.basisCount}
    {atomA atomB atomX atomY : Fin 6}
    (hAB : atomA ≠ atomB) (hAX : atomA ≠ atomX) (hAY : atomA ≠ atomY)
    (hBX : atomB ≠ atomX) (hBY : atomB ≠ atomY) (hXY : atomX ≠ atomY)
    (hsupportOne : datumTightSupport data.tightDir (data.basisLabel slotOne)
      = {atomA, atomB, atomX})
    (hsupportTwo : datumTightSupport data.tightDir (data.basisLabel slotTwo)
      = {atomA, atomB, atomY})
    (hforeignX : (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotTwo)) atomX = 0)
    (hforeignY : (chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
      *ᵥ data.tightDir (data.basisLabel slotOne)) atomY = 0)
    (hminor : chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomY
        * chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomY
      = (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomX atomX
          - chartObjective (chartPointOfDesign crux.design))
        * (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomY atomY
          - chartObjective (chartPointOfDesign crux.design)))
    (hcorner : chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomB
        * chartStationaryGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight atomX atomB
      = (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomX atomX
          - chartObjective (chartPointOfDesign crux.design))
        * (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomB atomB
          - chartObjective (chartPointOfDesign crux.design))) :
    shiftedGapDiag (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) atomX
      + shiftedGapDiag (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) atomY
      + shiftedGapDiag (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) atomB ≤ 1 :=
  gapBlockRankOne_shifted_sum_le_one data.hdata.isSymmetric data.hdata.isIdempotent
    hXY (Ne.symm hBX) (Ne.symm hBY) (data.captureDiag_nonneg atomX)
    (data.captureDiag_nonneg atomY) (data.captureDiag_nonneg atomB)
    (data.captureDiag_lt_one atomX) (data.captureDiag_lt_one atomY)
    (data.captureDiag_lt_one atomB) (data.shiftedGapDiag_pos atomX)
    (data.shiftedGapDiag_pos atomY) (data.shiftedGapDiag_pos atomB)
    (data.splitPair_saturated_gapBlockRankOne hAB hAX hAY hBX hBY hsupportOne
      hsupportTwo hforeignX hforeignY hminor hcorner)

end SharedPrivateData

/-! ## Layer 3 — the two residues with the new equations supplied -/

/-- **THE LIVE-WEDGE RESIDUE WITH THE SINGULAR MIXED TRIPLES.**  The
impure live-wedge residue, together with the two determinant laws of
`Gtz/Wave/NoPairCircuit.lean`.  The two mixed triples of the four-atom
union carry a singular shifted gap block. -/
def SharedPrivateCircuitSplitWedgeImpureSingularClosed : Prop :=
  ∀ (crux : SixThreeCrux) (data : SharedPrivateData crux)
    (label : data.activeIndex),
    label ∈ data.activeSet →
    0 < data.reducedWeight label →
    ∀ slotOne slotTwo : Fin data.basisCount, slotOne ≠ slotTwo →
      data.labelCoeff label slotOne ≠ 0 →
      data.labelCoeff label slotTwo ≠ 0 →
      (∀ slot, slot ≠ slotOne → slot ≠ slotTwo →
        data.labelCoeff label slot = 0) →
      ∀ atomA atomB atomX atomY : Fin 6,
        atomA ≠ atomB → atomA ≠ atomX → atomA ≠ atomY →
        atomB ≠ atomX → atomB ≠ atomY → atomX ≠ atomY →
        datumTightSupport data.tightDir (data.basisLabel slotOne)
          = {atomA, atomB, atomX} →
        datumTightSupport data.tightDir (data.basisLabel slotTwo)
          = {atomA, atomB, atomY} →
        (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
          *ᵥ data.tightDir (data.basisLabel slotTwo)) atomX = 0 →
        (chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
          *ᵥ data.tightDir (data.basisLabel slotOne)) atomY = 0 →
        data.tightDir (data.basisLabel slotOne) atomA
            * data.tightDir (data.basisLabel slotTwo) atomB
          - data.tightDir (data.basisLabel slotOne) atomB
            * data.tightDir (data.basisLabel slotTwo) atomA ≠ 0 →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomA
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomB
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomX ≤ 2 →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomA
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomB
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomY ≤ 2 →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomB
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomX
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomY ≤ 2 →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomA
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomX
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomY ≤ 2 →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomA
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomB
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomX
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomY ≤ 3 →
        -- the two shared atoms are not both pure
        ((∀ other : Fin data.basisCount, other ≠ slotOne → other ≠ slotTwo →
            data.tightDir (data.basisLabel other) atomA = 0) →
          (∀ other : Fin data.basisCount, other ≠ slotOne → other ≠ slotTwo →
            data.tightDir (data.basisLabel other) atomB = 0) →
          False) →
        shiftedGapTripleDet (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design))
            atomA atomX atomY = 0 →
        shiftedGapTripleDet (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design))
            atomB atomX atomY = 0 →
        False

/-- **THE LIVE-WEDGE SINGULARITY BRIDGE.**  The two determinant laws are
theorems at the datum, so the singular residue closes the impure one. -/
theorem sharedPrivateCircuitSplitWedgeImpureClosed_of_singular
    (hsingular : SharedPrivateCircuitSplitWedgeImpureSingularClosed) :
    SharedPrivateCircuitSplitWedgeImpureClosed := by
  intro crux data label hmem hpos slotOne slotTwo hne hcoeffOne hcoeffTwo hpair
    atomA atomB atomX atomY hAB hAX hAY hBX hBY hXY hsupportOne hsupportTwo
    hforeignX hforeignY hwedge hbudgetOne hbudgetTwo htripleBXY htripleAXY
    hquad hpure
  exact hsingular crux data label hmem hpos slotOne slotTwo hne hcoeffOne
    hcoeffTwo hpair atomA atomB atomX atomY hAB hAX hAY hBX hBY hXY
    hsupportOne hsupportTwo hforeignX hforeignY hwedge hbudgetOne hbudgetTwo
    htripleBXY htripleAXY hquad hpure
    (data.splitPair_mixedTriple_det_eq_zero_left hAB hAX hAY hBX hBY
      hsupportOne hsupportTwo hforeignX hforeignY)
    (data.splitPair_sharedTriple_det_eq_zero hAB hAX hAY hBX hBY
      hsupportOne hsupportTwo hforeignX hforeignY)

/-- **THE DEAD-WEDGE RESIDUE WITH THE COLUMN LAWS.**  The paid dead-wedge
residue, together with the four column laws.  The `X` column and the `Y`
column of the shifted gap agree, up to one ratio, at each of the two
shared atoms. -/
def SharedPrivateCircuitSplitPairSaturatedSingularClosed : Prop :=
  ∀ (crux : SixThreeCrux) (data : SharedPrivateData crux)
    (label : data.activeIndex),
    label ∈ data.activeSet →
    0 < data.reducedWeight label →
    ∀ slotOne slotTwo : Fin data.basisCount, slotOne ≠ slotTwo →
      data.labelCoeff label slotOne ≠ 0 →
      data.labelCoeff label slotTwo ≠ 0 →
      (∀ slot, slot ≠ slotOne → slot ≠ slotTwo →
        data.labelCoeff label slot = 0) →
      ∀ atomA atomB atomX atomY : Fin 6,
        atomA ≠ atomB → atomA ≠ atomX → atomA ≠ atomY →
        atomB ≠ atomX → atomB ≠ atomY → atomX ≠ atomY →
        datumTightSupport data.tightDir (data.basisLabel slotOne)
          = {atomA, atomB, atomX} →
        datumTightSupport data.tightDir (data.basisLabel slotTwo)
          = {atomA, atomB, atomY} →
        data.tightDir label atomA = 0 →
        data.tightDir label atomB = 0 →
        chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomX atomY
            * chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomX atomY
          = (chartStationaryGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight atomX atomX
              - chartObjective (chartPointOfDesign crux.design))
            * (chartStationaryGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight atomY atomY
              - chartObjective (chartPointOfDesign crux.design)) →
        (∀ atomIndex, atomIndex ≠ atomX → atomIndex ≠ atomY →
          data.tightDir label atomIndex = 0) →
        data.tightDir label atomX ≠ 0 →
        data.tightDir label atomY ≠ 0 →
        chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomA atomX
            * chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomB atomY
          = chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomA atomY
            * chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomB atomX →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomX
          / (1 - (chartObjective (chartPointOfDesign crux.design)
            + (chartPointOfDesign crux.design).weight atomX))
        + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomY
          / (1 - (chartObjective (chartPointOfDesign crux.design)
            + (chartPointOfDesign crux.design).weight atomY)) ≤ 1 →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomX
          + shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomY ≤ 1 →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomY
          * chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomA atomX
          = chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomX atomY
            * chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomA atomY →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomX
          * chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomA atomY
          = chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomX atomY
            * chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomA atomX →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomY
          * chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomB atomX
          = chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomX atomY
            * chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomB atomY →
        shiftedGapDiag (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) atomX
          * chartStationaryGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight atomB atomY
          = chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomX atomY
            * chartStationaryGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight atomB atomX →
        False

/-- **THE DEAD-WEDGE SINGULARITY BRIDGE.**  The foreign rows of a pair
circuit are dead at the datum, so the two mixed triple determinants
vanish.  A singular private pair then makes each determinant a perfect
square, and the four column laws follow.  The singular residue closes the
paid one. -/
theorem sharedPrivateCircuitSplitPairSaturatedClosed_of_singular
    (hsingular : SharedPrivateCircuitSplitPairSaturatedSingularClosed) :
    SharedPrivateCircuitSplitPairSaturatedClosed := by
  classical
  intro crux data label hmem hpos slotOne slotTwo hne hcoeffOne hcoeffTwo hpair
    atomA atomB atomX atomY hAB hAX hAY hBX hBY hXY hsupportOne hsupportTwo
    hdeadA hdeadB hminor hsupp hliveX hliveY hparallel hratio hplain
  have hinX : atomX ∈ datumTightSupport data.tightDir (data.basisLabel slotOne) := by
    rw [hsupportOne]; simp
  have houtX : atomX ∉ datumTightSupport data.tightDir (data.basisLabel slotTwo) := by
    rw [hsupportTwo]
    simp [Ne.symm hAX, Ne.symm hBX, hXY]
  have hinY : atomY ∈ datumTightSupport data.tightDir (data.basisLabel slotTwo) := by
    rw [hsupportTwo]; simp
  have houtY : atomY ∉ datumTightSupport data.tightDir (data.basisLabel slotOne) := by
    rw [hsupportOne]
    simp [Ne.symm hAY, Ne.symm hBY, Ne.symm hXY]
  have hforeignX := data.splitPair_foreign_row hmem hpos hne hcoeffOne hcoeffTwo
    hpair hinX houtX
  have hforeignY := data.splitPair_foreign_row hmem hpos (Ne.symm hne) hcoeffTwo
    hcoeffOne (fun slot hone htwo => hpair slot htwo hone) hinY houtY
  have hminor' : chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomX atomY
      * chartStationaryGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight atomX atomY
      = shiftedGapDiag (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) atomX
        * shiftedGapDiag (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) atomY := hminor
  have hdetA := data.splitPair_mixedTriple_det_eq_zero_left hAB hAX hAY hBX hBY
    hsupportOne hsupportTwo hforeignX hforeignY
  have hdetB := data.splitPair_sharedTriple_det_eq_zero hAB hAX hAY hBX hBY
    hsupportOne hsupportTwo hforeignX hforeignY
  simp only [shiftedGapTripleDet] at hdetA hdetB
  exact hsingular crux data label hmem hpos slotOne slotTwo hne hcoeffOne
    hcoeffTwo hpair atomA atomB atomX atomY hAB hAX hAY hBX hBY hXY
    hsupportOne hsupportTwo hdeadA hdeadB hminor hsupp hliveX hliveY hparallel
    hratio hplain
    (column_eq_of_saturated_tripleDet hminor' hdetA)
    (column_eq_of_saturated_tripleDet' hminor' hdetA)
    (column_eq_of_saturated_tripleDet hminor' hdetB)
    (column_eq_of_saturated_tripleDet' hminor' hdetB)

/-! ## Layer 4 — the cell on the two weakened residues -/

/-- **THE CELL ON THE TWO SINGULAR SPLIT RESIDUES.**  The wide-residue
road, with each split residue replaced by its weaker singular form.  The
identical residue is absent, because the pair fold removes that branch. -/
theorem cellAssembly_sixThree_of_singularSplitResidues
    (hwide : RankFourCaptureLineWideFlooredClosed)
    (hfiveOne : RankFiveSupportTwoClosed)
    (hfiveDense : RankFiveDenseClosed)
    (hsixOne : RankSixSupportTwoClosed)
    (hsixDense : RankSixDenseClosed)
    (hwedgeLive : SharedPrivateCircuitSplitWedgeImpureSingularClosed)
    (hwedgeDead : SharedPrivateCircuitSplitPairSaturatedSingularClosed)
    (hwideCircuit : SharedPrivateCircuitWideDistinctClosed) :
    GtzWeighted 6 3 :=
  cellAssembly_sixThree_of_wideResidue_of_foldLattice hwide hfiveOne hfiveDense
    hsixOne hsixDense
    (sharedPrivateCircuitSplitWedgeImpureClosed_of_singular hwedgeLive)
    (sharedPrivateCircuitSplitPairSaturatedClosed_of_singular hwedgeDead)
    hwideCircuit

/-- The rank-three payoff of the road on the two singular split
residues. -/
theorem gtzWeightedAll_three_of_singularSplitResidues
    (hwide : RankFourCaptureLineWideFlooredClosed)
    (hfiveOne : RankFiveSupportTwoClosed)
    (hfiveDense : RankFiveDenseClosed)
    (hsixOne : RankSixSupportTwoClosed)
    (hsixDense : RankSixDenseClosed)
    (hwedgeLive : SharedPrivateCircuitSplitWedgeImpureSingularClosed)
    (hwedgeDead : SharedPrivateCircuitSplitPairSaturatedSingularClosed)
    (hwideCircuit : SharedPrivateCircuitWideDistinctClosed) :
    GtzWeightedAll 3 :=
  gtzWeightedAll_three_of_wideResidue_of_foldLattice hwide hfiveOne hfiveDense
    hsixOne hsixDense
    (sharedPrivateCircuitSplitWedgeImpureClosed_of_singular hwedgeLive)
    (sharedPrivateCircuitSplitPairSaturatedClosed_of_singular hwedgeDead)
    hwideCircuit

end Gtz
