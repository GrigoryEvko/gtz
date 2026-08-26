import Gtz.Wave.CellAssemblyAudit
import Gtz.Wave.SharedPrivatePairFold

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The circuit road on three residues, and the paid wide residue

The wide-residue road to the deciding cell asks for five upper closures
and the circuit residues of the impure lattice.  The assembly of
`Gtz/Wave/CellAssemblyAudit.lean` names FOUR circuit residues.  The pair
fold of `Gtz/Wave/SharedPrivatePairFold.lean` needs THREE: the fold
rebases a support-paired Gram core onto a diagonal one, and the landed
diagonal kill closes that branch with no residue.  This module records
the road on three residues, and it pays two landed laws into the wide
residue.

The identical residue.  `Gtz.sharedPrivateKilled_of_foldLattice` splits
on one predicate: every nonzero off-diagonal Gram entry joins two slots
of equal support, or one entry joins two slots of different support.
The first branch dies at `Gtz.SharedPrivateData.false_of_supportPaired_gram`.
The second branch gives a positive label on two slots of different
support, and that label is a split circuit or a wide circuit.  No branch
asks for the identical residue.

The two payments.  A wide circuit carries a coefficient on three slots
or more.  The outside pairing law says that an atom outside the label
block which one live support carries sits in a second live support.  The
pin privacy law says that the private coefficient dies when the pin atom
sits outside the label block.  Both laws are landed, and the paid
residue below carries them as hypotheses.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.cellAssembly_sixThree_of_wideResidue_of_foldLattice` — **THE CELL
  ON THREE CIRCUIT RESIDUES**: the deciding cell from the wide residue,
  the four rung closures and the three circuit residues of the fold
  lattice.  The identical residue is absent.
* `Gtz.gtzWeightedAll_three_of_wideResidue_of_foldLattice` — the
  rank-three payoff of the same road.
* `Gtz.cellAssembly_identicalResidue_unused` — the same conclusion with
  the identical residue present and unread.
* `Gtz.SharedPrivateCircuitWideDistinctPairedClosed` — **THE PAID WIDE
  RESIDUE**: the distinct wide residue with the outside pairing law and
  the pin privacy law as hypotheses.
* `Gtz.sharedPrivateCircuitWideDistinctClosed_of_paired` — **THE WIDE
  PAYMENT BRIDGE**: the two added hypotheses are theorems at the datum.
  The paid residue closes the plain one.
* `Gtz.cellAssembly_sixThree_of_wideResidue_of_paidFoldLattice` — the
  cell on the two split residues and the paid wide residue.

## Vacuity

Every datum statement quantifies over shared-private data, and no such
datum exists if `Gtz.GtzWeighted 6 3` holds.  The assembly theorems are
conditional on their hypotheses and carry no vacuity.
-/

namespace Gtz

/-! ## Layer 1 — the cell on three circuit residues -/

/-- **THE CELL ON THREE CIRCUIT RESIDUES.**  The wide-residue road with
the shared-private pair of the upper closures supplied by the fold
lattice.  The identical residue of the impure lattice is not a
hypothesis. -/
theorem cellAssembly_sixThree_of_wideResidue_of_foldLattice
    (hwide : RankFourCaptureLineWideFlooredClosed)
    (hfiveOne : RankFiveSupportTwoClosed)
    (hfiveDense : RankFiveDenseClosed)
    (hsixOne : RankSixSupportTwoClosed)
    (hsixDense : RankSixDenseClosed)
    (hwedgeLive : SharedPrivateCircuitSplitWedgeImpureClosed)
    (hwedgeDead : SharedPrivateCircuitSplitPairSaturatedClosed)
    (hwideCircuit : SharedPrivateCircuitWideDistinctClosed) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_wideResidue_of_upperClosures hwide hfiveOne
    (rankFiveSharedPrivateClosed_of_foldLattice hwedgeLive hwedgeDead
      hwideCircuit)
    hfiveDense hsixOne
    (rankSixSharedPrivateClosed_of_foldLattice hwedgeLive hwedgeDead
      hwideCircuit)
    hsixDense

/-- The rank-three payoff of the road on three circuit residues. -/
theorem gtzWeightedAll_three_of_wideResidue_of_foldLattice
    (hwide : RankFourCaptureLineWideFlooredClosed)
    (hfiveOne : RankFiveSupportTwoClosed)
    (hfiveDense : RankFiveDenseClosed)
    (hsixOne : RankSixSupportTwoClosed)
    (hsixDense : RankSixDenseClosed)
    (hwedgeLive : SharedPrivateCircuitSplitWedgeImpureClosed)
    (hwedgeDead : SharedPrivateCircuitSplitPairSaturatedClosed)
    (hwideCircuit : SharedPrivateCircuitWideDistinctClosed) :
    GtzWeightedAll 3 :=
  gtzWeightedAll_three_of_wideResidue_of_upperClosures hwide hfiveOne
    (rankFiveSharedPrivateClosed_of_foldLattice hwedgeLive hwedgeDead
      hwideCircuit)
    hfiveDense hsixOne
    (rankSixSharedPrivateClosed_of_foldLattice hwedgeLive hwedgeDead
      hwideCircuit)
    hsixDense

/-- **THE IDENTICAL RESIDUE IS UNREAD.**  The nine-hypothesis assembly of
`Gtz.cellAssembly_sixThree_of_wideResidue_of_circuitResidues` reaches the
same conclusion without its identical hypothesis.  The hypothesis stays
in the signature and the proof ignores it. -/
theorem cellAssembly_identicalResidue_unused
    (hwide : RankFourCaptureLineWideFlooredClosed)
    (hfiveOne : RankFiveSupportTwoClosed)
    (hfiveDense : RankFiveDenseClosed)
    (hsixOne : RankSixSupportTwoClosed)
    (hsixDense : RankSixDenseClosed)
    (_hidentical : SharedPrivateCircuitPairIdenticalImpureClosed)
    (hwedgeLive : SharedPrivateCircuitSplitWedgeImpureClosed)
    (hwedgeDead : SharedPrivateCircuitSplitPairSaturatedClosed)
    (hwideCircuit : SharedPrivateCircuitWideDistinctClosed) :
    GtzWeighted 6 3 :=
  cellAssembly_sixThree_of_wideResidue_of_foldLattice hwide hfiveOne hfiveDense
    hsixOne hsixDense hwedgeLive hwedgeDead hwideCircuit

/-! ## Layer 2 — the paid wide residue -/

/-- **THE PAID WIDE RESIDUE.**  The distinct wide residue with the two
landed laws of the circuit frame as hypotheses.  The first hypothesis is
the outside pairing law: an atom outside the label block that one live
support carries sits in a second basis support.  The second hypothesis is
the pin privacy law: the private coefficient dies when the pin atom sits
outside the label block. -/
def SharedPrivateCircuitWideDistinctPairedClosed : Prop :=
  ∀ (crux : SixThreeCrux) (data : SharedPrivateData crux)
    (label : data.activeIndex),
    label ∈ data.activeSet →
    0 < data.reducedWeight label →
    ∀ slotOne slotTwo slotThree : Fin data.basisCount,
      slotOne ≠ slotTwo → slotOne ≠ slotThree → slotTwo ≠ slotThree →
      data.labelCoeff label slotOne ≠ 0 →
      data.labelCoeff label slotTwo ≠ 0 →
      data.labelCoeff label slotThree ≠ 0 →
      ¬ (datumTightSupport data.tightDir (data.basisLabel slotTwo)
            = datumTightSupport data.tightDir (data.basisLabel slotOne)
          ∧ datumTightSupport data.tightDir (data.basisLabel slotThree)
            = datumTightSupport data.tightDir (data.basisLabel slotOne)) →
      (∀ slot : Fin data.basisCount, data.labelCoeff label slot ≠ 0 →
        ∀ atomIndex : Fin 6, atomIndex ∉ data.activeSubset label →
          atomIndex ∈ datumTightSupport data.tightDir (data.basisLabel slot) →
          ∃ other : Fin data.basisCount, other ≠ slot
            ∧ atomIndex ∈ datumTightSupport data.tightDir
                (data.basisLabel other)) →
      (data.pinAtom ∉ data.activeSubset label →
        data.labelCoeff label data.privateSlot = 0) →
      False

/-- **THE WIDE PAYMENT BRIDGE.**  The two hypotheses that the paid residue
adds are theorems at every datum.  The paid residue closes the plain
distinct wide residue. -/
theorem sharedPrivateCircuitWideDistinctClosed_of_paired
    (hpaid : SharedPrivateCircuitWideDistinctPairedClosed) :
    SharedPrivateCircuitWideDistinctClosed := by
  intro crux data label hmem hpos slotOne slotTwo slotThree hOneTwo hOneThree
    hTwoThree hcoeffOne hcoeffTwo hcoeffThree hdistinct
  refine hpaid crux data label hmem hpos slotOne slotTwo slotThree hOneTwo
    hOneThree hTwoThree hcoeffOne hcoeffTwo hcoeffThree hdistinct ?_ ?_
  · intro slot hcoeff atomIndex hout hin
    by_contra hnone
    exact data.wideCircuit_two_le_outside_slots hmem hpos hcoeff hout hin
      fun other hother hmemOther => hnone ⟨other, hother, hmemOther⟩
  · intro hpin
    exact data.labelCoeff_privateSlot_eq_zero hmem hpos hpin

/-! ## Layer 3 — the road on the paid wide residue -/

/-- The generic kill from the two split residues and the paid wide
residue. -/
theorem sharedPrivateKilled_of_paidFoldLattice
    (hwedgeLive : SharedPrivateCircuitSplitWedgeImpureClosed)
    (hwedgeDead : SharedPrivateCircuitSplitPairSaturatedClosed)
    (hpaid : SharedPrivateCircuitWideDistinctPairedClosed) :
    SharedPrivateKilled :=
  sharedPrivateKilled_of_foldLattice hwedgeLive hwedgeDead
    (sharedPrivateCircuitWideDistinctClosed_of_paired hpaid)

/-- **THE CELL ON THE PAID LATTICE.**  The deciding cell from the wide
residue, the four rung closures, the two split residues and the paid wide
residue. -/
theorem cellAssembly_sixThree_of_wideResidue_of_paidFoldLattice
    (hwide : RankFourCaptureLineWideFlooredClosed)
    (hfiveOne : RankFiveSupportTwoClosed)
    (hfiveDense : RankFiveDenseClosed)
    (hsixOne : RankSixSupportTwoClosed)
    (hsixDense : RankSixDenseClosed)
    (hwedgeLive : SharedPrivateCircuitSplitWedgeImpureClosed)
    (hwedgeDead : SharedPrivateCircuitSplitPairSaturatedClosed)
    (hpaid : SharedPrivateCircuitWideDistinctPairedClosed) :
    GtzWeighted 6 3 :=
  cellAssembly_sixThree_of_wideResidue_of_foldLattice hwide hfiveOne hfiveDense
    hsixOne hsixDense hwedgeLive hwedgeDead
    (sharedPrivateCircuitWideDistinctClosed_of_paired hpaid)

/-- The rank-three payoff of the paid road. -/
theorem gtzWeightedAll_three_of_wideResidue_of_paidFoldLattice
    (hwide : RankFourCaptureLineWideFlooredClosed)
    (hfiveOne : RankFiveSupportTwoClosed)
    (hfiveDense : RankFiveDenseClosed)
    (hsixOne : RankSixSupportTwoClosed)
    (hsixDense : RankSixDenseClosed)
    (hwedgeLive : SharedPrivateCircuitSplitWedgeImpureClosed)
    (hwedgeDead : SharedPrivateCircuitSplitPairSaturatedClosed)
    (hpaid : SharedPrivateCircuitWideDistinctPairedClosed) :
    GtzWeightedAll 3 :=
  gtzWeightedAll_three_of_wideResidue_of_foldLattice hwide hfiveOne hfiveDense
    hsixOne hsixDense hwedgeLive hwedgeDead
    (sharedPrivateCircuitWideDistinctClosed_of_paired hpaid)

end Gtz

