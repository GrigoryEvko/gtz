import Gtz.Wave.SharedPrivateCircuitSaturation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The split pair union — two mixed triples of the shifted gap go singular

The pair branch of the shared-private circuit residue survives only in its
SPLIT shape.  The fold dispatch decides on support equality, and the
identical shape leaves the lattice there, so the two basis supports of a
surviving pair circuit share exactly two atoms.

The four-atom union.  Write the two supports as `{A, B, X}` and
`{A, B, Y}` with four distinct atoms.  Each column is tight on its own
block, and the foreign row law makes each column tight at the other
column's private atom.  Both columns are tight on the union, and both
columns vanish outside the union.  The shifted gap block on the union
annihilates a plane.

The mixed triples.  A plane in the kernel of a four-by-four block holds a
vector that vanishes at any one chosen coordinate.  Killing the `A`
coordinate leaves a kernel vector of the block on `{B, X, Y}`, and killing
the `B` coordinate leaves one of the block on `{A, X, Y}`.  Neither vector
dies: the `Y` entry of the first is the product of the live entries
`dirOne A` and `dirTwo Y`, and the `Y` entry of the second is the product
of `dirOne B` and `dirTwo Y`.  Both mixed triples carry a singular block.

This is unconditional.  It reads no budget, no wedge and no chart value.
The two triples `{A, X, Y}` and `{B, X, Y}` mix one shared atom with the
two private atoms, and no single basis column is supported on either one.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.shiftedGapTripleDet` — the determinant of the shifted gap block on
  three atoms.
* `Gtz.det_symm_three_eq_zero_of_kernel_third` — **THE KERNEL
  DETERMINANT LAW**: a symmetric three-block with a kernel vector alive at
  its third entry is singular.
* `Gtz.SharedPrivateData.splitPair_sharedTriple_det_eq_zero` — **THE
  MIXED TRIPLE LAW**: the shifted gap block on one shared atom and the two
  private atoms is singular.
* `Gtz.SharedPrivateData.splitPair_mixedTriple_det_eq_zero_left` — the
  same law at the other shared atom.

## Vacuity

The statements quantify over shared-private data, and no datum exists if
`Gtz.GtzWeighted 6 3` holds.
-/

namespace Gtz

open Matrix

/-! ## Layer 1 — the determinant of a shifted gap block on three atoms -/

/-- The determinant of the shifted gap block on three atoms.  The
diagonal reads `Gtz.shiftedGapDiag` and the off-diagonal reads the gap
entry, so this is the determinant of the block that a tight direction on
the triple annihilates. -/
noncomputable def shiftedGapTripleDet {size : ℕ}
    (projection : Matrix (Fin size) (Fin size) ℝ) (weight : Fin size → ℝ)
    (value : ℝ) (atomOne atomTwo atomThree : Fin size) : ℝ :=
  shiftedGapDiag projection weight value atomOne
      * (shiftedGapDiag projection weight value atomTwo
          * shiftedGapDiag projection weight value atomThree
        - chartStationaryGap projection weight atomTwo atomThree
          * chartStationaryGap projection weight atomTwo atomThree)
    - chartStationaryGap projection weight atomOne atomTwo
      * (chartStationaryGap projection weight atomOne atomTwo
          * shiftedGapDiag projection weight value atomThree
        - chartStationaryGap projection weight atomTwo atomThree
          * chartStationaryGap projection weight atomOne atomThree)
    + chartStationaryGap projection weight atomOne atomThree
      * (chartStationaryGap projection weight atomOne atomTwo
          * chartStationaryGap projection weight atomTwo atomThree
        - shiftedGapDiag projection weight value atomTwo
          * chartStationaryGap projection weight atomOne atomThree)

/-- **THE KERNEL DETERMINANT LAW.**  A symmetric three-by-three block
that annihilates a vector alive at its third entry is singular.  The
adjugate row at the third slot turns the three row equations into the
determinant scaled by that entry. -/
theorem det_symm_three_eq_zero_of_kernel_third
    {diagOne diagTwo diagThree crossOneTwo crossOneThree crossTwoThree
      partOne partTwo partThree : ℝ}
    (hrowOne : diagOne * partOne + crossOneTwo * partTwo
      + crossOneThree * partThree = 0)
    (hrowTwo : crossOneTwo * partOne + diagTwo * partTwo
      + crossTwoThree * partThree = 0)
    (hrowThree : crossOneThree * partOne + crossTwoThree * partTwo
      + diagThree * partThree = 0)
    (hlive : partThree ≠ 0) :
    diagOne * (diagTwo * diagThree - crossTwoThree * crossTwoThree)
        - crossOneTwo * (crossOneTwo * diagThree
          - crossTwoThree * crossOneThree)
      + crossOneThree * (crossOneTwo * crossTwoThree
        - diagTwo * crossOneThree) = 0 := by
  have hscaled : (diagOne * (diagTwo * diagThree - crossTwoThree * crossTwoThree)
        - crossOneTwo * (crossOneTwo * diagThree
          - crossTwoThree * crossOneThree)
      + crossOneThree * (crossOneTwo * crossTwoThree
        - diagTwo * crossOneThree)) * partThree = 0 := by
    linear_combination (crossOneTwo * crossTwoThree - diagTwo * crossOneThree) * hrowOne
      + (crossOneTwo * crossOneThree - diagOne * crossTwoThree) * hrowTwo
      + (diagOne * diagTwo - crossOneTwo * crossOneTwo) * hrowThree
  exact (mul_eq_zero.mp hscaled).resolve_right hlive

/-! ## Layer 2 — the mixed triple of a split pair -/

namespace SharedPrivateData

variable {crux : SixThreeCrux}

/-- **THE MIXED TRIPLE LAW.**  Two basis slots whose supports share the
two atoms `atomA` and `atomB`, with the two foreign tight rows, make the
shifted gap block on `atomB`, `atomX` and `atomY` singular.

The kernel vector is `dirTwo atomA` times the first column minus
`dirOne atomA` times the second.  It kills the `atomA` coordinate by
construction, and its `atomY` entry is minus the product of the live
entries `dirOne atomA` and `dirTwo atomY`.

This law consumes no circuit, no width, no wedge and no chart value. -/
theorem splitPair_sharedTriple_det_eq_zero (data : SharedPrivateData crux)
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
      *ᵥ data.tightDir (data.basisLabel slotOne)) atomY = 0) :
    shiftedGapTripleDet (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design)) atomB atomX atomY = 0 := by
  classical
  -- the two supports, read as vanishing laws and as liveness laws
  have hsuppOne : ∀ atomIndex, atomIndex ≠ atomA → atomIndex ≠ atomB →
      atomIndex ≠ atomX → data.tightDir (data.basisLabel slotOne) atomIndex = 0 := by
    intro atomIndex hnA hnB hnX
    refine data.basis_dead_of_notMem_support ?_
    rw [hsupportOne]
    simp [hnA, hnB, hnX]
  have hsuppTwo : ∀ atomIndex, atomIndex ≠ atomA → atomIndex ≠ atomB →
      atomIndex ≠ atomY → data.tightDir (data.basisLabel slotTwo) atomIndex = 0 := by
    intro atomIndex hnA hnB hnY
    refine data.basis_dead_of_notMem_support ?_
    rw [hsupportTwo]
    simp [hnA, hnB, hnY]
  have hliveOneA : data.tightDir (data.basisLabel slotOne) atomA ≠ 0 :=
    data.basis_live_of_mem_support (by rw [hsupportOne]; simp)
  have hliveTwoY : data.tightDir (data.basisLabel slotTwo) atomY ≠ 0 :=
    data.basis_live_of_mem_support (by rw [hsupportTwo]; simp)
  -- the block of a basis slot is its support
  have hblockOne := data.basisBlock_eq_support slotOne
  have hblockTwo := data.basisBlock_eq_support slotTwo
  -- the tight rows of the first column at its own block atoms
  have hrowB1 := data.hdata.tightDir_isTight (data.basisLabel slotOne)
    (data.basisLabel_mem_activeSet slotOne) atomB
    (by rw [hblockOne, hsupportOne]; simp)
  have hrowX1 := data.hdata.tightDir_isTight (data.basisLabel slotOne)
    (data.basisLabel_mem_activeSet slotOne) atomX
    (by rw [hblockOne, hsupportOne]; simp)
  -- the tight rows of the second column at its own block atoms
  have hrowB2 := data.hdata.tightDir_isTight (data.basisLabel slotTwo)
    (data.basisLabel_mem_activeSet slotTwo) atomB
    (by rw [hblockTwo, hsupportTwo]; simp)
  have hrowY2 := data.hdata.tightDir_isTight (data.basisLabel slotTwo)
    (data.basisLabel_mem_activeSet slotTwo) atomY
    (by rw [hblockTwo, hsupportTwo]; simp)
  -- read every row through the support of its own column
  rw [mulVec_apply_of_triple_support _ hAB hAX hBX hsuppOne atomB] at hrowB1
  rw [mulVec_apply_of_triple_support _ hAB hAX hBX hsuppOne atomX] at hrowX1
  rw [mulVec_apply_of_triple_support _ hAB hAX hBX hsuppOne atomY] at hforeignY
  rw [mulVec_apply_of_triple_support _ hAB hAY hBY hsuppTwo atomB] at hrowB2
  rw [mulVec_apply_of_triple_support _ hAB hAY hBY hsuppTwo atomY] at hrowY2
  rw [mulVec_apply_of_triple_support _ hAB hAY hBY hsuppTwo atomX] at hforeignX
  -- the gap entries are symmetric
  have hsymmXB := chartStationaryGap_entry_symm data.hdata atomX atomB
  have hsymmYB := chartStationaryGap_entry_symm data.hdata atomY atomB
  have hsymmYX := chartStationaryGap_entry_symm data.hdata atomY atomX
  -- the kernel vector of the block on the mixed triple
  refine det_symm_three_eq_zero_of_kernel_third
    (partOne := data.tightDir (data.basisLabel slotTwo) atomA
        * data.tightDir (data.basisLabel slotOne) atomB
      - data.tightDir (data.basisLabel slotOne) atomA
        * data.tightDir (data.basisLabel slotTwo) atomB)
    (partTwo := data.tightDir (data.basisLabel slotTwo) atomA
      * data.tightDir (data.basisLabel slotOne) atomX)
    (partThree := -(data.tightDir (data.basisLabel slotOne) atomA
      * data.tightDir (data.basisLabel slotTwo) atomY))
    ?_ ?_ ?_ ?_
  · simp only [shiftedGapDiag]
    linear_combination (data.tightDir (data.basisLabel slotTwo) atomA) * hrowB1
      - (data.tightDir (data.basisLabel slotOne) atomA) * hrowB2
  · simp only [shiftedGapDiag]
    linear_combination (data.tightDir (data.basisLabel slotTwo) atomA) * hrowX1
      - (data.tightDir (data.basisLabel slotOne) atomA) * hforeignX
      - (data.tightDir (data.basisLabel slotTwo) atomA
          * data.tightDir (data.basisLabel slotOne) atomB
        - data.tightDir (data.basisLabel slotOne) atomA
          * data.tightDir (data.basisLabel slotTwo) atomB) * hsymmXB
  · simp only [shiftedGapDiag]
    linear_combination (data.tightDir (data.basisLabel slotTwo) atomA) * hforeignY
      - (data.tightDir (data.basisLabel slotOne) atomA) * hrowY2
      - (data.tightDir (data.basisLabel slotTwo) atomA
          * data.tightDir (data.basisLabel slotOne) atomB
        - data.tightDir (data.basisLabel slotOne) atomA
          * data.tightDir (data.basisLabel slotTwo) atomB) * hsymmYB
      - (data.tightDir (data.basisLabel slotTwo) atomA
        * data.tightDir (data.basisLabel slotOne) atomX) * hsymmYX
  · exact neg_ne_zero.mpr (mul_ne_zero hliveOneA hliveTwoY)

/-- **THE SECOND MIXED TRIPLE.**  The same law at the other shared atom.
The split configuration is symmetric in the two shared atoms, so the
block on `atomA`, `atomX` and `atomY` is singular as well.  Here the
kernel vector is `dirTwo atomB` times the first column minus
`dirOne atomB` times the second. -/
theorem splitPair_mixedTriple_det_eq_zero_left (data : SharedPrivateData crux)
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
      *ᵥ data.tightDir (data.basisLabel slotOne)) atomY = 0) :
    shiftedGapTripleDet (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design)) atomA atomX atomY = 0 :=
  data.splitPair_sharedTriple_det_eq_zero (Ne.symm hAB) hBX hBY hAX hAY
    (hsupportOne.trans (Finset.insert_comm atomA atomB {atomX}))
    (hsupportTwo.trans (Finset.insert_comm atomA atomB {atomY}))
    hforeignX hforeignY

end SharedPrivateData

end Gtz
