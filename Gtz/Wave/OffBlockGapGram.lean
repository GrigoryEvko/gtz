/-
# The off-block gap Gram of an active triple

The landed block tightness says that the shifted block of an active triple dominates the
identity: `G_T - 1 ⪰ 0` with `G_T = Σ_{c ∈ T} ã_c ã_cᵀ`
(`Gtz.posSemidef_shiftedBlockSum_sub_one`, `Gtz.SixThreeCrux.blockTightness`).  Every reading of
that fact in the tree contracts it at ONE vector.  The DIAGONAL contraction at one off-block
shifted atom is the atom row bound `P_dd ≤ Σ_{c ∈ T} P_cd² / w_c`
(`Gtz.chart_diag_le_sum_chart_sq_div`), the one reading that the population attains with
EQUALITY, at exactly two of the thirteen genuine count-six census classes.

This module carries the WHOLE Gram of the gap at the six frame rows,

    M_T[d, e] = V_d ⬝ ((G_T - 1) V_e) = Σ_{c ∈ T} P_cd P_ce / w_c - P_de ,

a six-by-six matrix that is polynomial in the chart entries and the inverse level weights.  Its
diagonal is the landed bound.  Its two-by-two minors are a Cauchy-Schwarz that the tree does not
carry, and that BINDS THIRTY TIMES MORE OFTEN than the diagonal.  Its three-by-three minors all
vanish, so its determinant reading is an equality and carries no inequality at all.

## What is here

1. **The object and its closed form.**  `Gtz.blockGapGram` and `Gtz.blockGapGram_eq`.  The
   congruence factor is the scaled frame `V`, not a square root of the level weights, so the
   entries carry no root outside the shifted block.

2. **The dictionary is an equivalence, with no frame and no ordering.**
   `Gtz.posSemidef_blockGapGram_iff` and
   `Gtz.SixThreeCrux.mem_chartArgmaxFamily_iff_posSemidef_blockGapGram`.  Parseval gives
   `Vᵀ V = 1`, so the congruence by `V` is faithful in both directions and a triple is active
   exactly when its six-by-six gap Gram is positive semidefinite.  The inactive half is
   `Gtz.SixThreeCrux.not_posSemidef_blockGapGram_of_notMem`.

3. **The pair minors.**  `Gtz.blockGapGram_offDiag_sq_le`.  The measurement below shows that this
   is a STRICTLY SHARPER instrument than the diagonal on the population, by a factor of thirty in
   how often it binds.

4. **The rank collapse.**  `Gtz.blockGapGram_mul_chart`, `Gtz.blockGapGram_mulVec_chart_mulVec_tightDir`
   and `Gtz.det_blockGapGram_submatrix_eq_zero`.  The gap Gram kills the kernel of the chart and
   it kills the chart image of the tight direction, so it has rank at most two and EVERY
   three-by-three minor vanishes.

5. **The three pair minors are pairwise perfect squares.**
   `Gtz.blockGapGram_pairMinor_mul_pairMinor_eq_sq`:

       (M_ee M_ff - M_ef²) (M_dd M_ff - M_df²) = (M_de M_ff - M_df M_ef)² .

   The Jacobi identity turns the vanishing determinant into an EQUALITY between the pair minors,
   so the three pair minors of the off-block block are the squares of one vector.  Six variables
   and one `ring` call, with no adjugate and no eigenvalue.

6. **The equality theory.**  `Gtz.blockGapGram_diag_eq_zero_iff` (a zero diagonal entry is
   exactly a frame row in the kernel of the block gap), `Gtz.blockGapGram_row_eq_zero_of_diag_eq_zero`
   with its chart form `Gtz.chart_eq_sum_chart_mul_div_of_diag_eq` (a zero diagonal entry
   annihilates the whole row), and
   `Gtz.shiftedBlockSum_sub_one_mulVec_pairCombination_eq_zero` (a vanishing pair minor produces
   one explicit kernel vector of the block gap).

7. **The trace partition and the row law.**  `Gtz.trace_blockGapGram` splits the trace slack
   `tr G_T - 3` into six nonnegative atom slacks, and `Gtz.sum_blockGapGram_mul_chart_eq` gives
   `M_dd (1 - P_dd) = Σ_{e ≠ d} M_de P_de`.

8. **The cross-block share law.**  `Gtz.SixThreeCrux.sum_levelShareEntry_le_sum_levelShareEntry`
   with its equality characterization and its strict form.  The share row of one active triple
   puts at least as much mass on the atoms of every other active triple as on its own, with
   equality exactly when the two range tight vectors are parallel.

## TWO OVERLAPS THE CONTENT SCAN CAUGHT

### One, with a shipped module

`Gtz/Wave/InactiveBlockGap.lean` already carries the share entry `Gtz.levelShareEntry`, the
identity `Gtz.SixThreeCrux.dotProduct_shiftedBlockGap_rangeTight_eq`, the own-block total
`Gtz.SixThreeCrux.sum_levelShareEntry_eq_normSq_rangeTight` and the certificate
`Gtz.SixThreeCrux.not_posSemidef_shiftedBlockSum_of_sum_levelShareEntry_lt`.  A first draft of
this module reproved all four in the chart-image normalization.  No name is shared, and this
module did not import that one, so only a CONTENT scan could find them.  The four proofs were
deleted, this module now imports the sibling, and section 12 states only the delta: the POSITIVE
law at a pair of ACTIVE triples, which the shipped certificate does not give because it never
pairs two active triples.

### Two, with a CONCURRENT module of the same wave

`Gtz/Wave/ContractedRowEquality.lean` (untracked at the time of writing, so its olean does not
exist and `lake env lean` cannot import it) carries the SCALAR theory of the same object:
`Gtz.contractedCrossSlack design T b d` is entry for entry the right side of
`Gtz.blockGapGram_eq`, and `Gtz.contractedRowSlack` is the right side of
`Gtz.blockGapGram_diagonal`.  Its `Gtz.contractedCrossSlack_sq_le_mul` is the pair minor, its
`Gtz.contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec` is the diagonal dichotomy, and its
`Gtz.contractedRowSlack_eq_zero_iff_forall_cross` is the zero row at the three atoms of the
block.  One exact chart-entry duplicate of that module was DELETED from this one, and the two
matrix twins that remain (`Gtz.blockGapGram_offDiag_sq_le` and
`Gtz.blockGapGram_diag_eq_zero_iff`) carry an OVERLAP note in their own docstrings, because the
matrix equality theory of sections 8 and 10 consumes them.

What this module has and that one does not: the six-by-six MATRIX itself, the argmax equivalence
in both directions, the rank collapse and the vanishing three-by-three minors, the pairwise
perfect squares, the kernel vector of a vanishing PAIR minor, the zero row at all SIX atoms and
not only the three of the block, the trace partition, the row law, the multiplier-average
congruence, and the cross-block share law.

## What this does NOT do, stated plainly

The open set does not shrink here.  Two fences say so, and both are already in the tree.

* `Gtz.blockTightness_not_bound_weightTotal` (`Gtz/Wave/BlockTightnessScalar.lean`) exhibits six
  shifted atoms and six positive level weights that satisfy the whole block dictionary at level
  weight total three, against a crux need of `389/500`.  Every statement of this module is a
  consequence of the block tightness at one triple, so no combination of them bounds the level
  weight total.
* The multiplier average of the gap Grams is the frame congruence of `Σ_c (μ(c) - w_c) ã_c ã_cᵀ`,
  the landed `Gtz.SixThreeCrux.posSemidef_multiplierMassGap`
  (`Gtz/Wave/BlockDominationLoewner.lean`).  `Gtz.sum_multiplier_smul_blockGapGram` records that
  identity so that the aggregate is not mistaken for a new instrument.

What the module buys is the SHAPE of the instrument, and one measured gain: the determinant
reading is an EQUALITY, while the pair minor is attained at 63 slots against the diagonal's 2.

## Measurement

`scratchpad/fakecrux/qoffgram.jl`, `qoffgram2.jl` and `qoffgram3.jl`, 88 stationary data of
counts five to nine, 649 active blocks, 256 bits.

* Identities.  The closed form holds to `1.4e-70`, the trace partition to `7.2e-71`, the chart
  absorption to `3.6e-71`, the row law to `2.7e-71`.
* The positive semidefinite half.  The six-by-six gap Gram is positive semidefinite at 88 of 88
  data with least eigenvalue `-1.4e-71`, the three off-block pair minors are nonnegative with
  least value `-5.0e-76`.
* The rank collapse.  The third eigenvalue and the off-block determinant are ZERO to `1.1e-72`
  and `4.5e-72`, every two-by-two minor of the adjugate of the off-block block vanishes to
  `1.6e-66`, and the off-block block has rank two at 639 of the 649 active blocks, rank one at
  the other ten, and rank three at NONE.
* Where the instrument binds.  The DIAGONAL vanishes at 2 of the 1947 off-block slots, at the two
  classes `nc_r4_942` (triple `(2,3,6)`, atom 1) and `nc_r4_1171` (triple `(3,5,6)`, atom 1).  The
  PAIR MINOR vanishes at 63 slots at 19 data with BOTH diagonals strictly positive.  At true tight
  count six the pair minor binds at 3 slots against the diagonal's 2.
* The zero-row prediction FIRES at exactly the two classes that attain the atom row bound: at
  `nc_r4_942` the diagonal is `9.7e-77` and the largest entry of that row is `5.2e-74`, at
  `nc_r4_1171` the diagonal is `2.5e-77` and the largest entry of that row is `8.4e-76`.
* The equivalence.  Over the 1760 triple slots, 695 tight, 614 above and 451 below, with ZERO sign
  mismatches between the least eigenvalue of the gap Gram and the least eigenvalue of the level
  block, and a least eigenvalue at most `-0.0046` at every below slot.  Those three counts
  reproduce the split of section 7z-v of the ledger independently.
* The share law.  0 violations at 88 of 88 data, least value `-8.0e-78`.  Of 4220 ordered pairs of
  distinct active triples, 24 carry equality, at 7 data, and at every one of them the two range
  tight vectors are parallel to residual `4.1e-70`.  Every equality sits at true tight count eight
  or ten, and the law is STRICT at all thirteen genuine count-six data.
-/
import Mathlib
import Gtz.Wave.BlockTightnessDual
import Gtz.Wave.BlockTightnessScalar
import Gtz.Wave.BlockDominationLoewner
import Gtz.Wave.InactiveBlockGap
import Gtz.LinAlg.RankOneForm

namespace Gtz

open Matrix

variable {design : WeightedDesign 6 3}

/-! ## 1. The object and its closed form -/

/-- **THE GAP GRAM OF A TRIPLE.**  The Gram matrix of the block gap `G_T - 1` at the six rows of
the scaled frame.  The congruence factor is the frame itself, so the entries carry no square
root outside the shifted block. -/
noncomputable def blockGapGram (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  scaledAtomRows design * (shiftedBlockSum design triple - 1) * (scaledAtomRows design)ᵀ

/-- An entry of the gap Gram is the pairing of two frame rows through the block gap. -/
theorem blockGapGram_apply (design : WeightedDesign 6 3) (triple : Finset (Fin 6))
    (rowIndex colIndex : Fin 6) :
    blockGapGram design triple rowIndex colIndex
      = scaledAtomRows design rowIndex
        ⬝ᵥ ((shiftedBlockSum design triple - 1) *ᵥ scaledAtomRows design colIndex) := by
  simp only [blockGapGram, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun leftCoord _ => Finset.sum_congr rfl fun rightCoord _ => ?_
  ring

/-- The gap Gram is symmetric. -/
theorem blockGapGram_transpose (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) :
    (blockGapGram design triple)ᵀ = blockGapGram design triple := by
  have hblock : (shiftedBlockSum design triple)ᵀ = shiftedBlockSum design triple := by
    rw [shiftedBlockSum, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun blockIndex _ => atomMatrix_transpose _
  rw [blockGapGram, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_assoc, hblock]

/-- The pairing of a shifted atom with a frame row, in chart entries. -/
private theorem dotProduct_shiftedAtom_scaledAtomRows (design : WeightedDesign 6 3)
    (blockIndex atomIndex : Fin 6) :
    shiftedAtom design blockIndex ⬝ᵥ scaledAtomRows design atomIndex
      = (Real.sqrt ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
        * (chartPointOfDesign design).chart blockIndex atomIndex := by
  rw [dotProduct_shiftedAtom,
    chart_apply_eq_dotProduct_scaledAtomRows design blockIndex atomIndex]

/-- **THE CLOSED FORM.**  The entries of the gap Gram are polynomial in the chart entries and
the inverse level weights:

    M_T[d, e] = Σ_{c ∈ T} P_cd P_ce / w_c - P_de .

No square root survives, because the two roots of the shifted atoms multiply to the inverse
level weight. -/
theorem blockGapGram_eq {triple : Finset (Fin 6)}
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) (rowIndex colIndex : Fin 6) :
    blockGapGram design triple rowIndex colIndex
      = (∑ blockIndex ∈ triple, (chartPointOfDesign design).chart blockIndex rowIndex
          * (chartPointOfDesign design).chart blockIndex colIndex
          / ((chartPointOfDesign design).weight blockIndex
            + chartObjective (chartPointOfDesign design)))
        - (chartPointOfDesign design).chart rowIndex colIndex := by
  classical
  rw [blockGapGram_apply, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    ← chart_apply_eq_dotProduct_scaledAtomRows design rowIndex colIndex]
  congr 1
  rw [shiftedBlockSum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun blockIndex hblock => ?_
  rw [atomMatrix, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul,
    dotProduct_shiftedAtom_scaledAtomRows, dotProduct_comm,
    dotProduct_shiftedAtom_scaledAtomRows]
  have hsq := inv_sqrt_mul_inv_sqrt (hfloor blockIndex)
  rw [div_eq_mul_inv, ← hsq]
  ring

/-- **THE DIAGONAL IS THE ATOM ROW SLACK.**  The `d`-th diagonal entry of the gap Gram is the
slack of the landed atom row bound at the atom `d`. -/
theorem blockGapGram_diagonal {triple : Finset (Fin 6)}
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) (atomIndex : Fin 6) :
    blockGapGram design triple atomIndex atomIndex
      = (∑ blockIndex ∈ triple, ((chartPointOfDesign design).chart blockIndex atomIndex) ^ 2
          / ((chartPointOfDesign design).weight blockIndex
            + chartObjective (chartPointOfDesign design)))
        - (chartPointOfDesign design).chart atomIndex atomIndex := by
  rw [blockGapGram_eq hfloor]
  congr 1
  exact Finset.sum_congr rfl fun blockIndex _ => by rw [sq]

/-! ## 2. Parseval makes the congruence faithful -/

/-- The gap Gram acts on a probe by the frame, the block gap, and the frame again. -/
theorem blockGapGram_mulVec (design : WeightedDesign 6 3) (triple : Finset (Fin 6))
    (probe : Fin 6 → ℝ) :
    blockGapGram design triple *ᵥ probe
      = scaledAtomRows design *ᵥ ((shiftedBlockSum design triple - 1)
          *ᵥ ((scaledAtomRows design)ᵀ *ᵥ probe)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, blockGapGram]

/-- The frame recovers the block gap from the gap Gram.  This is the one step that consumes
Parseval, in the form `Vᵀ V = 1`. -/
theorem transpose_mul_blockGapGram_mul (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) :
    (scaledAtomRows design)ᵀ * blockGapGram design triple * scaledAtomRows design
      = shiftedBlockSum design triple - 1 := by
  simp only [blockGapGram, Matrix.mul_assoc]
  rw [transpose_mul_scaledAtomRows, Matrix.mul_one, ← Matrix.mul_assoc,
    transpose_mul_scaledAtomRows, Matrix.one_mul]

/-- The frame is injective, because Parseval makes its columns orthonormal. -/
theorem scaledAtomRows_mulVec_eq_zero_iff (design : WeightedDesign 6 3) {probe : Fin 3 → ℝ} :
    scaledAtomRows design *ᵥ probe = 0 ↔ probe = 0 := by
  refine ⟨fun hzero => ?_, fun hzero => by rw [hzero, Matrix.mulVec_zero]⟩
  have hback : (scaledAtomRows design)ᵀ *ᵥ (scaledAtomRows design *ᵥ probe) = probe := by
    rw [Matrix.mulVec_mulVec, transpose_mul_scaledAtomRows, Matrix.one_mulVec]
  rw [hzero, Matrix.mulVec_zero] at hback
  exact hback.symm

/-- **THE GAP GRAM IS POSITIVE SEMIDEFINITE EXACTLY WHEN THE BLOCK GAP IS.**  The congruence by
the scaled frame is faithful in both directions, because Parseval makes the columns of the frame
orthonormal. -/
theorem posSemidef_blockGapGram_iff (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) :
    (blockGapGram design triple).PosSemidef ↔ (shiftedBlockSum design triple - 1).PosSemidef := by
  constructor
  · intro hgram
    have hstep := hgram.conjTranspose_mul_mul_same (scaledAtomRows design)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul_blockGapGram_mul] at hstep
  · intro hblock
    have hstep := hblock.mul_mul_conjTranspose_same (scaledAtomRows design)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, ← blockGapGram] at hstep

/-- **THE GAP GRAM OF AN ACTIVE TRIPLE IS POSITIVE SEMIDEFINITE.** -/
theorem posSemidef_blockGapGram {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    (blockGapGram design triple).PosSemidef :=
  (posSemidef_blockGapGram_iff design triple).mpr
    (posSemidef_shiftedBlockSum_sub_one hcard hfloor hmem)

/-- **MEMBERSHIP OF THE ARGMAX FAMILY IS POSITIVE SEMIDEFINITENESS OF THE GAP GRAM.**  The gap
Gram carries no frame, no ordering of the triple and no square root outside its own entries, so
this is the block dictionary in chart coordinates alone. -/
theorem posSemidef_blockGapGram_iff_reachesObjective {triple : Finset (Fin 6)}
    (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    (blockGapGram design triple).PosSemidef
      ↔ chartObjective (chartPointOfDesign design)
        ≤ chartBlockValue 3 (((chartPointOfDesign design).chart,
          (chartPointOfDesign design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple :=
  (posSemidef_blockGapGram_iff design triple).trans
    (posSemidef_shiftedBlockSum_sub_one_iff hcard hfloor)

/-! ## 3. The diagonal, the pair minors and the zero row -/

/-- The diagonal of a positive semidefinite matrix is nonnegative. -/
private theorem diag_nonneg_of_posSemidef {size : ℕ} {mat : Matrix (Fin size) (Fin size) ℝ}
    (hpsd : mat.PosSemidef) (index : Fin size) : 0 ≤ mat index index := by
  have hquad := quadForm_nonneg_of_posSemidef_rankOne hpsd (Pi.single index (1 : ℝ))
  rwa [single_pair_dotProduct_mulVec, one_mul, one_mul] at hquad

/-- **THE ATOM ROW BOUND IS THE DIAGONAL.**  A restatement of the landed
`Gtz.chart_diag_le_sum_chart_sq_div` through the gap Gram, with the same content. -/
theorem blockGapGram_diagonal_nonneg {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) (atomIndex : Fin 6) :
    0 ≤ blockGapGram design triple atomIndex atomIndex :=
  diag_nonneg_of_posSemidef (posSemidef_blockGapGram hcard hfloor hmem) atomIndex

/-- **THE PAIR MINOR.**  The off-diagonal entry of the gap Gram is bounded by the two diagonal
entries it sits between.  This is the Cauchy-Schwarz that the diagonal readings throw away.

OVERLAP, for the merge: this is the matrix form of `Gtz.contractedCrossSlack_sq_le_mul` of the
concurrent `Gtz/Wave/ContractedRowEquality.lean`, whose scalar `Gtz.contractedCrossSlack` is
entry for entry the right side of `Gtz.blockGapGram_eq`.  At merge time this theorem is one
`rw [blockGapGram_eq]` away from that one, and this module cannot import it, because the sibling
was not wired when this module was written. -/
theorem blockGapGram_offDiag_sq_le {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) (rowIndex colIndex : Fin 6) :
    (blockGapGram design triple rowIndex colIndex) ^ 2
      ≤ blockGapGram design triple rowIndex rowIndex
        * blockGapGram design triple colIndex colIndex :=
  posSemidef_offDiag_sq_le (posSemidef_blockGapGram hcard hfloor hmem) rowIndex colIndex

/-- **THE ZERO-ROW LAW.**  A vanishing diagonal entry of the gap Gram annihilates its whole
row.  The atom row bound is attained at two of the thirteen genuine count-six census classes, so
this law is not vacuous on the population. -/
theorem blockGapGram_row_eq_zero_of_diag_eq_zero {triple : Finset (Fin 6)}
    (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) {rowIndex : Fin 6}
    (hzero : blockGapGram design triple rowIndex rowIndex = 0) (colIndex : Fin 6) :
    blockGapGram design triple rowIndex colIndex = 0 :=
  posSemidef_offDiag_eq_zero_of_diag_eq_zero (posSemidef_blockGapGram hcard hfloor hmem) hzero
    colIndex

/-- **THE ZERO-ROW LAW IN CHART ENTRIES.**  Equality in the atom row bound at one atom forces
equality in the off-diagonal companion at EVERY other atom.

The concurrent `Gtz.contractedRowSlack_eq_zero_iff_forall_cross`
(`Gtz/Wave/ContractedRowEquality.lean`) carries the same conclusion at the three atoms OF THE
BLOCK.  This statement carries it at all six atoms, because it contracts the six-by-six gap Gram
and not the three-by-three block gap. -/
theorem chart_eq_sum_chart_mul_div_of_diag_eq {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) {rowIndex : Fin 6}
    (hequality : (chartPointOfDesign design).chart rowIndex rowIndex
      = ∑ blockIndex ∈ triple, ((chartPointOfDesign design).chart blockIndex rowIndex) ^ 2
        / ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design))) (colIndex : Fin 6) :
    (chartPointOfDesign design).chart rowIndex colIndex
      = ∑ blockIndex ∈ triple, (chartPointOfDesign design).chart blockIndex rowIndex
        * (chartPointOfDesign design).chart blockIndex colIndex
        / ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design)) := by
  have hdiag : blockGapGram design triple rowIndex rowIndex = 0 := by
    rw [blockGapGram_diagonal hfloor, hequality, sub_self]
  have hrow := blockGapGram_row_eq_zero_of_diag_eq_zero hcard hfloor hmem hdiag colIndex
  rw [blockGapGram_eq hfloor, sub_eq_zero] at hrow
  exact hrow.symm

/-- **THE EQUALITY CASE IS A FRAME COINCIDENCE, IN BOTH DIRECTIONS.**  The diagonal entry of the
gap Gram at an atom vanishes exactly when the block gap annihilates the frame row of that atom.
With the kernel identity, and with the rank collapse below, that kernel is the line of the tight
vector, which is what the population shows at the two classes that attain the atom row bound:
`nc_r4_942` at the triple `(2,3,6)` and `nc_r4_1171` at the triple `(3,5,6)`, both at the first
atom, verified at 256 bits with residual `8.1e-74`.

OVERLAP, for the merge: the concurrent `Gtz/Wave/ContractedRowEquality.lean` states the same
dichotomy at the SHIFTED ATOM, `Gtz.contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec`.  The
two vectors differ by the positive scalar `w_d^{-1/2}`, so the two statements are the same fact
in two normalizations. -/
theorem blockGapGram_diag_eq_zero_iff {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) (rowIndex : Fin 6) :
    blockGapGram design triple rowIndex rowIndex = 0
      ↔ (shiftedBlockSum design triple - 1) *ᵥ scaledAtomRows design rowIndex = 0 := by
  rw [blockGapGram_apply]
  exact Matrix.PosSemidef.dotProduct_mulVec_zero_iff
    (posSemidef_shiftedBlockSum_sub_one hcard hfloor hmem) _

/-! ## 4. The rank collapse -/

/-- The gap Gram kills the kernel of the chart. -/
theorem blockGapGram_mulVec_eq_zero_of_transpose_mulVec_eq_zero (design : WeightedDesign 6 3)
    (triple : Finset (Fin 6)) {probe : Fin 6 → ℝ}
    (hkernel : (scaledAtomRows design)ᵀ *ᵥ probe = 0) :
    blockGapGram design triple *ᵥ probe = 0 := by
  rw [blockGapGram_mulVec, hkernel, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **THE CHART ABSORPTION.**  The gap Gram lives in the range of the chart. -/
theorem blockGapGram_mul_chart (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) :
    blockGapGram design triple * (chartPointOfDesign design).chart
      = blockGapGram design triple := by
  show blockGapGram design triple * (scaledAtomRows design * (scaledAtomRows design)ᵀ) = _
  simp only [blockGapGram, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((scaledAtomRows design)ᵀ) (scaledAtomRows design),
    transpose_mul_scaledAtomRows, Matrix.one_mul]

/-- **THE GAP GRAM KILLS THE CHART IMAGE OF THE TIGHT DIRECTION.**  With the kernel of the chart
this makes the kernel of the gap Gram at least four dimensional, so the rank is at most two. -/
theorem blockGapGram_mulVec_chart_mulVec_tightDir {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) :
    blockGapGram design triple *ᵥ ((chartPointOfDesign design).chart *ᵥ tightDir triple) = 0 := by
  have hchart : (chartPointOfDesign design).chart *ᵥ tightDir triple
      = scaledAtomRows design *ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) := by
    rw [Matrix.mulVec_mulVec]
    rfl
  have hidem : (scaledAtomRows design)ᵀ
      *ᵥ (scaledAtomRows design *ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple))
      = (scaledAtomRows design)ᵀ *ᵥ tightDir triple := by
    rw [Matrix.mulVec_mulVec, transpose_mul_scaledAtomRows, Matrix.one_mulVec]
  rw [hchart, blockGapGram_mulVec, hidem, Matrix.sub_mulVec, Matrix.one_mulVec,
    shiftedBlockSum_mulVec_rangeTight htight hfloor hmem, sub_self, Matrix.mulVec_zero]

/-- A triple product of matrices, read at one entry as a pairing through the middle factor. -/
private theorem tripleProduct_apply {rowSize colSize : ℕ}
    (leftMat : Matrix (Fin rowSize) (Fin 3) ℝ) (midMat : Matrix (Fin 3) (Fin 3) ℝ)
    (rightMat : Matrix (Fin colSize) (Fin 3) ℝ) (rowIndex : Fin rowSize)
    (colIndex : Fin colSize) :
    (leftMat * midMat * rightMatᵀ) rowIndex colIndex
      = leftMat rowIndex ⬝ᵥ (midMat *ᵥ rightMat colIndex) := by
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun leftCoord _ => Finset.sum_congr rfl fun rightCoord _ => ?_
  ring

/-- Any three-by-three submatrix of the gap Gram is the block gap conjugated by the two selected
frames. -/
theorem blockGapGram_submatrix_eq (design : WeightedDesign 6 3) (triple : Finset (Fin 6))
    (rowPick colPick : Fin 3 → Fin 6) :
    (blockGapGram design triple).submatrix rowPick colPick
      = (scaledAtomRows design).submatrix rowPick id * (shiftedBlockSum design triple - 1)
        * ((scaledAtomRows design).submatrix colPick id)ᵀ := by
  ext rowIndex colIndex
  rw [Matrix.submatrix_apply, blockGapGram_apply, tripleProduct_apply]
  rfl

/-- **THE BLOCK GAP OF AN ACTIVE TRIPLE IS SINGULAR.**  The kernel identity puts the tight vector
in the kernel of `G_T - 1`, and the tight vector is nonzero in the frame. -/
theorem det_shiftedBlockSum_sub_one_eq_zero {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family)
    (hne : (scaledAtomRows design)ᵀ *ᵥ tightDir triple ≠ 0) :
    (shiftedBlockSum design triple - 1).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨(scaledAtomRows design)ᵀ *ᵥ tightDir triple, hne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, shiftedBlockSum_mulVec_rangeTight htight hfloor hmem,
    sub_self]

/-- **EVERY THREE-BY-THREE MINOR OF THE GAP GRAM VANISHES.**  The gap Gram has rank at most two,
so its off-block three-by-three block has determinant ZERO and not merely a nonnegative one.  The
determinant reading of this object carries no inequality at all. -/
theorem det_blockGapGram_submatrix_eq_zero {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family)
    (hne : (scaledAtomRows design)ᵀ *ᵥ tightDir triple ≠ 0) (rowPick colPick : Fin 3 → Fin 6) :
    ((blockGapGram design triple).submatrix rowPick colPick).det = 0 := by
  rw [blockGapGram_submatrix_eq, Matrix.det_mul, Matrix.det_mul,
    det_shiftedBlockSum_sub_one_eq_zero htight hfloor hmem hne]
  ring

/-! ## 5. The trace partition -/

/-- **THE TRACE PARTITION.**  The six diagonal entries of the gap Gram total the trace slack of
the block dictionary.  At an active triple all six are nonnegative, so the atom row bound is a
REFINEMENT of the trace reading `tr G_T ≥ 3`, split over the atoms.  Measured, the trace slack is
at least `3.86` at every active block of the 88 stationary data, which is exactly why the trace
reading is two orders away from the level ceiling: it aggregates six separate slacks. -/
theorem trace_blockGapGram (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) :
    Matrix.trace (blockGapGram design triple)
      = Matrix.trace (shiftedBlockSum design triple) - 3 := by
  rw [blockGapGram, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    transpose_mul_scaledAtomRows, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin]
  norm_num

/-! ## 6. The frame bridge: the six-by-six reading is the three-by-three reading -/

/-- The frame preserves the pairing, because Parseval makes its columns orthonormal. -/
private theorem dotProduct_scaledAtomRows_mulVec_pair (design : WeightedDesign 6 3)
    (leftVec rightVec : Fin 3 → ℝ) :
    (scaledAtomRows design *ᵥ leftVec) ⬝ᵥ (scaledAtomRows design *ᵥ rightVec)
      = leftVec ⬝ᵥ rightVec := by
  have hstep : (scaledAtomRows design *ᵥ leftVec) ⬝ᵥ (scaledAtomRows design *ᵥ rightVec)
      = leftVec ⬝ᵥ (((scaledAtomRows design)ᵀ * scaledAtomRows design) *ᵥ rightVec) := by
    rw [← Matrix.mulVec_mulVec,
      show leftVec ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ (scaledAtomRows design *ᵥ rightVec))
          = (leftVec ᵥ* (scaledAtomRows design)ᵀ) ⬝ᵥ (scaledAtomRows design *ᵥ rightVec) from
        Matrix.dotProduct_mulVec _ _ _, Matrix.vecMul_transpose]
  rw [hstep, transpose_mul_scaledAtomRows, Matrix.one_mulVec]

/-- The chart image of a direction is the frame image of its frame reading. -/
private theorem chart_mulVec_eq_frame (design : WeightedDesign 6 3) (probeDir : Fin 6 → ℝ) :
    (chartPointOfDesign design).chart *ᵥ probeDir
      = scaledAtomRows design *ᵥ ((scaledAtomRows design)ᵀ *ᵥ probeDir) := by
  rw [Matrix.mulVec_mulVec]
  rfl

/-- **THE GAP GRAM AT A CHART IMAGE IS THE BLOCK GAP AT THE FRAME READING.**  The congruence is
faithful, so the six-by-six gap Gram read at the chart image of a direction is the three-by-three
block gap read at the frame image of that direction.  This is the bridge that turns every reading
of the block dictionary into a reading in chart coordinates. -/
theorem dotProduct_chart_blockGapGram_frame (design : WeightedDesign 6 3)
    (triple : Finset (Fin 6)) (probeDir : Fin 6 → ℝ) :
    ((chartPointOfDesign design).chart *ᵥ probeDir)
        ⬝ᵥ (blockGapGram design triple
          *ᵥ ((chartPointOfDesign design).chart *ᵥ probeDir))
      = ((scaledAtomRows design)ᵀ *ᵥ probeDir)
        ⬝ᵥ ((shiftedBlockSum design triple - 1)
          *ᵥ ((scaledAtomRows design)ᵀ *ᵥ probeDir)) := by
  have hidem : (scaledAtomRows design)ᵀ
      *ᵥ (scaledAtomRows design *ᵥ ((scaledAtomRows design)ᵀ *ᵥ probeDir))
      = (scaledAtomRows design)ᵀ *ᵥ probeDir := by
    rw [Matrix.mulVec_mulVec, transpose_mul_scaledAtomRows, Matrix.one_mulVec]
  conv_lhs => rw [chart_mulVec_eq_frame design probeDir]
  rw [blockGapGram_mulVec, hidem, dotProduct_scaledAtomRows_mulVec_pair]

/-! ## 7. The readings at a crux -/

/-- The gap Gram of an active triple of a crux is positive semidefinite. -/
theorem SixThreeCrux.posSemidef_blockGapGram (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (blockGapGram crux.design triple).PosSemidef :=
  Gtz.posSemidef_blockGapGram hcard (crux.weight_add_value_pos_of_tightDir htight) hmem

/-- **MEMBERSHIP OF THE ARGMAX FAMILY IS POSITIVE SEMIDEFINITENESS OF THE SIX-BY-SIX GAP GRAM.**
The chart entries and the level weights decide the argmax family with no frame, no ordering and
no square root. -/
theorem SixThreeCrux.mem_chartArgmaxFamily_iff_posSemidef_blockGapGram (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
      ↔ (blockGapGram crux.design triple).PosSemidef :=
  (crux.mem_chartArgmaxFamily_iff_posSemidef_shiftedBlockSum_sub_one htight hcard).trans
    (posSemidef_blockGapGram_iff crux.design triple).symm

/-- **THE PAIR MINOR AT A CRUX.**  The one reading of the block dictionary whose diagonal the
population attains, taken off the diagonal. -/
theorem SixThreeCrux.blockGapGram_offDiag_sq_le (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (rowIndex colIndex : Fin 6) :
    (blockGapGram crux.design triple rowIndex colIndex) ^ 2
      ≤ blockGapGram crux.design triple rowIndex rowIndex
        * blockGapGram crux.design triple colIndex colIndex :=
  Gtz.blockGapGram_offDiag_sq_le hcard (crux.weight_add_value_pos_of_tightDir htight) hmem
    rowIndex colIndex

/-- **THE ZERO-ROW LAW AT A CRUX.**  Equality in the atom row bound at one atom of one active
triple forces the whole gap row of that atom to vanish. -/
theorem SixThreeCrux.blockGapGram_row_eq_zero_of_diag_eq_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) {rowIndex : Fin 6}
    (hzero : blockGapGram crux.design triple rowIndex rowIndex = 0) (colIndex : Fin 6) :
    blockGapGram crux.design triple rowIndex colIndex = 0 :=
  Gtz.blockGapGram_row_eq_zero_of_diag_eq_zero hcard
    (crux.weight_add_value_pos_of_tightDir htight) hmem hzero colIndex

/-- **THE RANK COLLAPSE AT A CRUX.**  Every three-by-three minor of the gap Gram of an active
triple vanishes.  The determinant reading of the off-block three-by-three block is therefore an
EQUALITY and carries no inequality at all, which is why the sharp readings of this object are the
pair minor and the zero row. -/
theorem SixThreeCrux.det_blockGapGram_submatrix_eq_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (rowPick colPick : Fin 3 → Fin 6) :
    ((blockGapGram crux.design triple).submatrix rowPick colPick).det = 0 :=
  Gtz.det_blockGapGram_submatrix_eq_zero htight
    (crux.weight_add_value_pos_of_tightDir htight) hmem
    (crux.tightVec_frame_ne_zero htight hmem) rowPick colPick

/-! ## 8. Where the instrument binds: the equality theory -/

/-- The gap Gram is symmetric, read at one pair of entries. -/
private theorem blockGapGram_symm (design : WeightedDesign 6 3) (triple : Finset (Fin 6))
    (rowIndex colIndex : Fin 6) :
    blockGapGram design triple colIndex rowIndex = blockGapGram design triple rowIndex colIndex := by
  have hstep := congrFun (congrFun (blockGapGram_transpose design triple) colIndex) rowIndex
  rw [Matrix.transpose_apply] at hstep
  exact hstep.symm

/-- **A VANISHING PAIR MINOR IS A KERNEL VECTOR.**  When the pair minor of the gap Gram at two
atoms vanishes, the block gap annihilates one explicit combination of their two frame rows.  This
is the equality case of the Cauchy-Schwarz reading, and it is a genuine coincidence of the
configuration: nothing in the block dictionary forces it.

Measured (`scratchpad/fakecrux/qoffgram3.jl`, 88 data, 649 active blocks, 1947 off-block pair
slots, 256 bits): the DIAGONAL of the gap Gram vanishes at 2 slots at 2 data, while the PAIR
MINOR vanishes at 63 slots at 19 data with BOTH diagonals strictly positive, so the pair minor
binds thirty times more often than the diagonal.  At true tight count six it binds at 3 slots
against the diagonal's 2.  The kernel vector below is verified to residual `4.9e-76`. -/
theorem shiftedBlockSum_sub_one_mulVec_pairCombination_eq_zero {triple : Finset (Fin 6)}
    (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design))
    (rowIndex colIndex : Fin 6)
    (hminor : blockGapGram design triple rowIndex rowIndex
        * blockGapGram design triple colIndex colIndex
      = (blockGapGram design triple rowIndex colIndex) ^ 2) :
    (shiftedBlockSum design triple - 1)
      *ᵥ (blockGapGram design triple colIndex colIndex • scaledAtomRows design rowIndex
        - blockGapGram design triple rowIndex colIndex • scaledAtomRows design colIndex) = 0 := by
  have hpsd := posSemidef_shiftedBlockSum_sub_one hcard hfloor hmem
  have hsymm := blockGapGram_symm design triple rowIndex colIndex
  have hexpand : ∀ (leftVec rightVec : Fin 3 → ℝ) (leftScale rightScale : ℝ),
      (leftScale • leftVec - rightScale • rightVec)
          ⬝ᵥ ((shiftedBlockSum design triple - 1)
            *ᵥ (leftScale • leftVec - rightScale • rightVec))
        = leftScale * leftScale
              * (leftVec ⬝ᵥ ((shiftedBlockSum design triple - 1) *ᵥ leftVec))
            - leftScale * rightScale
              * (leftVec ⬝ᵥ ((shiftedBlockSum design triple - 1) *ᵥ rightVec))
            - rightScale * leftScale
              * (rightVec ⬝ᵥ ((shiftedBlockSum design triple - 1) *ᵥ leftVec))
            + rightScale * rightScale
              * (rightVec ⬝ᵥ ((shiftedBlockSum design triple - 1) *ᵥ rightVec)) := by
    intro leftVec rightVec leftScale rightScale
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  refine (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd _).mp ?_
  rw [star_trivial, hexpand, ← blockGapGram_apply, ← blockGapGram_apply, ← blockGapGram_apply,
    ← blockGapGram_apply, hsymm]
  linear_combination (blockGapGram design triple colIndex colIndex) * hminor

/-! ## 9. The row law, the inactive side, and the multiplier average -/

/-- **THE ROW LAW.**  The chart absorption, read at one entry.  With the symmetry of the chart it
says `M_dd (1 - P_dd) = Σ_{e ≠ d} M_de P_de`: the diagonal slack of an atom is a chart-weighted
total of the off-diagonal entries of its own row.  So an atom whose atom row bound is nearly
attained forces its chart neighbours to have small gap entries as well.

Measured at 88 data, 256 bits, worst residual `2.7e-71`. -/
theorem sum_blockGapGram_mul_chart_eq (design : WeightedDesign 6 3) (triple : Finset (Fin 6))
    (rowIndex colIndex : Fin 6) :
    ∑ other : Fin 6, blockGapGram design triple rowIndex other
        * (chartPointOfDesign design).chart other colIndex
      = blockGapGram design triple rowIndex colIndex := by
  have hstep := congrFun (congrFun (blockGapGram_mul_chart design triple) rowIndex) colIndex
  rwa [Matrix.mul_apply] at hstep

/-- **THE INACTIVE SIDE.**  At a crux the gap Gram of a triple that misses the argmax family is
NOT positive semidefinite.  Measured over the 1760 triple slots of the 88 stationary data: 695
tight, 614 above, 451 below, with ZERO sign mismatches between the least eigenvalue of the gap
Gram and the least eigenvalue of the level block, and with the least eigenvalue of the gap Gram
at most `-0.0046` at every one of the 451 below slots. -/
theorem SixThreeCrux.not_posSemidef_blockGapGram_of_notMem (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hnotMem : triple ∉ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ¬ (blockGapGram crux.design triple).PosSemidef := fun hpsd =>
  hnotMem ((crux.mem_chartArgmaxFamily_iff_posSemidef_blockGapGram htight hcard).mpr hpsd)

/-- The multiplier average of the shifted blocks is the mass-weighted total of the atom dyads.
This repeats a module-private step of `Gtz/Wave/BlockDominationLoewner.lean`, which is why it is
private here too: the identity below is a bridge and not a new theorem. -/
private theorem sum_multiplier_smul_shiftedBlockSum (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) :
    ∑ triple ∈ family, multiplier triple • shiftedBlockSum design triple
      = ∑ atomIndex : Fin 6, familyMultiplierMass family multiplier atomIndex
          • atomMatrix (shiftedAtom design atomIndex) := by
  classical
  have hexpand : ∀ triple : Finset (Fin 6),
      multiplier triple • shiftedBlockSum design triple
        = ∑ atomIndex : Fin 6, (if atomIndex ∈ triple then multiplier triple else 0)
            • atomMatrix (shiftedAtom design atomIndex) := by
    intro triple
    calc multiplier triple • shiftedBlockSum design triple
        = ∑ atomIndex ∈ triple, (if atomIndex ∈ triple then multiplier triple else 0)
            • atomMatrix (shiftedAtom design atomIndex) := by
          rw [shiftedBlockSum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun atomIndex hin => by simp only [hin, ↓reduceIte]
      _ = ∑ atomIndex : Fin 6, (if atomIndex ∈ triple then multiplier triple else 0)
            • atomMatrix (shiftedAtom design atomIndex) :=
          Finset.sum_subset (Finset.subset_univ triple) fun atomIndex _ hnot => by
            simp only [hnot, ↓reduceIte, zero_smul]
  rw [Finset.sum_congr rfl fun triple _ => hexpand triple, Finset.sum_comm]
  exact Finset.sum_congr rfl fun atomIndex _ => by rw [familyMultiplierMass, Finset.sum_smul]

/-- **THE MULTIPLIER AVERAGE OF THE GAP GRAMS IS THE LANDED MASS GAP, CONGRUATED BY THE FRAME.**
With the level Parseval the multiplier average of the six-by-six gap Grams is the frame
congruence of `Σ_c (μ(c) - w_c) ã_c ã_cᵀ`, the matrix of
`Gtz.SixThreeCrux.posSemidef_multiplierMassGap` in `Gtz/Wave/BlockDominationLoewner.lean`.

This identity is the honest statement of what an AGGREGATE of the present object can reach: the
plain multiplier average is a landed instrument whose contractions the campaign has already
spent, so a new consequence has to come from the pointwise readings and not from the average. -/
theorem sum_multiplier_smul_blockGapGram (family : Finset (Finset (Fin 6)))
    {multiplier : Finset (Fin 6) → ℝ} (hmulSum : ∑ triple ∈ family, multiplier triple = 1)
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    ∑ triple ∈ family, multiplier triple • blockGapGram design triple
      = scaledAtomRows design
        * (∑ atomIndex : Fin 6,
            (familyMultiplierMass family multiplier atomIndex
              - ((chartPointOfDesign design).weight atomIndex
                + chartObjective (chartPointOfDesign design)))
              • atomMatrix (shiftedAtom design atomIndex))
        * (scaledAtomRows design)ᵀ := by
  classical
  have hgap : ∑ atomIndex : Fin 6,
      (familyMultiplierMass family multiplier atomIndex
        - ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)))
        • atomMatrix (shiftedAtom design atomIndex)
      = ∑ triple ∈ family, multiplier triple • (shiftedBlockSum design triple - 1) := by
    rw [Finset.sum_congr rfl fun atomIndex (_ : atomIndex ∈ (Finset.univ : Finset (Fin 6))) =>
        sub_smul (familyMultiplierMass family multiplier atomIndex)
          ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design))
          (atomMatrix (shiftedAtom design atomIndex)),
      Finset.sum_sub_distrib, ← sum_multiplier_smul_shiftedBlockSum family multiplier,
      sum_smul_atomMatrix_shiftedAtom hfloor]
    calc (∑ triple ∈ family, multiplier triple • shiftedBlockSum design triple)
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = (∑ triple ∈ family, multiplier triple • shiftedBlockSum design triple)
            - ∑ triple ∈ family, multiplier triple • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          rw [← Finset.sum_smul, hmulSum, one_smul]
      _ = ∑ triple ∈ family,
            (multiplier triple • shiftedBlockSum design triple
              - multiplier triple • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ triple ∈ family, multiplier triple • (shiftedBlockSum design triple - 1) :=
          Finset.sum_congr rfl fun triple _ => (smul_sub _ _ _).symm
  rw [hgap, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun triple _ => by
    rw [blockGapGram, Matrix.mul_smul, Matrix.smul_mul]

/-! ## 10. The three pair minors are pairwise perfect squares -/

/-- **THE JACOBI IDENTITY FOR A SYMMETRIC THREE-BY-THREE.**  The product of two principal
two-by-two minors, minus the square of the mixed minor between them, is the remaining diagonal
entry times the determinant.  Six variables and one `ring` call, with no adjugate and no
eigenvalue. -/
private theorem pairMinor_mul_pairMinor_sub_sq_eq {mat : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : matᵀ = mat) :
    (mat 1 1 * mat 2 2 - mat 1 2 ^ 2) * (mat 0 0 * mat 2 2 - mat 0 2 ^ 2)
        - (mat 0 1 * mat 2 2 - mat 0 2 * mat 1 2) ^ 2
      = mat 2 2 * mat.det := by
  have hten : mat 1 0 = mat 0 1 := by
    have hstep := congrFun (congrFun hsymm 1) 0
    rw [Matrix.transpose_apply] at hstep
    exact hstep.symm
  have htwenty : mat 2 0 = mat 0 2 := by
    have hstep := congrFun (congrFun hsymm 2) 0
    rw [Matrix.transpose_apply] at hstep
    exact hstep.symm
  have htwentyone : mat 2 1 = mat 1 2 := by
    have hstep := congrFun (congrFun hsymm 2) 1
    rw [Matrix.transpose_apply] at hstep
    exact hstep.symm
  rw [Matrix.det_fin_three, hten, htwenty, htwentyone]
  ring

/-- The three-by-three selection of the gap Gram at three atoms is symmetric. -/
private theorem submatrix_blockGapGram_transpose (design : WeightedDesign 6 3)
    (triple : Finset (Fin 6)) (pick : Fin 3 → Fin 6) :
    ((blockGapGram design triple).submatrix pick pick)ᵀ
      = (blockGapGram design triple).submatrix pick pick := by
  rw [Matrix.transpose_submatrix, blockGapGram_transpose]

/-- **THE THREE PAIR MINORS ARE PAIRWISE PERFECT SQUARES.**  At an active triple the gap Gram has
rank at most two, so every three-by-three minor vanishes, and the Jacobi identity turns the
product of two pair minors into the square of the mixed minor:

    (M_ee M_ff - M_ef²) (M_dd M_ff - M_df²) = (M_de M_ff - M_df M_ef)² .

The three pair minors of the off-block three-by-three block are therefore the squares of one
vector, which is the kernel vector of that block.  Nothing in the Cauchy-Schwarz reading alone
gives this: it is the rank collapse acting on the pair minors.

Measured (`scratchpad/fakecrux/qoffgram2.jl`, 88 data, 649 active blocks, 256 bits): every
two-by-two minor of the adjugate of the off-block block vanishes, worst value `1.6e-66`.  The
off-block block has rank two at 639 of the 649 active blocks and rank one at the other ten, and
rank three at NONE. -/
theorem blockGapGram_pairMinor_mul_pairMinor_eq_sq {family : Finset (Finset (Fin 6))}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family)
    (hne : (scaledAtomRows design)ᵀ *ᵥ tightDir triple ≠ 0)
    (firstAtom secondAtom thirdAtom : Fin 6) :
    (blockGapGram design triple secondAtom secondAtom
          * blockGapGram design triple thirdAtom thirdAtom
        - (blockGapGram design triple secondAtom thirdAtom) ^ 2)
        * (blockGapGram design triple firstAtom firstAtom
            * blockGapGram design triple thirdAtom thirdAtom
          - (blockGapGram design triple firstAtom thirdAtom) ^ 2)
      = (blockGapGram design triple firstAtom secondAtom
          * blockGapGram design triple thirdAtom thirdAtom
        - blockGapGram design triple firstAtom thirdAtom
          * blockGapGram design triple secondAtom thirdAtom) ^ 2 := by
  classical
  set pick : Fin 3 → Fin 6 := ![firstAtom, secondAtom, thirdAtom] with hpick
  have hjacobi := pairMinor_mul_pairMinor_sub_sq_eq
    (submatrix_blockGapGram_transpose design triple pick)
  rw [det_blockGapGram_submatrix_eq_zero htight hfloor hmem hne pick pick, mul_zero] at hjacobi
  simp only [Matrix.submatrix_apply, hpick, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at hjacobi
  linarith [hjacobi]

/-! ## 11. The remaining readings at a crux -/

/-- **THE DIAGONAL EQUALITY AT A CRUX.** -/
theorem SixThreeCrux.blockGapGram_diag_eq_zero_iff (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) (rowIndex : Fin 6) :
    blockGapGram crux.design triple rowIndex rowIndex = 0
      ↔ (shiftedBlockSum crux.design triple - 1)
        *ᵥ scaledAtomRows crux.design rowIndex = 0 :=
  Gtz.blockGapGram_diag_eq_zero_iff hcard (crux.weight_add_value_pos_of_tightDir htight) hmem
    rowIndex

/-- **THE PAIR-MINOR EQUALITY AT A CRUX.** -/
theorem SixThreeCrux.shiftedBlockSum_sub_one_mulVec_pairCombination_eq_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (rowIndex colIndex : Fin 6)
    (hminor : blockGapGram crux.design triple rowIndex rowIndex
        * blockGapGram crux.design triple colIndex colIndex
      = (blockGapGram crux.design triple rowIndex colIndex) ^ 2) :
    (shiftedBlockSum crux.design triple - 1)
      *ᵥ (blockGapGram crux.design triple colIndex colIndex
            • scaledAtomRows crux.design rowIndex
          - blockGapGram crux.design triple rowIndex colIndex
            • scaledAtomRows crux.design colIndex) = 0 :=
  Gtz.shiftedBlockSum_sub_one_mulVec_pairCombination_eq_zero hcard
    (crux.weight_add_value_pos_of_tightDir htight) hmem rowIndex colIndex hminor

/-- **THE PAIRWISE PERFECT SQUARES AT A CRUX.** -/
theorem SixThreeCrux.blockGapGram_pairMinor_mul_pairMinor_eq_sq (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (firstAtom secondAtom thirdAtom : Fin 6) :
    (blockGapGram crux.design triple secondAtom secondAtom
          * blockGapGram crux.design triple thirdAtom thirdAtom
        - (blockGapGram crux.design triple secondAtom thirdAtom) ^ 2)
        * (blockGapGram crux.design triple firstAtom firstAtom
            * blockGapGram crux.design triple thirdAtom thirdAtom
          - (blockGapGram crux.design triple firstAtom thirdAtom) ^ 2)
      = (blockGapGram crux.design triple firstAtom secondAtom
          * blockGapGram crux.design triple thirdAtom thirdAtom
        - blockGapGram crux.design triple firstAtom thirdAtom
          * blockGapGram crux.design triple secondAtom thirdAtom) ^ 2 :=
  Gtz.blockGapGram_pairMinor_mul_pairMinor_eq_sq htight
    (crux.weight_add_value_pos_of_tightDir htight) hmem
    (crux.tightVec_frame_ne_zero htight hmem) firstAtom secondAtom thirdAtom

/-! ## 12. The cross-block share law, on the shipped share entry

`Gtz/Wave/InactiveBlockGap.lean` already carries the share entry `Gtz.levelShareEntry`, the
identity `Gtz.SixThreeCrux.dotProduct_shiftedBlockGap_rangeTight_eq`, the own-block total
`Gtz.SixThreeCrux.sum_levelShareEntry_eq_normSq_rangeTight`, and the certificate
`Gtz.SixThreeCrux.not_posSemidef_shiftedBlockSum_of_sum_levelShareEntry_lt`, which says that a
triple whose share total falls below the squared length of the range vector FAILS the block
domination.  A whole-tree content scan found those four, and this module therefore states only
what is NOT there: the POSITIVE law at a pair of ACTIVE triples, its equality characterization
and its strict form. -/

/-- **THE SHARE-MASS LAW.**  Let `S` and `T` be two active triples and `y_S` the tight direction
of `S`.  The share row of `S` puts at least as much mass on the atoms of `T` as it puts on the
atoms of `S` itself:

    Σ_{c ∈ S} R[S, c]  ≤  Σ_{c ∈ T} R[S, c] ,      R[S, c] = (P y_S)_c² / w_c .

The own block is therefore the MINIMUM of the share mass over the active family, with equality at
`T = S`.  This is the contraction of the block dictionary of `T` at the tight vector of `S`, a
reading no earlier module took: the shipped certificate is the contrapositive at an arbitrary
direction and an arbitrary triple, and it never pairs two ACTIVE triples.

Measured (`scratchpad/fakecrux/qoffgram.jl`, 88 data of counts five to nine, 256 bits, every
ordered pair of active triples): 0 violations, least value `-8.0e-78`.

The multiplier average over `T` of this law is `Σ_c w_c ≤ 3`, which is the landed
`Gtz.SixThreeCrux.sum_levelWeight_le_three` and is spent.  The pointwise law is strictly
stronger. -/
theorem SixThreeCrux.sum_levelShareEntry_le_sum_levelShareEntry (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {ownTriple probeTriple : Finset (Fin 6)}
    (hown : ownTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hcard : probeTriple.card = 3)
    (hmem : probeTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (∑ atomIndex ∈ ownTriple, levelShareEntry crux (tightDir ownTriple) atomIndex)
      ≤ ∑ atomIndex ∈ probeTriple, levelShareEntry crux (tightDir ownTriple) atomIndex := by
  by_contra hcontra
  rw [not_le, crux.sum_levelShareEntry_eq_normSq_rangeTight htight hown] at hcontra
  exact crux.not_posSemidef_shiftedBlockSum_of_sum_levelShareEntry_lt (tightDir ownTriple)
    probeTriple hcontra (crux.blockTightness htight hcard hmem)

/-- **THE SHARE EQUALITY IS A KERNEL COINCIDENCE.**  The share-mass law holds with equality at a
pair of active triples exactly when the block gap of the probe triple annihilates the frame
reading of the own triple's tight direction.  With the rank collapse of section 4 the kernel of
that block gap is the line of the probe triple's own tight vector, so equality forces the two
range tight vectors to be PARALLEL.

Measured (`scratchpad/fakecrux/qoffgram3.jl`): of 4220 ordered pairs of distinct active triples
over 88 data, 24 carry equality, at 7 data, and at every one of them the two range tight vectors
are parallel to residual `4.1e-70`.  EVERY equality sits at true tight count eight or ten, and
the law is STRICT at all thirteen genuine count-six data. -/
theorem SixThreeCrux.sum_levelShareEntry_eq_iff (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {ownTriple probeTriple : Finset (Fin 6)}
    (hown : ownTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hcard : probeTriple.card = 3)
    (hmem : probeTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (∑ atomIndex ∈ probeTriple, levelShareEntry crux (tightDir ownTriple) atomIndex)
        = ∑ atomIndex ∈ ownTriple, levelShareEntry crux (tightDir ownTriple) atomIndex
      ↔ (shiftedBlockSum crux.design probeTriple - 1)
        *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir ownTriple) = 0 := by
  have hpsd := crux.blockTightness htight hcard hmem
  have hread := crux.dotProduct_shiftedBlockGap_rangeTight_eq (tightDir ownTriple) probeTriple
  rw [← crux.sum_levelShareEntry_eq_normSq_rangeTight htight hown] at hread
  rw [← Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd
    ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir ownTriple), star_trivial, hread]
  constructor
  · intro heq; linarith [heq]
  · intro heq; linarith [heq]

/-- **THE SHARE-MASS LAW IS STRICT AWAY FROM THE KERNEL COINCIDENCE.**  Measured, every one of
the 24 equalities over 4220 ordered pairs of distinct active triples sits at true tight count
eight or ten, and the law is STRICT at all thirteen genuine count-six data. -/
theorem SixThreeCrux.sum_levelShareEntry_lt_sum_levelShareEntry (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {ownTriple probeTriple : Finset (Fin 6)}
    (hown : ownTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hcard : probeTriple.card = 3)
    (hmem : probeTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hne : (shiftedBlockSum crux.design probeTriple - 1)
      *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir ownTriple) ≠ 0) :
    (∑ atomIndex ∈ ownTriple, levelShareEntry crux (tightDir ownTriple) atomIndex)
      < ∑ atomIndex ∈ probeTriple, levelShareEntry crux (tightDir ownTriple) atomIndex := by
  rcases lt_or_eq_of_le
    (crux.sum_levelShareEntry_le_sum_levelShareEntry htight hown hcard hmem) with hlt | heq
  · exact hlt
  · exact absurd ((crux.sum_levelShareEntry_eq_iff htight hown hcard hmem).mp heq.symm) hne

end Gtz
