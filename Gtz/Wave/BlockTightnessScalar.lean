/-
# Block tightness in scalar form: the Loewner half of the block dictionary

## What this module does

`Gtz/Wave/WhitenedConfiguration.lean` builds the shifted atom `ã_c = w_c^{-1/2} V_c` of a
datum, with `w_c = t_c + v` the level weight and `V_c` the row of the scaled frame, and the
SHIFTED BLOCK `Gtz.shiftedBlockSum design T = Σ_{c ∈ T} ã_c ã_cᵀ` of a triple.  It lands the
KERNEL half of the block dictionary, `G_T a_T = a_T`, and it states in its own docstring that
the LOEWNER half `G_T ⪰ 1` is NOT in the tree and enters only as a hypothesis.  Every layer
built after it keeps the row law, which is the `Ra`-projection of the kernel half, and drops
the Loewner half.  This module lands the Loewner half and reads it in scalar invariants.

* `Gtz.posSemidef_shiftedBlockSum_sub_one_of_reachesObjective`: at a triple whose block value reaches the chart
  objective, `G_T - 1` is positive semidefinite.  The proof reads the block domination at ONE
  probe and then flips `B Bᵀ ⪰ 1` to `Bᵀ B ⪰ 1` with the shipped square transfer
  `Gtz.posSemidef_transpose_mul_sub_one_comm`.  No eigenvalue, no matrix root.
* `Gtz.SixThreeCrux.posSemidef_shiftedBlockSum_sub_one_of_mem`: the same at every active triple of a
  crux, with the strict floor supplied by a tight selection.

## The scalar invariants

Write `s1 = tr G_T`, `s2 = e_2(G_T)` and `s3 = det G_T`.  The kernel identity puts a root of
the characteristic cubic at one, so

    s2 = s1 + s3 - 1                 (`Gtz.secondInvariant_shiftedBlockSum_eq`),

and the other two roots are the roots of `x² - (s1 - 1) x + s3`.  Both of them are at least
one exactly when `s1 ≥ 3` and `s3 + 2 ≥ s1`.  The second law reads

    det G_T + 2 - tr G_T = e_2(G_T - 1) ≥ 0
      (`Gtz.SixThreeCrux.trace_shiftedBlockSum_le_det_add_two`,
       `Gtz.SixThreeCrux.det_add_two_sub_trace_shiftedBlockSum_eq`).

The two sides have closed forms in the chart and the level weights, with no matrix root:

    tr G_T = Σ_{c ∈ T} P_cc / w_c            (`Gtz.trace_shiftedBlockSum`),
    det G_T * Π_{c ∈ T} w_c = det P[T]       (`Gtz.det_shiftedBlockSum_mul_prod_levelWeight`).

The level enters both of them ALONE, and not through `w(1 - w)`, which is the homogeneity that
every refuted route of the campaign ran into.

## The trace half is automatic, and the unit-atom reading is wrong

`Gtz.SixThreeCrux.three_lt_trace_shiftedBlockSum` proves `3 < tr G_T` at EVERY triple of a
crux, active or not, from `Gtz.AllHeavy` and the negative level alone: `P_cc = t_c ℓ_c > t_c >
t_c + v = w_c`.  So the trace half of block tightness carries no information about which
triples are active.  Measured (`scratchpad/fakecrux/qbts.jl`, `logs/qbts.log`, 88 stationary
data of counts five to nine, 256 bits): `tr G_T ≥ 3` holds at 1111 of 1111 INACTIVE triples,
while `det G_T + 2 ≥ tr G_T` fails at 296 of them and the Loewner half fails at 451.  Only the
second scalar law separates.

The reading that makes the trace half automatic BY UNIT ATOMS is wrong: `|ã_c|² = P_cc / w_c`
and not `t_c / w_c`, because the frame row is `V_c = √t_c g_c` with `|g_c|² = ℓ_c` the leverage
and not one.  Measured: `|P_cc - t_c| ≥ 1/3` at every one of the 88 data.

## The dictionary is an EQUIVALENCE, and the active family is its solution set

`Gtz.posSemidef_shiftedBlockSum_sub_one_iff`: a triple of three atoms reaches the chart
objective EXACTLY when its shifted block dominates the identity.  The converse half is the same
probe substitution run backwards, `u_i ↦ w_i^{1/2} u_i`.  So the level-shifted design sees the
chart objective as the plain domination level one, and
`Gtz.SixThreeCrux.mem_chartArgmaxFamily_iff_posSemidef_shiftedBlockSum_sub_one` reads the active
family of a crux as the set of triples whose shifted block dominates the identity.  Measured
(`scratchpad/fakecrux/qbts2.jl`, `logs/qbts2.log`): the least eigenvalue of `G_T - 1` and the
least eigenvalue of `M_T = P[T] - diag(w_T)` have the SAME sign at 1760 of 1760 triples of the
88 data, zero mismatches.

## What the module also proves

* `Gtz.SixThreeCrux.chartDiagonal_le_sum_sq_div_levelWeight`: `P_cc ≤ Σ_{d ∈ T} P_cd² / w_d` at
  EVERY atom `c` and every active triple `T`.  Summing over `c` and closing the column sums with
  `Σ_c P_cd² = P_dd` (`Gtz.sum_sq_chart_eq_chart_diagonal`, the idempotence of the chart) gives
  the trace law back: `Gtz.SixThreeCrux.three_le_trace_shiftedBlockSum_of_mem`.  So the atom law
  is the trace law refined atom by atom.
* `Gtz.SixThreeCrux.prod_levelWeight_le_det_chart_submatrix`: `Π_{c ∈ T} w_c ≤ det P[T]`.
* `Gtz.SixThreeCrux.posSemidef_smul_subsetSum_sub_one`: THE INFLATED RAW BLOCK DOMINATES.  The
  shifted block is the RAW block of the triple with each atom inflated by `t_c / w_c = 1 +
  |v| / w_c` (`Gtz.shiftedBlockSum_eq_sum_inflation_smul`), so an active triple becomes a
  dominator in the sense of `Gtz.Dominates` after ONE uniform inflation by
  `t_min / (t_min + v)`.  It says how far an active triple is from dominating, and it is
  consistent with `Gtz.SixThreeCrux.hasNoDominatingTriple` because the factor exceeds one.
  Measured: at 1760 of 1760 triples the inflated raw block dominates whenever the triple is at
  or above the level, and the Rayleigh reading `λ_min(S_T) ≥ 1 / scale_T` holds with least slack
  `-6.9e-77`, that is with equality somewhere.  The inflation runs from `1.011` to `3.7e5` over
  the 88 data.
* `Gtz.SixThreeCrux.posSemidef_multiplierDegree_sub_one`: the multiplier average of the
  Loewner half, `Σ_c μ(c) ã_c ã_cᵀ ⪰ 1` with `μ(c) = Σ_{T ∋ c} μ_T`.

## THE SHARP READING IS THE ATOM ROW BOUND, NOT A TRACE

Every trace reading of this module is loose by two orders on the population.  The reading that
touches it is the atom row bound contracted against the column law of the idempotent chart:

    `Σ_{c ∉ T} P_cd² ≤ Σ_{c ∈ T} P_cd² (1 - w_c) / w_c`
      (`Gtz.SixThreeCrux.sum_offBlock_sq_chart_le`),
    `ω P_dd ≤ Σ_{c ∈ T} P_cd²`  for every `ω` below the level weights of `T`
      (`Gtz.SixThreeCrux.levelWeightFloor_mul_chartDiagonal_le`).

The coefficient `(1 - w) / w` falls as the level weight rises, so the first form caps the
weights from ABOVE, and the second says the SMALLEST level weight of an active triple is at
most the share `Σ_{c ∈ T} P_cd² / P_dd` that the triple takes of the column of `d`.  Measured
(`scratchpad/fakecrux/qbts3.jl`, `logs/qbts3.log`, 88 data, all active triples, all six atoms,
256 bits): the least slack of the contracted form is `2.2e-77` and the least slack of the
weight cap is `1.5e-78`, that is EXACTLY ZERO for both, attained at the two stress-free
count-six classes `nc_r4_942` at level `-0.079923` and `nc_r4_1171` at `-0.076057`, where an
off-block shifted atom is parallel to the block tight vector.  Against that, the trace
readings have least slack `3.86` and `1.88`.

THE SUM DESTROYS THE SHARPNESS.  Adding the cap over the six atoms gives
`3 ω ≤ Σ_{c ∈ T} P_cc` (`Gtz.SixThreeCrux.three_mul_levelWeightFloor_le_sum_chartDiagonal`),
whose least slack over the same data is `0.894`.  A ceiling proof must keep the atom index.

## THE REFUTATION: block tightness does not bound the level weight total

`Gtz.blockTightness_not_bound_weightTotal`.  Three orthonormal directions, each taken TWICE,
with every level weight `1/2`, satisfy the level Parseval, and every transversal triple has
`G_T = 1` exactly.  So `G_T - 1 ⪰ 0`, `det(G_T - 1) = 0`, `tr G_T = 3` and
`det G_T + 2 - tr G_T = 0`: the whole block dictionary holds, with EQUALITY in both scalar
laws, at weight total THREE.  A crux needs `Σ_c w_c > 389/500`, so no consequence of block
tightness alone bounds the level.  This is the same witness that `Gtz.WhitenedConfiguration`
uses against the five whitened facts, and it survives the two clauses this module adds.  A
ceiling proof must consume the nondegeneracy of the blocks or the stress-freeness of the
atoms, exactly as that module says.

Measured (`scratchpad/fakecrux/qbts.jl`, `qbts2.jl`, `qbts3.jl`, logs of the same names, 88 data
of counts five to nine, 256 bits): every identity of this module holds with worst residual
`3.1e-69`, the Loewner half holds at every active triple with margin `-8.7e-76`, and the two
scalar laws have slack `3.86` and `1.88` at worst.  The multiplier-averaged law has margin at
least `0.72` and its trace reading at least `7.24`, so neither is tight anywhere in the
population.  The census data are stationary points and not cruxes: 442 of their 1760 triples
already dominate RAW, which a crux forbids.

## Overlap with the two sibling modules of this wave

`Gtz/Wave/BlockTightnessDual.lean` and `Gtz/Wave/BlockDominationLoewner.lean` prove the LOEWNER
HALF independently, by a dual frame and by a conjugation.  This module proves it a third way,
by the shipped square transfer `Gtz.posSemidef_transpose_mul_sub_one_comm`.  The three proofs
are different, the statements are the same, and only ONE of them belongs in the tree.  What is
NOT duplicated here is the CONVERSE and the equivalence, the cubic relation, the two closed
forms, the second scalar law with its exact defect, the automatic trace half, the inflated raw
block, the weight cap, and the doubled-atom refutation.

`Gtz.SixThreeCrux.secondInvariant_shiftedBlockSum_le` reads the second scalar law in the
inverse-sharp form `e_2(G_T) ≤ 2 det G_T + 1`.  The general identity behind it,
`Gtz.det_add_two_sub_trace_sub_secondInvariant` of `Gtz/Wave/BlockTightnessDual.lean`, says the
difference of the two forms is `-det(G - 1)`, and the kernel identity kills that determinant,
so the two forms are the SAME real number at an active triple.
-/
import Gtz.Wave.WhitenedConfiguration
import Gtz.Wave.AffineDescent
import Gtz.Wave.TripleVolumeRowLaw
import Gtz.Quantitative.WindowPolarity
import Gtz.Wave.SelfDualStratumDescent
import Gtz.Reduction.DiagonalRungs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix

variable {design : WeightedDesign 6 3}

/-! ## 1. The shifted block frame of a triple -/

/-- **The shifted block frame** of a triple: the three-by-three matrix whose rows are the
shifted atoms of the triple, in the order the triple carries.  Its transpose product is the
shifted block `Gtz.shiftedBlockSum`, and its plain product is the Gram matrix of the three
shifted atoms. -/
noncomputable def shiftedBlockFrame (design : WeightedDesign 6 3) (triple : Finset (Fin 6))
    (hcard : triple.card = 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun blockIndex coord =>
    shiftedAtom design (triple.orderEmbOfFin hcard blockIndex) coord

/-- A row of the shifted block frame is the shifted atom it selects. -/
private theorem shiftedBlockFrame_row (triple : Finset (Fin 6)) (hcard : triple.card = 3)
    (blockIndex : Fin 3) :
    shiftedBlockFrame design triple hcard blockIndex
      = shiftedAtom design (triple.orderEmbOfFin hcard blockIndex) := rfl

/-- **THE TRANSPOSE PRODUCT IS THE SHIFTED BLOCK.**  Summing the rank-one atoms of the three
selected shifted atoms along the order embedding is summing them over the triple. -/
theorem transpose_mul_shiftedBlockFrame (triple : Finset (Fin 6)) (hcard : triple.card = 3) :
    (shiftedBlockFrame design triple hcard)ᵀ * shiftedBlockFrame design triple hcard
      = shiftedBlockSum design triple := by
  ext row col
  rw [transpose_mul_self_eq_sum_rows, shiftedBlockSum, Matrix.sum_apply, Matrix.sum_apply]
  exact sum_orderEmbOfFin_eq_sum triple hcard
    (fun atomIndex => atomMatrix (shiftedAtom design atomIndex) row col)

/-- The shifted block frame is the scaled frame's block, rescaled row by row. -/
private theorem shiftedBlockFrame_apply (triple : Finset (Fin 6)) (hcard : triple.card = 3)
    (blockIndex : Fin 3) (coord : Fin 3) :
    shiftedBlockFrame design triple hcard blockIndex coord
      = (Real.sqrt ((chartPointOfDesign design).weight (triple.orderEmbOfFin hcard blockIndex)
          + chartObjective (chartPointOfDesign design)))⁻¹
        * ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id) blockIndex coord :=
  rfl

/-- **THE PROBE TRANSFER.**  The scaled frame's block, applied to the rescaled probe, is the
shifted block frame applied to the probe. -/
private theorem transpose_submatrix_mulVec_rescaled_eq (triple : Finset (Fin 6)) (hcard : triple.card = 3)
    (probe : Fin 3 → ℝ) :
    ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ
        *ᵥ (fun blockIndex => (Real.sqrt ((chartPointOfDesign design).weight
            (triple.orderEmbOfFin hcard blockIndex)
              + chartObjective (chartPointOfDesign design)))⁻¹ * probe blockIndex)
      = (shiftedBlockFrame design triple hcard)ᵀ *ᵥ probe := by
  funext coord
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, shiftedBlockFrame_apply]
  exact Finset.sum_congr rfl fun blockIndex _ => by ring

/-! ## 2. The block domination in the frame, and the Loewner half -/

/-- **THE BLOCK DOMINATION IN THE FRAME.**  A triple whose block value reaches the chart
objective satisfies, at every probe of the three-index frame,

    `Σ_i w_{pick i} u_i² ≤ |Rᵀ u|²` ,

with `R` the block of the scaled frame.  This is the chart's block domination with the
eigenvalue reading removed and the projection expanded through the frame. -/
private theorem sum_levelWeight_mul_sq_le_of_active
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hactive : chartObjective (chartPointOfDesign design)
      ≤ chartBlockValue 3 (((chartPointOfDesign design).chart,
        (chartPointOfDesign design).weight) :
          (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple)
    (direction : Fin 3 → ℝ) :
    ∑ blockIndex : Fin 3, ((chartPointOfDesign design).weight
          (triple.orderEmbOfFin hcard blockIndex)
            + chartObjective (chartPointOfDesign design)) * direction blockIndex ^ 2
      ≤ (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ *ᵥ direction)
        ⬝ᵥ (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ
          *ᵥ direction) := by
  classical
  rw [chartBlockValue_chartConfig (chartPointOfDesign design) hcard] at hactive
  have hray := (le_lambdaMinMat_iff_forall_dotProduct _ _).mp hactive direction
  have hdiag : direction ⬝ᵥ ((Matrix.diagonal
        (fun index => design.weight (triple.orderEmbOfFin hcard index))) *ᵥ direction)
      = ∑ blockIndex : Fin 3,
        design.weight (triple.orderEmbOfFin hcard blockIndex) * direction blockIndex ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun blockIndex _ => by ring
  have hframe : direction ⬝ᵥ (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id
        * ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ) *ᵥ direction)
      = (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ *ᵥ direction)
        ⬝ᵥ (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ
          *ᵥ direction) := by
    rw [← Matrix.mulVec_mulVec]
    exact (dotProduct_mulVec_transpose
      ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id) direction
      (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ *ᵥ direction)).symm
  rw [chartPointGap_submatrix_eq design (triple.orderEmbOfFin hcard)
      (Finset.orderEmbOfFin triple hcard).injective, Matrix.sub_mulVec, dotProduct_sub, hdiag,
    hframe] at hray
  have hvalue : chartObjective (chartPointOfDesign design) * (direction ⬝ᵥ direction)
      = ∑ blockIndex : Fin 3,
        chartObjective (chartPointOfDesign design) * direction blockIndex ^ 2 := by
    rw [dotProduct_self_eq_sum_sq, Finset.mul_sum]
  rw [hvalue] at hray
  have hcombine : ∑ blockIndex : Fin 3, ((chartPointOfDesign design).weight
        (triple.orderEmbOfFin hcard blockIndex)
          + chartObjective (chartPointOfDesign design)) * direction blockIndex ^ 2
      = (∑ blockIndex : Fin 3,
          chartObjective (chartPointOfDesign design) * direction blockIndex ^ 2)
        + ∑ blockIndex : Fin 3,
          design.weight (triple.orderEmbOfFin hcard blockIndex) * direction blockIndex ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun blockIndex _ => ?_
    simp only [chartPointOfDesign]
    ring
  rw [hcombine]
  linarith

/-- **THE GRAM OF THE SHIFTED ATOMS DOMINATES THE IDENTITY.**  A triple whose block value
reaches the chart objective satisfies `B Bᵀ ⪰ 1` for the shifted block frame `B`.

This is the block domination read at the probe `u_i = w_i^{-1/2} z_i`: the weight side becomes
`Σ z_i²` exactly, and the projection side becomes the squared length of `Bᵀ z`. -/
private theorem posSemidef_shiftedBlockFrame_mul_transpose_sub_one
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hactive : chartObjective (chartPointOfDesign design)
      ≤ chartBlockValue 3 (((chartPointOfDesign design).chart,
        (chartPointOfDesign design).weight) :
          (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple) :
    (shiftedBlockFrame design triple hcard
      * (shiftedBlockFrame design triple hcard)ᵀ - 1).PosSemidef := by
  classical
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_transpose_eq ?_,
    fun probe => ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · have hquad : probe ⬝ᵥ ((shiftedBlockFrame design triple hcard
          * (shiftedBlockFrame design triple hcard)ᵀ - 1) *ᵥ probe)
        = ((shiftedBlockFrame design triple hcard)ᵀ *ᵥ probe)
            ⬝ᵥ ((shiftedBlockFrame design triple hcard)ᵀ *ᵥ probe)
          - probe ⬝ᵥ probe := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      congr 1
      exact (dotProduct_mulVec_transpose (shiftedBlockFrame design triple hcard) probe
        ((shiftedBlockFrame design triple hcard)ᵀ *ᵥ probe)).symm
    rw [star_trivial, hquad]
    set rescaled : Fin 3 → ℝ := fun blockIndex =>
      (Real.sqrt ((chartPointOfDesign design).weight
        (triple.orderEmbOfFin hcard blockIndex)
          + chartObjective (chartPointOfDesign design)))⁻¹ * probe blockIndex with hrescaled
    have hbound := sum_levelWeight_mul_sq_le_of_active hcard hactive rescaled
    rw [transpose_submatrix_mulVec_rescaled_eq triple hcard probe] at hbound
    have hweight : ∑ blockIndex : Fin 3, ((chartPointOfDesign design).weight
          (triple.orderEmbOfFin hcard blockIndex)
            + chartObjective (chartPointOfDesign design)) * rescaled blockIndex ^ 2
        = probe ⬝ᵥ probe := by
      rw [dotProduct_self_eq_sum_sq]
      refine Finset.sum_congr rfl fun blockIndex _ => ?_
      rw [hrescaled, mul_pow, ← mul_assoc, inv_pow,
        Real.sq_sqrt (hfloor (triple.orderEmbOfFin hcard blockIndex)).le,
        mul_inv_cancel₀ (hfloor (triple.orderEmbOfFin hcard blockIndex)).ne', one_mul]
    rw [hweight] at hbound
    linarith

/-- **THE LOEWNER HALF OF THE BLOCK DICTIONARY.**  At a triple whose block value reaches the
chart objective the shifted block dominates the identity, `Σ_{c ∈ T} ã_c ã_cᵀ ⪰ 1`.

The transfer from the Gram of the three shifted atoms to their outer sum is the shipped square
flip `Gtz.posSemidef_transpose_mul_sub_one_comm`, which needs neither a matrix root nor an
eigenvalue: either side forces invertibility, and the contraction of the inverse transposes by
Cauchy-Schwarz. -/
theorem posSemidef_shiftedBlockSum_sub_one_of_reachesObjective
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hactive : chartObjective (chartPointOfDesign design)
      ≤ chartBlockValue 3 (((chartPointOfDesign design).chart,
        (chartPointOfDesign design).weight) :
          (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple) :
    (shiftedBlockSum design triple - 1).PosSemidef := by
  rw [← transpose_mul_shiftedBlockFrame triple hcard]
  exact (posSemidef_transpose_mul_sub_one_comm (shiftedBlockFrame design triple hcard)).mpr
    (posSemidef_shiftedBlockFrame_mul_transpose_sub_one hcard hfloor hactive)

/-- **THE LOEWNER HALF AT A CRUX.**  Every active triple of a crux carries it, with the strict
floor supplied by a tight selection. -/
theorem SixThreeCrux.posSemidef_shiftedBlockSum_sub_one_of_mem (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (shiftedBlockSum crux.design triple - 1).PosSemidef := by
  obtain ⟨hcard, hvalue⟩ :=
    (mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem
  exact _root_.Gtz.posSemidef_shiftedBlockSum_sub_one_of_reachesObjective hcard
    (crux.weight_add_value_pos_of_tightDir htight) hvalue

/-- **THE CONVERSE.**  The Loewner half is not weaker than the block domination: if the shifted
block dominates the identity, the block value of the triple reaches the chart objective.  The
probe substitution `u_i ↦ w_i^{1/2} u_i` inverts the one used above. -/
theorem le_chartBlockValue_of_posSemidef_shiftedBlockSum_sub_one
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hpsd : (shiftedBlockSum design triple - 1).PosSemidef) :
    chartObjective (chartPointOfDesign design)
      ≤ chartBlockValue 3 (((chartPointOfDesign design).chart,
        (chartPointOfDesign design).weight) :
          (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple := by
  classical
  -- the Gram of the three shifted atoms dominates the identity
  have hgram : (shiftedBlockFrame design triple hcard
      * (shiftedBlockFrame design triple hcard)ᵀ - 1).PosSemidef := by
    refine (posSemidef_transpose_mul_sub_one_comm (shiftedBlockFrame design triple hcard)).mp ?_
    rwa [transpose_mul_shiftedBlockFrame triple hcard]
  rw [chartBlockValue_chartConfig (chartPointOfDesign design) hcard,
    le_lambdaMinMat_iff_forall_dotProduct]
  intro direction
  -- the inverse rescaling of the probe
  set inflated : Fin 3 → ℝ := fun blockIndex =>
    Real.sqrt ((chartPointOfDesign design).weight (triple.orderEmbOfFin hcard blockIndex)
      + chartObjective (chartPointOfDesign design)) * direction blockIndex with hinflated
  have hquad := quadForm_nonneg_of_posSemidef hgram inflated
  have hsplit : inflated ⬝ᵥ ((shiftedBlockFrame design triple hcard
        * (shiftedBlockFrame design triple hcard)ᵀ - 1) *ᵥ inflated)
      = (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ *ᵥ direction)
          ⬝ᵥ (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ
            *ᵥ direction)
        - ∑ blockIndex : Fin 3, ((chartPointOfDesign design).weight
            (triple.orderEmbOfFin hcard blockIndex)
              + chartObjective (chartPointOfDesign design)) * direction blockIndex ^ 2 := by
    have himage : (shiftedBlockFrame design triple hcard)ᵀ *ᵥ inflated
        = ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ *ᵥ direction := by
      funext coord
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, shiftedBlockFrame_apply,
        hinflated]
      refine Finset.sum_congr rfl fun blockIndex _ => ?_
      have hcancel : (Real.sqrt ((chartPointOfDesign design).weight
            (triple.orderEmbOfFin hcard blockIndex)
              + chartObjective (chartPointOfDesign design)))⁻¹
          * Real.sqrt ((chartPointOfDesign design).weight
            (triple.orderEmbOfFin hcard blockIndex)
              + chartObjective (chartPointOfDesign design)) = 1 :=
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr
          (hfloor (triple.orderEmbOfFin hcard blockIndex)))
      calc ((Real.sqrt ((chartPointOfDesign design).weight
              (triple.orderEmbOfFin hcard blockIndex)
                + chartObjective (chartPointOfDesign design)))⁻¹
            * ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)
              blockIndex coord)
          * (Real.sqrt ((chartPointOfDesign design).weight
              (triple.orderEmbOfFin hcard blockIndex)
                + chartObjective (chartPointOfDesign design)) * direction blockIndex)
          = ((Real.sqrt ((chartPointOfDesign design).weight
              (triple.orderEmbOfFin hcard blockIndex)
                + chartObjective (chartPointOfDesign design)))⁻¹
            * Real.sqrt ((chartPointOfDesign design).weight
              (triple.orderEmbOfFin hcard blockIndex)
                + chartObjective (chartPointOfDesign design)))
            * (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)
              blockIndex coord * direction blockIndex) := by ring
        _ = ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)
              blockIndex coord * direction blockIndex := by rw [hcancel, one_mul]
    have hweight : inflated ⬝ᵥ inflated
        = ∑ blockIndex : Fin 3, ((chartPointOfDesign design).weight
            (triple.orderEmbOfFin hcard blockIndex)
              + chartObjective (chartPointOfDesign design)) * direction blockIndex ^ 2 := by
      rw [dotProduct_self_eq_sum_sq]
      refine Finset.sum_congr rfl fun blockIndex _ => ?_
      rw [hinflated, mul_pow, Real.sq_sqrt (hfloor (triple.orderEmbOfFin hcard blockIndex)).le]
    have hcore : inflated ⬝ᵥ ((shiftedBlockFrame design triple hcard
          * (shiftedBlockFrame design triple hcard)ᵀ - 1) *ᵥ inflated)
        = ((shiftedBlockFrame design triple hcard)ᵀ *ᵥ inflated)
            ⬝ᵥ ((shiftedBlockFrame design triple hcard)ᵀ *ᵥ inflated)
          - inflated ⬝ᵥ inflated := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      congr 1
      exact (dotProduct_mulVec_transpose (shiftedBlockFrame design triple hcard) inflated
        ((shiftedBlockFrame design triple hcard)ᵀ *ᵥ inflated)).symm
    rw [hcore, himage, hweight]
  rw [hsplit] at hquad
  have hdiag : direction ⬝ᵥ ((Matrix.diagonal
        (fun index => design.weight (triple.orderEmbOfFin hcard index))) *ᵥ direction)
      = ∑ blockIndex : Fin 3,
        design.weight (triple.orderEmbOfFin hcard blockIndex) * direction blockIndex ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun blockIndex _ => by ring
  have hframe : direction ⬝ᵥ (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id
        * ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ) *ᵥ direction)
      = (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ *ᵥ direction)
        ⬝ᵥ (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ
          *ᵥ direction) := by
    rw [← Matrix.mulVec_mulVec]
    exact (dotProduct_mulVec_transpose
      ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id) direction
      (((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id)ᵀ *ᵥ direction)).symm
  rw [chartPointGap_submatrix_eq design (triple.orderEmbOfFin hcard)
      (Finset.orderEmbOfFin triple hcard).injective, Matrix.sub_mulVec, dotProduct_sub, hdiag,
    hframe]
  have hvalue : chartObjective (chartPointOfDesign design) * (direction ⬝ᵥ direction)
      = ∑ blockIndex : Fin 3,
        chartObjective (chartPointOfDesign design) * direction blockIndex ^ 2 := by
    rw [dotProduct_self_eq_sum_sq, Finset.mul_sum]
  have hcombine : ∑ blockIndex : Fin 3, ((chartPointOfDesign design).weight
        (triple.orderEmbOfFin hcard blockIndex)
          + chartObjective (chartPointOfDesign design)) * direction blockIndex ^ 2
      = (∑ blockIndex : Fin 3,
          chartObjective (chartPointOfDesign design) * direction blockIndex ^ 2)
        + ∑ blockIndex : Fin 3,
          design.weight (triple.orderEmbOfFin hcard blockIndex) * direction blockIndex ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun blockIndex _ => ?_
    simp only [chartPointOfDesign]
    ring
  rw [hvalue]
  rw [hcombine] at hquad
  linarith

/-- **THE BLOCK DICTIONARY IS AN EQUIVALENCE.**  A triple of three atoms reaches the chart
objective exactly when its shifted block dominates the identity.  So the LEVEL-SHIFTED design
sees the chart objective as the plain domination level one, at every triple. -/
theorem posSemidef_shiftedBlockSum_sub_one_iff
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    (shiftedBlockSum design triple - 1).PosSemidef
      ↔ chartObjective (chartPointOfDesign design)
        ≤ chartBlockValue 3 (((chartPointOfDesign design).chart,
          (chartPointOfDesign design).weight) :
            (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple :=
  ⟨le_chartBlockValue_of_posSemidef_shiftedBlockSum_sub_one hcard hfloor,
    posSemidef_shiftedBlockSum_sub_one_of_reachesObjective hcard hfloor⟩

/-- **THE ACTIVE FAMILY IS THE SET OF SHIFTED DOMINATORS.**  At a crux a triple of three atoms
is active exactly when its shifted block dominates the identity.  Every INACTIVE triple
therefore fails the Loewner half, and with it the second scalar law is free to fail: measured,
the Loewner half fails at 451 of the 1111 inactive triples of the 88 stationary data, and
`det G_T + 2 ≥ tr G_T` fails at 296 of them. -/
theorem SixThreeCrux.mem_chartArgmaxFamily_iff_posSemidef_shiftedBlockSum_sub_one
    (crux : SixThreeCrux) {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
      ↔ (shiftedBlockSum crux.design triple - 1).PosSemidef := by
  rw [mem_chartArgmaxFamily_iff, posSemidef_shiftedBlockSum_sub_one_iff hcard
    (crux.weight_add_value_pos_of_tightDir htight)]
  exact ⟨fun hmem => hmem.2, fun hvalue => ⟨hcard, hvalue⟩⟩

/-! ## 3. The closed forms of the two invariants -/

/-- An entry of the chart is the pairing of the two frame rows. -/
private theorem chart_entry_eq_dotProduct_scaledAtomRows (leftIndex rightIndex : Fin 6) :
    (chartPointOfDesign design).chart leftIndex rightIndex
      = scaledAtomRows design leftIndex ⬝ᵥ scaledAtomRows design rightIndex := by
  simp only [chartPointOfDesign, projectionOfDesign, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct]

/-- The diagonal of the chart is the squared length of the frame row. -/
private theorem chart_diagonal_eq_dotProduct_scaledAtomRows (atomIndex : Fin 6) :
    (chartPointOfDesign design).chart atomIndex atomIndex
      = scaledAtomRows design atomIndex ⬝ᵥ scaledAtomRows design atomIndex :=
  chart_entry_eq_dotProduct_scaledAtomRows atomIndex atomIndex

/-- The squared length of a shifted atom is the chart diagonal over the level weight. -/
private theorem dotProduct_shiftedAtom_self_eq_chartDiag_div {atomIndex : Fin 6}
    (hpos : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    shiftedAtom design atomIndex ⬝ᵥ shiftedAtom design atomIndex
      = (chartPointOfDesign design).chart atomIndex atomIndex
        / ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) := by
  rw [shiftedAtom, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_sqrt_mul_inv_sqrt hpos, chart_diagonal_eq_dotProduct_scaledAtomRows, div_eq_inv_mul]

/-- **THE TRACE IN CLOSED FORM.**  `tr G_T = Σ_{c ∈ T} P_cc / w_c`: no matrix root, and the
level enters alone. -/
theorem trace_shiftedBlockSum_eq_sum_chartDiag_div (triple : Finset (Fin 6))
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    Matrix.trace (shiftedBlockSum design triple)
      = ∑ atomIndex ∈ triple, (chartPointOfDesign design).chart atomIndex atomIndex
        / ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) := by
  rw [shiftedBlockSum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [trace_atomMatrix, leverageOf_eq_dotProduct_self,
    dotProduct_shiftedAtom_self_eq_chartDiag_div (hfloor atomIndex)]

/-- The chart's block is the scaled frame's block times its transpose. -/
private theorem chart_submatrix_eq_scaledAtomRows_mul_transpose (pick : Fin 3 → Fin 6) :
    (chartPointOfDesign design).chart.submatrix pick pick
      = (scaledAtomRows design).submatrix pick id
        * ((scaledAtomRows design).submatrix pick id)ᵀ := by
  ext row col
  simp only [chartPointOfDesign, projectionOfDesign, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply, id_eq]

/-- **THE DETERMINANT IN CLOSED FORM.**  `det G_T * Π_{c ∈ T} w_c = det P[T]`, the block
determinant of the chart against the product of the level weights. -/
theorem det_shiftedBlockSum_mul_prod_levelWeight {triple : Finset (Fin 6)}
    (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    (shiftedBlockSum design triple).det
        * ∏ blockIndex : Fin 3, ((chartPointOfDesign design).weight
          (triple.orderEmbOfFin hcard blockIndex)
            + chartObjective (chartPointOfDesign design))
      = ((chartPointOfDesign design).chart.submatrix (triple.orderEmbOfFin hcard)
          (triple.orderEmbOfFin hcard)).det := by
  classical
  have hfactor : shiftedBlockFrame design triple hcard
      = Matrix.diagonal (fun blockIndex : Fin 3 =>
          (Real.sqrt ((chartPointOfDesign design).weight
            (triple.orderEmbOfFin hcard blockIndex)
              + chartObjective (chartPointOfDesign design)))⁻¹)
        * (scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id := by
    ext blockIndex coord
    rw [Matrix.diagonal_mul, shiftedBlockFrame_apply]
  have hprod : (∏ blockIndex : Fin 3,
        (Real.sqrt ((chartPointOfDesign design).weight
          (triple.orderEmbOfFin hcard blockIndex)
            + chartObjective (chartPointOfDesign design)))⁻¹) ^ 2
      * ∏ blockIndex : Fin 3, ((chartPointOfDesign design).weight
          (triple.orderEmbOfFin hcard blockIndex)
            + chartObjective (chartPointOfDesign design))
      = 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun blockIndex _ => ?_
    rw [inv_pow, Real.sq_sqrt (hfloor (triple.orderEmbOfFin hcard blockIndex)).le,
      inv_mul_cancel₀ (hfloor (triple.orderEmbOfFin hcard blockIndex)).ne']
  have hdetBlock : (shiftedBlockSum design triple).det
      = (∏ blockIndex : Fin 3,
          (Real.sqrt ((chartPointOfDesign design).weight
            (triple.orderEmbOfFin hcard blockIndex)
              + chartObjective (chartPointOfDesign design)))⁻¹) ^ 2
        * ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id).det ^ 2 := by
    rw [← transpose_mul_shiftedBlockFrame triple hcard, Matrix.det_mul, Matrix.det_transpose,
      hfactor, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have hdetChart : ((chartPointOfDesign design).chart.submatrix (triple.orderEmbOfFin hcard)
        (triple.orderEmbOfFin hcard)).det
      = ((scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id).det ^ 2 := by
    rw [chart_submatrix_eq_scaledAtomRows_mul_transpose (triple.orderEmbOfFin hcard), Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hdetBlock, hdetChart]
  nlinarith [hprod]

/-! ## 4. The kernel identity as the cubic relation -/

/-- **THE CUBIC RELATION.**  A matrix that fixes a nonzero vector has a root of its
characteristic cubic at one, so its second invariant is the trace plus the determinant minus
one.  Stated for any three-by-three matrix and any nonzero fixed vector. -/
theorem secondInvariantOfThree_eq_of_mulVec_eq {form : Matrix (Fin 3) (Fin 3) ℝ}
    {fixedVec : Fin 3 → ℝ} (hne : fixedVec ≠ 0) (hfixed : form *ᵥ fixedVec = fixedVec) :
    secondInvariantOfThree form = Matrix.trace form + form.det - 1 := by
  have hscalar : Matrix.scalar (Fin 3) (1 : ℝ) = 1 := by simp
  have hkernel : (Matrix.scalar (Fin 3) (1 : ℝ) - form) *ᵥ fixedVec = 0 := by
    rw [Matrix.sub_mulVec, hfixed, hscalar, Matrix.one_mulVec, sub_self]
  have hdet : (Matrix.scalar (Fin 3) (1 : ℝ) - form).det = 0 := by
    by_contra hunit
    exact hne (Matrix.eq_zero_of_mulVec_eq_zero hunit hkernel)
  rw [det_scalar_sub_eq_characteristicCubic form 1] at hdet
  linarith [hdet]

/-- **THE CUBIC RELATION AT AN ACTIVE TRIPLE.**  The shifted block fixes the tight vector of
its own triple, so `e_2(G_T) = tr G_T + det G_T - 1`. -/
theorem secondInvariant_shiftedBlockSum_eq
    {family : Finset (Finset (Fin 6))} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family)
    (hne : (scaledAtomRows design)ᵀ *ᵥ tightDir triple ≠ 0) :
    secondInvariantOfThree (shiftedBlockSum design triple)
      = Matrix.trace (shiftedBlockSum design triple) + (shiftedBlockSum design triple).det - 1 :=
  secondInvariantOfThree_eq_of_mulVec_eq hne
    (shiftedBlockSum_mulVec_rangeTight htight hfloor hmem)

/-! ## 5. The two scalar laws -/

/-- **THE SCALAR SPLIT.**  For every three-by-three matrix,

    `det G + 2 - tr G = e_2(G - 1) + det(G - 1)` ,

the expansion of the shifted determinant at `G = 1 + (G - 1)`. -/
theorem det_add_two_sub_trace_eq (form : Matrix (Fin 3) (Fin 3) ℝ) :
    form.det + 2 - Matrix.trace form
      = secondInvariantOfThree (form - 1) + (form - 1).det := by
  have hshift : form = 1 + (form - 1) := by abel
  have hdet := det_one_add_eq (form - 1)
  rw [← hshift] at hdet
  have htrace : Matrix.trace form = 3 + Matrix.trace (form - 1) := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    push_cast
    ring
  have hsame : secondMinorSum (form - 1) = secondInvariantOfThree (form - 1) := rfl
  rw [hdet, htrace, hsame]
  ring

/-- **THE SECOND SCALAR LAW.**  At an active triple of a crux the determinant of the shifted
block, plus two, is at least its trace.

This is the eigenvalue statement `(λ₂ - 1)(λ₃ - 1) ≥ 0` with no eigenvalue in the proof: the
second invariant of a positive semidefinite matrix is a total of principal two-by-two minors,
each of them nonnegative. -/
theorem SixThreeCrux.trace_shiftedBlockSum_le_det_add_two (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    Matrix.trace (shiftedBlockSum crux.design triple)
      ≤ (shiftedBlockSum crux.design triple).det + 2 := by
  have hpsd := crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hmem
  have hsplit := det_add_two_sub_trace_eq (shiftedBlockSum crux.design triple)
  have hsecond := secondMinorSum_nonneg hpsd
  have hsame : secondMinorSum (shiftedBlockSum crux.design triple - 1)
      = secondInvariantOfThree (shiftedBlockSum crux.design triple - 1) := rfl
  rw [hsame] at hsecond
  linarith [hpsd.det_nonneg]

/-- **THE DEFECT OF THE SECOND SCALAR LAW IS EXACT.**  At an active triple the kernel identity
kills `det(G_T - 1)`, so the slack in the law is exactly `e_2(G_T - 1)`. -/
theorem SixThreeCrux.det_add_two_sub_trace_shiftedBlockSum_eq (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hne : (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple ≠ 0) :
    (shiftedBlockSum crux.design triple).det + 2
        - Matrix.trace (shiftedBlockSum crux.design triple)
      = secondInvariantOfThree (shiftedBlockSum crux.design triple - 1) := by
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hfixed := shiftedBlockSum_mulVec_rangeTight htight hfloor hmem
  have hkernel : (shiftedBlockSum crux.design triple - 1)
      *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfixed, sub_self]
  have hdet : (shiftedBlockSum crux.design triple - 1).det = 0 := by
    by_contra hunit
    exact hne (Matrix.eq_zero_of_mulVec_eq_zero hunit hkernel)
  rw [det_add_two_sub_trace_eq, hdet, add_zero]

/-- **THE INVERSE-SHARP FORM IS THE SAME NUMBER.**  At an active triple the cubic relation turns
the second scalar law into `e_2(G_T) ≤ 2 det G_T + 1`.  The general identity behind it is
`Gtz.det_add_two_sub_trace_sub_secondInvariant` of `Gtz/Wave/BlockTightnessDual.lean`, which
says that the difference of the two forms is `-det(G - 1)`, and the kernel identity kills that
determinant. -/
theorem SixThreeCrux.secondInvariant_shiftedBlockSum_le (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hne : (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple ≠ 0) :
    secondInvariantOfThree (shiftedBlockSum crux.design triple)
      ≤ 2 * (shiftedBlockSum crux.design triple).det + 1 := by
  have hcubic := secondInvariant_shiftedBlockSum_eq htight
    (crux.weight_add_value_pos_of_tightDir htight) hmem hne
  have hlaw := crux.trace_shiftedBlockSum_le_det_add_two htight hmem
  rw [hcubic]
  linarith

/-! ## 6. The trace half is automatic -/

/-- **THE LEVEL WEIGHT IS BELOW THE CHART DIAGONAL AT A CRUX.**  `w_c = t_c + v < t_c ℓ_c =
P_cc`, from `Gtz.AllHeavy` and the negative level.  No block and no triple enters. -/
theorem SixThreeCrux.levelWeight_lt_chart_diagonal (crux : SixThreeCrux) (atomIndex : Fin 6) :
    (chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)
      < (chartPointOfDesign crux.design).chart atomIndex atomIndex := by
  have hheavy : 1 < leverageOf (crux.design.atom atomIndex) := crux.isAllHeavy atomIndex
  have hweight : 0 < crux.design.weight atomIndex := crux.design.weight_pos atomIndex
  have hdiag : (chartPointOfDesign crux.design).chart atomIndex atomIndex
      = crux.design.weight atomIndex * leverageOf (crux.design.atom atomIndex) :=
    projectionOfDesign_diagonal crux.design atomIndex
  have hvalue := crux.hasNegativeChartValue
  have hgrow : crux.design.weight atomIndex
      < crux.design.weight atomIndex * leverageOf (crux.design.atom atomIndex) := by
    nlinarith
  have hweightEq : (chartPointOfDesign crux.design).weight atomIndex
      = crux.design.weight atomIndex := rfl
  rw [hdiag, hweightEq]
  linarith

/-- **THE TRACE HALF IS AUTOMATIC.**  At a crux `3 < tr G_T` at EVERY triple of three atoms,
active or not, so the trace half of block tightness separates nothing.

The whole content is `w_c < P_cc` at each of the three atoms.  Measured: the trace law holds at
1111 of 1111 inactive triples of the 88 stationary data. -/
theorem SixThreeCrux.three_lt_trace_shiftedBlockSum (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    3 < Matrix.trace (shiftedBlockSum crux.design triple) := by
  classical
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  rw [trace_shiftedBlockSum_eq_sum_chartDiag_div triple hfloor]
  have hterm : ∀ atomIndex ∈ triple,
      (1 : ℝ) < (chartPointOfDesign crux.design).chart atomIndex atomIndex
        / ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) := by
    intro atomIndex _
    rw [lt_div_iff₀ (hfloor atomIndex), one_mul]
    exact crux.levelWeight_lt_chart_diagonal atomIndex
  have hnonempty : triple.Nonempty := Finset.card_pos.mp (by rw [hcard]; norm_num)
  have hstrict := Finset.sum_lt_sum_of_nonempty hnonempty hterm
  have hconst : ∑ _atomIndex ∈ triple, (1 : ℝ) = 3 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  linarith [hstrict, hconst]

/-! ## 7. The atom law and the determinant reading -/

/-- The pairing of two shifted atoms is the chart entry over the two square roots. -/
private theorem dotProduct_shiftedAtom_shiftedAtom (leftIndex rightIndex : Fin 6) :
    shiftedAtom design leftIndex ⬝ᵥ shiftedAtom design rightIndex
      = (Real.sqrt ((chartPointOfDesign design).weight leftIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
        * ((Real.sqrt ((chartPointOfDesign design).weight rightIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
          * (chartPointOfDesign design).chart leftIndex rightIndex) := by
  rw [shiftedAtom, shiftedAtom, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← chart_entry_eq_dotProduct_scaledAtomRows]

/-- The quadratic form of the shifted block at a probe. -/
private theorem dotProduct_shiftedBlockSum_mulVec_eq_sum_sq (triple : Finset (Fin 6)) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (shiftedBlockSum design triple *ᵥ probe)
      = ∑ atomIndex ∈ triple, (shiftedAtom design atomIndex ⬝ᵥ probe) ^ 2 := by
  rw [shiftedBlockSum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [atomMatrix, vecMulVec_self_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  ring

/-- **THE ATOM LAW.**  At every atom `c` and every active triple `T` of a crux,

    `P_cc ≤ Σ_{d ∈ T} P_cd² / w_d` .

Summing over `c` and using `Σ_c P_cd² = P_dd` gives the trace law back, so this is the trace
law refined atom by atom.  The proof reads the Loewner half at the shifted atom of `c`. -/
theorem SixThreeCrux.chartDiagonal_le_sum_sq_div_levelWeight (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (atomIndex : Fin 6) :
    (chartPointOfDesign crux.design).chart atomIndex atomIndex
      ≤ ∑ blockIndex ∈ triple,
        (chartPointOfDesign crux.design).chart atomIndex blockIndex ^ 2
          / ((chartPointOfDesign crux.design).weight blockIndex
            + chartObjective (chartPointOfDesign crux.design)) := by
  classical
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hpsd := crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hmem
  have hquad := quadForm_nonneg_of_posSemidef hpsd (shiftedAtom crux.design atomIndex)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    dotProduct_shiftedBlockSum_mulVec_eq_sum_sq triple (shiftedAtom crux.design atomIndex),
    dotProduct_shiftedAtom_self_eq_chartDiag_div (hfloor atomIndex)] at hquad
  have hleft : ∑ blockIndex ∈ triple,
      (shiftedAtom crux.design blockIndex ⬝ᵥ shiftedAtom crux.design atomIndex) ^ 2
      = (∑ blockIndex ∈ triple,
          (chartPointOfDesign crux.design).chart atomIndex blockIndex ^ 2
            / ((chartPointOfDesign crux.design).weight blockIndex
              + chartObjective (chartPointOfDesign crux.design)))
        * ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun blockIndex _ => ?_
    have hsym : (chartPointOfDesign crux.design).chart blockIndex atomIndex
        = (chartPointOfDesign crux.design).chart atomIndex blockIndex := by
      have hsymm := (chartPointOfDesign crux.design).isSymmetric
      exact congrFun (congrFun hsymm atomIndex) blockIndex
    rw [dotProduct_shiftedAtom_shiftedAtom, hsym, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (hfloor blockIndex).le, Real.sq_sqrt (hfloor atomIndex).le, div_eq_inv_mul]
    ring
  rw [hleft, div_eq_inv_mul] at hquad
  have hinv : 0 < ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))⁻¹ := inv_pos.mpr (hfloor atomIndex)
  nlinarith [hquad, hinv]

/-- **THE DETERMINANT READING.**  At an active triple of a crux the block determinant of the
chart is at least the product of the three level weights, `Π_{c ∈ T} w_c ≤ det P[T]`. -/
theorem SixThreeCrux.prod_levelWeight_le_det_chart_submatrix (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hcard : triple.card = 3) :
    ∏ blockIndex : Fin 3, ((chartPointOfDesign crux.design).weight
        (triple.orderEmbOfFin hcard blockIndex)
          + chartObjective (chartPointOfDesign crux.design))
      ≤ ((chartPointOfDesign crux.design).chart.submatrix (triple.orderEmbOfFin hcard)
          (triple.orderEmbOfFin hcard)).det := by
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hpsd := crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hmem
  have hone : 1 ≤ (shiftedBlockSum crux.design triple).det := by
    have hshift : shiftedBlockSum crux.design triple
        = 1 + (shiftedBlockSum crux.design triple - 1) := by abel
    rw [hshift]
    exact one_le_det_one_add_posSemidef hpsd
  have hprodPos : 0 < ∏ blockIndex : Fin 3,
      ((chartPointOfDesign crux.design).weight (triple.orderEmbOfFin hcard blockIndex)
        + chartObjective (chartPointOfDesign crux.design)) :=
    Finset.prod_pos fun blockIndex _ => hfloor (triple.orderEmbOfFin hcard blockIndex)
  have hclosed := det_shiftedBlockSum_mul_prod_levelWeight (design := crux.design) hcard hfloor
  nlinarith [hone, hprodPos, hclosed]

/-! ## 8. The raw block, inflated by the level -/

/-- **THE INFLATION FACTOR.**  The rank-one atom of a shifted atom is the rank-one atom of the
RAW atom, scaled by the inflation `t_c / w_c = 1 + |v| / w_c`. -/
private theorem atomMatrix_shiftedAtom_eq {atomIndex : Fin 6}
    (hpos : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    atomMatrix (shiftedAtom design atomIndex)
      = (design.weight atomIndex / ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)))
        • atomMatrix (design.atom atomIndex) := by
  rw [shiftedAtom, scaledAtomRows_row, smul_smul, atomMatrix_smul]
  congr 1
  rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt (design.weight_pos atomIndex).le,
    div_eq_inv_mul]

/-- The shifted block is the raw block of the triple with each atom inflated by `t_c / w_c`. -/
theorem shiftedBlockSum_eq_sum_inflation_smul (triple : Finset (Fin 6))
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    shiftedBlockSum design triple
      = ∑ atomIndex ∈ triple, (design.weight atomIndex
          / ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)))
        • atomMatrix (design.atom atomIndex) := by
  rw [shiftedBlockSum]
  exact Finset.sum_congr rfl fun atomIndex _ => atomMatrix_shiftedAtom_eq (hfloor atomIndex)

/-- **THE INFLATED RAW BLOCK DOMINATES.**  At a triple whose block value reaches the chart
objective, inflating the raw atoms of the triple by ANY common factor at least `t_c / w_c`
makes the triple a dominator in the sense of `Gtz.Dominates`.

The factor exceeds one at every atom, because the level is negative, so the statement is
consistent with `Gtz.SixThreeCrux.hasNoDominatingTriple`.  It says how far from dominating an
active triple is: the raw block of an active triple is inside the domination cone after a
uniform inflation by `t_min / (t_min + v)`. -/
theorem posSemidef_smul_subsetSum_sub_one_of_reachesObjective
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) {scale : ℝ}
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hscale : ∀ atomIndex ∈ triple, design.weight atomIndex
      / ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design)) ≤ scale)
    (hactive : chartObjective (chartPointOfDesign design)
      ≤ chartBlockValue 3 (((chartPointOfDesign design).chart,
        (chartPointOfDesign design).weight) :
          (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple) :
    (scale • subsetSum design triple - 1).PosSemidef := by
  classical
  have hblock := posSemidef_shiftedBlockSum_sub_one_of_reachesObjective hcard hfloor hactive
  have hgap : (scale • subsetSum design triple
      - shiftedBlockSum design triple).PosSemidef := by
    have hrewrite : scale • subsetSum design triple - shiftedBlockSum design triple
        = ∑ atomIndex ∈ triple, (scale - design.weight atomIndex
            / ((chartPointOfDesign design).weight atomIndex
              + chartObjective (chartPointOfDesign design)))
          • atomMatrix (design.atom atomIndex) := by
      rw [subsetSum, Finset.smul_sum, shiftedBlockSum_eq_sum_inflation_smul triple hfloor,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun atomIndex _ => (sub_smul _ _ _).symm
    rw [hrewrite]
    exact Matrix.posSemidef_sum triple fun atomIndex hmem =>
      (posSemidef_atomMatrix (design.atom atomIndex)).smul (by linarith [hscale atomIndex hmem])
  have hsplit : scale • subsetSum design triple - 1
      = (scale • subsetSum design triple - shiftedBlockSum design triple)
        + (shiftedBlockSum design triple - 1) := by abel
  rw [hsplit]
  exact hgap.add hblock

/-- **THE INFLATED RAW BLOCK AT A CRUX.** -/
theorem SixThreeCrux.posSemidef_smul_subsetSum_sub_one (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {scale : ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hscale : ∀ atomIndex ∈ triple, crux.design.weight atomIndex
      / ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) ≤ scale) :
    (scale • subsetSum crux.design triple - 1).PosSemidef := by
  obtain ⟨hcard, hvalue⟩ :=
    (mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem
  exact _root_.Gtz.posSemidef_smul_subsetSum_sub_one_of_reachesObjective hcard
    (crux.weight_add_value_pos_of_tightDir htight) hscale hvalue

/-! ## 9. The atom law sums back to the trace law -/

/-- **THE COLUMN LAW OF AN IDEMPOTENT SYMMETRIC CHART.**  The squares of one column of the
chart total its diagonal entry. -/
theorem sum_sq_chart_eq_chart_diagonal (colIndex : Fin 6) :
    ∑ rowIndex : Fin 6, (chartPointOfDesign design).chart rowIndex colIndex ^ 2
      = (chartPointOfDesign design).chart colIndex colIndex := by
  have hentry : ((chartPointOfDesign design).chart * (chartPointOfDesign design).chart)
      colIndex colIndex = (chartPointOfDesign design).chart colIndex colIndex := by
    rw [(chartPointOfDesign design).isIdempotent]
  rw [Matrix.mul_apply] at hentry
  rw [← hentry]
  refine Finset.sum_congr rfl fun rowIndex _ => ?_
  have hsym : (chartPointOfDesign design).chart colIndex rowIndex
      = (chartPointOfDesign design).chart rowIndex colIndex :=
    congrFun (congrFun (chartPointOfDesign design).isSymmetric rowIndex) colIndex
  rw [hsym, pow_two]

/-- The chart diagonal totals the rank. -/
private theorem sum_chart_diagonal_eq_three :
    ∑ atomIndex : Fin 6, (chartPointOfDesign design).chart atomIndex atomIndex = (3 : ℝ) := by
  have htrace := (chartPointOfDesign design).hasTraceRank
  rw [Matrix.trace] at htrace
  simpa using htrace

/-- **THE ATOM LAW SUMS BACK TO THE TRACE LAW.**  Adding the atom law over all six atoms and
closing the column sums with the idempotence of the chart gives `3 ≤ tr G_T` at every active
triple.  This is the second, independent proof of the trace half: the first
(`Gtz.SixThreeCrux.three_lt_trace_shiftedBlockSum`) uses `Gtz.AllHeavy` and holds at every
triple, this one uses the Loewner half and holds at the active ones. -/
theorem SixThreeCrux.three_le_trace_shiftedBlockSum_of_mem (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    3 ≤ Matrix.trace (shiftedBlockSum crux.design triple) := by
  classical
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hsum := Finset.sum_le_sum fun atomIndex (_ : atomIndex ∈ Finset.univ) =>
    crux.chartDiagonal_le_sum_sq_div_levelWeight htight hmem atomIndex
  have hleft : ∑ atomIndex : Fin 6,
      (chartPointOfDesign crux.design).chart atomIndex atomIndex = (3 : ℝ) :=
    sum_chart_diagonal_eq_three
  have hright : ∑ atomIndex : Fin 6, ∑ blockIndex ∈ triple,
        (chartPointOfDesign crux.design).chart atomIndex blockIndex ^ 2
          / ((chartPointOfDesign crux.design).weight blockIndex
            + chartObjective (chartPointOfDesign crux.design))
      = Matrix.trace (shiftedBlockSum crux.design triple) := by
    rw [trace_shiftedBlockSum_eq_sum_chartDiag_div triple hfloor, Finset.sum_comm]
    refine Finset.sum_congr rfl fun blockIndex _ => ?_
    rw [← Finset.sum_div, sum_sq_chart_eq_chart_diagonal]
  rw [hleft, hright] at hsum
  exact hsum

/-- **THE ATOM ROW BOUND, CONTRACTED.**  Move the on-block part of the column law to the right
side of the atom law: at every atom `d` and every active triple `T` of a crux,

    `Σ_{c ∉ T} P_cd² ≤ Σ_{c ∈ T} P_cd² (1 - w_c) / w_c` .

The coefficient `(1 - w) / w` falls as the level weight rises, so this reading caps the level
weights from ABOVE, which is the direction a ceiling needs.  Measured over the 88 stationary
data, all active triples and all six atoms, its least slack is EXACTLY ZERO (`2.2e-77`),
attained at the two stress-free count-six classes `nc_r4_942` at level `-0.079923` and
`nc_r4_1171` at `-0.076057`, where an off-block shifted atom is parallel to the block tight
vector.  The trace readings of this module are two orders looser. -/
theorem SixThreeCrux.sum_offBlock_sq_chart_le (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (atomIndex : Fin 6) :
    ∑ other ∈ Finset.univ \ triple,
        (chartPointOfDesign crux.design).chart other atomIndex ^ 2
      ≤ ∑ other ∈ triple, (chartPointOfDesign crux.design).chart other atomIndex ^ 2
        * (1 - ((chartPointOfDesign crux.design).weight other
            + chartObjective (chartPointOfDesign crux.design)))
          / ((chartPointOfDesign crux.design).weight other
            + chartObjective (chartPointOfDesign crux.design)) := by
  classical
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hatom := crux.chartDiagonal_le_sum_sq_div_levelWeight htight hmem atomIndex
  have hcolumn : ∑ other ∈ Finset.univ \ triple,
        (chartPointOfDesign crux.design).chart other atomIndex ^ 2
      = (chartPointOfDesign crux.design).chart atomIndex atomIndex
        - ∑ other ∈ triple, (chartPointOfDesign crux.design).chart other atomIndex ^ 2 := by
    rw [← sum_sq_chart_eq_chart_diagonal atomIndex,
      ← Finset.sum_sdiff (Finset.subset_univ triple)]
    ring
  have hsplit : ∑ other ∈ triple, (chartPointOfDesign crux.design).chart other atomIndex ^ 2
        * (1 - ((chartPointOfDesign crux.design).weight other
            + chartObjective (chartPointOfDesign crux.design)))
          / ((chartPointOfDesign crux.design).weight other
            + chartObjective (chartPointOfDesign crux.design))
      = (∑ other ∈ triple, (chartPointOfDesign crux.design).chart atomIndex other ^ 2
          / ((chartPointOfDesign crux.design).weight other
            + chartObjective (chartPointOfDesign crux.design)))
        - ∑ other ∈ triple, (chartPointOfDesign crux.design).chart other atomIndex ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun other hin => ?_
    have hsym : (chartPointOfDesign crux.design).chart atomIndex other
        = (chartPointOfDesign crux.design).chart other atomIndex :=
      congrFun (congrFun (chartPointOfDesign crux.design).isSymmetric other) atomIndex
    rw [hsym]
    field_simp [(hfloor other).ne']
  rw [hcolumn, hsplit]
  linarith

/-- **THE WEIGHT CAP AT AN ATOM.**  If every level weight of an active triple is at least `ω`,
then `ω P_dd ≤ Σ_{c ∈ T} P_cd²` at every atom `d`.  So the smallest level weight of an active
triple is at most the share `Σ_{c ∈ T} P_cd² / P_dd` that the triple takes of the column of
`d`.  This is the atom row bound read as a cap on the weights, the direction the level ceiling
needs. -/
theorem SixThreeCrux.levelWeightFloor_mul_chartDiagonal_le (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {floor : ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hfloorPos : 0 < floor)
    (hfloorLe : ∀ other ∈ triple, floor ≤ (chartPointOfDesign crux.design).weight other
      + chartObjective (chartPointOfDesign crux.design))
    (atomIndex : Fin 6) :
    floor * (chartPointOfDesign crux.design).chart atomIndex atomIndex
      ≤ ∑ other ∈ triple,
        (chartPointOfDesign crux.design).chart atomIndex other ^ 2 := by
  classical
  have hatom := crux.chartDiagonal_le_sum_sq_div_levelWeight htight hmem atomIndex
  have hbound : ∑ other ∈ triple, (chartPointOfDesign crux.design).chart atomIndex other ^ 2
        / ((chartPointOfDesign crux.design).weight other
          + chartObjective (chartPointOfDesign crux.design))
      ≤ (∑ other ∈ triple,
          (chartPointOfDesign crux.design).chart atomIndex other ^ 2) / floor := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun other hin => ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) hfloorPos (hfloorLe other hin)
  have hle : (chartPointOfDesign crux.design).chart atomIndex atomIndex
      ≤ (∑ other ∈ triple,
        (chartPointOfDesign crux.design).chart atomIndex other ^ 2) / floor :=
    le_trans hatom hbound
  rw [le_div_iff₀ hfloorPos] at hle
  linarith

/-- **THE WEIGHT CAP SUMMED.**  Adding the cap over the six atoms and closing the column sums
gives `3 ω ≤ Σ_{c ∈ T} P_cc` at every active triple: three times the smallest level weight of an
active triple is at most the leverage total of that triple. -/
theorem SixThreeCrux.three_mul_levelWeightFloor_le_sum_chartDiagonal (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {floor : ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hfloorPos : 0 < floor)
    (hfloorLe : ∀ other ∈ triple, floor ≤ (chartPointOfDesign crux.design).weight other
      + chartObjective (chartPointOfDesign crux.design)) :
    3 * floor ≤ ∑ other ∈ triple,
      (chartPointOfDesign crux.design).chart other other := by
  classical
  have hsum := Finset.sum_le_sum fun atomIndex (_ : atomIndex ∈ Finset.univ) =>
    crux.levelWeightFloor_mul_chartDiagonal_le htight hmem hfloorPos hfloorLe atomIndex
  have hleft : ∑ atomIndex : Fin 6, floor
        * (chartPointOfDesign crux.design).chart atomIndex atomIndex = 3 * floor := by
    rw [← Finset.mul_sum, sum_chart_diagonal_eq_three]
    ring
  have hright : ∑ atomIndex : Fin 6, ∑ other ∈ triple,
        (chartPointOfDesign crux.design).chart atomIndex other ^ 2
      = ∑ other ∈ triple, (chartPointOfDesign crux.design).chart other other := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun other _ => sum_sq_chart_eq_chart_diagonal other
  rw [hleft, hright] at hsum
  exact hsum

/-! ## 10. The multiplier average of the Loewner half -/

/-- The shifted block of a triple, spread over all six atoms with an indicator. -/
private theorem smul_shiftedBlockSum_eq (triple : Finset (Fin 6)) (scale : ℝ) :
    scale • shiftedBlockSum design triple
      = ∑ atomIndex : Fin 6, (if atomIndex ∈ triple then scale else 0)
        • atomMatrix (shiftedAtom design atomIndex) := by
  classical
  rw [shiftedBlockSum, Finset.smul_sum,
    ← Finset.sum_subset (Finset.subset_univ triple) (fun atomIndex _ hnot => by
      simp only [hnot, ↓reduceIte, zero_smul])]
  exact Finset.sum_congr rfl fun atomIndex hin => by simp only [hin, ↓reduceIte]

/-- **THE MULTIPLIER-AVERAGED LOEWNER LAW.**  With `μ(c) = Σ_{T ∋ c} μ_T` the multiplier degree
of an atom, `Σ_c μ(c) ã_c ã_cᵀ ⪰ 1` at a crux whose multipliers are nonnegative and sum to one.

The proof averages the Loewner half over the active family.  Measured: the margin is at least
`0.72` and its trace reading `Σ_c (μ(c) - w_c) P_cc / w_c` at least `7.24` over the 88 data, so
the averaged law is nowhere tight and it does not bound the level weight total. -/
theorem SixThreeCrux.posSemidef_multiplierDegree_sub_one (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1) :
    ((∑ atomIndex : Fin 6, (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        (if atomIndex ∈ triple then multiplier triple else 0))
          • atomMatrix (shiftedAtom crux.design atomIndex)) - 1).PosSemidef := by
  classical
  set family := chartArgmaxFamily (chartPointOfDesign crux.design) with hfamily
  have hstep : (∑ triple ∈ family,
      multiplier triple • (shiftedBlockSum crux.design triple - 1)).PosSemidef := by
    refine Finset.sum_induction _ (fun form : Matrix (Fin 3) (Fin 3) ℝ => form.PosSemidef)
      (fun _ _ hleft hright => hleft.add hright) Matrix.PosSemidef.zero ?_
    intro triple hmem
    exact (crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hmem).smul (hnonneg triple hmem)
  have hsum : ∑ triple ∈ family, multiplier triple • (shiftedBlockSum crux.design triple - 1)
      = (∑ triple ∈ family, multiplier triple • shiftedBlockSum crux.design triple)
        - (∑ triple ∈ family, multiplier triple) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun triple _ => smul_sub _ _ _
  have hspread : ∑ triple ∈ family, multiplier triple • shiftedBlockSum crux.design triple
      = ∑ atomIndex : Fin 6, (∑ triple ∈ family,
          (if atomIndex ∈ triple then multiplier triple else 0))
            • atomMatrix (shiftedAtom crux.design atomIndex) := by
    calc ∑ triple ∈ family, multiplier triple • shiftedBlockSum crux.design triple
        = ∑ triple ∈ family, ∑ atomIndex : Fin 6,
            (if atomIndex ∈ triple then multiplier triple else 0)
              • atomMatrix (shiftedAtom crux.design atomIndex) :=
          Finset.sum_congr rfl fun triple _ => smul_shiftedBlockSum_eq triple (multiplier triple)
      _ = ∑ atomIndex : Fin 6, ∑ triple ∈ family,
            (if atomIndex ∈ triple then multiplier triple else 0)
              • atomMatrix (shiftedAtom crux.design atomIndex) := Finset.sum_comm
      _ = ∑ atomIndex : Fin 6, (∑ triple ∈ family,
            (if atomIndex ∈ triple then multiplier triple else 0))
              • atomMatrix (shiftedAtom crux.design atomIndex) :=
          Finset.sum_congr rfl fun atomIndex _ => Finset.sum_smul.symm
  rw [hsum, hspread, hmulSum, one_smul] at hstep
  exact hstep

/-! ## 11. The refutation: block tightness does not bound the level weight total -/

/-- The six DOUBLED atoms: three orthonormal directions of `ℝ³`, each taken twice.  The atoms
`0` and `1` point along the coordinate `0`, the atoms `2` and `3` along the coordinate `1`, and
the atoms `4` and `5` along the coordinate `2`. -/
def doubledAtom (atomIndex : Fin 6) (coord : Fin 3) : ℝ :=
  if (atomIndex : ℕ) = 2 * (coord : ℕ) ∨ (atomIndex : ℕ) = 2 * (coord : ℕ) + 1 then 1 else 0

/-- The level weight of every doubled atom is one half. -/
noncomputable def doubledWeight : Fin 6 → ℝ := fun _ => 1 / 2

/-- The doubled atoms carry a Parseval frame with the level weights. -/
theorem sum_doubledWeight_smul_atomMatrix :
    ∑ atomIndex : Fin 6, doubledWeight atomIndex • atomMatrix (doubledAtom atomIndex)
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num +decide [doubledAtom, doubledWeight, atomMatrix, Matrix.vecMulVec_apply,
      Fin.sum_univ_six, Matrix.one_apply]

/-- **EVERY TRANSVERSAL TRIPLE OF THE DOUBLED ATOMS IS EXACTLY THE IDENTITY.**  So the shifted
block of such a triple dominates the identity with the whole space in its kernel. -/
theorem doubledBlock_eq_one {first second third : Fin 6}
    (hfirst : first = 0 ∨ first = 1) (hsecond : second = 2 ∨ second = 3)
    (hthird : third = 4 ∨ third = 5) :
    atomMatrix (doubledAtom first) + atomMatrix (doubledAtom second)
        + atomMatrix (doubledAtom third)
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rcases hfirst with rfl | rfl <;> rcases hsecond with rfl | rfl <;>
    rcases hthird with rfl | rfl <;>
    (ext row col;
      fin_cases row <;> fin_cases col <;>
        norm_num +decide [doubledAtom, atomMatrix, Matrix.vecMulVec_apply, Matrix.one_apply])

/-- The level weight total of the doubled configuration is three. -/
theorem sum_doubledWeight : ∑ atomIndex : Fin 6, doubledWeight atomIndex = (3 : ℝ) := by
  norm_num [doubledWeight, Fin.sum_univ_six]

/-- **BLOCK TIGHTNESS DOES NOT BOUND THE LEVEL WEIGHT TOTAL.**  Six shifted atoms and six
positive level weights satisfy the level Parseval, every transversal triple satisfies the WHOLE
block dictionary — the Loewner half `G_T ⪰ 1`, the kernel identity with a full kernel, the
trace law `tr G_T = 3` and the second scalar law `det G_T + 2 - tr G_T = 0`, both with
EQUALITY — and the level weight total is THREE.

A crux has `Σ_c w_c = 1 + 6v > 389/500`, so no consequence of block tightness alone excludes
one.  This is the doubled-atom witness of `Gtz.WhitenedConfiguration`, and the two clauses this
module adds do not touch it.  A ceiling proof must consume the nondegeneracy of the blocks or
the stress-freeness of the atoms. -/
theorem blockTightness_not_bound_weightTotal :
    ∃ (atom : Fin 6 → (Fin 3 → ℝ)) (weight : Fin 6 → ℝ),
      (∀ atomIndex : Fin 6, 0 < weight atomIndex)
      ∧ (∑ atomIndex : Fin 6, weight atomIndex • atomMatrix (atom atomIndex)
          = (1 : Matrix (Fin 3) (Fin 3) ℝ))
      ∧ (∀ first second third : Fin 6, (first = 0 ∨ first = 1) → (second = 2 ∨ second = 3) →
          (third = 4 ∨ third = 5) →
          ∃ block : Matrix (Fin 3) (Fin 3) ℝ,
            block = atomMatrix (atom first) + atomMatrix (atom second) + atomMatrix (atom third)
            ∧ (block - 1).PosSemidef
            ∧ (block - 1).det = 0
            ∧ Matrix.trace block = 3
            ∧ block.det + 2 - Matrix.trace block = 0)
      ∧ ∑ atomIndex : Fin 6, weight atomIndex = 3 := by
  refine ⟨doubledAtom, doubledWeight, fun atomIndex => by norm_num [doubledWeight],
    sum_doubledWeight_smul_atomMatrix, ?_, sum_doubledWeight⟩
  intro first second third hfirst hsecond hthird
  refine ⟨atomMatrix (doubledAtom first) + atomMatrix (doubledAtom second)
    + atomMatrix (doubledAtom third), rfl, ?_, ?_, ?_, ?_⟩ <;>
    rw [doubledBlock_eq_one hfirst hsecond hthird]
  · rw [sub_self]
    exact Matrix.PosSemidef.zero
  · rw [sub_self, Matrix.det_zero]
  · rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  · rw [Matrix.det_one, Matrix.trace_one, Fintype.card_fin]
    norm_num

end Gtz
