/-
# What the Loewner half buys for the level ceiling, and why it is not the ceiling

## What this module does

`Gtz/Wave/WhitenedConfiguration.lean` builds the whitened configuration of a count-six crux and
takes the SEMIDEFINITE half of its block dictionary as a hypothesis on a probe weight.  That half
is landed in `Gtz/Wave/BlockTightnessDual.lean` as `Gtz.posSemidef_shiftedBlockSum_sub_one` and
`Gtz.SixThreeCrux.blockTightness`, in the form `Σ_{c ∈ T} ã_c ã_cᵀ ⪰ 1` with `ã_c = w_c^{-1/2} V_c`
the shifted atom and `w_c = t_c + v` the level weight.  This module takes that half as given, and
follows it to the end of the ceiling route.

Nothing of the half is reproved here.  The one private wrapper `blockLoewner` supplies the
cardinality from the argmax membership and calls the landed theorem.

## The chain

* `Gtz.SixThreeCrux.shiftedDominates_levelWeight`: **THE PROBE HYPOTHESIS IS DISCHARGED.**  The
  hypothesis of the landed `Gtz.SixThreeCrux.sum_le_sum_levelWeight_of_shiftedDomination` holds at
  the level weight itself, and `Gtz.SixThreeCrux.shiftedDominates_smul_levelWeight` holds at every
  scaling of it by a factor at most one.  That was the whole reason the hypothesis was there.
* `Gtz.SixThreeCrux.posSemidef_whitenedBlockGap`: **THE HALF IN THE WHITENED PICTURE,** `G_T ⪰ U`.
  Whitening is a congruence, and the frame operator of any congruence of the shifted atoms is
  `root rootᵀ` by the level Parseval, so the whitened statement is the congruence of the landed
  shifted one and no new proof is needed.
* `Gtz.SixThreeCrux.posSemidef_multiplierMassGap`: **THE MULTIPLIER AVERAGE.**
  `Σ_c (μ(c) - w_c) ã_c ã_cᵀ ⪰ 0` with `μ(c)` the multiplier mass of the blocks through `c`, and
  `Gtz.SixThreeCrux.zero_le_sum_multiplierMassGap_share`, its reading on the share matrix.
* `Gtz.SixThreeCrux.three_le_sum_chart_div_levelWeight`: the trace reading `Σ_{c∈T} P_cc/w_c ≥ 3`.
* `Gtz.SixThreeCrux.sum_multiplier_blockDeficit_eq`: the multiplier average of a block gap at the
  tight vectors is `1/2 - Σ_c w_c / 6`, THE SAME NUMBER at every active triple.
* `Gtz.SixThreeCrux.shiftedBlockSum_ne_one`: **EVERY ACTIVE BLOCK OF A CRUX IS NONDEGENERATE**,
  the exact negation of the doubled-atom witness.
* `Gtz.SixThreeCrux.sum_levelWeight_le_three`: **THE CEILING THE PACKAGE GIVES.**

## THE ROUTE IS REFUTED.  The package does not bound the level

The corner law makes a crux carry `Σ_c w_c = 1 + 6 v > 389/500 = 0.778`.  The package of this
module gives `Σ_c w_c ≤ 3`, and that bound is ATTAINED, so no smaller ceiling follows.

THE WITNESS IS VERIFIED AT 256 BITS (`scratchpad/fakecrux/qbdl_census.jl`,
`logs/qbdl_census.log`, and `scratchpad/fakecrux/qbdl_verify.jl`, `logs/qbdl_verify.log`).  Write
the count-six package with a fixed covering six-family as 54 equations in 48 unknowns: six unit
atoms `z_c`, six weights `w_c > 0`, six tight vectors `u_T`, six multipliers `μ_T > 0`, the
multiplier-tight frame `Σ_T μ_T u_T u_Tᵀ = 1`, the kernel `(G_T - U) u_T = 0`, the row law
`Σ_{T ∋ c} μ_T (z_c ⬝ᵥ u_T) u_T = w_c z_c`, the unit tight clause `Σ_{c ∈ T} (z_c ⬝ᵥ u_T)²/w_c = 6`
and the LOEWNER HALF `G_T ⪰ U`.  Gauss-Newton from 400 random starts at each of six covering
families finds solutions with weight totals from `1.374` to `3.000`, EVERY ONE far above the crux
window.  Seven solutions of one family, polished with Newton at 256 bits to equality residual
`1.5e-76`, carry `Σ_c w_c` from `1.0117` to `1.3875`, with

* BLOCK NONDEGENERACY: `λ₂(G_T - U)` from `0.019` to `0.154`, strictly positive, and
* STRESS-FREE atoms: Veronese determinant of the six atom dyads from `0.095` to `0.312`.

Those are the two ingredients the ledger named as load-bearing against the doubled-atom witness,
and they hold at `Σ_c w_c = 1.3875`.  So `Gtz.WhitenedLevelCeilingSixThree` is NOT a consequence
of the whitened configuration together with the Loewner half, block nondegeneracy and
stress-freeness.  What the package drops is the COMMON LEVEL SHIFT: a design has
`w_c - t_c = v` at every atom with `Σ_c t_c = 1`, which is what turns `v < 0` into `Σ_c w_c < 1`.
The package sees the weights only through the atoms, and it never sees the raw weights at all.

THE REASON THE CEILING IS THREE, and no less, is one identity, landed here as
`Gtz.sum_dotProduct_shiftedAtom_dyadAssembly`: the assembly reads `1/2` on EVERY triple of three
atoms, active or inactive, because it reads `1/6` at every shifted atom.  The assembly pairing
cannot separate a dominating block from an inactive one, and the assembly is the pairing the
datum supplies: a crux is stress-free, so the six shifted atom dyads are a basis of the symmetric
forms, and the assembly is the ONE symmetric matrix that reads the same at every shifted atom.

## The other measurements

Measured (`scratchpad/fakecrux/qbdl_whiten.jl`, `logs/qbdl_whiten.log`, 88 stationary data of
counts five to nine, 256 bits).  The Loewner half holds at every active triple of every datum,
least margin `-8.7e-76`.  The multiplier average holds with least eigenvalue `0.72`, and its share
reading with least value `0.0132`.  The trace reading holds with slack between `3.86` and `65.4`.

Ten of the 88 stationary data carry a weight total INSIDE the crux window, the largest `0.98507`
at `orb7_70797_346`.  Six sit at count seven and four at count eight.  Every one of them has
nondegenerate blocks (`λ₂(G̃_T - 1) ≥ 0.279` over all 88 data, zero degenerate blocks) and
stress-free atoms.  So the route was already dead for a count-blind argument before the census
killed it at count six.

The package is RIGID at the stationary data (`scratchpad/fakecrux/qbdl_rank.jl`,
`logs/qbdl_rank.log`, `qbdl_climb.jl`, `logs/qbdl_climb.log`).  The orthogonal group turns the
atoms and the tight vectors at once, so a three-dimensional gauge orbit always lies in the kernel
of the Jacobian.  The Jacobian has rank 45 at thirteen of the eighteen count-six data, so the
tangent space IS the gauge orbit.  The rank is 44 at the four data of the `(1 - √2)/6` family and
at `nc_r2_642`, the two levels that the census flags as corank one, and the one extra tangent
direction there leaves the weight total fixed to `3e-10`.  A manifold ascent on the weight total
moves it at ZERO of the eighteen seeds.  So the solution set is a discrete set of gauge orbits,
and the census above finds orbits of that set at weight total three.
-/
import Gtz.Wave.WhitenedConfiguration
import Gtz.Wave.BlockTightnessDual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## 1. The quadratic form of the shifted block -/

variable {design : WeightedDesign 6 3}

/-- The shifted block is symmetric, because each of its terms is a self dyad. -/
private theorem transpose_shiftedBlockSum (triple : Finset (Fin 6)) :
    (shiftedBlockSum design triple)ᵀ = shiftedBlockSum design triple := by
  rw [shiftedBlockSum, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [atomMatrix, Matrix.transpose_vecMulVec]

/-- **THE QUADRATIC FORM OF THE SHIFTED BLOCK.**  It is the sum of the squared readings of the
shifted atoms of the triple. -/
private theorem dotProduct_shiftedBlockSum_mulVec (triple : Finset (Fin 6)) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (shiftedBlockSum design triple *ᵥ probe)
      = ∑ atomIndex ∈ triple, (shiftedAtom design atomIndex ⬝ᵥ probe) ^ 2 := by
  rw [shiftedBlockSum, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun atomIndex _ =>
    dotProduct_atomMatrix_mulVec_self (shiftedAtom design atomIndex) probe

/-- The squared reading of a shifted atom is the squared reading of the frame row, divided by
the level weight. -/
private theorem sq_dotProduct_shiftedAtom_eq {atomIndex : Fin 6}
    (hpos : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) (probe : Fin 3 → ℝ) :
    (shiftedAtom design atomIndex ⬝ᵥ probe) ^ 2
      = (scaledAtomRows design atomIndex ⬝ᵥ probe) ^ 2
        / ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) := by
  rw [dotProduct_shiftedAtom, mul_pow, inv_pow, Real.sq_sqrt hpos.le, div_eq_inv_mul]

/-- The quadratic form of the shifted block, read on the frame rows. -/
private theorem dotProduct_shiftedBlockSum_mulVec_frame {triple : Finset (Fin 6)}
    (hpos : ∀ atomIndex ∈ triple, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (shiftedBlockSum design triple *ᵥ probe)
      = ∑ atomIndex ∈ triple, (scaledAtomRows design atomIndex ⬝ᵥ probe) ^ 2
          / ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)) := by
  rw [dotProduct_shiftedBlockSum_mulVec]
  exact Finset.sum_congr rfl fun atomIndex hmem =>
    sq_dotProduct_shiftedAtom_eq (hpos atomIndex hmem) probe

/-! ## 2. The Loewner half -/

variable {crux : SixThreeCrux}

/-- The Loewner half at an active triple of a crux, in the shape this module uses.

THE MATHEMATICS IS NOT MINE.  `Gtz.posSemidef_shiftedBlockSum_sub_one`
(`Gtz/Wave/BlockTightnessDual.lean`) proves it from the positive semidefinite level block, the
independence of the three frame rows and the positive level weights.  This wrapper only supplies
the cardinality from the membership, and it is private so that no name of this module competes
with the landed one. -/
private theorem blockLoewner (crux : SixThreeCrux) {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) :
    (shiftedBlockSum crux.design triple - 1).PosSemidef :=
  posSemidef_shiftedBlockSum_sub_one
    ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1 hpos hmem

/-- **THE KERNEL OF THE BLOCK GAP.**  The tight vector of an active triple sits in the
kernel of the gap, so the gap is a positive semidefinite matrix of rank at most two. -/
theorem shiftedBlockSum_sub_one_mulVec_rangeTight
    {family : Finset (Finset (Fin 6))} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) :
    (shiftedBlockSum design triple - 1) *ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec,
    shiftedBlockSum_mulVec_rangeTight htight hpos hmem, sub_self]

/-! ## 3. The probe hypothesis of the maximality theorem -/

/-- **THE PROBE HYPOTHESIS IS DISCHARGED AT THE LEVEL WEIGHT.**  Every active triple dominates
the shifted design at the level weight itself.  The maximality theorem
`Gtz.SixThreeCrux.sum_le_sum_levelWeight_of_shiftedDomination` then says only that the level
weight total is at most itself, so the level weight is a FEASIBLE point of the convex program and
its optimum, and no ceiling comes out of that reading alone. -/
theorem SixThreeCrux.shiftedDominates_levelWeight (crux : SixThreeCrux)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (shiftedBlockSum crux.design triple
      - ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (shiftedAtom crux.design atomIndex)).PosSemidef := by
  rw [sum_smul_atomMatrix_shiftedAtom hpos]
  exact blockLoewner crux hmem hpos

/-- **THE FEASIBLE SEGMENT.**  Every scaling of the level weight by a factor at most one still
dominates, so the feasible set of the convex program contains the whole segment from the origin
to the level weight, and the level weight is its farthest point. -/
theorem SixThreeCrux.shiftedDominates_smul_levelWeight (crux : SixThreeCrux)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))
    {scale : ℝ} (hone : scale ≤ 1)
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (shiftedBlockSum crux.design triple
      - ∑ atomIndex : Fin 6, (scale * ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)))
          • atomMatrix (shiftedAtom crux.design atomIndex)).PosSemidef := by
  have hsum : ∑ atomIndex : Fin 6, (scale * ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)))
          • atomMatrix (shiftedAtom crux.design atomIndex)
      = scale • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← sum_smul_atomMatrix_shiftedAtom hpos, Finset.smul_sum]
    exact Finset.sum_congr rfl fun atomIndex _ => by rw [smul_smul]
  have hsplit : shiftedBlockSum crux.design triple - scale • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = (shiftedBlockSum crux.design triple - 1) + (1 - scale) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [sub_smul, one_smul]
    abel
  rw [hsum, hsplit]
  exact (blockLoewner crux hmem hpos).add
    (Matrix.PosSemidef.smul Matrix.PosSemidef.one (by linarith))

/-! ## 4. The trace reading and the atom reading -/

/-- The trace of the shifted block is the sum of the squared lengths of its shifted atoms. -/
private theorem trace_shiftedBlockSum (triple : Finset (Fin 6)) :
    Matrix.trace (shiftedBlockSum design triple)
      = ∑ atomIndex ∈ triple, shiftedAtom design atomIndex ⬝ᵥ shiftedAtom design atomIndex := by
  rw [shiftedBlockSum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  have hone := trace_mul_atomMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) (shiftedAtom design atomIndex)
  rw [Matrix.one_mul, Matrix.one_mulVec] at hone
  exact hone

/-- The squared length of a shifted atom is the chart diagonal over the level weight. -/
private theorem dotProduct_shiftedAtom_self {atomIndex : Fin 6}
    (hpos : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    shiftedAtom design atomIndex ⬝ᵥ shiftedAtom design atomIndex
      = (chartPointOfDesign design).chart atomIndex atomIndex
        / ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) := by
  have hchart : scaledAtomRows design atomIndex ⬝ᵥ scaledAtomRows design atomIndex
      = (chartPointOfDesign design).chart atomIndex atomIndex := by
    show _ = (projectionOfDesign design) atomIndex atomIndex
    rw [projectionOfDesign, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun coord _ => by rw [Matrix.transpose_apply]
  rw [shiftedAtom, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_sqrt_mul_inv_sqrt hpos, hchart, div_eq_inv_mul]

/-- **THE TRACE READING.**  At an active triple the chart diagonal over the level weight sums to
at least three.  The trace of a positive semidefinite matrix is nonnegative, and the trace of the
identity on three coordinates is three. -/
theorem SixThreeCrux.three_le_sum_chart_div_levelWeight (crux : SixThreeCrux)
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) :
    (3 : ℝ) ≤ ∑ atomIndex ∈ triple, (chartPointOfDesign crux.design).chart atomIndex atomIndex
      / ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) := by
  classical
  have hgap := blockLoewner crux hmem hpos
  have htrace : 0 ≤ Matrix.trace ((shiftedBlockSum crux.design triple - 1)) := by
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun coord _ => ?_
    have hquad := quadForm_nonneg_of_posSemidef hgap (Pi.single coord (1 : ℝ))
    have hread : Pi.single coord (1 : ℝ)
        ⬝ᵥ ((shiftedBlockSum crux.design triple - 1) *ᵥ Pi.single coord (1 : ℝ))
        = Matrix.diag ((shiftedBlockSum crux.design triple - 1)) coord := by
      simp [dotProduct, Matrix.mulVec, Matrix.diag_apply, Pi.single_apply]
    rwa [hread] at hquad
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    trace_shiftedBlockSum] at htrace
  have hterms : ∑ atomIndex ∈ triple,
        shiftedAtom crux.design atomIndex ⬝ᵥ shiftedAtom crux.design atomIndex
      = ∑ atomIndex ∈ triple, (chartPointOfDesign crux.design).chart atomIndex atomIndex
        / ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) :=
    Finset.sum_congr rfl fun atomIndex _ => dotProduct_shiftedAtom_self (hpos atomIndex)
  rw [hterms] at htrace
  push_cast at htrace
  linarith

/-! The atom reading of the Loewner half is `Gtz.SixThreeCrux.chart_diag_le_sum_chart_sq_div`
(`Gtz/Wave/BlockTightnessDual.lean`): at an active triple and at every atom the squared chart
entries against the block, weighted by the inverse level weights, sum to at least the chart
diagonal of that atom.  Nothing is restated here. -/

/-! ## 5. The multiplier average -/

/-- **THE MULTIPLIER MASS OF AN ATOM.**  The total multiplier of the blocks of the family that
carry the atom.  The masses of the six atoms sum to three times the multiplier total, because
every block of the family has three atoms. -/
noncomputable def familyMultiplierMass (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (atomIndex : Fin 6) : ℝ :=
  ∑ triple ∈ family, if atomIndex ∈ triple then multiplier triple else 0

/-- The multiplier average of the shifted blocks is the mass-weighted sum of the atom dyads. -/
private theorem sum_multiplier_shiftedBlockSum_eq (family : Finset (Finset (Fin 6)))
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
          exact Finset.sum_congr rfl fun atomIndex hin => by
            simp only [hin, ↓reduceIte]
      _ = ∑ atomIndex : Fin 6, (if atomIndex ∈ triple then multiplier triple else 0)
            • atomMatrix (shiftedAtom design atomIndex) :=
          Finset.sum_subset (Finset.subset_univ triple) fun atomIndex _ hnot => by
            simp only [hnot, ↓reduceIte, zero_smul]
  rw [Finset.sum_congr rfl fun triple _ => hexpand triple, Finset.sum_comm]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [familyMultiplierMass, Finset.sum_smul]

/-- **THE MULTIPLIER AVERAGE OF THE LOEWNER HALF.**  At a crux the mass-weighted atom dyads
dominate the identity, so the difference of the mass and the level weight is a positive
semidefinite combination:  `Σ_c (μ(c) - w_c) ã_c ã_cᵀ ⪰ 0`.

Every landed contraction of this matrix is an identity of the datum, and its trace against the
assembly is `3 - Σ_c w_c`, which the corner law already knows.  It is a matrix statement all the
same, and it is not implied by the trace. -/
theorem SixThreeCrux.posSemidef_multiplierMassGap (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ}
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) :
    (∑ atomIndex : Fin 6,
      (familyMultiplierMass (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex
        - ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)))
        • atomMatrix (shiftedAtom crux.design atomIndex)).PosSemidef := by
  classical
  set family := chartArgmaxFamily (chartPointOfDesign crux.design) with hfamily
  have haverage : (∑ triple ∈ family,
      multiplier triple • (shiftedBlockSum crux.design triple - 1)).PosSemidef := by
    refine Finset.sum_induction _ Matrix.PosSemidef (fun left right hl hr => hl.add hr)
      Matrix.PosSemidef.zero ?_
    intro triple hmem
    exact Matrix.PosSemidef.smul (blockLoewner crux hmem hpos) (hnonneg triple hmem)
  have hsplit : ∑ triple ∈ family, multiplier triple • (shiftedBlockSum crux.design triple - 1)
      = ∑ atomIndex : Fin 6,
        (familyMultiplierMass family multiplier atomIndex
          - ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design)))
          • atomMatrix (shiftedAtom crux.design atomIndex) := by
    have hgapsum : ∑ triple ∈ family, multiplier triple • (shiftedBlockSum crux.design triple - 1)
        = (∑ triple ∈ family, multiplier triple • shiftedBlockSum crux.design triple)
          - (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      calc ∑ triple ∈ family, multiplier triple • (shiftedBlockSum crux.design triple - 1)
          = ∑ triple ∈ family, (multiplier triple • shiftedBlockSum crux.design triple
              - multiplier triple • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
            Finset.sum_congr rfl fun triple _ => smul_sub _ _ _
        _ = (∑ triple ∈ family, multiplier triple • shiftedBlockSum crux.design triple)
              - ∑ triple ∈ family, multiplier triple • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
            Finset.sum_sub_distrib _ _
        _ = (∑ triple ∈ family, multiplier triple • shiftedBlockSum crux.design triple)
              - (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
            rw [← Finset.sum_smul, hmulSum, one_smul]
    rw [hgapsum, sum_multiplier_shiftedBlockSum_eq, ← sum_smul_atomMatrix_shiftedAtom hpos,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by rw [sub_smul]
  rwa [hsplit] at haverage

/-- The reading of a shifted atom against a chart image, in the frame. -/
private theorem dotProduct_shiftedAtom_transpose_mulVec {atomIndex : Fin 6}
    (hpos : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) (probeDir : Fin 6 → ℝ) :
    (shiftedAtom design atomIndex ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ probeDir)) ^ 2
      = ((chartPointOfDesign design).chart *ᵥ probeDir) atomIndex ^ 2
        / ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) := by
  rw [sq_dotProduct_shiftedAtom_eq hpos, ← chart_mulVec_eq_row_dotProduct design probeDir atomIndex]

/-- **THE SHARE READING OF THE MULTIPLIER AVERAGE.**  Contract the multiplier average at the
chart image of any direction.  With `y_T` the tight direction of an active triple the readings
are the entries `R[T, c] = (P y_T)_c² / w_c` of the SHARE MATRIX, so the reading says that the
share matrix pairs the multiplier mass above the level weight at every active triple.

Measured (`scratchpad/fakecrux/logs/qbdl_whiten.log`, 88 data, 256 bits): the reading is
positive at every active triple of every datum, least value `0.0132`. -/
theorem SixThreeCrux.zero_le_sum_multiplierMassGap_share (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ}
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))
    (probeDir : Fin 6 → ℝ) :
    0 ≤ ∑ atomIndex : Fin 6,
      (familyMultiplierMass (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex
        - ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)))
        * (((chartPointOfDesign crux.design).chart *ᵥ probeDir) atomIndex ^ 2
          / ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design))) := by
  classical
  have haverage := crux.posSemidef_multiplierMassGap hnonneg hmulSum hpos
  have hquad := quadForm_nonneg_of_posSemidef haverage
    ((scaledAtomRows crux.design)ᵀ *ᵥ probeDir)
  have hform : ((scaledAtomRows crux.design)ᵀ *ᵥ probeDir)
      ⬝ᵥ ((∑ atomIndex : Fin 6,
        (familyMultiplierMass (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            atomIndex
          - ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design)))
          • atomMatrix (shiftedAtom crux.design atomIndex))
        *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ probeDir))
      = ∑ atomIndex : Fin 6,
        (familyMultiplierMass (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            atomIndex
          - ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design)))
          * (((chartPointOfDesign crux.design).chart *ᵥ probeDir) atomIndex ^ 2
            / ((chartPointOfDesign crux.design).weight atomIndex
              + chartObjective (chartPointOfDesign crux.design))) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_atomMatrix_mulVec_self,
      dotProduct_shiftedAtom_transpose_mulVec (hpos atomIndex) probeDir]
  rwa [hform] at hquad

/-! ## 6. The assembly pairing is blind to domination -/

/-- **THE ASSEMBLY READS ONE HALF ON EVERY TRIPLE.**  The sphere puts the assembly reading of
every shifted atom at `1/6`, so the sum over a triple is `1/2` whether the triple is active or
inactive.  The assembly pairing cannot separate a dominating block from an inactive one.  That
is why the ceiling that the Loewner half gives is `3` and not less. -/
theorem sum_dotProduct_shiftedAtom_dyadAssembly
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    ∑ atomIndex ∈ triple, shiftedAtom design atomIndex
        ⬝ᵥ (dyadAssembly family multiplier (fun block => (scaledAtomRows design)ᵀ
          *ᵥ tightDir block) *ᵥ shiftedAtom design atomIndex) = 1 / 2 := by
  rw [Finset.sum_congr rfl fun atomIndex _ =>
    dotProduct_shiftedAtom_dyadAssembly htight hassembly hcommute (hpos atomIndex),
    Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-! ## 7. The ceiling that the package gives, and the nondegeneracy of every active block -/

/-- **THE ASSEMBLY PAIRING OF A BLOCK GAP IS THE LEVEL DEFICIT.**  At every active triple the
multiplier average of the block gap, read at the tight vectors, is `1/2 - Σ_c w_c / 6`.  The
sphere gives the `1/2` and the trace law gives the rest, so the reading does not depend on the
triple.  This is the one identity that both the ceiling and the nondegeneracy below rest on. -/
theorem SixThreeCrux.sum_multiplier_blockDeficit_eq (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    ∑ block ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier block
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
          ⬝ᵥ ((shiftedBlockSum crux.design triple - 1)
            *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)))
      = 1 / 2 - (∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))) / 6 := by
  classical
  set family := chartArgmaxFamily (chartPointOfDesign crux.design) with hfamily
  set assembly := dyadAssembly family multiplier
    (fun block => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir block) with hassemblyDef
  have hpos := crux.weight_add_value_pos_of_tightDir htight
  have hleft : ∑ block ∈ family, multiplier block
      * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
        ⬝ᵥ (shiftedBlockSum crux.design triple
          *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))) = 1 / 2 := by
    rw [← sum_dotProduct_shiftedAtom_dyadAssembly htight hassembly hcommute hpos hcard]
    rw [Finset.sum_congr rfl fun block _ => by
      rw [dotProduct_shiftedBlockSum_mulVec]]
    rw [Finset.sum_congr rfl fun block _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [← hassemblyDef, dotProduct_dyadAssembly_mulVec]
    exact Finset.sum_congr rfl fun block _ => by rw [dotProduct_comm]
  have hright : ∑ block ∈ family, multiplier block
      * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))
      = (∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design))) / 6 := by
    rw [sum_levelWeight_eq_six_mul_sum_multiplier_normSq htight hassembly hcommute hpos]
    ring
  rw [← hleft, ← hright, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun block _ => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, mul_sub]

/-- The level weight total of a crux is below one, because the chart value is negative.

DUPLICATE OF `Gtz.sum_levelWeight_lt_one` (`Gtz/Wave/LevelFlip.lean:240`), which is the same fact
behind the abbreviation `Gtz.levelWeight`, with the same proof.  That module is not in the import
closure of this one, and the abbreviation would have to be unfolded at every use here.  This copy
is PRIVATE, so the public namespace carries the fact one time only. -/
private theorem SixThreeCrux.sum_weight_add_value_lt_one (crux : SixThreeCrux) :
    ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) < 1 := by
  rw [Finset.sum_add_distrib, (chartPointOfDesign crux.design).weight_sum_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hneg := crux.hasNegativeChartValue
  linarith

/-- **EVERY ACTIVE BLOCK OF A CRUX IS NONDEGENERATE.**  The shifted block gap of an active triple
is not the zero matrix.

This is the exact negation of the doubled-atom witness, which meets every clause of the whitened
configuration with `G_T - U = 0` at every triple and weight total three.  The proof is the
identity above: the multiplier average of the block gap at the tight vectors is
`1/2 - Σ_c w_c / 6`, which is positive because a crux has `Σ_c w_c < 1`.  A zero gap would make
that reading zero. -/
theorem SixThreeCrux.shiftedBlockSum_ne_one (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    (shiftedBlockSum crux.design triple - 1) ≠ 0 := by
  classical
  intro hzero
  have hlaw := crux.sum_multiplier_blockDeficit_eq htight hassembly hcommute hcard
  rw [hzero] at hlaw
  have hvanish : ∑ block ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier block
      * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
        ⬝ᵥ ((0 : Matrix (Fin 3) (Fin 3) ℝ)
          *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))) = 0 :=
    Finset.sum_eq_zero fun block _ => by rw [Matrix.zero_mulVec, dotProduct_zero, mul_zero]
  rw [hvanish] at hlaw
  have hless := crux.sum_weight_add_value_lt_one
  linarith

/-- **THE CEILING.**  The level weight total of a crux is at most three.

Pair the Loewner half at one active triple with the assembly, which is a nonnegative combination
of dyads.  The left side is `1/2` by the sphere, and the right side is `Σ_c w_c / 6` by the trace
law.  No inverse, no square root, no whitening.

THE BOUND IS SHARP FOR THE PACKAGE and it is WEAKER than the `Σ_c w_c < 1` that a crux carries
for free from `v < 0`.  Three doubled orthonormal atoms with `w_c = 1/2` meet every clause of the
whitened configuration with weight total three, and the corner law needs `Σ_c w_c > 389/500`. -/
theorem SixThreeCrux.sum_levelWeight_le_three (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) ≤ 3 := by
  classical
  set family := chartArgmaxFamily (chartPointOfDesign crux.design) with hfamily
  have hpos := crux.weight_add_value_pos_of_tightDir htight
  obtain ⟨triple, hmem⟩ := crux.chartArgmaxFamily_nonempty
  have hcard : triple.card = 3 :=
    ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
  have hgap := blockLoewner crux hmem hpos
  have hpair : 0 ≤ ∑ block ∈ family, multiplier block
      * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
        ⬝ᵥ ((shiftedBlockSum crux.design triple - 1)
          *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))) :=
    Finset.sum_nonneg fun block hblock =>
      mul_nonneg (hnonneg block hblock) (quadForm_nonneg_of_posSemidef hgap _)
  rw [crux.sum_multiplier_blockDeficit_eq htight hassembly hcommute hcard] at hpair
  linarith

/-! ## 8. The whitened form of the Loewner half -/

/-- A congruence carries the shifted block gap to the whitened block gap. -/
private theorem whitenedBlock_sub_frame_eq (root : Matrix (Fin 3) (Fin 3) ℝ)
    (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) :
    (∑ atomIndex ∈ triple, atomMatrix (root *ᵥ shiftedAtom design atomIndex)) - root * rootᵀ
      = root * (shiftedBlockSum design triple - 1) * rootᵀ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, shiftedBlockSum,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun atomIndex _ => atomMatrix_conj root _

/-- A congruence of a positive semidefinite matrix by a real matrix is positive semidefinite. -/
private theorem posSemidef_conj_transpose {left target : Matrix (Fin 3) (Fin 3) ℝ}
    (htarget : target.PosSemidef) : (left * target * leftᵀ).PosSemidef := by
  have hconj := htarget.mul_mul_conjTranspose_same left
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hconj

/-- **THE FRAME OPERATOR OF A CONGRUENCE.**  The level Parseval of the shifted atoms says that
the level-weighted dyads of the congruent atoms rebuild the congruence of the identity.  So the
frame operator `U` of the whitened picture is `root rootᵀ`, whatever the root. -/
private theorem sum_smul_atomMatrix_mulVec_shiftedAtom (root : Matrix (Fin 3) (Fin 3) ℝ)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
          • atomMatrix (root *ᵥ shiftedAtom design atomIndex)
      = root * rootᵀ := by
  calc ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
          • atomMatrix (root *ᵥ shiftedAtom design atomIndex)
      = root * (∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
            • atomMatrix (shiftedAtom design atomIndex)) * rootᵀ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun atomIndex _ => by
          rw [atomMatrix_conj, Matrix.mul_smul, Matrix.smul_mul]
    _ = root * rootᵀ := by rw [sum_smul_atomMatrix_shiftedAtom hpos, Matrix.mul_one]

/-- **THE LOEWNER HALF IN THE WHITENED PICTURE, `G_T ⪰ U`.**  Congruence by ANY matrix carries
the shifted Loewner half to the whitened one.  With the root of six times the assembly, which a
count-six crux carries by `Gtz.SixThreeCrux.posDef_dyadAssembly`, the congruent atoms are the
UNIT vectors `z_c` of `Gtz.SixThreeCrux.exists_whitenedConfiguration`, the frame operator
`root rootᵀ` is `U = Σ_c w_c z_c z_cᵀ` by
`Gtz.sum_smul_atomMatrix_mulVec_shiftedAtom`, and the block is `G_T = Σ_{c ∈ T} z_c z_cᵀ`.  So
this theorem is the missing semidefinite half of the block dictionary, in the frame in which the
whitened configuration states it.

The statement holds at every congruence, which is stronger than the whitened reading and costs
nothing: the Loewner order is preserved by congruence in both directions when the root is
invertible. -/
theorem SixThreeCrux.posSemidef_whitenedBlockGap (crux : SixThreeCrux)
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))
    (root : Matrix (Fin 3) (Fin 3) ℝ) :
    ((∑ atomIndex ∈ triple, atomMatrix (root *ᵥ shiftedAtom crux.design atomIndex))
      - ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
            • atomMatrix (root *ᵥ shiftedAtom crux.design atomIndex)).PosSemidef := by
  rw [sum_smul_atomMatrix_mulVec_shiftedAtom root hpos, whitenedBlock_sub_frame_eq]
  exact posSemidef_conj_transpose (blockLoewner crux hmem hpos)

/-- **THE UNIT ATOMS OF THE WHITENED PICTURE.**  At the root of six times the assembly the
congruent atoms are unit vectors, because the assembly reads `1/6` at every shifted atom.  With
`Gtz.SixThreeCrux.posSemidef_whitenedBlockGap` this closes the block dictionary: the whitened
block has trace three and dominates the frame operator, whose trace is the level weight total. -/
private theorem dotProduct_mulVec_shiftedAtom_self_of_root
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {root : Matrix (Fin 3) (Fin 3) ℝ}
    (hroot : rootᵀ * root = (6 : ℝ) • dyadAssembly family multiplier
      (fun block => (scaledAtomRows design)ᵀ *ᵥ tightDir block))
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    {atomIndex : Fin 6}
    (hpos : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    (root *ᵥ shiftedAtom design atomIndex) ⬝ᵥ (root *ᵥ shiftedAtom design atomIndex) = 1 := by
  have hswap := dotProduct_mulVec_transpose rootᵀ (shiftedAtom design atomIndex)
    (root *ᵥ shiftedAtom design atomIndex)
  rw [Matrix.transpose_transpose] at hswap
  rw [hswap, Matrix.mulVec_mulVec, hroot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_shiftedAtom_dyadAssembly htight hassembly hcommute hpos]
  norm_num

end Gtz
