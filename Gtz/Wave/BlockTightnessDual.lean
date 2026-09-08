/-
# The inverse form of the block tightness: the dual basis of an active triple

## What this module does

At a crux the level-shifted design carries the SHIFTED ATOMS `ã_c = w_c^{-1/2} V_c` with
`w_c = t_c + v` the level weight and `V = scaledAtomRows` the range frame
(`Gtz.shiftedAtom`).  The shifted block of a triple is `G_T = Σ_{c∈T} ã_c ã_cᵀ`
(`Gtz.shiftedBlockSum`), and `Gtz.shiftedBlockSum_mulVec_rangeTight` already says that an
active triple fixes its own tight vector, `G_T a_T = a_T`.  The SEMIDEFINITE half of that
dictionary, `G_T ⪰ 1`, was a HYPOTHESIS everywhere in the tree.  This module proves it, and
then reads it through the inverse.

## The four layers

1. **Block tightness is a theorem.**  `Gtz.posSemidef_shiftedFrameGram_sub_one`: with the three
   frame rows of the triple independent and the level weights positive, the level block
   `Gtz.levelBlockOf` positive semidefinite gives `G_T ⪰ 1`.  The proof is one termwise bound
   `2 p q ≤ p²/w + w q²`, no matrix inverse and no spectral theorem.
   `Gtz.posSemidef_shiftedBlockSum_sub_one` is the reading at a triple of a design and
   `Gtz.SixThreeCrux.blockTightness` the reading at a crux, where the hypothesis is membership
   in the argmax family alone.

2. **The dual basis.**  `Gtz.dualFrameVec frameV weight index` is `√(w_i)` times the column `i`
   of `frameV⁻¹`.  It is biorthogonal to the shifted rows
   (`Gtz.dotProduct_dualFrameVec_shiftedFrameRow`), its dyads sum to the inverse of the block
   Gram (`Gtz.shiftedFrameGram_mul_dualFrameDyadSum`), and

       1 - G_T^{-1} = frameV⁻¹ (frameV frameVᵀ - diagonal w) (frameV⁻¹)ᵀ

   is a CONGRUENCE of the level block (`Gtz.one_sub_dualFrameDyadSum_eq`).  So the block
   tightness and the bound `tr G_T^{-1} ≤ 3` are the same statement read on the two sides.

3. **The inverse-free readings.**  `Gtz.secondInvariantOfThree_shiftedFrameGram_le` turns
   `tr G_T^{-1} ≤ 3` into `σ₂(G_T) ≤ 3 det G_T`, with no inverse, through
   `Gtz.trace_adjugate_eq_secondInvariantOfThree`.  In the raw frame it is
   `Gtz.sum_levelWeight_mul_adjugate_diag_le`,

       Σ_{c∈T} w_c · adjugate(P[T])_{cc}  ≤  3 · det P[T],

   a polynomial inequality in the entries of the chart and the level weights alone.

4. **The dual Parseval, and the atom row bound.**  The level Parseval `Σ_c w_c ã_c ã_cᵀ = 1`
   read at a dual basis vector splits the squared length into the own weight and the off-block
   coordinates (`Gtz.normSq_dualBlockVec_eq`):

       |f_{T,c}|² = w_c + Σ_{d ∉ T} w_d (f_{T,c} · ã_d)² ,

   whose trace is `tr G_T^{-1} = Σ_{c∈T} w_c + Σ_{d∉T} w_d |χ_T(d)|²` with `χ_T(d)` the
   coordinate vector of the shifted atom `d` in the basis of the triple's own shifted atoms.
   The same tightness read at `ã_d` gives the ATOM ROW BOUND
   (`Gtz.chart_diag_le_sum_chart_sq_div`),

       Σ_{c∈T} P_{cd}² / w_c  ≥  P_{dd} ,   equivalently
       Σ_{c∈T} P_{cd}² (1 - w_c) / w_c  ≥  Σ_{c∉T} P_{cd}² ,

   which is inverse-free and level-sensitive.  The coordinate `χ_{T,i}(d) = f_{T,i} · ã_d` is
   the entry of the landed hat matrix `Gtz.solveMatrix (scaledAtomRows design) pick`
   (`Gtz/Reduction/MaximalVolume.lean`) rescaled by `√(w_i / w_d)`, so nothing of that layer is
   rebuilt here.

## The bridge to the scalar invariant form

`Gtz.det_add_two_sub_trace_sub_secondInvariant` is a polynomial identity for every
three-by-three matrix:

    (det G + 2 - tr G) - (2 det G + 1 - σ₂(G)) = - det (G - 1).

At a TIGHT block the right side vanishes, because `(G - 1) a_T = 0` with `a_T ≠ 0`.  So the
scalar invariant `det G + 2 ≥ tr G` and the sharp inverse form `tr G^{-1} ≤ 2 + det G^{-1}`
are THE SAME NUMBER there, and this module lands only the identity, not the inequality.

## What the measurement says, and what it refutes

Measured at 256 bits over the 88 stationary data of counts five to nine.  The scripts are
`scratchpad/fakecrux/qbtdual.jl`, `qbtdual2.jl` and `qbtdual3.jl`, and their logs carry the
same names.  Every identity of this module holds: the kernel identity at `3.0e-69`, the
congruence and the frame reading at `2.3e-75`, the dual Parseval at `3.5e-77`, the projector
identity `Σ_c P_{cd}² = P_{dd}` at `4.3e-77`, the bridge identity at `1.9e-70`.  Block
tightness holds at 88 of 88 data, worst margin `-8.7e-76`.

THE TRACE BOUNDS ARE FAR FROM TIGHT, AND THE MULTIPLIER AVERAGE CARRIES NOTHING.  `tr G_T^{-1}`
runs over `[1.0639, 1.8795]` against the ceiling three, so `3 - tr G_T^{-1} ≥ 1.12` at every
block of every datum.  The multiplier average `Σ_T μ_T tr G_T^{-1}` runs over `[1.065, 1.489]`,
so `3 - Σ_T μ_T tr G_T^{-1} ≥ 1.51` at every datum, with no closed form against the level
total: `Σ_T μ_T tr G_T^{-1} / Σ_c w_c` runs over `[1.44, 6.90]`.  The atom degrees
`μ(c) = Σ_{T ∋ c} μ_T` run over `[0.167, 0.859]`, so the natural cover weight is not constant
either.  The assembly reading `f' Ra f ≤ (Σ_c w_c)/6`, which Cauchy-Schwarz turns into
`ã_c' Ra⁻¹ ã_c ≥ 6 / Σ_c w_c`, is WEAKER at 87 of 87 data with an invertible assembly than the
automatic bound `6 (ℓ_c/w_c)²` from the sphere.  So the inverse form of the block tightness does
NOT bound the level total, and neither does its multiplier average.

The reason is exact.  For a three-by-three `G` with eigenvalues `1 = g₁ ≤ g₂ ≤ g₃`, block
tightness beyond the landed kernel identity is the pair `g₂ ≥ 1`, `g₃ ≥ 1`, that is
`tr G ≥ 3` together with `det G + 2 ≥ tr G`.  The inverse trace bound `σ₂(G) ≤ 3 det G` reads
`g₂ + g₃ ≤ 2 g₂ g₃`, which the pair implies with the slack `(g₂-1) + (g₃-1) + 2(g₂-1)(g₃-1)`.
So `tr G^{-1} ≤ 3` is STRICTLY WEAKER than the pair, and no aggregate of it can be sharper.
Measured, the pair itself is loose too: `tr G_T - 3 ≥ 3.86` and `det G_T + 2 - tr G_T ≥ 1.88`
at every block of every datum.

THE ATOM ROW BOUND IS THE ONE READING THAT THE POPULATION TOUCHES.  Its least slack over all
88 data, all active triples and all six atoms is `2.2e-77`, that is ZERO, and equality occurs
at EXACTLY TWO data, both of count six: `nc_r4_942` at the level `-0.079923` with the triple
`{2,3,6}` and the atom `1`, and `nc_r4_1171` at `-0.076057` with the triple `{3,5,6}` and the
atom `1`.  Both are stress-free genuine count-six classes.  In each case the equality is the
geometric coincidence the proof predicts: the shifted atom OFF the triple is parallel to the
tight vector of that triple, cosine one to `1e-8`.  Off those two data the least slack is
`4.4e-7` at count seven, `0.0063` at count eight, `0.0031` at count nine and `1.17` at count
five.  So a ceiling argument that consumes the block tightness must consume it at an atom, not
in a trace.

-/
import Gtz.Wave.WhitenedConfiguration
import Gtz.Wave.LeverageDeterminant
import Gtz.Wave.AffineDescent
import Gtz.Wave.FlatWeightExclusionGeneral
import Gtz.Wave.FunnelSecondInvariantFloor
import Gtz.Design.ConservationCalculus
import Gtz.Quantitative.BasisCoordinateGapExpansion
import Gtz.Reduction.MaximalVolume
import Gtz.Quantitative.ChartHadamard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix

/-! ## 1. The shifted rows of a triple and their Gram -/

variable {frameV : Matrix (Fin 3) (Fin 3) ℝ} {weight : Fin 3 → ℝ}

/-- **THE SHIFTED ROW.**  The frame row of the block index, divided by the square root of its
level weight.  At a triple of a design this is `Gtz.shiftedAtom`. -/
noncomputable def shiftedFrameRow (frameV : Matrix (Fin 3) (Fin 3) ℝ) (weight : Fin 3 → ℝ)
    (index : Fin 3) : Fin 3 → ℝ :=
  (Real.sqrt (weight index))⁻¹ • frameV index

/-- **THE SHIFTED GRAM.**  The block `G_T = Σ_i ã_i ã_iᵀ` of the shifted rows. -/
noncomputable def shiftedFrameGram (frameV : Matrix (Fin 3) (Fin 3) ℝ) (weight : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ index : Fin 3, atomMatrix (shiftedFrameRow frameV weight index)

/-- The shifted Gram in matrix form: the frame conjugated by the inverse level weights. -/
theorem shiftedFrameGram_eq (hweight : ∀ index, 0 < weight index) :
    shiftedFrameGram frameV weight
      = frameVᵀ * Matrix.diagonal (fun index => (weight index)⁻¹) * frameV := by
  rw [transpose_mul_diagonal_mul_eq_sum_atomMatrix]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [shiftedFrameRow, atomMatrix, atomMatrix, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
    smul_smul, ← mul_inv, Real.mul_self_sqrt (hweight index).le]

/-- The shifted Gram is symmetric. -/
theorem shiftedFrameGram_transpose :
    (shiftedFrameGram frameV weight)ᵀ = shiftedFrameGram frameV weight := by
  rw [shiftedFrameGram, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun index _ => by
    rw [atomMatrix, Matrix.transpose_vecMulVec]

/-- The quadratic form of the shifted Gram is the weighted sum of the squared frame readings. -/
theorem dotProduct_shiftedFrameGram_mulVec (hweight : ∀ index, 0 < weight index)
    (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (shiftedFrameGram frameV weight *ᵥ probe)
      = ∑ index : Fin 3, (weight index)⁻¹ * (frameV index ⬝ᵥ probe) ^ 2 := by
  rw [shiftedFrameGram, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [atomMatrix, vecMulVec_self_mulVec, dotProduct_smul, smul_eq_mul, shiftedFrameRow,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]
  have hsq := inv_sqrt_mul_inv_sqrt (hweight index)
  linear_combination (probe ⬝ᵥ frameV index) ^ 2 * hsq

/-! ## 2. Block tightness, with no inverse in the proof -/

/-- **BLOCK TIGHTNESS.**  If the three frame rows of a block are independent, the level weights
are positive, and the level block `frameV frameVᵀ - diagonal w` is positive semidefinite, then
the shifted Gram dominates the identity.

The proof is one termwise bound.  Write `q` for the solution of `frameVᵀ q = x` and `p` for
`frameV x`.  Then `x ⬝ x = p ⬝ q`, the shifted form is `Σ p_i²/w_i`, the level block at `q`
gives `Σ w_i q_i² ≤ x ⬝ x`, and `2 p_i q_i ≤ p_i²/w_i + w_i q_i²` closes it. -/
theorem posSemidef_shiftedFrameGram_sub_one (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index)
    (hlevel : (levelBlockOf frameV weight).PosSemidef) :
    (shiftedFrameGram frameV weight - 1).PosSemidef := by
  have hsymm : (shiftedFrameGram frameV weight - 1)ᵀ = shiftedFrameGram frameV weight - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, shiftedFrameGram_transpose]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq hsymm, fun probe => ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, sub_nonneg]
  -- the solution of `frameVᵀ q = probe`
  have hdetT : IsUnit (frameVᵀ).det := by rwa [Matrix.det_transpose]
  set solve : Fin 3 → ℝ := (frameVᵀ)⁻¹ *ᵥ probe with hsolve
  have hback : frameVᵀ *ᵥ solve = probe := by
    rw [hsolve, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  set reading : Fin 3 → ℝ := frameV *ᵥ probe with hreading
  -- `x ⬝ x = p ⬝ q`
  have hpair : probe ⬝ᵥ probe = ∑ index : Fin 3, reading index * solve index := by
    have hflip : reading ⬝ᵥ solve = probe ⬝ᵥ probe := by
      rw [dotProduct_comm, hreading, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hback]
    rw [← hflip]
    rfl
  -- the shifted form
  have hform : probe ⬝ᵥ (shiftedFrameGram frameV weight *ᵥ probe)
      = ∑ index : Fin 3, reading index ^ 2 / weight index := by
    rw [dotProduct_shiftedFrameGram_mulVec hweight]
    refine Finset.sum_congr rfl fun index _ => ?_
    rw [hreading]
    have hrow : (frameV *ᵥ probe) index = frameV index ⬝ᵥ probe := rfl
    rw [hrow]
    field_simp
  -- the level block at the solution
  have hlevelForm : ∑ index : Fin 3, weight index * solve index ^ 2 ≤ probe ⬝ᵥ probe := by
    have hnonneg := quadForm_nonneg_of_posSemidef hlevel solve
    rw [levelBlockOf, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnonneg
    have hleft : solve ⬝ᵥ (Matrix.diagonal weight *ᵥ solve)
        = ∑ index : Fin 3, weight index * solve index ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun index _ => by ring
    have hright : solve ⬝ᵥ ((frameV * frameVᵀ) *ᵥ solve) = probe ⬝ᵥ probe := by
      rw [← Matrix.mulVec_mulVec, hback, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hback]
    rw [hleft, hright] at hnonneg
    exact hnonneg
  -- the termwise bound
  have hterm : ∀ index : Fin 3, 2 * (reading index * solve index)
      ≤ reading index ^ 2 / weight index + weight index * solve index ^ 2 := by
    intro index
    have hpos := hweight index
    rw [← sub_nonneg]
    have hexpand : reading index ^ 2 / weight index + weight index * solve index ^ 2
        - 2 * (reading index * solve index)
        = (reading index - weight index * solve index) ^ 2 / weight index := by
      field_simp
      ring
    rw [hexpand]
    exact div_nonneg (sq_nonneg _) hpos.le
  have hsum : 2 * (probe ⬝ᵥ probe)
      ≤ (∑ index : Fin 3, reading index ^ 2 / weight index)
        + ∑ index : Fin 3, weight index * solve index ^ 2 := by
    rw [hpair, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun index _ => hterm index
  rw [hform]
  linarith

/-! ## 3. The dual basis of a block -/

/-- **THE DUAL BASIS.**  `f_{T,i} = √(w_i)` times the column `i` of `frameV⁻¹`.  It is the dual
basis of the shifted rows: `f_{T,i} ⬝ ã_j = δ_{ij}`. -/
noncomputable def dualFrameVec (frameV : Matrix (Fin 3) (Fin 3) ℝ) (weight : Fin 3 → ℝ)
    (index : Fin 3) : Fin 3 → ℝ :=
  Real.sqrt (weight index) • (frameV⁻¹)ᵀ index

/-- The columns of the inverse read the frame rows as the identity. -/
theorem dotProduct_transpose_inv_frameRow (hdet : IsUnit frameV.det) (row col : Fin 3) :
    (frameV⁻¹)ᵀ row ⬝ᵥ frameV col = if row = col then 1 else 0 := by
  have hentry : (frameV * frameV⁻¹) col row = (1 : Matrix (Fin 3) (Fin 3) ℝ) col row := by
    rw [Matrix.mul_nonsing_inv _ hdet]
  rw [Matrix.mul_apply] at hentry
  rw [dotProduct_comm]
  simp only [dotProduct, Matrix.transpose_apply]
  rw [hentry]
  by_cases hrc : row = col
  · subst hrc
    rw [Matrix.one_apply_eq]
    simp only [↓reduceIte]
  · rw [Matrix.one_apply_ne (Ne.symm hrc)]
    simp only [hrc, ↓reduceIte]

/-- **BIORTHOGONALITY.**  The dual basis pairs with the shifted rows as the identity. -/
theorem dotProduct_dualFrameVec_shiftedFrameRow (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index) (row col : Fin 3) :
    dualFrameVec frameV weight row ⬝ᵥ shiftedFrameRow frameV weight col
      = if row = col then 1 else 0 := by
  rw [dualFrameVec, shiftedFrameRow, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_transpose_inv_frameRow hdet]
  by_cases hrc : row = col
  · subst hrc
    simp only [↓reduceIte, mul_one]
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hweight row)).ne'
  · simp only [hrc, ↓reduceIte, mul_zero]

/-- **THE DUAL DYAD SUM.**  `Σ_i f_{T,i} f_{T,i}ᵀ`, which the next theorem identifies with the
inverse of the shifted Gram. -/
noncomputable def dualFrameDyadSum (frameV : Matrix (Fin 3) (Fin 3) ℝ) (weight : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ index : Fin 3, atomMatrix (dualFrameVec frameV weight index)

/-- The dual dyad sum in matrix form. -/
theorem dualFrameDyadSum_eq (hweight : ∀ index, 0 < weight index) :
    dualFrameDyadSum frameV weight
      = frameV⁻¹ * Matrix.diagonal weight * (frameV⁻¹)ᵀ := by
  have hexpand := transpose_mul_diagonal_mul_eq_sum_atomMatrix (frameV⁻¹)ᵀ weight
  rw [Matrix.transpose_transpose] at hexpand
  rw [dualFrameDyadSum, hexpand]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [dualFrameVec, atomMatrix, atomMatrix, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
    smul_smul, Real.mul_self_sqrt (hweight index).le]

/-- **THE DUAL DYAD SUM IS THE INVERSE OF THE SHIFTED GRAM.** -/
theorem shiftedFrameGram_mul_dualFrameDyadSum (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index) :
    shiftedFrameGram frameV weight * dualFrameDyadSum frameV weight = 1 := by
  have hdiag : Matrix.diagonal (fun index => (weight index)⁻¹) * Matrix.diagonal weight
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun index => inv_mul_cancel₀ (hweight index).ne')
  rw [shiftedFrameGram_eq hweight, dualFrameDyadSum_eq hweight]
  have hassoc : frameVᵀ * Matrix.diagonal (fun index => (weight index)⁻¹) * frameV
        * (frameV⁻¹ * Matrix.diagonal weight * (frameV⁻¹)ᵀ)
      = frameVᵀ * (Matrix.diagonal (fun index => (weight index)⁻¹)
          * ((frameV * frameV⁻¹) * (Matrix.diagonal weight * (frameV⁻¹)ᵀ))) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal fun index => (weight index)⁻¹)
      (Matrix.diagonal weight) ((frameV⁻¹)ᵀ),
    hdiag, Matrix.one_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet,
    Matrix.transpose_one]

/-- The dual dyad sum is literally the matrix inverse of the shifted Gram. -/
theorem dualFrameDyadSum_eq_inv (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index) :
    dualFrameDyadSum frameV weight = (shiftedFrameGram frameV weight)⁻¹ :=
  (Matrix.inv_eq_right_inv
    (shiftedFrameGram_mul_dualFrameDyadSum (frameV := frameV) (weight := weight)
      hdet hweight)).symm

/-! ## 4. The congruence, and the trace bound -/

/-- **THE CONGRUENCE.**  The defect of the dual dyad sum against the identity is the level block
conjugated by the inverse frame.  This is the exact bridge between the two sides of the block
tightness: `G_T ⪰ 1` on one side, `G_T^{-1} ⪯ 1` on the other. -/
theorem one_sub_dualFrameDyadSum_eq (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index) :
    1 - dualFrameDyadSum frameV weight
      = frameV⁻¹ * levelBlockOf frameV weight * (frameV⁻¹)ᵀ := by
  rw [dualFrameDyadSum_eq hweight, levelBlockOf, Matrix.mul_sub, Matrix.sub_mul]
  have hleft : frameV⁻¹ * (frameV * frameVᵀ) * (frameV⁻¹)ᵀ
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
      ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one]
  rw [hleft]

/-- **THE INVERSE SIDE OF THE BLOCK TIGHTNESS.**  The dual dyad sum is dominated by the
identity, because it is the congruence of the level block. -/
theorem posSemidef_one_sub_dualFrameDyadSum (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index)
    (hlevel : (levelBlockOf frameV weight).PosSemidef) :
    (1 - dualFrameDyadSum frameV weight).PosSemidef := by
  have hprod : (frameV⁻¹).det * frameV.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.det_one]
  have hdetInv : IsUnit ((frameV⁻¹)ᵀ).det := by
    rw [Matrix.det_transpose]
    refine isUnit_iff_ne_zero.mpr fun hzero => ?_
    rw [hzero, zero_mul] at hprod
    exact zero_ne_one hprod
  rw [one_sub_dualFrameDyadSum_eq hdet hweight]
  have hcongr := (posSemidef_congr_right (X := levelBlockOf frameV weight)
    (P := (frameV⁻¹)ᵀ) (levelBlockOf_transpose frameV weight) hdetInv).mp hlevel
  rwa [Matrix.transpose_transpose] at hcongr

/-- **THE TRACE BOUND.**  The squared lengths of the dual basis total at most three: the trace
of the inverse of the shifted Gram is at most the rank. -/
theorem sum_normSq_dualFrameVec_le_three (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index)
    (hlevel : (levelBlockOf frameV weight).PosSemidef) :
    ∑ index : Fin 3, dualFrameVec frameV weight index ⬝ᵥ dualFrameVec frameV weight index
      ≤ 3 := by
  have hpsd := posSemidef_one_sub_dualFrameDyadSum hdet hweight hlevel
  have htrace := hpsd.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_nonneg] at htrace
  have hsum : Matrix.trace (dualFrameDyadSum frameV weight)
      = ∑ index : Fin 3,
        dualFrameVec frameV weight index ⬝ᵥ dualFrameVec frameV weight index := by
    rw [dualFrameDyadSum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun index _ => ?_
    have hone := trace_mul_atomMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (dualFrameVec frameV weight index)
    rw [Matrix.one_mul, Matrix.one_mulVec] at hone
    exact hone
  rw [hsum] at htrace
  exact_mod_cast htrace

/-! ## 5. The inverse-free readings -/

/-- The trace against a diagonal factor reads the diagonal of the other factor. -/
theorem trace_diagonal_mul_eq_sum (diag : Fin 3 → ℝ) (mat : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (Matrix.diagonal diag * mat) = ∑ index : Fin 3, diag index * mat index index := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

/-- The adjugate of a unit matrix is its determinant times its inverse. -/
theorem adjugate_eq_det_smul_nonsing_inv {mat : Matrix (Fin 3) (Fin 3) ℝ}
    (hdetMat : IsUnit mat.det) : Matrix.adjugate mat = mat.det • mat⁻¹ := by
  rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv',
    mul_inv_cancel₀ (isUnit_iff_ne_zero.mp hdetMat), one_smul]

/-- **THE SECOND INVARIANT IS THE DETERMINANT TIMES THE INVERSE TRACE.**  For a three-by-three
matrix this is the identity `σ₂(M) = det M · tr M⁻¹`, and it is what turns every bound on the
inverse trace into a polynomial inequality. -/
theorem secondInvariantOfThree_eq_det_mul_trace_inv {mat : Matrix (Fin 3) (Fin 3) ℝ}
    (hdetMat : IsUnit mat.det) :
    secondInvariantOfThree mat = mat.det * Matrix.trace mat⁻¹ := by
  rw [← trace_adjugate_eq_secondInvariantOfThree, adjugate_eq_det_smul_nonsing_inv hdetMat,
    Matrix.trace_smul, smul_eq_mul]

/-- The determinant of the shifted Gram is positive: it is the squared frame determinant over
the product of the level weights. -/
theorem det_shiftedFrameGram_pos (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index) :
    0 < (shiftedFrameGram frameV weight).det := by
  rw [shiftedFrameGram_eq hweight, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  have hfr : frameV.det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  have hprodPos : 0 < ∏ index : Fin 3, (weight index)⁻¹ :=
    Finset.prod_pos fun index _ => inv_pos.mpr (hweight index)
  have hsq : 0 < frameV.det * frameV.det := mul_self_pos.mpr hfr
  nlinarith [hprodPos, hsq]

/-- **THE INVERSE-FREE TRACE BOUND.**  `σ₂(G_T) ≤ 3 det G_T` at a block whose level block is
positive semidefinite.  No matrix inverse and no square root appear in the statement. -/
theorem secondInvariantOfThree_shiftedFrameGram_le (hdet : IsUnit frameV.det)
    (hweight : ∀ index, 0 < weight index)
    (hlevel : (levelBlockOf frameV weight).PosSemidef) :
    secondInvariantOfThree (shiftedFrameGram frameV weight)
      ≤ 3 * (shiftedFrameGram frameV weight).det := by
  have hdetPos := det_shiftedFrameGram_pos hdet hweight
  have hdetUnit : IsUnit (shiftedFrameGram frameV weight).det := isUnit_iff_ne_zero.mpr hdetPos.ne'
  have hbound := sum_normSq_dualFrameVec_le_three hdet hweight hlevel
  have hsum : Matrix.trace (dualFrameDyadSum frameV weight)
      = ∑ index : Fin 3,
        dualFrameVec frameV weight index ⬝ᵥ dualFrameVec frameV weight index := by
    rw [dualFrameDyadSum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun index _ => ?_
    have hone := trace_mul_atomMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (dualFrameVec frameV weight index)
    rw [Matrix.one_mul, Matrix.one_mulVec] at hone
    exact hone
  rw [secondInvariantOfThree_eq_det_mul_trace_inv hdetUnit,
    ← dualFrameDyadSum_eq_inv hdet hweight, hsum]
  nlinarith [hdetPos, hbound]

/-! ## 6. The bridge to the scalar invariant form -/

/-- **THE BRIDGE IDENTITY.**  For every three-by-three matrix

    (det M + 2 - tr M) - (2 det M + 1 - σ₂(M)) = - det (M - 1).

At a TIGHT block the right side vanishes, so the scalar invariant `det M + 2 - tr M` and the
inverse invariant `2 det M + 1 - σ₂(M)` are the SAME NUMBER.  This module lands the identity
only: the inequality `det M + 2 ≥ tr M` is a separate statement. -/
theorem det_add_two_sub_trace_sub_secondInvariant (mat : Matrix (Fin 3) (Fin 3) ℝ) :
    (mat.det + 2 - Matrix.trace mat) - (2 * mat.det + 1 - secondInvariantOfThree mat)
      = - (mat - 1).det := by
  have hcubic := det_smul_one_sub_eq_characteristicCubic 1 mat
  rw [one_smul] at hcubic
  have hneg : (mat - 1).det = - ((1 : Matrix (Fin 3) (Fin 3) ℝ) - mat).det := by
    rw [show mat - 1 = -((1 : Matrix (Fin 3) (Fin 3) ℝ) - mat) by abel, Matrix.det_neg,
      Fintype.card_fin]
    norm_num
  rw [hneg, hcubic]
  ring

/-! ## 7. The block of a triple of a design -/

variable {design : WeightedDesign 6 3}

/-- The three frame rows of a triple, in the enumeration order of the triple. -/
noncomputable def tripleFrameRows (design : WeightedDesign 6 3) {triple : Finset (Fin 6)}
    (hcard : triple.card = 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (scaledAtomRows design).submatrix (triple.orderEmbOfFin hcard) id

/-- The three level weights of a triple, in the same order. -/
noncomputable def tripleLevelWeight (design : WeightedDesign 6 3) {triple : Finset (Fin 6)}
    (hcard : triple.card = 3) (index : Fin 3) : ℝ :=
  (chartPointOfDesign design).weight (triple.orderEmbOfFin hcard index)
    + chartObjective (chartPointOfDesign design)

/-- **THE DUAL BASIS OF A TRIPLE.**  The dual basis of the triple's own shifted atoms. -/
noncomputable def dualBlockVec (design : WeightedDesign 6 3) {triple : Finset (Fin 6)}
    (hcard : triple.card = 3) (index : Fin 3) : Fin 3 → ℝ :=
  dualFrameVec (tripleFrameRows design hcard) (tripleLevelWeight design hcard) index

/-- The shifted row of the block is the shifted atom of the enumerated position. -/
theorem shiftedFrameRow_tripleFrameRows {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (index : Fin 3) :
    shiftedFrameRow (tripleFrameRows design hcard) (tripleLevelWeight design hcard) index
      = shiftedAtom design (triple.orderEmbOfFin hcard index) := by
  rw [shiftedFrameRow, shiftedAtom, tripleLevelWeight, tripleFrameRows]
  rfl

/-- **THE BRIDGE.**  The shifted block of a triple is the shifted Gram of its frame rows. -/
theorem shiftedBlockSum_eq_shiftedFrameGram {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    shiftedBlockSum design triple
      = shiftedFrameGram (tripleFrameRows design hcard) (tripleLevelWeight design hcard) := by
  ext row col
  rw [shiftedFrameGram, shiftedBlockSum, Matrix.sum_apply, Matrix.sum_apply]
  rw [Finset.sum_congr rfl fun index (_ : index ∈ (Finset.univ : Finset (Fin 3))) =>
    congrArg (fun mat : Matrix (Fin 3) (Fin 3) ℝ => mat row col)
      (congrArg atomMatrix (shiftedFrameRow_tripleFrameRows hcard index))]
  exact (sum_orderEmbOfFin_eq_sum triple hcard
    (fun atomIndex => atomMatrix (shiftedAtom design atomIndex) row col)).symm

/-- The compressed chart of a triple is the Gram of its frame rows. -/
theorem chart_submatrix_eq_tripleFrameRows_mul_transpose {triple : Finset (Fin 6)}
    (hcard : triple.card = 3) :
    ((chartPointOfDesign design).chart).submatrix (triple.orderEmbOfFin hcard)
        (triple.orderEmbOfFin hcard)
      = tripleFrameRows design hcard * (tripleFrameRows design hcard)ᵀ := by
  have hinj := (triple.orderEmbOfFin hcard).injective
  have hgap := chartPointGap_submatrix_eq design (triple.orderEmbOfFin hcard) hinj
  have hexp : (chartPointGap (chartPointOfDesign design)).submatrix
        (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard)
      = ((chartPointOfDesign design).chart).submatrix (triple.orderEmbOfFin hcard)
          (triple.orderEmbOfFin hcard)
        - Matrix.diagonal (fun index => design.weight (triple.orderEmbOfFin hcard index)) := by
    ext row col
    simp only [chartPointGap, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      hinj.eq_iff]
    rfl
  rw [hexp] at hgap
  exact sub_left_inj.mp hgap

/-- The level block of the frame rows is the chart's own level block. -/
theorem levelBlockOf_tripleFrameRows_eq {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    levelBlockOf (tripleFrameRows design hcard) (tripleLevelWeight design hcard)
      = chartLevelBlock (chartPointOfDesign design) triple hcard := by
  rw [levelBlockOf, ← chart_submatrix_eq_tripleFrameRows_mul_transpose hcard, chartLevelBlock]
  ext row col
  simp only [chartPointGap, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul,
    ((triple.orderEmbOfFin hcard).injective).eq_iff]
  by_cases hrc : row = col
  · subst hrc
    simp only [↓reduceIte, mul_one]
    rw [tripleLevelWeight]
    ring
  · simp only [hrc, ↓reduceIte, mul_zero]
    ring

/-- The frame rows of an ACTIVE triple are independent. -/
theorem isUnit_det_tripleFrameRows {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    IsUnit (tripleFrameRows design hcard).det := by
  have hactive : chartBlockValue 3 (((chartPointOfDesign design).chart,
      (chartPointOfDesign design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple
      = chartObjective (chartPointOfDesign design) :=
    le_antisymm (chartBlockValue_le_chartObjective (chartPointOfDesign design) hcard)
      ((mem_chartArgmaxFamily_iff (chartPointOfDesign design) triple).mp hmem).2
  exact isUnit_iff_ne_zero.mpr
    (det_scaledAtomRows_submatrix_ne_zero design hcard hfloor hactive)

/-- **BLOCK TIGHTNESS AT AN ACTIVE TRIPLE.**  The shifted block of a triple at the level
dominates the identity.  This is the semidefinite half of the block dictionary of
`Gtz.WhitenedConfiguration`, which that module could only take as a hypothesis. -/
theorem posSemidef_shiftedBlockSum_sub_one {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    (shiftedBlockSum design triple - 1).PosSemidef := by
  have hlevel : (levelBlockOf (tripleFrameRows design hcard)
      (tripleLevelWeight design hcard)).PosSemidef := by
    rw [levelBlockOf_tripleFrameRows_eq hcard]
    exact (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily (chartPointOfDesign design)
      hcard).mpr hmem
  rw [shiftedBlockSum_eq_shiftedFrameGram hcard]
  exact posSemidef_shiftedFrameGram_sub_one (isUnit_det_tripleFrameRows hcard hfloor hmem)
    (fun index => hfloor _) hlevel

/-- **THE TRACE BOUND AT AN ACTIVE TRIPLE.**  The squared lengths of the dual basis of an
active triple total at most three. -/
theorem sum_normSq_dualBlockVec_le_three {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    ∑ index : Fin 3, dualBlockVec design hcard index ⬝ᵥ dualBlockVec design hcard index ≤ 3 := by
  have hlevel : (levelBlockOf (tripleFrameRows design hcard)
      (tripleLevelWeight design hcard)).PosSemidef := by
    rw [levelBlockOf_tripleFrameRows_eq hcard]
    exact (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily (chartPointOfDesign design)
      hcard).mpr hmem
  exact sum_normSq_dualFrameVec_le_three (isUnit_det_tripleFrameRows hcard hfloor hmem)
    (fun index => hfloor _) hlevel

/-- **THE INVERSE-FREE READING AT AN ACTIVE TRIPLE.** -/
theorem secondInvariantOfThree_shiftedBlockSum_le {triple : Finset (Fin 6)}
    (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    secondInvariantOfThree (shiftedBlockSum design triple)
      ≤ 3 * (shiftedBlockSum design triple).det := by
  have hlevel : (levelBlockOf (tripleFrameRows design hcard)
      (tripleLevelWeight design hcard)).PosSemidef := by
    rw [levelBlockOf_tripleFrameRows_eq hcard]
    exact (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily (chartPointOfDesign design)
      hcard).mpr hmem
  rw [shiftedBlockSum_eq_shiftedFrameGram hcard]
  exact secondInvariantOfThree_shiftedFrameGram_le
    (isUnit_det_tripleFrameRows hcard hfloor hmem) (fun index => hfloor _) hlevel

/-! ## 8. The dual Parseval -/

/-- The chart entry is the pairing of two frame rows. -/
theorem chart_apply_eq_dotProduct_scaledAtomRows (design : WeightedDesign 6 3)
    (rowIndex colIndex : Fin 6) :
    (chartPointOfDesign design).chart rowIndex colIndex
      = scaledAtomRows design rowIndex ⬝ᵥ scaledAtomRows design colIndex := by
  show projectionOfDesign design rowIndex colIndex
    = scaledAtomRows design rowIndex ⬝ᵥ scaledAtomRows design colIndex
  rw [projectionOfDesign, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun coord _ => by rw [Matrix.transpose_apply]

/-- The level Parseval read at a probe: the squared length is the weighted total of the squared
readings at the shifted atoms. -/
theorem normSq_eq_sum_levelWeight_mul_sq
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ probe = ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
      * (probe ⬝ᵥ shiftedAtom design atomIndex) ^ 2 := by
  have hpar := sum_smul_atomMatrix_shiftedAtom (design := design) hfloor
  have hread := congrArg (fun mat : Matrix (Fin 3) (Fin 3) ℝ => probe ⬝ᵥ (mat *ᵥ probe)) hpar
  simp only [Matrix.one_mulVec] at hread
  rw [← hread, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [Matrix.smul_mulVec, atomMatrix, vecMulVec_self_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm]
  ring

/-- **THE DUAL PARSEVAL.**  The squared length of a dual basis vector splits into the level
weight of its own atom and the level-weighted squares of its readings at the atoms OFF the
triple.  This is the level Parseval read once at the dual basis, and it is the exact accounting
that ties the block tightness to the level weights. -/
theorem normSq_dualBlockVec_eq {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) (index : Fin 3) :
    dualBlockVec design hcard index ⬝ᵥ dualBlockVec design hcard index
      = tripleLevelWeight design hcard index
        + ∑ atomIndex ∈ tripleᶜ, ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design))
          * (dualBlockVec design hcard index ⬝ᵥ shiftedAtom design atomIndex) ^ 2 := by
  classical
  set probe := dualBlockVec design hcard index with hprobe
  have hsplit := Finset.sum_add_sum_compl triple (fun atomIndex : Fin 6 =>
    ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
      * (probe ⬝ᵥ shiftedAtom design atomIndex) ^ 2)
  have hown : ∑ atomIndex ∈ triple, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
      * (probe ⬝ᵥ shiftedAtom design atomIndex) ^ 2
      = tripleLevelWeight design hcard index := by
    rw [← sum_orderEmbOfFin_eq_sum triple hcard (fun atomIndex : Fin 6 =>
      ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
        * (probe ⬝ᵥ shiftedAtom design atomIndex) ^ 2)]
    have hterm : ∀ position : Fin 3,
        ((chartPointOfDesign design).weight (triple.orderEmbOfFin hcard position)
            + chartObjective (chartPointOfDesign design))
          * (probe ⬝ᵥ shiftedAtom design (triple.orderEmbOfFin hcard position)) ^ 2
        = if position = index then tripleLevelWeight design hcard index else 0 := by
      intro position
      rw [← shiftedFrameRow_tripleFrameRows hcard position, hprobe, dualBlockVec,
        dotProduct_dualFrameVec_shiftedFrameRow
          (frameV := tripleFrameRows design hcard) (weight := tripleLevelWeight design hcard)
          (isUnit_det_tripleFrameRows hcard hfloor hmem)
          (fun other => hfloor (triple.orderEmbOfFin hcard other))]
      by_cases hpos : index = position
      · subst hpos
        simp only [↓reduceIte, one_pow, mul_one]
        rw [tripleLevelWeight]
      · have hne : ¬ position = index := fun hcollide => hpos hcollide.symm
        simp only [hpos, hne, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl fun position _ => hterm position, Finset.sum_ite_eq'
      (Finset.univ : Finset (Fin 3)) index (fun _ => tripleLevelWeight design hcard index)]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hnorm := normSq_eq_sum_levelWeight_mul_sq (design := design)
    (fun atomIndex => hfloor atomIndex) probe
  rw [hnorm, ← hsplit, hown]

/-- **THE TRACE OF THE DUAL PARSEVAL.**  Summed over the triple, the accounting reads
`tr G_T^{-1} = Σ_{c ∈ T} w_c + Σ_{d ∉ T} w_d |χ_T(d)|²`, with `χ_T(d)` the coordinate vector
of the shifted atom `d` in the basis of the triple's own shifted atoms. -/
theorem sum_normSq_dualBlockVec_eq {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    ∑ index : Fin 3, dualBlockVec design hcard index ⬝ᵥ dualBlockVec design hcard index
      = (∑ atomIndex ∈ triple, ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)))
        + ∑ atomIndex ∈ tripleᶜ, ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design))
          * ∑ index : Fin 3,
            (dualBlockVec design hcard index ⬝ᵥ shiftedAtom design atomIndex) ^ 2 := by
  classical
  rw [Finset.sum_congr rfl fun index (_ : index ∈ (Finset.univ : Finset (Fin 3))) =>
    normSq_dualBlockVec_eq hcard hfloor hmem index, Finset.sum_add_distrib]
  congr 1
  · exact sum_orderEmbOfFin_eq_sum triple hcard
      (fun atomIndex => (chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun atomIndex _ => by rw [Finset.mul_sum]

/-! ## 9. The atom row bound -/

/-- **THE ATOM ROW BOUND.**  The block tightness read at the shifted atom of ANY atom `d`:

    Σ_{c ∈ T} P_{cd}² / w_c  ≥  P_{dd} .

It is inverse-free, polynomial in the chart entries, and level-sensitive: the small weights
carry the large coefficients. -/
theorem chart_diag_le_sum_chart_sq_div {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) (atomIndex : Fin 6) :
    (chartPointOfDesign design).chart atomIndex atomIndex
      ≤ ∑ other ∈ triple, ((chartPointOfDesign design).chart other atomIndex) ^ 2
        / ((chartPointOfDesign design).weight other
          + chartObjective (chartPointOfDesign design)) := by
  classical
  have hposd : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design) := hfloor atomIndex
  have hsq := inv_sqrt_mul_inv_sqrt hposd
  have hquad := quadForm_nonneg_of_posSemidef
    (posSemidef_shiftedBlockSum_sub_one hcard hfloor hmem) (shiftedAtom design atomIndex)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, sub_nonneg,
    shiftedBlockSum_eq_shiftedFrameGram hcard,
    dotProduct_shiftedFrameGram_mulVec
      (frameV := tripleFrameRows design hcard) (weight := tripleLevelWeight design hcard)
      (fun other => hfloor (triple.orderEmbOfFin hcard other))] at hquad
  -- the two sides, in chart entries
  have hrow : ∀ position : Fin 3,
      tripleFrameRows design hcard position ⬝ᵥ shiftedAtom design atomIndex
        = (Real.sqrt ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)))⁻¹
          * (chartPointOfDesign design).chart (triple.orderEmbOfFin hcard position)
            atomIndex := by
    intro position
    rw [shiftedAtom, dotProduct_smul, smul_eq_mul,
      chart_apply_eq_dotProduct_scaledAtomRows design (triple.orderEmbOfFin hcard position)
        atomIndex]
    rfl
  have hself : shiftedAtom design atomIndex ⬝ᵥ shiftedAtom design atomIndex
      = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))⁻¹
        * (chartPointOfDesign design).chart atomIndex atomIndex := by
    rw [chart_apply_eq_dotProduct_scaledAtomRows design atomIndex atomIndex, shiftedAtom,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq]
  rw [hself, Finset.sum_congr rfl fun position (_ : position ∈ (Finset.univ : Finset (Fin 3))) =>
    by rw [hrow position]] at hquad
  -- clear the common factor `1 / w_d`
  have hclear : ∑ position : Fin 3,
      (tripleLevelWeight design hcard position)⁻¹
        * ((Real.sqrt ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)))⁻¹
          * (chartPointOfDesign design).chart (triple.orderEmbOfFin hcard position)
            atomIndex) ^ 2
      = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))⁻¹ * ∑ position : Fin 3,
        ((chartPointOfDesign design).chart (triple.orderEmbOfFin hcard position) atomIndex) ^ 2
          / (tripleLevelWeight design hcard position) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun position _ => ?_
    linear_combination (tripleLevelWeight design hcard position)⁻¹
      * ((chartPointOfDesign design).chart (triple.orderEmbOfFin hcard position) atomIndex) ^ 2
      * hsq
  rw [hclear] at hquad
  have hinvPos : 0 < ((chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))⁻¹ := inv_pos.mpr hposd
  have hcancel := le_of_mul_le_mul_left hquad hinvPos
  rw [← sum_orderEmbOfFin_eq_sum triple hcard (fun other : Fin 6 =>
    ((chartPointOfDesign design).chart other atomIndex) ^ 2
      / ((chartPointOfDesign design).weight other
        + chartObjective (chartPointOfDesign design)))]
  exact hcancel

/-- **THE COMPLEMENT FORM.**  Since `Σ_c P_{cd}² = P_{dd}` at a projector, the atom row bound is

    Σ_{c ∈ T} P_{cd}² (1 - w_c)/w_c  ≥  Σ_{c ∉ T} P_{cd}² .

The left side grows as the level weights fall, so the bound caps the weights from above at
every active triple and every atom. -/
theorem sum_chart_sq_mul_le {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) (atomIndex : Fin 6) :
    ∑ other ∈ tripleᶜ, ((chartPointOfDesign design).chart other atomIndex) ^ 2
      ≤ ∑ other ∈ triple, ((chartPointOfDesign design).chart other atomIndex) ^ 2
        * (1 - ((chartPointOfDesign design).weight other
            + chartObjective (chartPointOfDesign design)))
          / ((chartPointOfDesign design).weight other
            + chartObjective (chartPointOfDesign design)) := by
  classical
  have hbound := chart_diag_le_sum_chart_sq_div hcard hfloor hmem atomIndex
  have hrowSum : ∑ other : Fin 6, ((chartPointOfDesign design).chart other atomIndex) ^ 2
      = (chartPointOfDesign design).chart atomIndex atomIndex := by
    rw [← sum_sq_projectionRow_eq_diagonal (chartPointOfDesign design).isSymmetric
      (chartPointOfDesign design).isIdempotent atomIndex]
    exact Finset.sum_congr rfl fun other _ => by
      rw [projection_apply_comm (chartPointOfDesign design).isSymmetric atomIndex other]
  have hsplit := Finset.sum_add_sum_compl triple (fun other : Fin 6 =>
    ((chartPointOfDesign design).chart other atomIndex) ^ 2)
  have hgap : ∑ other ∈ triple, ((chartPointOfDesign design).chart other atomIndex) ^ 2
        / ((chartPointOfDesign design).weight other
          + chartObjective (chartPointOfDesign design))
      - ∑ other ∈ triple, ((chartPointOfDesign design).chart other atomIndex) ^ 2
      = ∑ other ∈ triple, ((chartPointOfDesign design).chart other atomIndex) ^ 2
        * (1 - ((chartPointOfDesign design).weight other
            + chartObjective (chartPointOfDesign design)))
          / ((chartPointOfDesign design).weight other
            + chartObjective (chartPointOfDesign design)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun other _ => ?_
    have hne : (chartPointOfDesign design).weight other
        + chartObjective (chartPointOfDesign design) ≠ 0 := (hfloor other).ne'
    field_simp
  rw [← hgap]
  rw [hrowSum] at hsplit
  linarith [hbound, hsplit]

/-! ## 10. The raw-frame reading: a polynomial inequality in the chart and the weights -/

/-- **THE INVERSE-FREE ATOM FORM.**  At an active triple

    Σ_{c ∈ T} w_c · adjugate(P[T])_{cc}  ≤  3 · det P[T] ,

with `P[T]` the compressed chart of the triple.  No inverse, no square root, no eigenvalue: the
statement is a polynomial inequality in the entries of the chart and the level weights. -/
theorem sum_levelWeight_mul_adjugate_diag_le {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    ∑ index : Fin 3, tripleLevelWeight design hcard index
        * (Matrix.adjugate (((chartPointOfDesign design).chart).submatrix
            (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard))) index index
      ≤ 3 * (((chartPointOfDesign design).chart).submatrix
          (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard)).det := by
  classical
  have hdetV := isUnit_det_tripleFrameRows hcard hfloor hmem
  have hweight : ∀ index : Fin 3, 0 < tripleLevelWeight design hcard index :=
    fun index => hfloor (triple.orderEmbOfFin hcard index)
  set gram := ((chartPointOfDesign design).chart).submatrix (triple.orderEmbOfFin hcard)
    (triple.orderEmbOfFin hcard) with hgram
  have hgramEq : gram = tripleFrameRows design hcard * (tripleFrameRows design hcard)ᵀ :=
    chart_submatrix_eq_tripleFrameRows_mul_transpose hcard
  have hdetPos : 0 < gram.det := by
    rw [hgramEq, Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr (isUnit_iff_ne_zero.mp hdetV)
  have hdetGram : IsUnit gram.det := isUnit_iff_ne_zero.mpr hdetPos.ne'
  -- the inverse of the compressed chart, through the inverse frame
  have hinv : gram⁻¹ = ((tripleFrameRows design hcard)⁻¹)ᵀ
      * (tripleFrameRows design hcard)⁻¹ := by
    rw [hgramEq, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  -- the diagonal reading is the trace of the dual dyad sum
  have htrace : Matrix.trace (Matrix.diagonal (tripleLevelWeight design hcard) * gram⁻¹)
      = Matrix.trace (dualFrameDyadSum (tripleFrameRows design hcard)
        (tripleLevelWeight design hcard)) := by
    rw [hinv, dualFrameDyadSum_eq (frameV := tripleFrameRows design hcard)
      (weight := tripleLevelWeight design hcard) hweight, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hbound := sum_normSq_dualBlockVec_le_three hcard hfloor hmem
  have hsum : Matrix.trace (dualFrameDyadSum (tripleFrameRows design hcard)
        (tripleLevelWeight design hcard))
      = ∑ index : Fin 3, dualBlockVec design hcard index ⬝ᵥ dualBlockVec design hcard index := by
    rw [dualFrameDyadSum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun index _ => ?_
    have hone := trace_mul_atomMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (dualFrameVec (tripleFrameRows design hcard) (tripleLevelWeight design hcard) index)
    rw [Matrix.one_mul, Matrix.one_mulVec] at hone
    exact hone
  have hdiag : ∑ index : Fin 3, tripleLevelWeight design hcard index
        * (Matrix.adjugate gram) index index
      = gram.det * Matrix.trace (Matrix.diagonal (tripleLevelWeight design hcard) * gram⁻¹) := by
    rw [← trace_diagonal_mul_eq_sum, adjugate_eq_det_smul_nonsing_inv hdetGram,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hdiag, htrace, hsum]
  nlinarith [hdetPos, hbound]

/-! ## 11. The multiplier average -/

/-- **THE BLOCK TRACE.**  The trace of the inverse of the shifted block, a total function of
the triple.  At an active triple it is the total of the squared lengths of the dual basis. -/
noncomputable def blockDualTrace (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) : ℝ :=
  Matrix.trace (shiftedBlockSum design triple)⁻¹

/-- At an active triple the block trace is the total of the squared dual lengths. -/
theorem blockDualTrace_eq_sum_normSq {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    blockDualTrace design triple
      = ∑ index : Fin 3, dualBlockVec design hcard index
        ⬝ᵥ dualBlockVec design hcard index := by
  rw [blockDualTrace, shiftedBlockSum_eq_shiftedFrameGram hcard,
    ← dualFrameDyadSum_eq_inv (frameV := tripleFrameRows design hcard)
      (weight := tripleLevelWeight design hcard) (isUnit_det_tripleFrameRows hcard hfloor hmem)
      (fun index => hfloor (triple.orderEmbOfFin hcard index)),
    dualFrameDyadSum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun index _ => ?_
  have hone := trace_mul_atomMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (dualFrameVec (tripleFrameRows design hcard) (tripleLevelWeight design hcard) index)
  rw [Matrix.one_mul, Matrix.one_mulVec] at hone
  exact hone

/-- At an active triple the block trace is at most three. -/
theorem blockDualTrace_le_three {triple : Finset (Fin 6)}
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign design)) :
    blockDualTrace design triple ≤ 3 := by
  have hcard : triple.card = 3 :=
    ((mem_chartArgmaxFamily_iff (chartPointOfDesign design) triple).mp hmem).1
  rw [blockDualTrace_eq_sum_normSq hcard hfloor hmem]
  exact sum_normSq_dualBlockVec_le_three hcard hfloor hmem

/-- **THE MULTIPLIER AVERAGE.**  A convex combination of active block traces is at most three.

Measured (`scratchpad/fakecrux/logs/qbtdual.log`, 88 stationary data of counts five to nine):
the average runs over `[1.065, 1.489]`, so the bound has slack at least `1.51` at every datum
and carries NO information about the level total.  The entry is here because the average is the
only shape in which the block traces meet the stationary package, and the measurement is the
refutation. -/
theorem sum_multiplier_mul_blockDualTrace_le_three {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ}
    (hfloor : ∀ atomIndex : Fin 6, 0 < design.weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (hactive : ∀ triple ∈ family, triple ∈ chartArgmaxFamily (chartPointOfDesign design))
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ family, multiplier triple = 1) :
    ∑ triple ∈ family, multiplier triple * blockDualTrace design triple ≤ 3 := by
  have hstep : ∑ triple ∈ family, multiplier triple * blockDualTrace design triple
      ≤ ∑ triple ∈ family, multiplier triple * 3 :=
    Finset.sum_le_sum fun triple hmem =>
      mul_le_mul_of_nonneg_left (blockDualTrace_le_three hfloor (hactive triple hmem))
        (hnonneg triple hmem)
  rw [← Finset.sum_mul, hmulSum, one_mul] at hstep
  exact hstep

/-! ## 12. The readings at a crux -/

/-- **BLOCK TIGHTNESS AT A CRUX.**  At an active triple of a crux the shifted block dominates
the identity.  The only hypothesis beyond the crux is a tight direction at every active triple,
which the strong stationarity bundle supplies. -/
theorem SixThreeCrux.blockTightness (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (shiftedBlockSum crux.design triple - 1).PosSemidef :=
  posSemidef_shiftedBlockSum_sub_one hcard (crux.weight_add_value_pos_of_tightDir htight) hmem

/-- **THE TRACE BOUND AT A CRUX.** -/
theorem SixThreeCrux.sum_normSq_dualBlockVec_le_three (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ∑ index : Fin 3, dualBlockVec crux.design hcard index
      ⬝ᵥ dualBlockVec crux.design hcard index ≤ 3 :=
  _root_.Gtz.sum_normSq_dualBlockVec_le_three hcard
    (crux.weight_add_value_pos_of_tightDir htight) hmem

/-- **THE ATOM ROW BOUND AT A CRUX.** -/
theorem SixThreeCrux.chart_diag_le_sum_chart_sq_div (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (atomIndex : Fin 6) :
    (chartPointOfDesign crux.design).chart atomIndex atomIndex
      ≤ ∑ other ∈ triple, ((chartPointOfDesign crux.design).chart other atomIndex) ^ 2
        / ((chartPointOfDesign crux.design).weight other
          + chartObjective (chartPointOfDesign crux.design)) :=
  _root_.Gtz.chart_diag_le_sum_chart_sq_div hcard
    (crux.weight_add_value_pos_of_tightDir htight) hmem atomIndex

/-- **THE INVERSE-FREE ATOM FORM AT A CRUX.** -/
theorem SixThreeCrux.sum_levelWeight_mul_adjugate_diag_le (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ∑ index : Fin 3, tripleLevelWeight crux.design hcard index
        * (Matrix.adjugate (((chartPointOfDesign crux.design).chart).submatrix
            (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard))) index index
      ≤ 3 * (((chartPointOfDesign crux.design).chart).submatrix
          (triple.orderEmbOfFin hcard) (triple.orderEmbOfFin hcard)).det :=
  _root_.Gtz.sum_levelWeight_mul_adjugate_diag_le hcard
    (crux.weight_add_value_pos_of_tightDir htight) hmem

end Gtz
