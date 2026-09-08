/-
# The fourteen inactive triples: the converse dictionary, and the determinant that decides

## What this module does

At a count-six crux twenty triples carry a level block and only six of them are active.  Every
module that reads the shifted block works on the ACTIVE side: it proves `G_T ⪰ 1` at a triple
of the argmax family, with `G_T = Σ_{c ∈ T} ã_c ã_cᵀ` the shifted block of
`Gtz.shiftedBlockSum`.  This module works on the OTHER side, the fourteen triples that the
argmax structure of a crux pushes strictly below the level.

The level block of a triple is the landed `Gtz.chartLevelBlock`, and the landed
`Gtz.posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily` says that membership in the argmax
family IS positive semidefiniteness of that block.  Two things are new here.

* `Gtz.posSemidef_chartLevelBlock_of_shiftedBlockSum`: **THE CONVERSE OF THE SHIFTED
  DICTIONARY.**  `G_S ⪰ 1` forces the level block of `S` to be positive semidefinite.  The
  shifted atoms of a triple are the columns of a SQUARE matrix `B`, so `G_S = B Bᵀ`, the
  shipped square transfer `Gtz.posSemidef_transpose_mul_sub_one_comm` turns `B Bᵀ ⪰ 1` into
  `Bᵀ B ⪰ 1`, and the level block is the congruence of `Bᵀ B - 1` by the diagonal of the square
  roots of the level weights.
* `Gtz.SixThreeCrux.not_posSemidef_shiftedBlockSum_sub_one_of_notMem`: **THE INACTIVE LAW.**
  At a crux every triple outside the argmax family has `G_S ⪰ 1` FALSE.  With the active half,
  which `Gtz/Wave/BlockTightnessDual.lean` supplies, the two make a biconditional.

## The scalar reduction: only the determinant fails

A symmetric three-by-three matrix is positive semidefinite exactly when its three elementary
symmetric functions are nonnegative, the shipped `Gtz.posSemidef_three_of_elementarySymmetric`.
Two of the three conditions carry no information at a crux.

* The trace condition is free.  The level block has diagonal `P_cc - w_c = t_c (ℓ_c - 1) - v`,
  strictly positive at EVERY atom by `Gtz.AllHeavy` and the negative level
  (`Gtz.SixThreeCrux.levelGap_diag_pos`).
* The second invariant is not free, but it is not what fails.  Measured
  (`scratchpad/fakecrux/qinactive.jl`, `logs/qinactive.log`, 88 stationary data of counts five
  to nine, 1760 triple slots, 256 bits): at the 451 slots strictly below the level the second
  invariant of `G_S - 1` is negative at 18 and the determinant of the level block is negative
  at 451 of 451.  The level block has exactly ONE negative eigenvalue at every one of the 451.

So one scalar functional decides: the determinant of the level block, zero on the argmax family
and negative below it.  This module proves the nonpositive half.

## The pair mechanism

`Gtz.SixThreeCrux.det_chartLevelBlock_nonpos_of_sharedPair`.  Let the triple `S` share TWO
atoms with an ACTIVE triple.  Then `det` of the level block of `S` is at most zero, and it is
strictly negative when `S` is not active and the shared pair carries a strictly positive pair
minor (`Gtz.SixThreeCrux.det_chartLevelBlock_neg_of_sharedPair`).

The mechanism is one algebraic identity and no eigenvalue.  With `a` the diagonal entry of the
level block at the first atom of the shared pair, `p = a e - b²` the pair minor of the shared
pair and `c₀ = a f - b d` the bordered cofactor at the third atom of `S`,

    p a xᵀH x = p (a x + b y + d z)² + (p y + c₀ z)² + a (det H) z²,

one `ring` step.  A pair inside an active triple has `p ≥ 0`, because the level gap is positive
semidefinite on the coordinate space of an active triple
(`Gtz.SixThreeCrux.levelGap_pairMinor_nonneg_of_mem_argmax`), and `a > 0` by the all-heavy law.
When `p > 0` the identity says `det H ≥ 0 → H ⪰ 0`, so a triple below the level has
`det H < 0`.  When `p = 0` the same identity read at `y = 0` gives `a det H = -c₀²`, so the
determinant is nonpositive anyway.

The geometry behind the identity is a dimension count.  Two negative eigenvalues of the level
block of `S` would give a two-dimensional subspace of the three-dimensional coordinate space of
`S` on which the level gap is negative definite.  A pair inside an active triple spans another
two-dimensional subspace of that same three-space, on which the level gap is positive
semidefinite, and two planes in a three-space meet in a line.

## How far the mechanism reaches, and the exact gap

The hypothesis is a statement about the FAMILY, not about the geometry.  Enumeration
(`scratchpad/fakecrux/qinactive6.jl`, `logs/qinactive6.log`): of the 38760 six-subsets of the
twenty triples, 37500 cover the atoms, and the landed count-six laws — every atom in some
active triple, no atom in all of them, the degree law `2 #{d_c = 1} + #{d_c = 2} ≤ 3`, its
dual, the complementary-pair kill and the crossing law — leave 33480, which reproduces the
filter ledger of the campaign exactly.  Of those 33480 families, 31920 have the property that
EVERY one of the twenty triples shares two atoms with a member, and the remaining 1560 have
exactly ONE triple that does not.  Over the 669600 (family, triple) slots the mechanism covers
668040, that is 99.7670 percent (`logs/qinactive7.log`).  At the 88 stationary data the
hypothesis holds at every one of the 451 slots below the level, and the seven slots with no
shared pair are all TIGHT (`logs/qinactive4.log`).

The DEGENERATE branch of the mechanism is not decoration.  Measured
(`scratchpad/fakecrux/qinactive8.jl`, `logs/qinactive8.log`): of the 1947 pairs that sit inside
an active triple over the 88 data, 10 carry a level pair minor of ZERO, because the tight
direction of that triple vanishes at its third atom.  So the strict pair minor is NOT free, the
strict law needs it as a hypothesis, and the unconditional statement of this module is the
nonpositive one.

`Gtz.sum_card_filter_mem_le_card_of_card_inter_le_one` is the bridge to the degree laws: a
triple with no shared pair against the family meets each member in at most one atom, so the
family degrees of its three atoms total at most the size of the family.  At a count-six crux
that reads `Σ_{c ∈ S} d_c ≤ 6` against `Σ_c d_c = 18`.

`Gtz.SharedPairCoverSixThree` is the residue as a Prop, and
`Gtz.det_chartLevelBlock_nonpos_of_sharedPairCover` closes the determinant law from it.

## The share row

`Gtz.SixThreeCrux.dotProduct_shiftedBlockGap_rangeTight_eq`.  Reading the shifted block gap of
a triple `S` at the tight vector `a_T` of an ACTIVE triple `T` gives the exact identity

    a_Tᵀ (G_S - 1) a_T = Σ_{c ∈ S} (P y_T)_c² / w_c - |a_T|²,

whose right side is a row of the SHARE MATRIX summed over the atoms of `S`.  At `S = T` the
landed kernel identity makes both sides zero, so the share row of a triple sums to `|a_T|²` on
its own atoms (`Gtz.SixThreeCrux.sum_levelShare_eq_normSq_rangeTight`).  A triple whose share
row sum falls short of `|a_T|²` therefore fails `G_S ⪰ 1`
(`Gtz.SixThreeCrux.not_posSemidef_shiftedBlockSum_of_sum_levelShare_lt`).  Measured: the defect
is nonnegative at 9669 of 9669 pairs with `S` at or above the level, and negative at some
active `T` at 192 of the 451 slots below it, so the certificate is sufficient and far from
necessary.
-/
import Gtz.Wave.WhitenedConfiguration
import Gtz.Wave.LevelFlip
import Gtz.Wave.FlatWeightExclusionGeneral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The scalar core: a ternary form decided by one determinant -/

/-- **THE SQUARE COMPLETION.**  With `a` the leading diagonal entry, `p = a e - b²` the leading
pair minor and `c₀ = a f - b d` the bordered cofactor, the ternary form obeys
`p a Q = p (a x + b y + d z)² + (p y + c₀ z)² + a Δ z²` with `Δ` the determinant.  A strictly
positive leading entry, a strictly positive pair minor and a nonnegative determinant make every
term of the right side nonnegative. -/
private theorem quadThreeNonnegOfLeadingPair {a e g b d f x y z : ℝ}
    (hdiag : 0 < a) (hpair : 0 < a * e - b ^ 2)
    (hdet : 0 ≤ a * e * g - a * f ^ 2 - b ^ 2 * g + 2 * b * d * f - d ^ 2 * e) :
    0 ≤ a * x ^ 2 + e * y ^ 2 + g * z ^ 2
      + 2 * b * (x * y) + 2 * d * (x * z) + 2 * f * (y * z) := by
  have hscale : 0 < (a * e - b ^ 2) * a := mul_pos hpair hdiag
  have hkey : (a * e - b ^ 2) * a * (a * x ^ 2 + e * y ^ 2 + g * z ^ 2
        + 2 * b * (x * y) + 2 * d * (x * z) + 2 * f * (y * z))
      = (a * e - b ^ 2) * (a * x + b * y + d * z) ^ 2
        + ((a * e - b ^ 2) * y + (a * f - b * d) * z) ^ 2
        + a * (a * e * g - a * f ^ 2 - b ^ 2 * g + 2 * b * d * f - d ^ 2 * e) * z ^ 2 := by
    ring
  have hfirst : 0 ≤ (a * e - b ^ 2) * (a * x + b * y + d * z) ^ 2 :=
    mul_nonneg hpair.le (sq_nonneg _)
  have hsecond : 0 ≤ ((a * e - b ^ 2) * y + (a * f - b * d) * z) ^ 2 := sq_nonneg _
  have hthird : 0 ≤ a * (a * e * g - a * f ^ 2 - b ^ 2 * g + 2 * b * d * f - d ^ 2 * e) * z ^ 2 :=
    mul_nonneg (mul_nonneg hdiag.le hdet) (sq_nonneg z)
  nlinarith [hkey, hfirst, hsecond, hthird, hscale]

/-- The off-diagonal entries of a symmetric matrix agree across the diagonal. -/
private theorem symmApplyComm {size : ℕ} {form : Matrix (Fin size) (Fin size) ℝ}
    (hsym : formᵀ = form) (rowIndex colIndex : Fin size) :
    form colIndex rowIndex = form rowIndex colIndex :=
  congrFun (congrFun hsym rowIndex) colIndex

/-- The ternary quadratic form of a symmetric three-by-three matrix, entry by entry. -/
private theorem dotProductMulVecThree {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form)
    (vec : Fin 3 → ℝ) :
    vec ⬝ᵥ (form *ᵥ vec)
      = form 0 0 * vec 0 ^ 2 + form 1 1 * vec 1 ^ 2 + form 2 2 * vec 2 ^ 2
        + 2 * form 0 1 * (vec 0 * vec 1) + 2 * form 0 2 * (vec 0 * vec 2)
        + 2 * form 1 2 * (vec 1 * vec 2) := by
  have h10 := symmApplyComm hsym 0 1
  have h20 := symmApplyComm hsym 0 2
  have h21 := symmApplyComm hsym 1 2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [h10, h20, h21]
  ring

/-- The determinant of a symmetric three-by-three matrix in the six independent entries. -/
private theorem detThreeSymm {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form) :
    form.det = form 0 0 * form 1 1 * form 2 2 - form 0 0 * form 1 2 ^ 2
      - form 0 1 ^ 2 * form 2 2 + 2 * form 0 1 * form 0 2 * form 1 2
      - form 0 2 ^ 2 * form 1 1 := by
  have h10 := symmApplyComm hsym 0 1
  have h20 := symmApplyComm hsym 0 2
  have h21 := symmApplyComm hsym 1 2
  rw [Matrix.det_fin_three, h10, h20, h21]
  ring

/-- The leading-pair criterion: a symmetric three-by-three matrix with a strictly positive
leading entry and a strictly positive leading pair minor is positive semidefinite as soon as its
determinant is nonnegative. -/
private theorem posSemidefThreeOfLeadingPair {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : formᵀ = form) (hdiag : 0 < form 0 0)
    (hpair : 0 < form 0 0 * form 1 1 - form 0 1 ^ 2) (hdet : 0 ≤ form.det) :
    form.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq hsym, fun vec => ?_⟩
  rw [star_trivial, dotProductMulVecThree hsym vec]
  rw [detThreeSymm hsym] at hdet
  exact quadThreeNonnegOfLeadingPair hdiag hpair (by linarith)

/-- The degenerate leading pair: when the leading pair minor vanishes the determinant is pinned,
`a Δ = -(a f - b d)²`.  This is the same square completion read at `y = 0`. -/
private theorem detMulDiagOfLeadingPair {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form)
    (hpair : form 0 0 * form 1 1 - form 0 1 ^ 2 = 0) :
    form 0 0 * form.det = -(form 0 0 * form 1 2 - form 0 1 * form 0 2) ^ 2 := by
  rw [detThreeSymm hsym]
  linear_combination (form 0 0 * form 2 2 - form 0 2 ^ 2) * hpair

/-- A permutation of `Fin 3` that carries `0` to a chosen index and `1` to another. -/
private theorem existsPermThree {i j : Fin 3} (hij : i ≠ j) :
    ∃ perm : Equiv.Perm (Fin 3), perm 0 = i ∧ perm 1 = j := by
  classical
  set first : Equiv.Perm (Fin 3) := Equiv.swap 0 i with hfirst
  have hfirstZero : first 0 = i := by rw [hfirst, Equiv.swap_apply_left]
  have himage : first j ≠ 0 := by
    intro hzero
    have hback : j = first 0 := by
      have hstep := congrArg first hzero
      rwa [Equiv.swap_apply_self] at hstep
    rw [hfirstZero] at hback
    exact hij hback.symm
  refine ⟨(Equiv.swap 1 (first j)).trans first, ?_, ?_⟩
  · have hzero : Equiv.swap 1 (first j) 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm himage)
    simp only [Equiv.trans_apply, hzero, hfirstZero]
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    rw [hfirst, Equiv.swap_apply_self]

/-- **THE PAIR CRITERION.**  A symmetric three-by-three matrix with a strictly positive diagonal
entry and a strictly positive pair minor at that entry and a partner is positive semidefinite as
soon as its determinant is nonnegative.  No eigenvalue and no matrix root. -/
theorem posSemidef_three_of_det_nonneg_of_indexPair {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : formᵀ = form) {rowIndex colIndex : Fin 3} (hne : rowIndex ≠ colIndex)
    (hdiag : 0 < form rowIndex rowIndex)
    (hpair : 0 < form rowIndex rowIndex * form colIndex colIndex - form rowIndex colIndex ^ 2)
    (hdet : 0 ≤ form.det) : form.PosSemidef := by
  obtain ⟨perm, hzero, hone⟩ := existsPermThree hne
  have hmoved : (form.submatrix perm perm)ᵀ = form.submatrix perm perm := by
    rw [Matrix.transpose_submatrix, hsym]
  have hdetMoved : (form.submatrix perm perm).det = form.det :=
    Matrix.det_submatrix_equiv_self perm form
  have hmovedPsd : (form.submatrix perm perm).PosSemidef := by
    refine posSemidefThreeOfLeadingPair hmoved ?_ ?_ ?_
    · simpa only [Matrix.submatrix_apply, hzero] using hdiag
    · simpa only [Matrix.submatrix_apply, hzero, hone] using hpair
    · rw [hdetMoved]; exact hdet
  exact (Matrix.posSemidef_submatrix_equiv perm).mp hmovedPsd

/-- **THE DETERMINANT IS NONPOSITIVE.**  A symmetric three-by-three matrix with a strictly
positive diagonal entry, a nonnegative pair minor at that entry and a partner, and which is NOT
positive semidefinite, has a nonpositive determinant. -/
theorem det_three_nonpos_of_indexPair {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form)
    {rowIndex colIndex : Fin 3} (hne : rowIndex ≠ colIndex)
    (hdiag : 0 < form rowIndex rowIndex)
    (hpair : 0 ≤ form rowIndex rowIndex * form colIndex colIndex - form rowIndex colIndex ^ 2)
    (hnot : ¬ form.PosSemidef) : form.det ≤ 0 := by
  rcases eq_or_lt_of_le hpair with hzero | hstrict
  · obtain ⟨perm, hpermZero, hpermOne⟩ := existsPermThree hne
    have hmoved : (form.submatrix perm perm)ᵀ = form.submatrix perm perm := by
      rw [Matrix.transpose_submatrix, hsym]
    have hmovedPair : (form.submatrix perm perm) 0 0 * (form.submatrix perm perm) 1 1
        - (form.submatrix perm perm) 0 1 ^ 2 = 0 := by
      simp only [Matrix.submatrix_apply, hpermZero, hpermOne]
      linarith [hzero]
    have hpin := detMulDiagOfLeadingPair hmoved hmovedPair
    rw [Matrix.det_submatrix_equiv_self perm form] at hpin
    simp only [Matrix.submatrix_apply, hpermZero] at hpin
    nlinarith [hpin, hdiag, sq_nonneg ((form.submatrix perm perm) 0 0
      * (form.submatrix perm perm) 1 2 - (form.submatrix perm perm) 0 1
        * (form.submatrix perm perm) 0 2)]
  · refine not_lt.mp fun hpos => hnot ?_
    exact posSemidef_three_of_det_nonneg_of_indexPair hsym hne hdiag hstrict hpos.le

/-- A pair minor of a positive semidefinite three-by-three matrix with a strictly positive
diagonal entry is nonnegative.  The probe is the kernel direction of the pair. -/
private theorem pairMinorNonnegOfPosSemidefThree {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : form.PosSemidef) {rowIndex colIndex : Fin 3} (hne : rowIndex ≠ colIndex)
    (hdiag : 0 < form rowIndex rowIndex) :
    0 ≤ form rowIndex rowIndex * form colIndex colIndex - form rowIndex colIndex ^ 2 := by
  have hformT : formᵀ = form := by
    ext firstIndex secondIndex
    have hentry := congrFun (congrFun hform.isHermitian firstIndex) secondIndex
    simpa [Matrix.conjTranspose_apply, star_trivial] using hentry
  obtain ⟨perm, hzero, hone⟩ := existsPermThree hne
  have hmovedSym : (form.submatrix perm perm)ᵀ = form.submatrix perm perm := by
    rw [Matrix.transpose_submatrix, hformT]
  have hmovedPsd : (form.submatrix perm perm).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv perm).mpr hform
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hmovedPsd).2
    (fun index => if index.val = 0 then (form.submatrix perm perm) 0 1
      else if index.val = 1 then -((form.submatrix perm perm) 0 0) else 0)
  rw [star_trivial, dotProductMulVecThree hmovedSym] at hquad
  norm_num at hquad
  simp only [hzero, hone] at hquad
  nlinarith [hquad, hdiag]

/-! ## 2. The level block, read in the level gap -/

variable {crux : SixThreeCrux}

/-- The level block of a triple has the entries of the level gap at the atoms of the triple. -/
private theorem chartLevelBlockApply (crux : SixThreeCrux) {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) (rowIndex colIndex : Fin 3) :
    chartLevelBlock (chartPointOfDesign crux.design) selected hcard rowIndex colIndex
      = levelGap crux (selected.orderEmbOfFin hcard rowIndex)
          (selected.orderEmbOfFin hcard colIndex) := by
  rw [chartLevelBlock, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    chartPointGap, Matrix.sub_apply, levelGap, Matrix.sub_apply]
  by_cases hdiag : rowIndex = colIndex
  · subst hdiag
    rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, levelWeight,
      smul_eq_mul]
    ring
  · have hne : selected.orderEmbOfFin hcard rowIndex ≠ selected.orderEmbOfFin hcard colIndex :=
      fun heq => hdiag ((selected.orderEmbOfFin hcard).injective heq)
    rw [Matrix.one_apply_ne hdiag, Matrix.diagonal_apply_ne _ hne,
      Matrix.diagonal_apply_ne _ hne, smul_eq_mul]
    ring

/-- Every atom of a triple is hit by the order embedding. -/
private theorem existsIndexOfMem {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    {atomIndex : Fin 6} (hmem : atomIndex ∈ selected) :
    ∃ index : Fin 3, selected.orderEmbOfFin hcard index = atomIndex := by
  have hrange : atomIndex ∈ Set.range (selected.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin selected hcard]
    exact hmem
  exact hrange

/-! ## 3. The converse of the shifted dictionary -/

/-- The shifted atoms of a triple, as the COLUMNS of a square matrix. -/
private noncomputable def shiftedAtomColumnMatrix (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun coord index => shiftedAtom design (selected.orderEmbOfFin hcard index) coord

/-- The frame operator of the shifted atoms of a triple IS the shifted block. -/
private theorem shiftedAtomColumnMatrixMulTranspose (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    shiftedAtomColumnMatrix design hcard * (shiftedAtomColumnMatrix design hcard)ᵀ
      = shiftedBlockSum design selected := by
  ext rowIndex colIndex
  rw [Matrix.mul_apply, shiftedBlockSum, Matrix.sum_apply]
  rw [← sum_orderEmbOfFin_eq_sum selected hcard
    (fun atomIndex => atomMatrix (shiftedAtom design atomIndex) rowIndex colIndex)]
  refine Finset.sum_congr rfl fun index _ => ?_
  simp only [shiftedAtomColumnMatrix, Matrix.of_apply, Matrix.transpose_apply, atomMatrix,
    Matrix.vecMulVec_apply]

/-- The Gram of the shifted atoms of a triple, entry by entry. -/
private theorem transposeMulShiftedAtomColumnMatrixApply (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) (rowIndex colIndex : Fin 3) :
    ((shiftedAtomColumnMatrix design hcard)ᵀ * shiftedAtomColumnMatrix design hcard)
        rowIndex colIndex
      = shiftedAtom design (selected.orderEmbOfFin hcard rowIndex)
          ⬝ᵥ shiftedAtom design (selected.orderEmbOfFin hcard colIndex) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftedAtomColumnMatrix, Matrix.of_apply,
    dotProduct]

/-- The frame row is the shifted atom rescaled by the square root of its level weight. -/
private theorem smulShiftedAtomLevelWeight (crux : SixThreeCrux) (atomIndex : Fin 6) :
    Real.sqrt (levelWeight crux atomIndex) • shiftedAtom crux.design atomIndex
      = scaledAtomRows crux.design atomIndex := by
  have hpos := levelWeight_pos crux atomIndex
  simp only [levelWeight] at hpos ⊢
  rw [shiftedAtom, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]

/-- The chart entry is the pairing of two frame rows. -/
private theorem chartApplyDotProductScaledAtomRows (design : WeightedDesign 6 3)
    (rowIndex colIndex : Fin 6) :
    (chartPointOfDesign design).chart rowIndex colIndex
      = scaledAtomRows design rowIndex ⬝ᵥ scaledAtomRows design colIndex := by
  show (scaledAtomRows design * (scaledAtomRows design)ᵀ) rowIndex colIndex = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]

/-- **THE CONGRUENCE.**  The level block of a triple is the Gram of its shifted atoms, minus
one, conjugated by the diagonal of the square roots of the level weights. -/
private theorem chartLevelBlockCongruence (crux : SixThreeCrux) {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) :
    chartLevelBlock (chartPointOfDesign crux.design) selected hcard
      = Matrix.diagonal (fun index =>
            Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard index)))
          * ((shiftedAtomColumnMatrix crux.design hcard)ᵀ
              * shiftedAtomColumnMatrix crux.design hcard - 1)
          * Matrix.diagonal (fun index =>
            Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard index))) := by
  ext rowIndex colIndex
  have hposRow := levelWeight_pos crux (selected.orderEmbOfFin hcard rowIndex)
  have hentry : (Matrix.diagonal (fun index =>
          Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard index)))
        * ((shiftedAtomColumnMatrix crux.design hcard)ᵀ
            * shiftedAtomColumnMatrix crux.design hcard - 1)
        * Matrix.diagonal (fun index =>
          Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard index))))
      rowIndex colIndex
      = Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard rowIndex))
        * (((shiftedAtomColumnMatrix crux.design hcard)ᵀ
            * shiftedAtomColumnMatrix crux.design hcard - 1) rowIndex colIndex)
        * Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard colIndex)) := by
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (mul_assoc _ _ _).symm
  have hframe : Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard rowIndex))
      * (shiftedAtom crux.design (selected.orderEmbOfFin hcard rowIndex)
          ⬝ᵥ shiftedAtom crux.design (selected.orderEmbOfFin hcard colIndex))
      * Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard colIndex))
      = (chartPointOfDesign crux.design).chart (selected.orderEmbOfFin hcard rowIndex)
          (selected.orderEmbOfFin hcard colIndex) := by
    rw [chartApplyDotProductScaledAtomRows,
      ← smulShiftedAtomLevelWeight crux (selected.orderEmbOfFin hcard rowIndex),
      ← smulShiftedAtomLevelWeight crux (selected.orderEmbOfFin hcard colIndex),
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hentry, Matrix.sub_apply, transposeMulShiftedAtomColumnMatrixApply,
    chartLevelBlockApply crux hcard, levelGap, Matrix.sub_apply]
  by_cases hdiag : rowIndex = colIndex
  · subst hdiag
    have hone : ((1 : Matrix (Fin 3) (Fin 3) ℝ)) rowIndex rowIndex = 1 := Matrix.one_apply_eq _
    have hsq : Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard rowIndex))
        * Real.sqrt (levelWeight crux (selected.orderEmbOfFin hcard rowIndex))
        = levelWeight crux (selected.orderEmbOfFin hcard rowIndex) :=
      Real.mul_self_sqrt hposRow.le
    rw [hone, Matrix.diagonal_apply_eq, mul_sub, sub_mul, hframe]
    simp only [mul_one]
    rw [hsq]
  · have hone : ((1 : Matrix (Fin 3) (Fin 3) ℝ)) rowIndex colIndex = 0 :=
      Matrix.one_apply_ne hdiag
    have hne : selected.orderEmbOfFin hcard rowIndex ≠ selected.orderEmbOfFin hcard colIndex :=
      fun heq => hdiag ((selected.orderEmbOfFin hcard).injective heq)
    rw [hone, sub_zero, hframe, Matrix.diagonal_apply_ne _ hne, sub_zero]

/-- Positive semidefiniteness under a diagonal congruence. -/
private theorem posSemidefDiagonalCongruence {scale : Fin 3 → ℝ}
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hform : form.PosSemidef) :
    (Matrix.diagonal scale * form * Matrix.diagonal scale).PosSemidef := by
  have hdiagT : (Matrix.diagonal scale)ᵀ = Matrix.diagonal scale := Matrix.diagonal_transpose scale
  have hquad : ∀ vec : Fin 3 → ℝ,
      vec ⬝ᵥ ((Matrix.diagonal scale * form * Matrix.diagonal scale) *ᵥ vec)
        = (Matrix.diagonal scale *ᵥ vec) ⬝ᵥ (form *ᵥ (Matrix.diagonal scale *ᵥ vec)) := by
    intro vec
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm vec (Matrix.diagonal scale *ᵥ (form *ᵥ (Matrix.diagonal scale *ᵥ vec)))]
    rw [← hdiagT, dotProduct_mulVec_transpose, dotProduct_comm, hdiagT]
  have hformT : formᵀ = form := by
    ext rowIndex colIndex
    have hentry := congrFun (congrFun hform.isHermitian rowIndex) colIndex
    simpa [Matrix.conjTranspose_apply, star_trivial] using hentry
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq ?_, fun vec => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hdiagT, hformT, ← Matrix.mul_assoc]
  · rw [star_trivial, hquad vec]
    have hbase := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hform).2
      (Matrix.diagonal scale *ᵥ vec)
    rwa [star_trivial] at hbase

/-- **THE CONVERSE OF THE SHIFTED DICTIONARY.**  If the shifted block of a triple dominates the
identity then the level block of that triple is positive semidefinite.  The shifted atoms of a
triple are the columns of a SQUARE matrix, so the shipped square transfer applies. -/
theorem posSemidef_chartLevelBlock_of_shiftedBlockSum (crux : SixThreeCrux)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    (hdominates : (shiftedBlockSum crux.design selected - 1).PosSemidef) :
    (chartLevelBlock (chartPointOfDesign crux.design) selected hcard).PosSemidef := by
  have hflip : ((shiftedAtomColumnMatrix crux.design hcard)ᵀ
      * shiftedAtomColumnMatrix crux.design hcard - 1).PosSemidef := by
    refine (posSemidef_transpose_mul_sub_one_comm
      (shiftedAtomColumnMatrix crux.design hcard)).mpr ?_
    rwa [shiftedAtomColumnMatrixMulTranspose]
  rw [chartLevelBlockCongruence crux hcard]
  exact posSemidefDiagonalCongruence hflip

/-- **BLOCK DOMINATION FORCES MEMBERSHIP.**  A triple whose shifted block dominates the identity
lies in the argmax family. -/
theorem SixThreeCrux.mem_chartArgmaxFamily_of_shiftedBlockSum (crux : SixThreeCrux)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    (hdominates : (shiftedBlockSum crux.design selected - 1).PosSemidef) :
    selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) :=
  (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily _ hcard).mp
    (posSemidef_chartLevelBlock_of_shiftedBlockSum crux hcard hdominates)

/-- **THE INACTIVE LAW.**  At a crux a triple outside the argmax family fails the shifted block
domination: `Σ_{c ∈ S} ã_c ã_cᵀ ⪰ 1` is FALSE at every one of the fourteen inactive triples of a
count-six crux. -/
theorem SixThreeCrux.not_posSemidef_shiftedBlockSum_sub_one_of_notMem (crux : SixThreeCrux)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    (hnot : selected ∉ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ¬ (shiftedBlockSum crux.design selected - 1).PosSemidef := fun hdominates =>
  hnot (crux.mem_chartArgmaxFamily_of_shiftedBlockSum hcard hdominates)

/-! ## 4. The pair mechanism and the determinant -/

/-- **THE DIAGONAL OF THE LEVEL GAP IS STRICTLY POSITIVE.**  `P_cc - w_c = t_c (ℓ_c - 1) - v`,
positive because every leverage exceeds one and the level is negative.  So the trace half of the
block criterion carries no information about which triples are active. -/
theorem SixThreeCrux.levelGap_diag_pos (crux : SixThreeCrux) (atomIndex : Fin 6) :
    0 < levelGap crux atomIndex atomIndex := by
  have hchart : (chartPointOfDesign crux.design).chart atomIndex atomIndex
      = crux.design.weight atomIndex * leverageOf (crux.design.atom atomIndex) :=
    projectionOfDesign_diagonal crux.design atomIndex
  have hheavy := crux.isAllHeavy atomIndex
  have hweight := crux.design.weight_pos atomIndex
  have hvalue := crux.hasNegativeChartValue
  have hweightEq : (chartPointOfDesign crux.design).weight atomIndex
      = crux.design.weight atomIndex := rfl
  rw [levelGap, Matrix.sub_apply, Matrix.diagonal_apply_eq, levelWeight, hchart, hweightEq]
  nlinarith [hheavy, hweight, hvalue]

/-- **THE LEVEL GAP IS POSITIVE SEMIDEFINITE ON AN ACTIVE TRIPLE.**  Membership in the argmax
family is exactly domination at the level, and that is the quadratic form of the level gap on
the probes supported in the triple. -/
theorem SixThreeCrux.levelGap_form_nonneg_of_mem_argmax (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (probe : Fin 6 → ℝ) (hsupport : ∀ atomIndex, atomIndex ∉ triple → probe atomIndex = 0) :
    0 ≤ probe ⬝ᵥ (levelGap crux *ᵥ probe) := by
  refine (chartBlockDominatesAtValue_iff_levelGap_nonneg crux).mp ?_ probe hsupport
  refine chartBlockDominatesAtValue_of_le_chartBlockValue _ hcard ?_
  exact ((mem_chartArgmaxFamily_iff _ triple).mp hmem).2

/-- **THE PAIR MINOR OF AN ACTIVE TRIPLE.**  Two atoms of a triple at the level carry a
nonnegative pair minor of the level gap. -/
theorem SixThreeCrux.levelGap_pairMinor_nonneg_of_mem_argmax (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {first second : Fin 6} (hne : first ≠ second) (hfirst : first ∈ triple)
    (hsecond : second ∈ triple) :
    0 ≤ levelGap crux first first * levelGap crux second second
      - levelGap crux first second ^ 2 := by
  obtain ⟨firstIndex, hfirstIndex⟩ := existsIndexOfMem hcard hfirst
  obtain ⟨secondIndex, hsecondIndex⟩ := existsIndexOfMem hcard hsecond
  have hindexNe : firstIndex ≠ secondIndex := by
    intro heq
    exact hne (by rw [← hfirstIndex, ← hsecondIndex, heq])
  have hblock : (chartLevelBlock (chartPointOfDesign crux.design) triple hcard).PosSemidef :=
    (posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily _ hcard).mpr hmem
  have hdiag : 0 < chartLevelBlock (chartPointOfDesign crux.design) triple hcard
      firstIndex firstIndex := by
    rw [chartLevelBlockApply crux hcard, hfirstIndex]
    exact crux.levelGap_diag_pos first
  have hminor := pairMinorNonnegOfPosSemidefThree hblock hindexNe hdiag
  rw [chartLevelBlockApply crux hcard, chartLevelBlockApply crux hcard,
    chartLevelBlockApply crux hcard, hfirstIndex, hsecondIndex] at hminor
  exact hminor

/-- **THE DETERMINANT LAW AT A SHARED PAIR.**  A triple that shares two atoms with a triple of
the argmax family, and that is itself outside the family, has a NONPOSITIVE level block
determinant.  This is the single scalar functional: it vanishes on the argmax family and it is
at most zero at every triple the mechanism reaches. -/
theorem SixThreeCrux.det_chartLevelBlock_nonpos_of_sharedPair (crux : SixThreeCrux)
    {selected triple : Finset (Fin 6)} (hcard : selected.card = 3) (htripleCard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {first second : Fin 6} (hne : first ≠ second)
    (hfirstSelected : first ∈ selected) (hsecondSelected : second ∈ selected)
    (hfirstTriple : first ∈ triple) (hsecondTriple : second ∈ triple)
    (hnot : selected ∉ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (chartLevelBlock (chartPointOfDesign crux.design) selected hcard).det ≤ 0 := by
  obtain ⟨firstIndex, hfirstIndex⟩ := existsIndexOfMem hcard hfirstSelected
  obtain ⟨secondIndex, hsecondIndex⟩ := existsIndexOfMem hcard hsecondSelected
  have hindexNe : firstIndex ≠ secondIndex := by
    intro heq
    exact hne (by rw [← hfirstIndex, ← hsecondIndex, heq])
  have hdiag : 0 < chartLevelBlock (chartPointOfDesign crux.design) selected hcard
      firstIndex firstIndex := by
    rw [chartLevelBlockApply crux hcard, hfirstIndex]
    exact crux.levelGap_diag_pos first
  have hpair : 0 ≤ chartLevelBlock (chartPointOfDesign crux.design) selected hcard
        firstIndex firstIndex
      * chartLevelBlock (chartPointOfDesign crux.design) selected hcard secondIndex secondIndex
      - chartLevelBlock (chartPointOfDesign crux.design) selected hcard
        firstIndex secondIndex ^ 2 := by
    rw [chartLevelBlockApply crux hcard, chartLevelBlockApply crux hcard,
      chartLevelBlockApply crux hcard, hfirstIndex, hsecondIndex]
    exact crux.levelGap_pairMinor_nonneg_of_mem_argmax htripleCard hmem hne hfirstTriple
      hsecondTriple
  refine det_three_nonpos_of_indexPair
    (chartLevelBlock_transpose _ selected hcard) hindexNe hdiag hpair ?_
  intro hpsd
  exact hnot ((posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily _ hcard).mp hpsd)

/-- **THE STRICT DETERMINANT LAW.**  With a strictly positive pair minor at the shared pair the
determinant of an inactive triple is strictly negative. -/
theorem SixThreeCrux.det_chartLevelBlock_neg_of_sharedPair (crux : SixThreeCrux)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    {first second : Fin 6} (hne : first ≠ second)
    (hfirstSelected : first ∈ selected) (hsecondSelected : second ∈ selected)
    (hpairPos : 0 < levelGap crux first first * levelGap crux second second
      - levelGap crux first second ^ 2)
    (hnot : selected ∉ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (chartLevelBlock (chartPointOfDesign crux.design) selected hcard).det < 0 := by
  obtain ⟨firstIndex, hfirstIndex⟩ := existsIndexOfMem hcard hfirstSelected
  obtain ⟨secondIndex, hsecondIndex⟩ := existsIndexOfMem hcard hsecondSelected
  have hindexNe : firstIndex ≠ secondIndex := by
    intro heq
    exact hne (by rw [← hfirstIndex, ← hsecondIndex, heq])
  have hdiag : 0 < chartLevelBlock (chartPointOfDesign crux.design) selected hcard
      firstIndex firstIndex := by
    rw [chartLevelBlockApply crux hcard, hfirstIndex]
    exact crux.levelGap_diag_pos first
  have hpair : 0 < chartLevelBlock (chartPointOfDesign crux.design) selected hcard
        firstIndex firstIndex
      * chartLevelBlock (chartPointOfDesign crux.design) selected hcard secondIndex secondIndex
      - chartLevelBlock (chartPointOfDesign crux.design) selected hcard
        firstIndex secondIndex ^ 2 := by
    rw [chartLevelBlockApply crux hcard, chartLevelBlockApply crux hcard,
      chartLevelBlockApply crux hcard, hfirstIndex, hsecondIndex]
    exact hpairPos
  by_contra hcontra
  refine hnot ((posSemidef_chartLevelBlock_iff_mem_chartArgmaxFamily _ hcard).mp ?_)
  exact posSemidef_three_of_det_nonneg_of_indexPair
    (chartLevelBlock_transpose _ selected hcard) hindexNe hdiag hpair (not_lt.mp hcontra)

/-! ## 5. The share row of an active triple, read at another triple -/

/-- **THE SHARE ENTRY** `R[T,c] = (P y_T)_c² / w_c`, the square of the pairing of the shifted
atom `ã_c` with the range tight vector of `T`. -/
noncomputable def levelShareEntry (crux : SixThreeCrux) (tightVec : Fin 6 → ℝ)
    (atomIndex : Fin 6) : ℝ :=
  ((chartPointOfDesign crux.design).chart *ᵥ tightVec) atomIndex ^ 2 / levelWeight crux atomIndex

/-- The pairing of a shifted atom with a range vector, squared, IS the share entry. -/
private theorem sqDotProductShiftedAtomRange (crux : SixThreeCrux) (tightVec : Fin 6 → ℝ)
    (atomIndex : Fin 6) :
    (shiftedAtom crux.design atomIndex ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec)) ^ 2
      = levelShareEntry crux tightVec atomIndex := by
  have hpos : (0 : ℝ) < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design) := levelWeight_pos crux atomIndex
  have hrow := chart_mulVec_eq_row_dotProduct crux.design tightVec atomIndex
  have hsq : (Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)))⁻¹ ^ 2
      = ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hpos.le]
  rw [dotProduct_shiftedAtom, ← hrow, mul_pow, levelShareEntry, div_eq_inv_mul]
  simp only [levelWeight]
  rw [hsq]

/-- **THE SHARE ROW IDENTITY.**  The shifted block gap of a triple, read at the range vector of
another triple, is the share row of that triple summed over the atoms of the first, minus the
squared length of the range vector. -/
theorem SixThreeCrux.dotProduct_shiftedBlockGap_rangeTight_eq (crux : SixThreeCrux)
    (tightVec : Fin 6 → ℝ) (selected : Finset (Fin 6)) :
    ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec)
        ⬝ᵥ ((shiftedBlockSum crux.design selected - 1)
          *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec))
      = (∑ atomIndex ∈ selected, levelShareEntry crux tightVec atomIndex)
        - ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec) := by
  classical
  have hblock : ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec)
        ⬝ᵥ (shiftedBlockSum crux.design selected
          *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec))
      = ∑ atomIndex ∈ selected, levelShareEntry crux tightVec atomIndex := by
    rw [shiftedBlockSum, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [atomMatrix, vecMulVec_self_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec)
        (shiftedAtom crux.design atomIndex), ← sq]
    exact sqDotProductShiftedAtomRange crux tightVec atomIndex
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hblock]

/-- **THE OWN SHARE ROW SUMS TO THE SQUARED LENGTH.**  At an active triple the kernel identity
of the shifted block makes the share row sum on its own atoms equal to `|a_T|²`. -/
theorem SixThreeCrux.sum_levelShareEntry_eq_normSq_rangeTight (crux : SixThreeCrux)
    {family : Finset (Finset (Fin 6))} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) :
    ∑ atomIndex ∈ triple, levelShareEntry crux (tightDir triple) atomIndex
      = ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) := by
  have hkernel := shiftedBlockSum_mulVec_rangeTight (design := crux.design) (family := family)
    (tightDir := tightDir) htight (fun atomIndex => levelWeight_pos crux atomIndex) hmem
  have hidentity := crux.dotProduct_shiftedBlockGap_rangeTight_eq (tightDir triple) triple
  rw [Matrix.sub_mulVec, dotProduct_sub, hkernel, Matrix.one_mulVec, sub_self] at hidentity
  linarith [hidentity]

/-- **THE SHARE ROW CERTIFICATE.**  A triple whose share row sum falls below the squared length
of the range vector fails the shifted block domination.  Measured: this fires at 192 of the 451
triple slots strictly below the level over the 88 stationary data. -/
theorem SixThreeCrux.not_posSemidef_shiftedBlockSum_of_sum_levelShareEntry_lt
    (crux : SixThreeCrux) (tightVec : Fin 6 → ℝ) (selected : Finset (Fin 6))
    (hlt : (∑ atomIndex ∈ selected, levelShareEntry crux tightVec atomIndex)
      < ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec)) :
    ¬ (shiftedBlockSum crux.design selected - 1).PosSemidef := by
  intro hdominates
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdominates).2
    ((scaledAtomRows crux.design)ᵀ *ᵥ tightVec)
  rw [star_trivial, crux.dotProduct_shiftedBlockGap_rangeTight_eq tightVec selected] at hform
  linarith [hform]

/-! ## 6. The combinatorial reach of the pair mechanism -/

/-- **THE DEGREE BOUND OF A TRIPLE WITH NO SHARED PAIR.**  If a triple meets every member of a
family in at most one atom then the family degrees of its atoms total at most the size of the
family.  At a count-six crux this reads `Σ_{c ∈ S} d_c ≤ 6` against `Σ_c d_c = 18`. -/
theorem sum_card_filter_mem_le_card_of_card_inter_le_one {family : Finset (Finset (Fin 6))}
    {selected : Finset (Fin 6)}
    (hshare : ∀ triple ∈ family, (selected ∩ triple).card ≤ 1) :
    ∑ atomIndex ∈ selected, (family.filter fun triple => atomIndex ∈ triple).card
      ≤ family.card := by
  classical
  have hswap : ∑ atomIndex ∈ selected, (family.filter fun triple => atomIndex ∈ triple).card
      = ∑ triple ∈ family, (selected.filter fun atomIndex => atomIndex ∈ triple).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ triple ∈ family, (selected.filter fun atomIndex => atomIndex ∈ triple).card
      ≤ ∑ _triple ∈ family, 1 := by
        refine Finset.sum_le_sum fun triple hmem => ?_
        have hinter : (selected.filter fun atomIndex => atomIndex ∈ triple)
            = selected ∩ triple := by
          ext atomIndex
          simp only [Finset.mem_filter, Finset.mem_inter]
        rw [hinter]
        exact hshare triple hmem
    _ = family.card := by simp

/-- **THE SHARED-PAIR COVER.**  At every count-six crux every triple shares two atoms with some
member of the argmax family.  Enumeration over the 33480 families that survive the landed
count-six laws: 31920 of them satisfy this for all twenty triples and the other 1560 fail it at
exactly ONE triple, so the statement holds at 686040 of 687600 (family, triple) slots.  It holds
at every triple below the level of every one of the 88 stationary data. -/
def SharedPairCoverSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
    ∀ selected : Finset (Fin 6), selected.card = 3 →
      ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        2 ≤ (selected ∩ triple).card

/-- **THE DETERMINANT LAW FROM THE COVER.**  Under the shared-pair cover every inactive triple
of a count-six crux has a nonpositive level block determinant.  With the trace half automatic
and the second invariant not the failing one, this is the single scalar reading of the fourteen
inactive triples. -/
theorem det_chartLevelBlock_nonpos_of_sharedPairCover (hcover : SharedPairCoverSixThree)
    (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    (hnot : selected ∉ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (chartLevelBlock (chartPointOfDesign crux.design) selected hcard).det ≤ 0 := by
  obtain ⟨triple, hmem, htwo⟩ := hcover crux hsix selected hcard
  obtain ⟨first, hfirst, second, hsecond, hne⟩ := Finset.one_lt_card.mp htwo
  rw [Finset.mem_inter] at hfirst hsecond
  exact crux.det_chartLevelBlock_nonpos_of_sharedPair hcard
    ((mem_chartArgmaxFamily_iff _ triple).mp hmem).1 hmem hne hfirst.1 hsecond.1 hfirst.2
    hsecond.2 hnot

end Gtz
