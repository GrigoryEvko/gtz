/-
# The double-plane family: the real counterpart of the trine

The complex counterexample of the `(6,3)` problem at uniform weight is the TRINE.  It is a
Hermitian rank-three projector on `C^6` with every share `1/2`, every real part
`Re(P_ab P_bc P_ca)` zero, and every gap determinant negative.  Over `R` the same
hypotheses collapse.  This module is the collapse, and the reason is one Ramsey number.

## What is here

* §1 **The shifted triple determinant.**  `Gtz.shiftedTripleDet` is the determinant of
  `S_C - shift` written in the three leverages and the three pairings.  At `shift = 1` it is
  the shipped `Gtz.tripleGapDet`, at `shift = 0` it decides coplanarity, and at `shift = 3`
  it reads the triangle product of an equal-share triple.  One lemma,
  `Gtz.det_subsetSum_triple_sub_smul_one`, covers all three.

* §2 **Two complementary coplanar triples.**  At ANY weight the kernel of one block and the
  kernel of the complementary block are ORTHOGONAL
  (`Gtz.exists_orthogonal_normals_of_complementary_coplanar`).  The reason is that the two
  blocks add to a multiple of the identity, so the kernel of one is an eigenvector of the
  other at the top level, and a symmetric matrix separates two levels.  At the uniform
  weight the gap determinant of such a triple is a LINE in its leverage sum,
  `Gtz.tripleGapDet_of_complementary_coplanar`:

      `det(S_C - 1) = 35 - 5 * (l_x + l_y + l_z)` .

  At equal shares the leverage sum is `9` and the value is `-10`, which is `216` times
  `-5/108`.  The tree carried the hypothesis (`Gtz.exists_dominating_of_twoPlanes`) and one
  coplanar triple (`Gtz.not_dominates_of_coplanar`), never this pair of conclusions.

* §3 **The self-mirror difference.**  The gap determinant of a subset minus that of its
  complement is a polynomial in the subset's own block
  (`Gtz.det_subsetSum_sub_one_sub_compl`).  The tree carried the two one-sided determinants
  `Gtz.det_add_third_smul_one` and `Gtz.det_third_smul_one_sub`, and their SUM
  (`Gtz.det_sub_sixth_add_det_fiveSixths_sub`).  It never carried the difference.  At equal
  shares the difference is four times the triangle product, so a triple agrees with its
  complement exactly when its triangle product vanishes.

* §4 **The Ramsey theorem.**  A vanishing product of three REAL numbers has a zero factor,
  so the graph of nonzero pairings of a triangle-product-free design is triangle free.  By
  `R(3,3) = 6`, landed as `Gtz.exists_monochromaticTriple_of_pairPredicate`, the graph of
  zero pairings carries a triangle.  At equal shares that triangle is an orthogonal triple
  of leverage-three atoms, so its subset sum is `3` and its complement's subset sum is `3`
  as well.  Both triples dominate with Loewner margin two, the cross block is three times an
  ORTHOGONAL matrix, and every gap determinant is at most `8`.

* §5 **The exact real counterpart**, `Gtz.doublePlaneDesign`.  Six atoms, uniform weight,
  every share `1/2`, every triangle product zero, seven vanishing pairings, one
  complementary coplanar pair at `-10` and two orthonormal triples at `+8`.  It is the real
  object that belongs beside the trine in a calibration table, and the tree had no design
  with these numbers.

* §6 **The closure lemma.**  Three plane unit vectors of sum `(1,0)` are `(1,0)` together
  with an antipodal pair (`Gtz.axis_and_antipodal_of_unit_sum`).  This is what forces the
  double-plane shape: the frame identity of a design whose two coplanar triples meet in a
  line reduces, in each plane, to exactly that condition on the doubled angles.

* §7 **The share isolation law, and the self-mirror corollary.**  Sum the level-three
  determinant over the ten triples that contain one atom and everything cancels except that
  atom's leverage defect (`Gtz.sum_shiftedTripleDet_three_base`):

      `sum over the ten triples through the label 0  =  -18 (l_0 - 3)` .

  The only inputs are the frame relations `sum_e g_ce g_ed = 6 g_cd` and the leverage total
  `18`, and the cofactors are explicit.  With the difference identity of §3 the law gives the
  full self-mirror corollary, `Gtz.isEqualShare_of_selfMirror`: a uniform `(6,3)` design whose
  every subset has the gap determinant of its complement has EVERY SHARE ONE HALF.  Then §3
  makes every triangle product vanish and §4 classifies it
  (`Gtz.exists_complementary_dominators_of_selfMirror`).

## What is NOT here, and why

The DOMINATION half of §4 is not new.  `Gtz.exists_dominating_triple_of_isEqualShare`
already proves that EVERY real equal-share `(6,3)` design has a dominating triple, with no
triangle-product hypothesis.  What §4 adds is the classification: the normal form, the exact
value `8` of the maximum, and the identification of the two dominators.
-/
import Mathlib
import Gtz.Wave.SignFreeTripleGate
import Gtz.Design.DominationGates
import Gtz.Quantitative.MirrorLaw
import Gtz.Quantitative.HollowInvolution
import Gtz.Quantitative.ExpectedCharPolynomial
import Gtz.Reduction.PolarGapDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. The shifted triple determinant -/

/-- **THE SHIFTED TRIPLE DETERMINANT.**  The determinant of `S_C - shift` at a triple,
written in the three leverages and the three pairings.  At `shift = 1` this is the shipped
`Gtz.tripleGapDet`. -/
noncomputable def shiftedTripleDet (shift : ℝ) (a b c : Fin 3 → ℝ) : ℝ :=
  (leverageOf a - shift) * (leverageOf b - shift) * (leverageOf c - shift)
    - (leverageOf a - shift) * (b ⬝ᵥ c) ^ 2
    - (leverageOf b - shift) * (a ⬝ᵥ c) ^ 2
    - (leverageOf c - shift) * (a ⬝ᵥ b) ^ 2
    + 2 * (a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c)

/-- At the unit shift the shifted determinant is the gap determinant. -/
theorem shiftedTripleDet_one (a b c : Fin 3 → ℝ) :
    shiftedTripleDet 1 a b c = tripleGapDet a b c := by
  rw [shiftedTripleDet, tripleGapDet]

/-- **THE DETERMINANT OF THE SHIFTED SUBSET SUM.**  At a card-three selection of a rank-three
design the determinant of `S_C - shift` is the shifted triple determinant.  No weight
hypothesis, no domination, every shift at once. -/
theorem det_subsetSum_triple_sub_smul_one (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (shift : ℝ) :
    (subsetSum D ({x, y, z} : Finset (Fin m)) - shift • 1).det
      = shiftedTripleDet shift (D.atom x) (D.atom y) (D.atom z) := by
  have hsum : subsetSum D ({x, y, z} : Finset (Fin m))
      = atomMatrix (D.atom x) + (atomMatrix (D.atom y) + atomMatrix (D.atom z)) :=
    sum_triple_eq hxy hxz hyz fun c => atomMatrix (D.atom c)
  rw [hsum, shiftedTripleDet, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    atomMatrix, Matrix.vecMulVec_apply, leverageOf, dotProduct, Fin.sum_univ_three,
    Fin.reduceEq, reduceIte, smul_eq_mul, mul_one, mul_zero]
  ring

/-- The gap determinant of a triple is the determinant of its gap matrix. -/
theorem det_subsetSum_triple_sub_one (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (subsetSum D ({x, y, z} : Finset (Fin m)) - 1).det
      = tripleGapDet (D.atom x) (D.atom y) (D.atom z) := by
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 : ℝ) • 1 := (one_smul ℝ _).symm
  rw [hone, det_subsetSum_triple_sub_smul_one D hxy hxz hyz, shiftedTripleDet_one]

/-- **THE COPLANAR READING.**  A triple is coplanar exactly when its shifted determinant at
shift zero vanishes. -/
theorem det_subsetSum_of_triple (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (subsetSum D ({x, y, z} : Finset (Fin m))).det
      = shiftedTripleDet 0 (D.atom x) (D.atom y) (D.atom z) := by
  have hzero : subsetSum D ({x, y, z} : Finset (Fin m))
      = subsetSum D ({x, y, z} : Finset (Fin m)) - (0 : ℝ) • 1 := by
    rw [zero_smul, sub_zero]
  rw [hzero, det_subsetSum_triple_sub_smul_one D hxy hxz hyz]

/-- **THE TRIANGLE READING.**  At three atoms of leverage three the shifted determinant at
shift three is twice the triangle product, and every leverage term drops out. -/
theorem shiftedTripleDet_three_of_leverage_eq_three {a b c : Fin 3 → ℝ}
    (ha : leverageOf a = 3) (hb : leverageOf b = 3) (hc : leverageOf c = 3) :
    shiftedTripleDet 3 a b c = 2 * ((a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c)) := by
  rw [shiftedTripleDet, ha, hb, hc]
  ring

/-- **THE GAP DETERMINANT AT EQUAL SHARES.**  At three atoms of leverage three the gap
determinant is `8` less twice the squared pairings plus twice the triangle product. -/
theorem tripleGapDet_of_leverage_eq_three {a b c : Fin 3 → ℝ}
    (ha : leverageOf a = 3) (hb : leverageOf b = 3) (hc : leverageOf c = 3) :
    tripleGapDet a b c
      = 8 - 2 * ((a ⬝ᵥ b) ^ 2 + (a ⬝ᵥ c) ^ 2 + (b ⬝ᵥ c) ^ 2)
        + 2 * ((a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c)) := by
  rw [tripleGapDet, ha, hb, hc]
  ring

/-! ## 2. Two complementary coplanar triples -/

/-- **THE CUBIC LAW, UNCONDITIONAL.**  For every real `3 x 3` matrix the determinant of
`S - 1` is a fixed linear combination of the trace, the determinant and the determinant at
level six.  The two coplanarity hypotheses kill the last two terms. -/
theorem det_sub_one_eq_trace_combination (S : Matrix (Fin 3) (Fin 3) ℝ) :
    (S - 1).det
      = 35 - 5 * Matrix.trace S + (5 / 6) * S.det + (1 / 6) * (S - (6 : ℝ) • 1).det := by
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.reduceEq, reduceIte]
  ring

/-- The subset sum is symmetric. -/
theorem subsetSum_isSymm (D : WeightedDesign m 3) (C : Finset (Fin m)) :
    (subsetSum D C)ᵀ = subsetSum D C := by
  rw [subsetSum, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [atomMatrix]
    exact vecMulVec_self_transpose (D.atom c)

/-- **THE SEPARATION OF TWO LEVELS.**  A symmetric matrix with a kernel vector and an
eigenvector at a nonzero level has the two vectors orthogonal.  This is the only place the
symmetry of the block is consumed. -/
theorem dotProduct_eq_zero_of_mulVec_eq_zero_of_mulVec_eq_smul
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : Sᵀ = S) {level : ℝ} (hlevel : level ≠ 0)
    {lowVec highVec : Fin 3 → ℝ} (hlow : S *ᵥ lowVec = 0)
    (hhigh : S *ᵥ highVec = level • highVec) :
    lowVec ⬝ᵥ highVec = 0 := by
  have hmove : lowVec ⬝ᵥ (S *ᵥ highVec) = (lowVec ᵥ* S) ⬝ᵥ highVec :=
    Matrix.dotProduct_mulVec lowVec S highVec
  have hvecMul : lowVec ᵥ* S = S *ᵥ lowVec := by
    rw [← Matrix.mulVec_transpose, hsymm]
  rw [hvecMul, hlow, zero_dotProduct] at hmove
  rw [hhigh, dotProduct_smul, smul_eq_mul] at hmove
  exact (mul_eq_zero.mp hmove).resolve_left hlevel

/-- **THE TWO NORMALS ARE ORTHOGONAL, AT ANY WEIGHT.**  If a subset and its complement are
both singular blocks of a uniform `(6,3)` design, then a kernel vector of the first and a
kernel vector of the second are orthogonal.  Geometrically: two complementary coplanar
triples have perpendicular planes. -/
theorem exists_orthogonal_normals_of_complementary_coplanar (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) (C : Finset (Fin 6))
    (hcop : (subsetSum D C).det = 0) (hcopCompl : (subsetSum D Cᶜ).det = 0) :
    ∃ lowVec highVec : Fin 3 → ℝ, lowVec ≠ 0 ∧ highVec ≠ 0 ∧
      subsetSum D C *ᵥ lowVec = 0 ∧ subsetSum D Cᶜ *ᵥ highVec = 0 ∧ lowVec ⬝ᵥ highVec = 0 := by
  obtain ⟨lowVec, hlowNe, hlow⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hcop
  obtain ⟨highVec, hhighNe, hhigh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hcopCompl
  refine ⟨lowVec, highVec, hlowNe, hhighNe, hlow, hhigh, ?_⟩
  have hsplit : subsetSum D C + subsetSum D Cᶜ = ((6 : ℝ)⁻¹)⁻¹ • 1 :=
    subsetSum_add_subsetSum_compl_of_uniformWeight D huniform C
  rw [inv_inv] at hsplit
  have hcompl : subsetSum D Cᶜ = (6 : ℝ) • 1 - subsetSum D C := eq_sub_of_add_eq' hsplit
  have hhighEig : subsetSum D C *ᵥ highVec = (6 : ℝ) • highVec := by
    have hzero : ((6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - subsetSum D C) *ᵥ highVec = 0 := by
      rw [← hcompl]; exact hhigh
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzero
    exact hzero.symm
  exact dotProduct_eq_zero_of_mulVec_eq_zero_of_mulVec_eq_smul (subsetSum_isSymm D C)
    (by norm_num) hlow hhighEig

/-- **THE GAP DETERMINANT OF A COMPLEMENTARY COPLANAR TRIPLE IS A LINE IN ITS LEVERAGE SUM.**
At the uniform weight of a `(6,3)` design, if a triple and its complementary triple are both
coplanar then

    `tripleGapDet = 35 - 5 * (l_x + l_y + l_z)` .

No spectral theorem: the two coplanarity hypotheses pin two coefficients of the
characteristic cubic, and the third is the trace. -/
theorem tripleGapDet_of_complementary_coplanar (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcop : (subsetSum D ({x, y, z} : Finset (Fin 6))).det = 0)
    (hcopCompl : (subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ).det = 0) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom z)
      = 35 - 5 * (leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z)) := by
  set C : Finset (Fin 6) := ({x, y, z} : Finset (Fin 6)) with hC
  have hsplit : subsetSum D C + subsetSum D Cᶜ = ((6 : ℝ)⁻¹)⁻¹ • 1 :=
    subsetSum_add_subsetSum_compl_of_uniformWeight D huniform C
  rw [inv_inv] at hsplit
  have hcompl : subsetSum D C - (6 : ℝ) • 1 = -subsetSum D Cᶜ := by
    rw [← hsplit]; abel
  have htop : (subsetSum D C - (6 : ℝ) • 1).det = 0 := by
    rw [hcompl, Matrix.det_neg, hcopCompl, Fintype.card_fin]
    ring
  have htrace : Matrix.trace (subsetSum D C)
      = leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) := by
    rw [trace_subsetSum, hC, sum_triple_eq hxy hxz hyz fun c => leverageOf (D.atom c)]
    ring
  have hmain := det_sub_one_eq_trace_combination (subsetSum D C)
  rw [hcop, htop, htrace] at hmain
  rw [← det_subsetSum_triple_sub_one D hxy hxz hyz, ← hC, hmain]
  ring

/-- **THE EQUAL-SHARE VALUE.**  A complementary coplanar pair of an equal-share `(6,3)`
design has gap determinant exactly `-10`, that is `216` times `-5/108`.  The trine also
carries two blocks at `-5/108`, and this is the only place the two objects agree. -/
theorem tripleGapDet_of_complementary_coplanar_of_isEqualShare (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcop : (subsetSum D ({x, y, z} : Finset (Fin 6))).det = 0)
    (hcopCompl : (subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ).det = 0) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom z) = -10 := by
  have huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹ := by
    intro atomIndex
    have := hequal.weight_eq atomIndex
    norm_num at this ⊢
    exact this
  have hlev : ∀ atomIndex : Fin 6, leverageOf (D.atom atomIndex) = 3 := by
    intro atomIndex
    have := hequal.leverage_eq atomIndex
    norm_num at this ⊢
    exact this
  rw [tripleGapDet_of_complementary_coplanar D huniform hxy hxz hyz hcop hcopCompl,
    hlev x, hlev y, hlev z]
  norm_num

/-! ## 3. The self-mirror difference -/

/-- **THE DIFFERENCE IDENTITY, UNCONDITIONAL.**  For every real `3 x 3` matrix

    `det(S - 1) + det(S - 5) = 8 (tr S - 9) + 2 det(S - 3)` .

The tree carried the two one-sided determinants at the shifts `1/3` and `-1/3`
(`Gtz.det_add_third_smul_one`, `Gtz.det_third_smul_one_sub`) and their SUM
(`Gtz.det_sub_sixth_add_det_fiveSixths_sub`).  This is the difference. -/
theorem det_sub_one_add_det_sub_five_smul_one (S : Matrix (Fin 3) (Fin 3) ℝ) :
    (S - 1).det + (S - (5 : ℝ) • 1).det
      = 8 * (Matrix.trace S - 9) + 2 * (S - (3 : ℝ) • 1).det := by
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.reduceEq, reduceIte]
  ring

/-- **THE SELF-MIRROR DIFFERENCE AT THE DESIGN LEVEL.**  At the uniform weight of a `(6,3)`
design the gap determinant of ANY subset minus that of its complement is a polynomial in the
subset's own block: eight times the trace defect plus twice the determinant at level three.
The subset need not have three elements. -/
theorem det_subsetSum_sub_one_sub_compl (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) (C : Finset (Fin 6)) :
    (subsetSum D C - 1).det - (subsetSum D Cᶜ - 1).det
      = 8 * (Matrix.trace (subsetSum D C) - 9) + 2 * (subsetSum D C - (3 : ℝ) • 1).det := by
  have hsplit : subsetSum D C + subsetSum D Cᶜ = ((6 : ℝ)⁻¹)⁻¹ • 1 :=
    subsetSum_add_subsetSum_compl_of_uniformWeight D huniform C
  rw [inv_inv] at hsplit
  have hcompl : subsetSum D Cᶜ - 1 = -(subsetSum D C - (5 : ℝ) • 1) := by
    rw [eq_sub_of_add_eq' hsplit]; module
  rw [hcompl, Matrix.det_neg, Fintype.card_fin]
  have hmain := det_sub_one_add_det_sub_five_smul_one (subsetSum D C)
  nlinarith [hmain]

/-- **THE EQUAL-SHARE READING.**  At equal shares a triple's gap determinant minus its
complement's is FOUR TIMES ITS TRIANGLE PRODUCT.  The trace defect vanishes because every
leverage is three, and the determinant at level three is twice the triangle product. -/
theorem tripleGapDet_sub_compl_of_isEqualShare (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det
        - (subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ - 1).det
      = 4 * ((D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z) * (D.atom y ⬝ᵥ D.atom z)) := by
  have huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹ := by
    intro atomIndex
    have := hequal.weight_eq atomIndex
    norm_num at this ⊢
    exact this
  have hlev : ∀ atomIndex : Fin 6, leverageOf (D.atom atomIndex) = 3 := by
    intro atomIndex
    have := hequal.leverage_eq atomIndex
    norm_num at this ⊢
    exact this
  have htrace : Matrix.trace (subsetSum D ({x, y, z} : Finset (Fin 6))) = 9 := by
    rw [trace_subsetSum, sum_triple_eq hxy hxz hyz fun c => leverageOf (D.atom c),
      hlev x, hlev y, hlev z]
    norm_num
  have hthree : (subsetSum D ({x, y, z} : Finset (Fin 6)) - (3 : ℝ) • 1).det
      = 2 * ((D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z) * (D.atom y ⬝ᵥ D.atom z)) := by
    rw [det_subsetSum_triple_sub_smul_one D hxy hxz hyz,
      shiftedTripleDet_three_of_leverage_eq_three (hlev x) (hlev y) (hlev z)]
  rw [det_subsetSum_sub_one_sub_compl D huniform, htrace, hthree]
  ring

/-- **SELF-MIRROR IS TRIANGLE-PRODUCT-FREE, AT EQUAL SHARES.**  A triple of an equal-share
`(6,3)` design has the same gap determinant as its complement exactly when its triangle
product vanishes. -/
theorem det_eq_compl_iff_triangleProduct_eq_zero (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det
        = (subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ - 1).det
      ↔ (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z) * (D.atom y ⬝ᵥ D.atom z) = 0 := by
  have hdiff := tripleGapDet_sub_compl_of_isEqualShare D hequal hxy hxz hyz
  constructor
  · intro heq
    rw [heq, sub_self] at hdiff
    linarith [hdiff]
  · intro hzero
    rw [hzero, mul_zero] at hdiff
    linarith [hdiff]

/-! ## 4. The Ramsey theorem -/

/-- **THE TRIANGLE PRODUCT OF THREE ATOMS.**  The product of the three pairings of a triple.
Over `R` it vanishes exactly when one of the three pairings does. -/
def atomTriangleProduct (D : WeightedDesign m 3) (x y z : Fin m) : ℝ :=
  (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z) * (D.atom y ⬝ᵥ D.atom z)

/-- **THE RAMSEY STEP.**  A six-atom design all of whose triangle products vanish carries a
PAIRWISE ORTHOGONAL triple.  Over `R` a vanishing product has a zero factor, so the graph of
nonzero pairings is triangle free, and `R(3,3) = 6` hands back a triangle of the other
colour.  The size six is load-bearing: at five atoms the pentagon defeats the dichotomy.

Over `C` the same hypothesis gives NOTHING, because a vanishing REAL PART of a product of
three complex numbers forces no factor to vanish.  The trine has all fifteen pairings
nonzero. -/
theorem exists_pairwise_orthogonal_triple_of_triangleProduct_eq_zero (D : WeightedDesign 6 3)
    (hzero : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → atomTriangleProduct D x y z = 0) :
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      D.atom x ⬝ᵥ D.atom y = 0 ∧ D.atom x ⬝ᵥ D.atom z = 0 ∧ D.atom y ⬝ᵥ D.atom z = 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hbranch⟩ :=
    exists_monochromaticTriple_of_pairPredicate
      (fun i j : Fin 6 => D.atom i ⬝ᵥ D.atom j ≠ 0) (id : Fin 6 → Fin 6)
  simp only [id_eq] at hbranch
  rcases hbranch with ⟨hnexy, hnexz, hneyz⟩ | ⟨hzxy, hzxz, hzyz⟩
  · exact absurd (hzero x y z hxy hxz hyz)
      (by rw [atomTriangleProduct]; exact mul_ne_zero (mul_ne_zero hnexy hnexz) hneyz)
  · exact ⟨x, y, z, hxy, hxz, hyz, not_not.mp hzxy, not_not.mp hzxz, not_not.mp hzyz⟩

/-- A Gram matrix that is a positive multiple of the identity flips sides.  This is the one
place squareness of the column matrix at rank three is consumed. -/
theorem mul_transpose_eq_three_smul_one_of_transpose_mul
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hgram : Gᵀ * G = (3 : ℝ) • 1) :
    G * Gᵀ = (3 : ℝ) • 1 := by
  have hdet : G.det * G.det = 3 ^ 3 := by
    have hstep := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.smul_one_eq_diagonal,
      Matrix.det_diagonal] at hstep
    simpa [Fin.prod_univ_three] using hstep
  have hunit : IsUnit G.det := by
    refine isUnit_iff_ne_zero.mpr fun hzero => ?_
    rw [hzero] at hdet
    norm_num at hdet
  have hinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hunit
  have htrans : Gᵀ = (3 : ℝ) • G⁻¹ := by
    calc Gᵀ = Gᵀ * (G * G⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = Gᵀ * G * G⁻¹ := by rw [Matrix.mul_assoc]
      _ = ((3 : ℝ) • 1) * G⁻¹ := by rw [hgram]
      _ = (3 : ℝ) • G⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [htrans, Matrix.mul_smul, hinv]

/-- **AN ORTHOGONAL TRIPLE OF LEVERAGE-THREE ATOMS HAS SUBSET SUM THREE.**  The Gram of the
three atoms is `3`, and at rank three the column matrix is square, so the subset sum is `3`
as well. -/
theorem subsetSum_eq_three_smul_one_of_orthogonal_triple (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlz : leverageOf (D.atom z) = 3)
    (hpxy : D.atom x ⬝ᵥ D.atom y = 0) (hpxz : D.atom x ⬝ᵥ D.atom z = 0)
    (hpyz : D.atom y ⬝ᵥ D.atom z = 0) :
    subsetSum D ({x, y, z} : Finset (Fin m)) = (3 : ℝ) • 1 := by
  have hgram : (columnMatrix (D.atom x) (D.atom y) (D.atom z))ᵀ
      * columnMatrix (D.atom x) (D.atom y) (D.atom z) = (3 : ℝ) • 1 := by
    rw [← tripleGram]
    have hyx : D.atom y ⬝ᵥ D.atom x = 0 := by rw [dotProduct_comm]; exact hpxy
    have hzx : D.atom z ⬝ᵥ D.atom x = 0 := by rw [dotProduct_comm]; exact hpxz
    have hzy : D.atom z ⬝ᵥ D.atom y = 0 := by rw [dotProduct_comm]; exact hpyz
    have hxx : D.atom x ⬝ᵥ D.atom x = 3 := by rw [← leverageOf_eq_dotProduct]; exact hlx
    have hyy : D.atom y ⬝ᵥ D.atom y = 3 := by rw [← leverageOf_eq_dotProduct]; exact hly
    have hzz : D.atom z ⬝ᵥ D.atom z = 3 := by rw [← leverageOf_eq_dotProduct]; exact hlz
    rw [Matrix.eta_fin_three (tripleGram (D.atom x) (D.atom y) (D.atom z))]
    simp only [tripleGram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, hxx, hyy, hzz, hpxy, hpxz, hpyz, hyx, hzx, hzy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [subsetSum_triple_eq_mul_transpose D x y z hxy hxz hyz]
  exact mul_transpose_eq_three_smul_one_of_transpose_mul hgram

/-- **AN ORTHOGONAL TRIPLE DOMINATES, WITH LOEWNER MARGIN TWO.** -/
theorem dominates_of_orthogonal_triple (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlz : leverageOf (D.atom z) = 3)
    (hpxy : D.atom x ⬝ᵥ D.atom y = 0) (hpxz : D.atom x ⬝ᵥ D.atom z = 0)
    (hpyz : D.atom y ⬝ᵥ D.atom z = 0) :
    Dominates D ({x, y, z} : Finset (Fin m)) := by
  have hsum := subsetSum_eq_three_smul_one_of_orthogonal_triple D hxy hxz hyz hlx hly hlz
    hpxy hpxz hpyz
  have hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1
      = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hsum]; module
  rw [Dominates, hgap]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num)

/-- **THE COMPLEMENT OF AN ORTHOGONAL TRIPLE IS AN ORTHOGONAL TRIPLE.**  At the uniform
weight of a `(6,3)` design the two subset sums add to `6`, so if one is `3` so is the other.
This is the mirror step of the classification, and it needs no spectral theorem. -/
theorem subsetSum_compl_eq_three_smul_one_of_orthogonal_triple (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlz : leverageOf (D.atom z) = 3)
    (hpxy : D.atom x ⬝ᵥ D.atom y = 0) (hpxz : D.atom x ⬝ᵥ D.atom z = 0)
    (hpyz : D.atom y ⬝ᵥ D.atom z = 0) :
    subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ = (3 : ℝ) • 1 := by
  have hsum := subsetSum_eq_three_smul_one_of_orthogonal_triple D hxy hxz hyz hlx hly hlz
    hpxy hpxz hpyz
  have hsplit : subsetSum D ({x, y, z} : Finset (Fin 6))
      + subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ = ((6 : ℝ)⁻¹)⁻¹ • 1 :=
    subsetSum_add_subsetSum_compl_of_uniformWeight D huniform _
  rw [inv_inv, hsum] at hsplit
  rw [eq_sub_of_add_eq' hsplit]
  module

/-- **THE COMPLEMENT DOMINATES TOO.** -/
theorem dominates_compl_of_orthogonal_triple (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlz : leverageOf (D.atom z) = 3)
    (hpxy : D.atom x ⬝ᵥ D.atom y = 0) (hpxz : D.atom x ⬝ᵥ D.atom z = 0)
    (hpyz : D.atom y ⬝ᵥ D.atom z = 0) :
    Dominates D ({x, y, z} : Finset (Fin 6))ᶜ := by
  have hsum := subsetSum_compl_eq_three_smul_one_of_orthogonal_triple D huniform hxy hxz hyz
    hlx hly hlz hpxy hpxz hpyz
  have hgap : subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ - 1
      = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hsum]; module
  rw [Dominates, hgap]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num)

/-- **THE CROSS BLOCK IS THREE TIMES AN ORTHOGONAL MATRIX.**  Both the orthogonal triple and
its complement have Gram `3`, so the matrix of the nine cross pairings, divided by three, is
orthogonal.  In chart units the projector is `(1/2) [[1, O], [Oᵀ, 1]]`, which is the normal
form of an equal-share triangle-product-free real design. -/
theorem crossBlock_orthogonal_of_orthogonal_triple (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlz : leverageOf (D.atom z) = 3)
    (hpxy : D.atom x ⬝ᵥ D.atom y = 0) (hpxz : D.atom x ⬝ᵥ D.atom z = 0)
    (hpyz : D.atom y ⬝ᵥ D.atom z = 0)
    {u v w : Fin 6} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hcompl : ({u, v, w} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6))ᶜ) :
    ((3 : ℝ)⁻¹ • ((columnMatrix (D.atom x) (D.atom y) (D.atom z))ᵀ
        * columnMatrix (D.atom u) (D.atom v) (D.atom w)))ᵀ
      * ((3 : ℝ)⁻¹ • ((columnMatrix (D.atom x) (D.atom y) (D.atom z))ᵀ
        * columnMatrix (D.atom u) (D.atom v) (D.atom w))) = 1 := by
  set leftCols := columnMatrix (D.atom x) (D.atom y) (D.atom z) with hleft
  set rightCols := columnMatrix (D.atom u) (D.atom v) (D.atom w) with hright
  have hleftSum : leftCols * leftColsᵀ = (3 : ℝ) • 1 := by
    rw [hleft, ← subsetSum_triple_eq_mul_transpose D x y z hxy hxz hyz]
    exact subsetSum_eq_three_smul_one_of_orthogonal_triple D hxy hxz hyz hlx hly hlz
      hpxy hpxz hpyz
  have hrightSum : rightCols * rightColsᵀ = (3 : ℝ) • 1 := by
    rw [hright, ← subsetSum_triple_eq_mul_transpose D u v w huv huw hvw, hcompl]
    exact subsetSum_compl_eq_three_smul_one_of_orthogonal_triple D huniform hxy hxz hyz
      hlx hly hlz hpxy hpxz hpyz
  have hrightGram : rightColsᵀ * rightCols = (3 : ℝ) • 1 := by
    have hflip := mul_transpose_eq_three_smul_one_of_transpose_mul (G := rightColsᵀ)
    rw [Matrix.transpose_transpose] at hflip
    exact hflip hrightSum
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc leftCols, hleftSum, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, hrightGram, smul_smul, smul_smul]
  norm_num

/-- **THE CEILING.**  At equal shares with every triangle product zero, every gap determinant
is at most `8`, which is `216` times `1/27`.  The trine's maximum is `-1/108`, and the whole
gap `5/108` is its least sum of squared pairings — a modulus quantity, not a sign. -/
theorem tripleGapDet_le_eight_of_isEqualShare (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D)
    (hzero : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → atomTriangleProduct D a b c = 0)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom z) ≤ 8 := by
  have hlev : ∀ atomIndex : Fin 6, leverageOf (D.atom atomIndex) = 3 := by
    intro atomIndex
    have := hequal.leverage_eq atomIndex
    norm_num at this ⊢
    exact this
  have htau : (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z) * (D.atom y ⬝ᵥ D.atom z) = 0 :=
    hzero x y z hxy hxz hyz
  rw [tripleGapDet_of_leverage_eq_three (hlev x) (hlev y) (hlev z), htau]
  nlinarith [sq_nonneg (D.atom x ⬝ᵥ D.atom y), sq_nonneg (D.atom x ⬝ᵥ D.atom z),
    sq_nonneg (D.atom y ⬝ᵥ D.atom z)]

/-- **EQUALITY AT THE CEILING IS ORTHOGONALITY.**  A gap determinant of `8` at equal shares
forces all three pairings of the triple to vanish, with no triangle-product hypothesis. -/
theorem pairings_eq_zero_of_tripleGapDet_eq_eight (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D)
    (hzero : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → atomTriangleProduct D a b c = 0)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : tripleGapDet (D.atom x) (D.atom y) (D.atom z) = 8) :
    D.atom x ⬝ᵥ D.atom y = 0 ∧ D.atom x ⬝ᵥ D.atom z = 0 ∧ D.atom y ⬝ᵥ D.atom z = 0 := by
  have hlev : ∀ atomIndex : Fin 6, leverageOf (D.atom atomIndex) = 3 := by
    intro atomIndex
    have := hequal.leverage_eq atomIndex
    norm_num at this ⊢
    exact this
  have htau : (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z) * (D.atom y ⬝ᵥ D.atom z) = 0 :=
    hzero x y z hxy hxz hyz
  rw [tripleGapDet_of_leverage_eq_three (hlev x) (hlev y) (hlev z), htau] at heq
  refine ⟨?_, ?_, ?_⟩ <;>
    [ nlinarith [sq_nonneg (D.atom x ⬝ᵥ D.atom y), sq_nonneg (D.atom x ⬝ᵥ D.atom z),
        sq_nonneg (D.atom y ⬝ᵥ D.atom z), sq_abs (D.atom x ⬝ᵥ D.atom y)];
      nlinarith [sq_nonneg (D.atom x ⬝ᵥ D.atom y), sq_nonneg (D.atom x ⬝ᵥ D.atom z),
        sq_nonneg (D.atom y ⬝ᵥ D.atom z), sq_abs (D.atom x ⬝ᵥ D.atom z)];
      nlinarith [sq_nonneg (D.atom x ⬝ᵥ D.atom y), sq_nonneg (D.atom x ⬝ᵥ D.atom z),
        sq_nonneg (D.atom y ⬝ᵥ D.atom z), sq_abs (D.atom y ⬝ᵥ D.atom z)] ]

/-- **THE RAMSEY THEOREM, ASSEMBLED.**  An equal-share `(6,3)` design over `R` with every
triangle product zero carries a triple and a complementary triple that BOTH dominate, each
with Loewner margin two, and every gap determinant of the design is at most `8`.

The domination half is not new: `Gtz.exists_dominating_triple_of_isEqualShare` proves that
every real equal-share `(6,3)` design has a dominating triple, with no triangle-product
hypothesis.  What is new is the PAIR of dominators and the exact ceiling. -/
theorem exists_complementary_dominators_of_isEqualShare_of_triangleProduct_eq_zero
    (D : WeightedDesign 6 3) (hequal : IsEqualShare D)
    (hzero : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → atomTriangleProduct D x y z = 0) :
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      subsetSum D ({x, y, z} : Finset (Fin 6)) = (3 : ℝ) • 1 ∧
      subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ = (3 : ℝ) • 1 ∧
      Dominates D ({x, y, z} : Finset (Fin 6)) ∧
      Dominates D ({x, y, z} : Finset (Fin 6))ᶜ := by
  have huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹ := by
    intro atomIndex
    have := hequal.weight_eq atomIndex
    norm_num at this ⊢
    exact this
  have hlev : ∀ atomIndex : Fin 6, leverageOf (D.atom atomIndex) = 3 := by
    intro atomIndex
    have := hequal.leverage_eq atomIndex
    norm_num at this ⊢
    exact this
  obtain ⟨x, y, z, hxy, hxz, hyz, hpxy, hpxz, hpyz⟩ :=
    exists_pairwise_orthogonal_triple_of_triangleProduct_eq_zero D hzero
  exact ⟨x, y, z, hxy, hxz, hyz,
    subsetSum_eq_three_smul_one_of_orthogonal_triple D hxy hxz hyz (hlev x) (hlev y) (hlev z)
      hpxy hpxz hpyz,
    subsetSum_compl_eq_three_smul_one_of_orthogonal_triple D huniform hxy hxz hyz (hlev x)
      (hlev y) (hlev z) hpxy hpxz hpyz,
    dominates_of_orthogonal_triple D hxy hxz hyz (hlev x) (hlev y) (hlev z) hpxy hpxz hpyz,
    dominates_compl_of_orthogonal_triple D huniform hxy hxz hyz (hlev x) (hlev y) (hlev z)
      hpxy hpxz hpyz⟩

/-- **THE GTZ FORM.**  The classification returns a dominating three-element subset. -/
theorem gtzWeighted_sixThree_of_isEqualShare_of_triangleProduct_eq_zero
    (D : WeightedDesign 6 3) (hequal : IsEqualShare D)
    (hzero : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → atomTriangleProduct D x y z = 0) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C := by
  obtain ⟨x, y, z, hxy, hxz, hyz, -, -, hdom, -⟩ :=
    exists_complementary_dominators_of_isEqualShare_of_triangleProduct_eq_zero D hequal hzero
  refine ⟨{x, y, z}, ?_, hdom⟩
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]

/-! ## 4b. The closed form of the determinant table on the Ramsey locus

The locus of §4 is `P = (1/2) [[1, O], [Oᵀ, 1]]` with `O` orthogonal.  Every triple is one of
the two orthonormal triples, or it has exactly TWO atoms in one of them.  The second case has
a closed form, and the closed form makes the ceiling of §4 an identity rather than an
inequality.
-/

/-- **PARSEVAL IN AN ORTHOGONAL TRIPLE.**  If a triple's subset sum is `3`, then the three
squared pairings of ANY atom against that triple add to three times its leverage.  This is
the expansion of the atom in the orthogonal basis that the triple carries. -/
theorem sum_sq_pairing_of_orthogonal_triple (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsum : subsetSum D ({x, y, z} : Finset (Fin m)) = (3 : ℝ) • 1) (u : Fin m) :
    (D.atom x ⬝ᵥ D.atom u) ^ 2 + (D.atom y ⬝ᵥ D.atom u) ^ 2 + (D.atom z ⬝ᵥ D.atom u) ^ 2
      = 3 * leverageOf (D.atom u) := by
  have hexp : subsetSum D ({x, y, z} : Finset (Fin m))
      = atomMatrix (D.atom x) + (atomMatrix (D.atom y) + atomMatrix (D.atom z)) :=
    sum_triple_eq hxy hxz hyz fun c => atomMatrix (D.atom c)
  have hentry : ∀ i j : Fin 3,
      D.atom x i * D.atom x j + (D.atom y i * D.atom y j + D.atom z i * D.atom z j)
        = 3 * (if i = j then (1 : ℝ) else 0) := by
    intro i j
    have hstep : (atomMatrix (D.atom x) + (atomMatrix (D.atom y) + atomMatrix (D.atom z))) i j
        = ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by rw [← hexp, hsum]
    simpa [atomMatrix, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] using hstep
  have hdiag : ∀ i : Fin 3,
      D.atom x i * D.atom x i + (D.atom y i * D.atom y i + D.atom z i * D.atom z i) = 3 := by
    intro i
    have hstep := hentry i i
    simpa using hstep
  have hoff : ∀ i j : Fin 3, i ≠ j →
      D.atom x i * D.atom x j + (D.atom y i * D.atom y j + D.atom z i * D.atom z j) = 0 := by
    intro i j hij
    have hstep := hentry i j
    simpa [hij] using hstep
  have h00 := hdiag 0
  have h11 := hdiag 1
  have h22 := hdiag 2
  have h01 := hoff 0 1 (by decide)
  have h02 := hoff 0 2 (by decide)
  have h12 := hoff 1 2 (by decide)
  simp only [dotProduct, leverageOf, Fin.sum_univ_three]
  linear_combination (D.atom u 0 ^ 2) * h00 + (D.atom u 1 ^ 2) * h11
    + (D.atom u 2 ^ 2) * h22 + (2 * D.atom u 0 * D.atom u 1) * h01
    + (2 * D.atom u 0 * D.atom u 2) * h02 + (2 * D.atom u 1 * D.atom u 2) * h12

/-- **THE CLOSED FORM OF A MIXED TRIPLE.**  Take an orthogonal triple `{x,y,z}` of
leverage-three atoms and any further leverage-three atom `u`.  The mixed triple `{x,y,u}`
has

    `tripleGapDet = 2 (a_z . a_u)^2 - 10` ,

and the third member `z` of the orthogonal triple, which the mixed triple does NOT contain,
is the only thing the value reads.  In chart units the pairing is `3 O_zu`, so the value is
`18 O_zu^2 - 10`. -/
theorem tripleGapDet_of_two_in_orthogonal_triple (D : WeightedDesign m 3)
    {x y z u : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsum : subsetSum D ({x, y, z} : Finset (Fin m)) = (3 : ℝ) • 1)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlu : leverageOf (D.atom u) = 3) (hpxy : D.atom x ⬝ᵥ D.atom y = 0) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom u)
      = 2 * (D.atom z ⬝ᵥ D.atom u) ^ 2 - 10 := by
  have hparseval := sum_sq_pairing_of_orthogonal_triple D hxy hxz hyz hsum u
  rw [hlu] at hparseval
  rw [tripleGapDet_of_leverage_eq_three hlx hly hlu, hpxy]
  linarith [hparseval]

/-- **THE CEILING, WITH NO TRIANGLE-PRODUCT HYPOTHESIS.**  A mixed triple of the Ramsey
locus has gap determinant at most `8`, because the squared pairing it reads is at most nine.
Equality asks the omitted member of the orthogonal triple to absorb the whole leverage. -/
theorem tripleGapDet_of_two_in_orthogonal_triple_le_eight (D : WeightedDesign m 3)
    {x y z u : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsum : subsetSum D ({x, y, z} : Finset (Fin m)) = (3 : ℝ) • 1)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlu : leverageOf (D.atom u) = 3) (hpxy : D.atom x ⬝ᵥ D.atom y = 0) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom u) ≤ 8 := by
  have hparseval := sum_sq_pairing_of_orthogonal_triple D hxy hxz hyz hsum u
  rw [hlu] at hparseval
  rw [tripleGapDet_of_two_in_orthogonal_triple D hxy hxz hyz hsum hlx hly hlu hpxy]
  nlinarith [sq_nonneg (D.atom x ⬝ᵥ D.atom u), sq_nonneg (D.atom y ⬝ᵥ D.atom u), hparseval]

/-- **THE CHART FORM.**  The same value read through the orthogonal matrix of the normal
form: with `orth = (a_z . a_u) / 3` the mixed triple has `216 D = 18 orth^2 - 10`, and `orth`
is an entry of an orthogonal matrix, so the value never exceeds `8`. -/
theorem tripleGapDet_of_two_in_orthogonal_triple_chart (D : WeightedDesign m 3)
    {x y z u : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsum : subsetSum D ({x, y, z} : Finset (Fin m)) = (3 : ℝ) • 1)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlu : leverageOf (D.atom u) = 3) (hpxy : D.atom x ⬝ᵥ D.atom y = 0) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom u)
      = 18 * ((D.atom z ⬝ᵥ D.atom u) / 3) ^ 2 - 10 := by
  rw [tripleGapDet_of_two_in_orthogonal_triple D hxy hxz hyz hsum hlx hly hlu hpxy]
  ring

/-- **THE ODD PART VANISHES ON THE RAMSEY LOCUS.**  A mixed triple with two members in the
first orthogonal triple and a mixed triple with two members in the second have the SAME gap
determinant when they are complementary, because both read the single squared pairing
`(a_z . a_u)^2`.  Nine pairs `(z,u)` give nine values, each twice. -/
theorem tripleGapDet_mixed_eq_mixed_of_two_orthogonal_triples (D : WeightedDesign m 3)
    {x y z u v w : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hfirst : subsetSum D ({x, y, z} : Finset (Fin m)) = (3 : ℝ) • 1)
    (hsecond : subsetSum D ({u, v, w} : Finset (Fin m)) = (3 : ℝ) • 1)
    (hlx : leverageOf (D.atom x) = 3) (hly : leverageOf (D.atom y) = 3)
    (hlz : leverageOf (D.atom z) = 3) (hlu : leverageOf (D.atom u) = 3)
    (hlv : leverageOf (D.atom v) = 3) (hlw : leverageOf (D.atom w) = 3)
    (hpxy : D.atom x ⬝ᵥ D.atom y = 0) (hpvw : D.atom v ⬝ᵥ D.atom w = 0) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom u)
      = tripleGapDet (D.atom v) (D.atom w) (D.atom z) := by
  have hleft := tripleGapDet_of_two_in_orthogonal_triple D hxy hxz hyz hfirst hlx hly hlu hpxy
  have hright := tripleGapDet_of_two_in_orthogonal_triple D hvw (Ne.symm huv) (Ne.symm huw)
    (by rw [show ({v, w, u} : Finset (Fin m)) = ({u, v, w} : Finset (Fin m)) by
          ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
        exact hsecond)
    hlv hlw hlz hpvw
  rw [hleft, hright, dotProduct_comm]

/-! ## 5. The exact real counterpart -/

/-- **THE FRAME OF THE REAL COUNTERPART OF THE TRINE.**  Six rows in two perpendicular
planes that share the third axis.  Each plane carries one atom on the other plane's normal
and two mutually orthogonal atoms, which is exactly the shape the closure lemma of §6
forces. -/
noncomputable def doublePlaneFrame : Matrix (Fin 6) (Fin 3) ℝ :=
  !![0, Real.sqrt 2 / 2, 0;
     0, 1 / 2, 1 / 2;
     0, 1 / 2, -(1 / 2);
     Real.sqrt 2 / 2, 0, 0;
     1 / 2, 0, 1 / 2;
     1 / 2, 0, -(1 / 2)]

private theorem sqrtTwo_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

/-- The frame has orthonormal columns. -/
theorem transpose_mul_doublePlaneFrame : doublePlaneFrameᵀ * doublePlaneFrame = 1 := by
  have hroot := sqrtTwo_mul_self
  ext leftSlot rightSlot
  fin_cases leftSlot <;> fin_cases rightSlot <;>
    simp [doublePlaneFrame, Matrix.mul_apply, Fin.sum_univ_six] <;>
    nlinarith [hroot]

/-- **THE REAL COUNTERPART OF THE TRINE.**  The uniform `(6,3)` design of the double-plane
frame. -/
noncomputable def doublePlaneDesign : WeightedDesign 6 3 :=
  rowDesign (by norm_num) doublePlaneFrame transpose_mul_doublePlaneFrame

theorem doublePlaneDesign_weight (atomIndex : Fin 6) :
    doublePlaneDesign.weight atomIndex = (6 : ℝ)⁻¹ := by
  show ((6 : ℕ) : ℝ)⁻¹ = (6 : ℝ)⁻¹
  norm_num

/-- The thirty-six atom pairings of the real counterpart, as a table.  The diagonal carries
the six leverages, all equal to three.  Seven of the fifteen off-diagonal pairs vanish, and
the eight that do not connect the two orthonormal triples `{0,4,5}` and `{1,2,3}`. -/
noncomputable def doublePlanePair : Fin 6 → Fin 6 → ℝ :=
  ![![3, 3 * Real.sqrt 2 / 2, 3 * Real.sqrt 2 / 2, 0, 0, 0],
    ![3 * Real.sqrt 2 / 2, 3, 0, 0, 3 / 2, -(3 / 2)],
    ![3 * Real.sqrt 2 / 2, 0, 3, 0, -(3 / 2), 3 / 2],
    ![0, 0, 0, 3, 3 * Real.sqrt 2 / 2, 3 * Real.sqrt 2 / 2],
    ![0, 3 / 2, -(3 / 2), 3 * Real.sqrt 2 / 2, 3, 0],
    ![0, -(3 / 2), 3 / 2, 3 * Real.sqrt 2 / 2, 0, 3]]

/-! ### The fifteen off-diagonal entries of the table

Nested vector notation does not reduce under `norm_num` at an index above one, so every
entry that a later proof reads is named here and proved by reduction. -/

theorem doublePlanePair_zeroOne : doublePlanePair 0 1 = 3 * Real.sqrt 2 / 2 := rfl
theorem doublePlanePair_zeroTwo : doublePlanePair 0 2 = 3 * Real.sqrt 2 / 2 := rfl
theorem doublePlanePair_zeroThree : doublePlanePair 0 3 = 0 := rfl
theorem doublePlanePair_zeroFour : doublePlanePair 0 4 = 0 := rfl
theorem doublePlanePair_zeroFive : doublePlanePair 0 5 = 0 := rfl
theorem doublePlanePair_oneTwo : doublePlanePair 1 2 = 0 := rfl
theorem doublePlanePair_oneThree : doublePlanePair 1 3 = 0 := rfl
theorem doublePlanePair_oneFour : doublePlanePair 1 4 = 3 / 2 := rfl
theorem doublePlanePair_oneFive : doublePlanePair 1 5 = -(3 / 2) := rfl
theorem doublePlanePair_twoThree : doublePlanePair 2 3 = 0 := rfl
theorem doublePlanePair_twoFour : doublePlanePair 2 4 = -(3 / 2) := rfl
theorem doublePlanePair_twoFive : doublePlanePair 2 5 = 3 / 2 := rfl
theorem doublePlanePair_threeFour : doublePlanePair 3 4 = 3 * Real.sqrt 2 / 2 := rfl
theorem doublePlanePair_threeFive : doublePlanePair 3 5 = 3 * Real.sqrt 2 / 2 := rfl
theorem doublePlanePair_fourFive : doublePlanePair 4 5 = 0 := rfl

theorem doublePlaneDesign_pairing (r s : Fin 6) :
    doublePlaneDesign.atom r ⬝ᵥ doublePlaneDesign.atom s = doublePlanePair r s := by
  rw [doublePlaneDesign, dotProduct_rowDesign_atom]
  fin_cases r <;> fin_cases s <;>
    simp [doublePlaneFrame, doublePlanePair, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [sqrtTwo_mul_self]

theorem doublePlaneDesign_leverage (r : Fin 6) :
    leverageOf (doublePlaneDesign.atom r) = 3 := by
  rw [leverageOf_eq_dotProduct, doublePlaneDesign_pairing]
  fin_cases r <;> rfl

/-- **THE REAL COUNTERPART LIVES ON THE EQUAL-SHARE STRATUM.**  Every weight is `1/6` and
every leverage is `3`, so every share is `1/2`. -/
theorem isEqualShare_doublePlaneDesign : IsEqualShare doublePlaneDesign where
  weight_eq := by
    intro atomIndex
    rw [doublePlaneDesign_weight]
    norm_num
  leverage_eq := by
    intro atomIndex
    rw [doublePlaneDesign_leverage]
    norm_num

theorem doublePlaneDesign_atomShare (atomIndex : Fin 6) :
    atomShare doublePlaneDesign atomIndex = 1 / 2 := by
  rw [atomShare, doublePlaneDesign_weight, doublePlaneDesign_leverage]
  norm_num

/-- **THE BIPARTITION.**  The two orthonormal triples of the real counterpart.  A pairing is
nonzero only across the parts, so the graph of nonzero pairings is bipartite, hence triangle
free — which is the conclusion §4 forces on every equal-share triangle-product-free real
design. -/
def doublePlanePart : Fin 6 → Bool := ![true, false, false, false, true, true]

/-- Two distinct atoms of the same part are orthogonal. -/
theorem doublePlanePair_eq_zero_of_part_eq {r s : Fin 6} (hne : r ≠ s)
    (hpart : doublePlanePart r = doublePlanePart s) : doublePlanePair r s = 0 := by
  fin_cases r <;> fin_cases s <;>
    first
      | rfl
      | exact absurd rfl hne
      | exact absurd hpart (by decide)

/-- Every triple of the real counterpart has an orthogonal pair, by the pigeonhole on two
parts. -/
theorem exists_zero_pairing_doublePlaneDesign {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    doublePlanePair x y = 0 ∨ doublePlanePair x z = 0 ∨ doublePlanePair y z = 0 := by
  by_cases hxyPart : doublePlanePart x = doublePlanePart y
  · exact Or.inl (doublePlanePair_eq_zero_of_part_eq hxy hxyPart)
  by_cases hxzPart : doublePlanePart x = doublePlanePart z
  · exact Or.inr (Or.inl (doublePlanePair_eq_zero_of_part_eq hxz hxzPart))
  refine Or.inr (Or.inr (doublePlanePair_eq_zero_of_part_eq hyz ?_))
  revert hxyPart hxzPart
  cases doublePlanePart x <;> cases doublePlanePart y <;> cases doublePlanePart z <;> simp

/-- **EVERY TRIANGLE PRODUCT OF THE REAL COUNTERPART VANISHES.** -/
theorem doublePlaneDesign_triangleProduct_eq_zero (x y z : Fin 6)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    atomTriangleProduct doublePlaneDesign x y z = 0 := by
  rw [atomTriangleProduct, doublePlaneDesign_pairing, doublePlaneDesign_pairing,
    doublePlaneDesign_pairing]
  rcases exists_zero_pairing_doublePlaneDesign hxy hxz hyz with hzero | hzero | hzero <;>
    rw [hzero] <;> ring

/-- The gap determinant of a triple of the real counterpart, in the pairing table. -/
theorem doublePlaneDesign_tripleGapDet (x y z : Fin 6)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    tripleGapDet (doublePlaneDesign.atom x) (doublePlaneDesign.atom y)
        (doublePlaneDesign.atom z)
      = 8 - 2 * (doublePlanePair x y ^ 2 + doublePlanePair x z ^ 2
          + doublePlanePair y z ^ 2) := by
  have htau := doublePlaneDesign_triangleProduct_eq_zero x y z hxy hxz hyz
  rw [atomTriangleProduct, doublePlaneDesign_pairing, doublePlaneDesign_pairing,
    doublePlaneDesign_pairing] at htau
  rw [tripleGapDet_of_leverage_eq_three (doublePlaneDesign_leverage x)
      (doublePlaneDesign_leverage y) (doublePlaneDesign_leverage z),
    doublePlaneDesign_pairing, doublePlaneDesign_pairing, doublePlaneDesign_pairing, htau]
  ring

/-- **THE FIRST ORTHONORMAL TRIPLE.**  `{0,4,5}` has gap determinant `8`, the maximum. -/
theorem doublePlaneDesign_tripleGapDet_zeroFourFive :
    tripleGapDet (doublePlaneDesign.atom 0) (doublePlaneDesign.atom 4)
      (doublePlaneDesign.atom 5) = 8 := by
  rw [doublePlaneDesign_tripleGapDet 0 4 5 (by decide) (by decide) (by decide),
    doublePlanePair_zeroFour, doublePlanePair_zeroFive, doublePlanePair_fourFive]
  norm_num

/-- **THE SECOND ORTHONORMAL TRIPLE.**  `{1,2,3}` has gap determinant `8`. -/
theorem doublePlaneDesign_tripleGapDet_oneTwoThree :
    tripleGapDet (doublePlaneDesign.atom 1) (doublePlaneDesign.atom 2)
      (doublePlaneDesign.atom 3) = 8 := by
  rw [doublePlaneDesign_tripleGapDet 1 2 3 (by decide) (by decide) (by decide),
    doublePlanePair_oneTwo, doublePlanePair_oneThree, doublePlanePair_twoThree]
  norm_num

/-- **THE COPLANAR TRIPLE OF THE FIRST PLANE.**  `{0,1,2}` has gap determinant `-10`. -/
theorem doublePlaneDesign_tripleGapDet_zeroOneTwo :
    tripleGapDet (doublePlaneDesign.atom 0) (doublePlaneDesign.atom 1)
      (doublePlaneDesign.atom 2) = -10 := by
  rw [doublePlaneDesign_tripleGapDet 0 1 2 (by decide) (by decide) (by decide),
    doublePlanePair_zeroOne, doublePlanePair_zeroTwo, doublePlanePair_oneTwo]
  linear_combination (-9 : ℝ) * sqrtTwo_mul_self

/-- **THE COPLANAR TRIPLE OF THE SECOND PLANE.**  `{3,4,5}` has gap determinant `-10`. -/
theorem doublePlaneDesign_tripleGapDet_threeFourFive :
    tripleGapDet (doublePlaneDesign.atom 3) (doublePlaneDesign.atom 4)
      (doublePlaneDesign.atom 5) = -10 := by
  rw [doublePlaneDesign_tripleGapDet 3 4 5 (by decide) (by decide) (by decide),
    doublePlanePair_threeFour, doublePlanePair_threeFive, doublePlanePair_fourFive]
  linear_combination (-9 : ℝ) * sqrtTwo_mul_self

/-- **A MIXED TRIPLE WITH ONE NONZERO PAIRING.**  `{0,1,3}` has gap determinant `-1`. -/
theorem doublePlaneDesign_tripleGapDet_zeroOneThree :
    tripleGapDet (doublePlaneDesign.atom 0) (doublePlaneDesign.atom 1)
      (doublePlaneDesign.atom 3) = -1 := by
  rw [doublePlaneDesign_tripleGapDet 0 1 3 (by decide) (by decide) (by decide),
    doublePlanePair_zeroOne, doublePlanePair_zeroThree, doublePlanePair_oneThree]
  linear_combination (-9 / 2 : ℝ) * sqrtTwo_mul_self

/-- **A MIXED TRIPLE WITH TWO NONZERO PAIRINGS.**  `{0,1,4}` has gap determinant `-11/2`. -/
theorem doublePlaneDesign_tripleGapDet_zeroOneFour :
    tripleGapDet (doublePlaneDesign.atom 0) (doublePlaneDesign.atom 1)
      (doublePlaneDesign.atom 4) = -(11 / 2) := by
  rw [doublePlaneDesign_tripleGapDet 0 1 4 (by decide) (by decide) (by decide),
    doublePlanePair_zeroOne, doublePlanePair_zeroFour, doublePlanePair_oneFour]
  linear_combination (-9 / 2 : ℝ) * sqrtTwo_mul_self

/-- **THE TWO DOMINATORS.**  The two orthonormal triples of the real counterpart dominate,
each with Loewner margin two in atom units and `1/3` in chart units. -/
theorem dominates_doublePlaneDesign_zeroFourFive :
    Dominates doublePlaneDesign ({0, 4, 5} : Finset (Fin 6)) := by
  refine dominates_of_orthogonal_triple doublePlaneDesign (by decide) (by decide) (by decide)
    (doublePlaneDesign_leverage 0) (doublePlaneDesign_leverage 4)
    (doublePlaneDesign_leverage 5) ?_ ?_ ?_
  · rw [doublePlaneDesign_pairing]; exact doublePlanePair_zeroFour
  · rw [doublePlaneDesign_pairing]; exact doublePlanePair_zeroFive
  · rw [doublePlaneDesign_pairing]; exact doublePlanePair_fourFive

theorem dominates_doublePlaneDesign_oneTwoThree :
    Dominates doublePlaneDesign ({1, 2, 3} : Finset (Fin 6)) := by
  refine dominates_of_orthogonal_triple doublePlaneDesign (by decide) (by decide) (by decide)
    (doublePlaneDesign_leverage 1) (doublePlaneDesign_leverage 2)
    (doublePlaneDesign_leverage 3) ?_ ?_ ?_
  · rw [doublePlaneDesign_pairing]; exact doublePlanePair_oneTwo
  · rw [doublePlaneDesign_pairing]; exact doublePlanePair_oneThree
  · rw [doublePlaneDesign_pairing]; exact doublePlanePair_twoThree

/-- **THE COMPLEMENTARY COPLANAR PAIR.**  The two planes of the real counterpart are
complementary coplanar triples, so §2 applies and returns their common value `-10`. -/
theorem det_subsetSum_doublePlaneDesign_zeroOneTwo :
    (subsetSum doublePlaneDesign ({0, 1, 2} : Finset (Fin 6))).det = 0 := by
  rw [det_subsetSum_of_triple doublePlaneDesign (x := 0) (y := 1) (z := 2)
      (by decide) (by decide) (by decide), shiftedTripleDet,
    doublePlaneDesign_leverage 0, doublePlaneDesign_leverage 1, doublePlaneDesign_leverage 2,
    doublePlaneDesign_pairing 1 2, doublePlaneDesign_pairing 0 2, doublePlaneDesign_pairing 0 1,
    doublePlanePair_oneTwo, doublePlanePair_zeroTwo, doublePlanePair_zeroOne]
  linear_combination (-27 / 2 : ℝ) * sqrtTwo_mul_self

theorem det_subsetSum_doublePlaneDesign_threeFourFive :
    (subsetSum doublePlaneDesign ({3, 4, 5} : Finset (Fin 6))).det = 0 := by
  rw [det_subsetSum_of_triple doublePlaneDesign (x := 3) (y := 4) (z := 5)
      (by decide) (by decide) (by decide), shiftedTripleDet,
    doublePlaneDesign_leverage 3, doublePlaneDesign_leverage 4, doublePlaneDesign_leverage 5,
    doublePlaneDesign_pairing 4 5, doublePlaneDesign_pairing 3 5, doublePlaneDesign_pairing 3 4,
    doublePlanePair_fourFive, doublePlanePair_threeFive, doublePlanePair_threeFour]
  linear_combination (-27 / 2 : ℝ) * sqrtTwo_mul_self

/-- The complement of `{0,1,2}` in six labels is `{3,4,5}`. -/
theorem compl_zeroOneTwo : ({0, 1, 2} : Finset (Fin 6))ᶜ = ({3, 4, 5} : Finset (Fin 6)) := by
  decide

/-- **THE CROSS-CHECK.**  The general law of §2 applied to the real counterpart reproduces
the value `-10` that the pairing table gives.  Two independent routes to the same number. -/
theorem doublePlaneDesign_tripleGapDet_zeroOneTwo_by_coplanarLaw :
    tripleGapDet (doublePlaneDesign.atom 0) (doublePlaneDesign.atom 1)
      (doublePlaneDesign.atom 2) = -10 := by
  refine tripleGapDet_of_complementary_coplanar_of_isEqualShare doublePlaneDesign
    isEqualShare_doublePlaneDesign (by decide) (by decide) (by decide)
    det_subsetSum_doublePlaneDesign_zeroOneTwo ?_
  rw [compl_zeroOneTwo]
  exact det_subsetSum_doublePlaneDesign_threeFourFive

/-- **THE CEILING IS ATTAINED.**  Every gap determinant of the real counterpart is at most
`8`, and `8` is attained at the two orthonormal triples. -/
theorem doublePlaneDesign_tripleGapDet_le_eight {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    tripleGapDet (doublePlaneDesign.atom x) (doublePlaneDesign.atom y)
      (doublePlaneDesign.atom z) ≤ 8 :=
  tripleGapDet_le_eight_of_isEqualShare doublePlaneDesign isEqualShare_doublePlaneDesign
    doublePlaneDesign_triangleProduct_eq_zero hxy hxz hyz

/-! ## 6. The closure lemma -/

/-- **THREE PLANE UNIT VECTORS OF SUM `(1,0)` ARE AN AXIS VECTOR AND AN ANTIPODAL PAIR.**

Write the three vectors as `(c_i, s_i)`.  The `3 x 3` Gram of three plane vectors is
singular, and the two sum conditions make the three pairings satisfy `p + q + r = -1` and
`e_2 + e_3 = 0`.  The cubic with roots `p, q, r` then factors as `(t + 1)(t^2 + e_2)`, so
one pairing is `-1`, that pair is antipodal, and the remaining vector is `(1,0)`.

This is the closure of the double-plane family: the frame identity of a design whose two
coplanar triples share an axis reduces, in each plane, to exactly this condition on the
doubled angles.  Hence each plane carries one atom on the other plane's normal and two
mutually orthogonal atoms, and every triangle product of the design vanishes. -/
theorem axis_and_antipodal_of_unit_sum
    (cosOne sinOne cosTwo sinTwo cosThree sinThree : ℝ)
    (hone : cosOne ^ 2 + sinOne ^ 2 = 1) (htwo : cosTwo ^ 2 + sinTwo ^ 2 = 1)
    (hthree : cosThree ^ 2 + sinThree ^ 2 = 1)
    (hcos : cosOne + cosTwo + cosThree = 1) (hsin : sinOne + sinTwo + sinThree = 0) :
    (cosOne = 1 ∧ sinOne = 0 ∧ cosTwo + cosThree = 0 ∧ sinTwo + sinThree = 0)
      ∨ (cosTwo = 1 ∧ sinTwo = 0 ∧ cosOne + cosThree = 0 ∧ sinOne + sinThree = 0)
      ∨ (cosThree = 1 ∧ sinThree = 0 ∧ cosOne + cosTwo = 0 ∧ sinOne + sinTwo = 0) := by
  set pairOneTwo := cosOne * cosTwo + sinOne * sinTwo with hpairOneTwo
  set pairOneThree := cosOne * cosThree + sinOne * sinThree with hpairOneThree
  set pairTwoThree := cosTwo * cosThree + sinTwo * sinThree with hpairTwoThree
  -- The squared length of the sum is one.
  have hsum : 3 + 2 * (pairOneTwo + pairOneThree + pairTwoThree) = 1 := by
    have hexpand : (cosOne + cosTwo + cosThree) ^ 2 + (sinOne + sinTwo + sinThree) ^ 2
        = (cosOne ^ 2 + sinOne ^ 2) + (cosTwo ^ 2 + sinTwo ^ 2) + (cosThree ^ 2 + sinThree ^ 2)
          + 2 * (pairOneTwo + pairOneThree + pairTwoThree) := by
      rw [hpairOneTwo, hpairOneThree, hpairTwoThree]; ring
    rw [hcos, hsin, hone, htwo, hthree] at hexpand
    linarith [hexpand]
  -- The Gram of three plane vectors is singular.
  have hgram : 1 + 2 * (pairOneTwo * pairOneThree * pairTwoThree)
      - pairOneTwo ^ 2 - pairOneThree ^ 2 - pairTwoThree ^ 2 = 0 := by
    have hcauchy : (cosOne ^ 2 + sinOne ^ 2) * (cosTwo ^ 2 + sinTwo ^ 2)
          * (cosThree ^ 2 + sinThree ^ 2)
        + 2 * (pairOneTwo * pairOneThree * pairTwoThree)
        - (cosOne ^ 2 + sinOne ^ 2) * pairTwoThree ^ 2
        - (cosTwo ^ 2 + sinTwo ^ 2) * pairOneThree ^ 2
        - (cosThree ^ 2 + sinThree ^ 2) * pairOneTwo ^ 2 = 0 := by
      rw [hpairOneTwo, hpairOneThree, hpairTwoThree]; ring
    rw [hone, htwo, hthree] at hcauchy
    linarith [hcauchy]
  -- The cubic with the three pairings as roots has `-1` as a root.
  have hfactor : (1 + pairOneTwo) * (1 + pairOneThree) * (1 + pairTwoThree) = 0 := by
    nlinarith [hsum, hgram]
  -- One pairing is `-1`, so that pair is antipodal.
  have hantipodal : ∀ cosLeft sinLeft cosRight sinRight : ℝ,
      cosLeft ^ 2 + sinLeft ^ 2 = 1 → cosRight ^ 2 + sinRight ^ 2 = 1 →
      cosLeft * cosRight + sinLeft * sinRight = -1 →
      cosLeft + cosRight = 0 ∧ sinLeft + sinRight = 0 := by
    intro cosLeft sinLeft cosRight sinRight hleft hright hpair
    have hsquare : (cosLeft + cosRight) ^ 2 + (sinLeft + sinRight) ^ 2 = 0 := by
      nlinarith [hleft, hright, hpair]
    constructor
    · nlinarith [sq_nonneg (cosLeft + cosRight), sq_nonneg (sinLeft + sinRight), hsquare]
    · nlinarith [sq_nonneg (cosLeft + cosRight), sq_nonneg (sinLeft + sinRight), hsquare]
  rcases mul_eq_zero.mp hfactor with hleft | hTwoThree
  · rcases mul_eq_zero.mp hleft with hOneTwo | hOneThree
    · -- the pair `(1,2)` is antipodal, so the third vector is the axis
      obtain ⟨hcosSum, hsinSum⟩ := hantipodal cosOne sinOne cosTwo sinTwo hone htwo
        (by rw [← hpairOneTwo]; linarith [hOneTwo])
      exact Or.inr (Or.inr ⟨by linarith [hcos, hcosSum], by linarith [hsin, hsinSum],
        hcosSum, hsinSum⟩)
    · obtain ⟨hcosSum, hsinSum⟩ := hantipodal cosOne sinOne cosThree sinThree hone hthree
        (by rw [← hpairOneThree]; linarith [hOneThree])
      exact Or.inr (Or.inl ⟨by linarith [hcos, hcosSum], by linarith [hsin, hsinSum],
        hcosSum, hsinSum⟩)
  · obtain ⟨hcosSum, hsinSum⟩ := hantipodal cosTwo sinTwo cosThree sinThree htwo hthree
      (by rw [← hpairTwoThree]; linarith [hTwoThree])
    exact Or.inl ⟨by linarith [hcos, hcosSum], by linarith [hsin, hsinSum], hcosSum, hsinSum⟩

/-! ## 7. The share isolation law, and the self-mirror corollary

The difference identity of §3 turns a self-mirror hypothesis into a statement about the
determinant at level three.  This section sums that determinant over the ten triples through
one atom.  The answer reads the atom's leverage alone, so a design that agrees with its own
mirror at every triple through an atom has that atom at share one half.

The engine is one polynomial identity in the twenty-one Gram scalars of a uniform `(6,3)`
design.  The only inputs are the frame relations `sum_e g_ce g_ed = 6 g_cd`, which are
Parseval read at a pair, and the leverage total `18`.
-/

/-- **THE SHARE ISOLATION LAW, IN GRAM SCALARS.**  Sum the shifted determinant at level three
over the ten triples that contain the label `0`.  Every term that is not the leverage of that
label cancels, and

    `sum over the ten triples = -18 (l_0 - 3)` .

The cofactors are explicit: half the leverage defect on the six row laws, the cross pairing
on the five transfer laws, and one quadratic on the leverage total. -/
theorem sum_shiftedTripleDet_three_base
    (lev0 lev1 lev2 lev3 lev4 lev5 : ℝ)
    (g01 g02 g03 g04 g05 g12 g13 g14 g15 g23 g24 g25 g34 g35 g45 : ℝ)
    (hA0 : g01 ^ 2 + g02 ^ 2 + g03 ^ 2 + g04 ^ 2 + g05 ^ 2 = 6 * lev0 - lev0 ^ 2)
    (hA1 : g01 ^ 2 + g12 ^ 2 + g13 ^ 2 + g14 ^ 2 + g15 ^ 2 = 6 * lev1 - lev1 ^ 2)
    (hA2 : g02 ^ 2 + g12 ^ 2 + g23 ^ 2 + g24 ^ 2 + g25 ^ 2 = 6 * lev2 - lev2 ^ 2)
    (hA3 : g03 ^ 2 + g13 ^ 2 + g23 ^ 2 + g34 ^ 2 + g35 ^ 2 = 6 * lev3 - lev3 ^ 2)
    (hA4 : g04 ^ 2 + g14 ^ 2 + g24 ^ 2 + g34 ^ 2 + g45 ^ 2 = 6 * lev4 - lev4 ^ 2)
    (hA5 : g05 ^ 2 + g15 ^ 2 + g25 ^ 2 + g35 ^ 2 + g45 ^ 2 = 6 * lev5 - lev5 ^ 2)
    (hB1 : g02 * g12 + g03 * g13 + g04 * g14 + g05 * g15 = g01 * (6 - lev0 - lev1))
    (hB2 : g01 * g12 + g03 * g23 + g04 * g24 + g05 * g25 = g02 * (6 - lev0 - lev2))
    (hB3 : g01 * g13 + g02 * g23 + g04 * g34 + g05 * g35 = g03 * (6 - lev0 - lev3))
    (hB4 : g01 * g14 + g02 * g24 + g03 * g34 + g05 * g45 = g04 * (6 - lev0 - lev4))
    (hB5 : g01 * g15 + g02 * g25 + g03 * g35 + g04 * g45 = g05 * (6 - lev0 - lev5))
    (hC : lev0 + lev1 + lev2 + lev3 + lev4 + lev5 = 18) :
    ((lev0 - 3) * (lev1 - 3) * (lev2 - 3) - (lev0 - 3) * g12 ^ 2
        - (lev1 - 3) * g02 ^ 2 - (lev2 - 3) * g01 ^ 2
        + 2 * g01 * g02 * g12)
      + ((lev0 - 3) * (lev1 - 3) * (lev3 - 3) - (lev0 - 3) * g13 ^ 2
        - (lev1 - 3) * g03 ^ 2 - (lev3 - 3) * g01 ^ 2
        + 2 * g01 * g03 * g13)
      + ((lev0 - 3) * (lev1 - 3) * (lev4 - 3) - (lev0 - 3) * g14 ^ 2
        - (lev1 - 3) * g04 ^ 2 - (lev4 - 3) * g01 ^ 2
        + 2 * g01 * g04 * g14)
      + ((lev0 - 3) * (lev1 - 3) * (lev5 - 3) - (lev0 - 3) * g15 ^ 2
        - (lev1 - 3) * g05 ^ 2 - (lev5 - 3) * g01 ^ 2
        + 2 * g01 * g05 * g15)
      + ((lev0 - 3) * (lev2 - 3) * (lev3 - 3) - (lev0 - 3) * g23 ^ 2
        - (lev2 - 3) * g03 ^ 2 - (lev3 - 3) * g02 ^ 2
        + 2 * g02 * g03 * g23)
      + ((lev0 - 3) * (lev2 - 3) * (lev4 - 3) - (lev0 - 3) * g24 ^ 2
        - (lev2 - 3) * g04 ^ 2 - (lev4 - 3) * g02 ^ 2
        + 2 * g02 * g04 * g24)
      + ((lev0 - 3) * (lev2 - 3) * (lev5 - 3) - (lev0 - 3) * g25 ^ 2
        - (lev2 - 3) * g05 ^ 2 - (lev5 - 3) * g02 ^ 2
        + 2 * g02 * g05 * g25)
      + ((lev0 - 3) * (lev3 - 3) * (lev4 - 3) - (lev0 - 3) * g34 ^ 2
        - (lev3 - 3) * g04 ^ 2 - (lev4 - 3) * g03 ^ 2
        + 2 * g03 * g04 * g34)
      + ((lev0 - 3) * (lev3 - 3) * (lev5 - 3) - (lev0 - 3) * g35 ^ 2
        - (lev3 - 3) * g05 ^ 2 - (lev5 - 3) * g03 ^ 2
        + 2 * g03 * g05 * g35)
      + ((lev0 - 3) * (lev4 - 3) * (lev5 - 3) - (lev0 - 3) * g45 ^ 2
        - (lev4 - 3) * g05 ^ 2 - (lev5 - 3) * g04 ^ 2
        + 2 * g04 * g05 * g45)
      = -18 * (lev0 - 3) := by
  linear_combination ((lev0 - 3) / 2) * hA0
    - ((lev0 - 3) / 2) * hA1
    - ((lev0 - 3) / 2) * hA2
    - ((lev0 - 3) / 2) * hA3
    - ((lev0 - 3) / 2) * hA4
    - ((lev0 - 3) / 2) * hA5
    + g01 * hB1
    + g02 * hB2
    + g03 * hB3
    + g04 * hB4
    + g05 * hB5
    + ((lev0 - 3) * (lev0 + lev1 + lev2 + lev3 + lev4 + lev5 - 18) / 2
      - ((g01 ^ 2 + g02 ^ 2 + g03 ^ 2 + g04 ^ 2 + g05 ^ 2) - (6 * lev0 - lev0 ^ 2)) - 9) * hC

/-- **THE ROW LAW.**  At the uniform weight of a `(6,3)` design the squared pairings of one
atom against all six add to six times its leverage.  Parseval read at one pair. -/
theorem sum_sq_atomPairing_row_of_uniformWeight (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) (c : Fin 6) :
    ∑ e, (D.atom c ⬝ᵥ D.atom e) ^ 2 = 6 * leverageOf (D.atom c) := by
  have htransfer := sum_weight_mul_atomPairing_mul_atomPairing D c c
  have hstep : ∑ e, (6 : ℝ)⁻¹ * ((D.atom c ⬝ᵥ D.atom e) ^ 2)
      = D.atom c ⬝ᵥ D.atom c := by
    rw [← htransfer]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [huniform e, dotProduct_comm (D.atom e) (D.atom c)]
    ring
  rw [← Finset.mul_sum] at hstep
  rw [← leverageOf_eq_dotProduct] at hstep
  linarith [hstep]

/-- **THE TRANSFER LAW.**  At the uniform weight the pairings of two atoms compose through
the six atoms to six times their own pairing. -/
theorem sum_atomPairing_mul_atomPairing_of_uniformWeight (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) (c b : Fin 6) :
    ∑ e, (D.atom c ⬝ᵥ D.atom e) * (D.atom e ⬝ᵥ D.atom b) = 6 * (D.atom c ⬝ᵥ D.atom b) := by
  have htransfer := sum_weight_mul_atomPairing_mul_atomPairing D c b
  have hstep : ∑ e, (6 : ℝ)⁻¹ * ((D.atom c ⬝ᵥ D.atom e) * (D.atom e ⬝ᵥ D.atom b))
      = D.atom c ⬝ᵥ D.atom b := by
    rw [← htransfer]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [huniform e]
  rw [← Finset.mul_sum] at hstep
  linarith [hstep]


/-- **THE SHARE ISOLATION LAW AT THE ATOM `0`.**  The ten triples of a uniform
`(6,3)` design that contain the atom `0` have their level-three determinants adding to
minus eighteen times that atom's leverage defect. -/
theorem sum_shiftedTripleDet_three_through_zero (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    shiftedTripleDet 3 (D.atom 0) (D.atom 1) (D.atom 2)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 1) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 1) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 1) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 2) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 2) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 2) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 3) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 3) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 0) (D.atom 4) (D.atom 5)
      = -18 * (leverageOf (D.atom 0) - 3) := by
  have hA0 : (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 0) - leverageOf (D.atom 0) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 0
    rw [Fin.sum_univ_six] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA1 : (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 1) - leverageOf (D.atom 1) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 1
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 1) (D.atom 0)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA2 : (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 2) - leverageOf (D.atom 2) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 2
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 1)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA3 : (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 3) - leverageOf (D.atom 3) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 3
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 3) (D.atom 2)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA4 : (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 4) - leverageOf (D.atom 4) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 4
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 4) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 2), dotProduct_comm (D.atom 4) (D.atom 3)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA5 : (D.atom 0 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 5) - leverageOf (D.atom 5) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 5
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 5) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 3), dotProduct_comm (D.atom 5) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hB1 : (D.atom 0 ⬝ᵥ D.atom 2) * (D.atom 1 ⬝ᵥ D.atom 2) + (D.atom 0 ⬝ᵥ D.atom 3) * (D.atom 1 ⬝ᵥ D.atom 3) + (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 4) + (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 5)
      = (D.atom 0 ⬝ᵥ D.atom 1) * (6 - leverageOf (D.atom 0) - leverageOf (D.atom 1)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 0 1
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 2) (D.atom 1), dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 1)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB2 : (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 2) + (D.atom 0 ⬝ᵥ D.atom 3) * (D.atom 2 ⬝ᵥ D.atom 3) + (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 2 ⬝ᵥ D.atom 4) + (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 2 ⬝ᵥ D.atom 5)
      = (D.atom 0 ⬝ᵥ D.atom 2) * (6 - leverageOf (D.atom 0) - leverageOf (D.atom 2)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 0 2
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 3) (D.atom 2), dotProduct_comm (D.atom 4) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 2)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB3 : (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 3) + (D.atom 0 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 3) + (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 3 ⬝ᵥ D.atom 4) + (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 3 ⬝ᵥ D.atom 5)
      = (D.atom 0 ⬝ᵥ D.atom 3) * (6 - leverageOf (D.atom 0) - leverageOf (D.atom 3)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 0 3
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 4) (D.atom 3), dotProduct_comm (D.atom 5) (D.atom 3)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB4 : (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 4) + (D.atom 0 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 4) + (D.atom 0 ⬝ᵥ D.atom 3) * (D.atom 3 ⬝ᵥ D.atom 4) + (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5)
      = (D.atom 0 ⬝ᵥ D.atom 4) * (6 - leverageOf (D.atom 0) - leverageOf (D.atom 4)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 0 4
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 5) (D.atom 4)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB5 : (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 5) + (D.atom 0 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 5) + (D.atom 0 ⬝ᵥ D.atom 3) * (D.atom 3 ⬝ᵥ D.atom 5) + (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 4 ⬝ᵥ D.atom 5)
      = (D.atom 0 ⬝ᵥ D.atom 5) * (6 - leverageOf (D.atom 0) - leverageOf (D.atom 5)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 0 5
    rw [Fin.sum_univ_six] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hC : leverageOf (D.atom 0) + leverageOf (D.atom 1) + leverageOf (D.atom 2) + leverageOf (D.atom 3) + leverageOf (D.atom 4) + leverageOf (D.atom 5) = 18 := by
    have htotal := sum_leverage_eq_eighteen_of_uniformWeight D huniform
    rw [Fin.sum_univ_six] at htotal
    linarith [htotal]
  simp only [shiftedTripleDet]
  exact sum_shiftedTripleDet_three_base (leverageOf (D.atom 0))
    (leverageOf (D.atom 1))
    (leverageOf (D.atom 2))
    (leverageOf (D.atom 3))
    (leverageOf (D.atom 4))
    (leverageOf (D.atom 5))
    (D.atom 0 ⬝ᵥ D.atom 1)
    (D.atom 0 ⬝ᵥ D.atom 2)
    (D.atom 0 ⬝ᵥ D.atom 3)
    (D.atom 0 ⬝ᵥ D.atom 4)
    (D.atom 0 ⬝ᵥ D.atom 5)
    (D.atom 1 ⬝ᵥ D.atom 2)
    (D.atom 1 ⬝ᵥ D.atom 3)
    (D.atom 1 ⬝ᵥ D.atom 4)
    (D.atom 1 ⬝ᵥ D.atom 5)
    (D.atom 2 ⬝ᵥ D.atom 3)
    (D.atom 2 ⬝ᵥ D.atom 4)
    (D.atom 2 ⬝ᵥ D.atom 5)
    (D.atom 3 ⬝ᵥ D.atom 4)
    (D.atom 3 ⬝ᵥ D.atom 5)
    (D.atom 4 ⬝ᵥ D.atom 5)
    hA0 hA1 hA2 hA3 hA4 hA5 hB1 hB2 hB3 hB4 hB5 hC

/-- **THE SHARE ISOLATION LAW AT THE ATOM `1`.**  The ten triples of a uniform
`(6,3)` design that contain the atom `1` have their level-three determinants adding to
minus eighteen times that atom's leverage defect. -/
theorem sum_shiftedTripleDet_three_through_one (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    shiftedTripleDet 3 (D.atom 1) (D.atom 0) (D.atom 2)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 0) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 0) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 0) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 2) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 2) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 2) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 3) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 3) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 1) (D.atom 4) (D.atom 5)
      = -18 * (leverageOf (D.atom 1) - 3) := by
  have hA0 : (D.atom 1 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 1) - leverageOf (D.atom 1) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 1
    rw [Fin.sum_univ_six] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA1 : (D.atom 1 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 0) - leverageOf (D.atom 0) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 0
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 0) (D.atom 1)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA2 : (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 2) - leverageOf (D.atom 2) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 2
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 1)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA3 : (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 3) - leverageOf (D.atom 3) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 3
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 3) (D.atom 2)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA4 : (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 4) - leverageOf (D.atom 4) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 4
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 4) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 2), dotProduct_comm (D.atom 4) (D.atom 3)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA5 : (D.atom 1 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 5) - leverageOf (D.atom 5) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 5
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 5) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 3), dotProduct_comm (D.atom 5) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hB1 : (D.atom 1 ⬝ᵥ D.atom 2) * (D.atom 0 ⬝ᵥ D.atom 2) + (D.atom 1 ⬝ᵥ D.atom 3) * (D.atom 0 ⬝ᵥ D.atom 3) + (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 4) + (D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 0 ⬝ᵥ D.atom 5)
      = (D.atom 1 ⬝ᵥ D.atom 0) * (6 - leverageOf (D.atom 1) - leverageOf (D.atom 0)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 1 0
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 0)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB2 : (D.atom 1 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 2) + (D.atom 1 ⬝ᵥ D.atom 3) * (D.atom 2 ⬝ᵥ D.atom 3) + (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 2 ⬝ᵥ D.atom 4) + (D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 2 ⬝ᵥ D.atom 5)
      = (D.atom 1 ⬝ᵥ D.atom 2) * (6 - leverageOf (D.atom 1) - leverageOf (D.atom 2)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 1 2
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 3) (D.atom 2), dotProduct_comm (D.atom 4) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 2)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB3 : (D.atom 1 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 3) + (D.atom 1 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 3) + (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 3 ⬝ᵥ D.atom 4) + (D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 3 ⬝ᵥ D.atom 5)
      = (D.atom 1 ⬝ᵥ D.atom 3) * (6 - leverageOf (D.atom 1) - leverageOf (D.atom 3)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 1 3
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 4) (D.atom 3), dotProduct_comm (D.atom 5) (D.atom 3)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB4 : (D.atom 1 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 4) + (D.atom 1 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 4) + (D.atom 1 ⬝ᵥ D.atom 3) * (D.atom 3 ⬝ᵥ D.atom 4) + (D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5)
      = (D.atom 1 ⬝ᵥ D.atom 4) * (6 - leverageOf (D.atom 1) - leverageOf (D.atom 4)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 1 4
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 5) (D.atom 4)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB5 : (D.atom 1 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 5) + (D.atom 1 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 5) + (D.atom 1 ⬝ᵥ D.atom 3) * (D.atom 3 ⬝ᵥ D.atom 5) + (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 4 ⬝ᵥ D.atom 5)
      = (D.atom 1 ⬝ᵥ D.atom 5) * (6 - leverageOf (D.atom 1) - leverageOf (D.atom 5)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 1 5
    rw [Fin.sum_univ_six] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hC : leverageOf (D.atom 1) + leverageOf (D.atom 0) + leverageOf (D.atom 2) + leverageOf (D.atom 3) + leverageOf (D.atom 4) + leverageOf (D.atom 5) = 18 := by
    have htotal := sum_leverage_eq_eighteen_of_uniformWeight D huniform
    rw [Fin.sum_univ_six] at htotal
    linarith [htotal]
  simp only [shiftedTripleDet]
  exact sum_shiftedTripleDet_three_base (leverageOf (D.atom 1))
    (leverageOf (D.atom 0))
    (leverageOf (D.atom 2))
    (leverageOf (D.atom 3))
    (leverageOf (D.atom 4))
    (leverageOf (D.atom 5))
    (D.atom 1 ⬝ᵥ D.atom 0)
    (D.atom 1 ⬝ᵥ D.atom 2)
    (D.atom 1 ⬝ᵥ D.atom 3)
    (D.atom 1 ⬝ᵥ D.atom 4)
    (D.atom 1 ⬝ᵥ D.atom 5)
    (D.atom 0 ⬝ᵥ D.atom 2)
    (D.atom 0 ⬝ᵥ D.atom 3)
    (D.atom 0 ⬝ᵥ D.atom 4)
    (D.atom 0 ⬝ᵥ D.atom 5)
    (D.atom 2 ⬝ᵥ D.atom 3)
    (D.atom 2 ⬝ᵥ D.atom 4)
    (D.atom 2 ⬝ᵥ D.atom 5)
    (D.atom 3 ⬝ᵥ D.atom 4)
    (D.atom 3 ⬝ᵥ D.atom 5)
    (D.atom 4 ⬝ᵥ D.atom 5)
    hA0 hA1 hA2 hA3 hA4 hA5 hB1 hB2 hB3 hB4 hB5 hC

/-- **THE SHARE ISOLATION LAW AT THE ATOM `2`.**  The ten triples of a uniform
`(6,3)` design that contain the atom `2` have their level-three determinants adding to
minus eighteen times that atom's leverage defect. -/
theorem sum_shiftedTripleDet_three_through_two (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    shiftedTripleDet 3 (D.atom 2) (D.atom 0) (D.atom 1)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 0) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 0) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 0) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 1) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 1) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 1) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 3) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 3) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 2) (D.atom 4) (D.atom 5)
      = -18 * (leverageOf (D.atom 2) - 3) := by
  have hA0 : (D.atom 2 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 2) - leverageOf (D.atom 2) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 2
    rw [Fin.sum_univ_six] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA1 : (D.atom 2 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 0) - leverageOf (D.atom 0) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 0
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 0) (D.atom 2)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA2 : (D.atom 2 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 1) - leverageOf (D.atom 1) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 1
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 1) (D.atom 0), dotProduct_comm (D.atom 1) (D.atom 2)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA3 : (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 3) - leverageOf (D.atom 3) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 3
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 3) (D.atom 2)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA4 : (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 4) - leverageOf (D.atom 4) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 4
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 4) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 2), dotProduct_comm (D.atom 4) (D.atom 3)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA5 : (D.atom 2 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 5) - leverageOf (D.atom 5) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 5
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 5) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 3), dotProduct_comm (D.atom 5) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hB1 : (D.atom 2 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 1) + (D.atom 2 ⬝ᵥ D.atom 3) * (D.atom 0 ⬝ᵥ D.atom 3) + (D.atom 2 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 4) + (D.atom 2 ⬝ᵥ D.atom 5) * (D.atom 0 ⬝ᵥ D.atom 5)
      = (D.atom 2 ⬝ᵥ D.atom 0) * (6 - leverageOf (D.atom 2) - leverageOf (D.atom 0)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 2 0
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 1) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 0)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB2 : (D.atom 2 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 1) + (D.atom 2 ⬝ᵥ D.atom 3) * (D.atom 1 ⬝ᵥ D.atom 3) + (D.atom 2 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 4) + (D.atom 2 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 5)
      = (D.atom 2 ⬝ᵥ D.atom 1) * (6 - leverageOf (D.atom 2) - leverageOf (D.atom 1)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 2 1
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 1)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB3 : (D.atom 2 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 3) + (D.atom 2 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 3) + (D.atom 2 ⬝ᵥ D.atom 4) * (D.atom 3 ⬝ᵥ D.atom 4) + (D.atom 2 ⬝ᵥ D.atom 5) * (D.atom 3 ⬝ᵥ D.atom 5)
      = (D.atom 2 ⬝ᵥ D.atom 3) * (6 - leverageOf (D.atom 2) - leverageOf (D.atom 3)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 2 3
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 4) (D.atom 3), dotProduct_comm (D.atom 5) (D.atom 3)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB4 : (D.atom 2 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 4) + (D.atom 2 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 4) + (D.atom 2 ⬝ᵥ D.atom 3) * (D.atom 3 ⬝ᵥ D.atom 4) + (D.atom 2 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5)
      = (D.atom 2 ⬝ᵥ D.atom 4) * (6 - leverageOf (D.atom 2) - leverageOf (D.atom 4)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 2 4
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 5) (D.atom 4)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB5 : (D.atom 2 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 5) + (D.atom 2 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 5) + (D.atom 2 ⬝ᵥ D.atom 3) * (D.atom 3 ⬝ᵥ D.atom 5) + (D.atom 2 ⬝ᵥ D.atom 4) * (D.atom 4 ⬝ᵥ D.atom 5)
      = (D.atom 2 ⬝ᵥ D.atom 5) * (6 - leverageOf (D.atom 2) - leverageOf (D.atom 5)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 2 5
    rw [Fin.sum_univ_six] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hC : leverageOf (D.atom 2) + leverageOf (D.atom 0) + leverageOf (D.atom 1) + leverageOf (D.atom 3) + leverageOf (D.atom 4) + leverageOf (D.atom 5) = 18 := by
    have htotal := sum_leverage_eq_eighteen_of_uniformWeight D huniform
    rw [Fin.sum_univ_six] at htotal
    linarith [htotal]
  simp only [shiftedTripleDet]
  exact sum_shiftedTripleDet_three_base (leverageOf (D.atom 2))
    (leverageOf (D.atom 0))
    (leverageOf (D.atom 1))
    (leverageOf (D.atom 3))
    (leverageOf (D.atom 4))
    (leverageOf (D.atom 5))
    (D.atom 2 ⬝ᵥ D.atom 0)
    (D.atom 2 ⬝ᵥ D.atom 1)
    (D.atom 2 ⬝ᵥ D.atom 3)
    (D.atom 2 ⬝ᵥ D.atom 4)
    (D.atom 2 ⬝ᵥ D.atom 5)
    (D.atom 0 ⬝ᵥ D.atom 1)
    (D.atom 0 ⬝ᵥ D.atom 3)
    (D.atom 0 ⬝ᵥ D.atom 4)
    (D.atom 0 ⬝ᵥ D.atom 5)
    (D.atom 1 ⬝ᵥ D.atom 3)
    (D.atom 1 ⬝ᵥ D.atom 4)
    (D.atom 1 ⬝ᵥ D.atom 5)
    (D.atom 3 ⬝ᵥ D.atom 4)
    (D.atom 3 ⬝ᵥ D.atom 5)
    (D.atom 4 ⬝ᵥ D.atom 5)
    hA0 hA1 hA2 hA3 hA4 hA5 hB1 hB2 hB3 hB4 hB5 hC

/-- **THE SHARE ISOLATION LAW AT THE ATOM `3`.**  The ten triples of a uniform
`(6,3)` design that contain the atom `3` have their level-three determinants adding to
minus eighteen times that atom's leverage defect. -/
theorem sum_shiftedTripleDet_three_through_three (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    shiftedTripleDet 3 (D.atom 3) (D.atom 0) (D.atom 1)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 0) (D.atom 2)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 0) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 0) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 1) (D.atom 2)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 1) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 1) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 2) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 2) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 3) (D.atom 4) (D.atom 5)
      = -18 * (leverageOf (D.atom 3) - 3) := by
  have hA0 : (D.atom 3 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 3) - leverageOf (D.atom 3) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 3
    rw [Fin.sum_univ_six] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA1 : (D.atom 3 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 0) - leverageOf (D.atom 0) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 0
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 0) (D.atom 3)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA2 : (D.atom 3 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 1) - leverageOf (D.atom 1) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 1
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 1) (D.atom 0), dotProduct_comm (D.atom 1) (D.atom 3)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA3 : (D.atom 3 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 2) - leverageOf (D.atom 2) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 2
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 1), dotProduct_comm (D.atom 2) (D.atom 3)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA4 : (D.atom 3 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 4) - leverageOf (D.atom 4) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 4
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 4) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 2), dotProduct_comm (D.atom 4) (D.atom 3)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA5 : (D.atom 3 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 5) - leverageOf (D.atom 5) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 5
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 5) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 3), dotProduct_comm (D.atom 5) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hB1 : (D.atom 3 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 1) + (D.atom 3 ⬝ᵥ D.atom 2) * (D.atom 0 ⬝ᵥ D.atom 2) + (D.atom 3 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 4) + (D.atom 3 ⬝ᵥ D.atom 5) * (D.atom 0 ⬝ᵥ D.atom 5)
      = (D.atom 3 ⬝ᵥ D.atom 0) * (6 - leverageOf (D.atom 3) - leverageOf (D.atom 0)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 3 0
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 1) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 0)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB2 : (D.atom 3 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 1) + (D.atom 3 ⬝ᵥ D.atom 2) * (D.atom 1 ⬝ᵥ D.atom 2) + (D.atom 3 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 4) + (D.atom 3 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 5)
      = (D.atom 3 ⬝ᵥ D.atom 1) * (6 - leverageOf (D.atom 3) - leverageOf (D.atom 1)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 3 1
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 2) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 1)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB3 : (D.atom 3 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 2) + (D.atom 3 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 2) + (D.atom 3 ⬝ᵥ D.atom 4) * (D.atom 2 ⬝ᵥ D.atom 4) + (D.atom 3 ⬝ᵥ D.atom 5) * (D.atom 2 ⬝ᵥ D.atom 5)
      = (D.atom 3 ⬝ᵥ D.atom 2) * (6 - leverageOf (D.atom 3) - leverageOf (D.atom 2)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 3 2
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 4) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 2)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB4 : (D.atom 3 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 4) + (D.atom 3 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 4) + (D.atom 3 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 4) + (D.atom 3 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5)
      = (D.atom 3 ⬝ᵥ D.atom 4) * (6 - leverageOf (D.atom 3) - leverageOf (D.atom 4)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 3 4
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 5) (D.atom 4)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB5 : (D.atom 3 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 5) + (D.atom 3 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 5) + (D.atom 3 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 5) + (D.atom 3 ⬝ᵥ D.atom 4) * (D.atom 4 ⬝ᵥ D.atom 5)
      = (D.atom 3 ⬝ᵥ D.atom 5) * (6 - leverageOf (D.atom 3) - leverageOf (D.atom 5)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 3 5
    rw [Fin.sum_univ_six] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hC : leverageOf (D.atom 3) + leverageOf (D.atom 0) + leverageOf (D.atom 1) + leverageOf (D.atom 2) + leverageOf (D.atom 4) + leverageOf (D.atom 5) = 18 := by
    have htotal := sum_leverage_eq_eighteen_of_uniformWeight D huniform
    rw [Fin.sum_univ_six] at htotal
    linarith [htotal]
  simp only [shiftedTripleDet]
  exact sum_shiftedTripleDet_three_base (leverageOf (D.atom 3))
    (leverageOf (D.atom 0))
    (leverageOf (D.atom 1))
    (leverageOf (D.atom 2))
    (leverageOf (D.atom 4))
    (leverageOf (D.atom 5))
    (D.atom 3 ⬝ᵥ D.atom 0)
    (D.atom 3 ⬝ᵥ D.atom 1)
    (D.atom 3 ⬝ᵥ D.atom 2)
    (D.atom 3 ⬝ᵥ D.atom 4)
    (D.atom 3 ⬝ᵥ D.atom 5)
    (D.atom 0 ⬝ᵥ D.atom 1)
    (D.atom 0 ⬝ᵥ D.atom 2)
    (D.atom 0 ⬝ᵥ D.atom 4)
    (D.atom 0 ⬝ᵥ D.atom 5)
    (D.atom 1 ⬝ᵥ D.atom 2)
    (D.atom 1 ⬝ᵥ D.atom 4)
    (D.atom 1 ⬝ᵥ D.atom 5)
    (D.atom 2 ⬝ᵥ D.atom 4)
    (D.atom 2 ⬝ᵥ D.atom 5)
    (D.atom 4 ⬝ᵥ D.atom 5)
    hA0 hA1 hA2 hA3 hA4 hA5 hB1 hB2 hB3 hB4 hB5 hC

/-- **THE SHARE ISOLATION LAW AT THE ATOM `4`.**  The ten triples of a uniform
`(6,3)` design that contain the atom `4` have their level-three determinants adding to
minus eighteen times that atom's leverage defect. -/
theorem sum_shiftedTripleDet_three_through_four (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    shiftedTripleDet 3 (D.atom 4) (D.atom 0) (D.atom 1)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 0) (D.atom 2)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 0) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 0) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 1) (D.atom 2)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 1) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 1) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 2) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 2) (D.atom 5)
      + shiftedTripleDet 3 (D.atom 4) (D.atom 3) (D.atom 5)
      = -18 * (leverageOf (D.atom 4) - 3) := by
  have hA0 : (D.atom 4 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 4) - leverageOf (D.atom 4) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 4
    rw [Fin.sum_univ_six] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA1 : (D.atom 4 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 0) - leverageOf (D.atom 0) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 0
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 0) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA2 : (D.atom 4 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 1) - leverageOf (D.atom 1) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 1
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 1) (D.atom 0), dotProduct_comm (D.atom 1) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA3 : (D.atom 4 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 2) - leverageOf (D.atom 2) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 2
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 1), dotProduct_comm (D.atom 2) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA4 : (D.atom 4 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 3) - leverageOf (D.atom 3) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 3
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 3) (D.atom 2), dotProduct_comm (D.atom 3) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA5 : (D.atom 4 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 5) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 5) ^ 2
      = 6 * leverageOf (D.atom 5) - leverageOf (D.atom 5) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 5
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 5) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 3), dotProduct_comm (D.atom 5) (D.atom 4)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hB1 : (D.atom 4 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 1) + (D.atom 4 ⬝ᵥ D.atom 2) * (D.atom 0 ⬝ᵥ D.atom 2) + (D.atom 4 ⬝ᵥ D.atom 3) * (D.atom 0 ⬝ᵥ D.atom 3) + (D.atom 4 ⬝ᵥ D.atom 5) * (D.atom 0 ⬝ᵥ D.atom 5)
      = (D.atom 4 ⬝ᵥ D.atom 0) * (6 - leverageOf (D.atom 4) - leverageOf (D.atom 0)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 4 0
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 1) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 5) (D.atom 0)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB2 : (D.atom 4 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 1) + (D.atom 4 ⬝ᵥ D.atom 2) * (D.atom 1 ⬝ᵥ D.atom 2) + (D.atom 4 ⬝ᵥ D.atom 3) * (D.atom 1 ⬝ᵥ D.atom 3) + (D.atom 4 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 5)
      = (D.atom 4 ⬝ᵥ D.atom 1) * (6 - leverageOf (D.atom 4) - leverageOf (D.atom 1)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 4 1
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 2) (D.atom 1), dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 1)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB3 : (D.atom 4 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 2) + (D.atom 4 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 2) + (D.atom 4 ⬝ᵥ D.atom 3) * (D.atom 2 ⬝ᵥ D.atom 3) + (D.atom 4 ⬝ᵥ D.atom 5) * (D.atom 2 ⬝ᵥ D.atom 5)
      = (D.atom 4 ⬝ᵥ D.atom 2) * (6 - leverageOf (D.atom 4) - leverageOf (D.atom 2)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 4 2
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 3) (D.atom 2), dotProduct_comm (D.atom 5) (D.atom 2)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB4 : (D.atom 4 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 3) + (D.atom 4 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 3) + (D.atom 4 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 3) + (D.atom 4 ⬝ᵥ D.atom 5) * (D.atom 3 ⬝ᵥ D.atom 5)
      = (D.atom 4 ⬝ᵥ D.atom 3) * (6 - leverageOf (D.atom 4) - leverageOf (D.atom 3)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 4 3
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 5) (D.atom 3)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB5 : (D.atom 4 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 5) + (D.atom 4 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 5) + (D.atom 4 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 5) + (D.atom 4 ⬝ᵥ D.atom 3) * (D.atom 3 ⬝ᵥ D.atom 5)
      = (D.atom 4 ⬝ᵥ D.atom 5) * (6 - leverageOf (D.atom 4) - leverageOf (D.atom 5)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 4 5
    rw [Fin.sum_univ_six] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hC : leverageOf (D.atom 4) + leverageOf (D.atom 0) + leverageOf (D.atom 1) + leverageOf (D.atom 2) + leverageOf (D.atom 3) + leverageOf (D.atom 5) = 18 := by
    have htotal := sum_leverage_eq_eighteen_of_uniformWeight D huniform
    rw [Fin.sum_univ_six] at htotal
    linarith [htotal]
  simp only [shiftedTripleDet]
  exact sum_shiftedTripleDet_three_base (leverageOf (D.atom 4))
    (leverageOf (D.atom 0))
    (leverageOf (D.atom 1))
    (leverageOf (D.atom 2))
    (leverageOf (D.atom 3))
    (leverageOf (D.atom 5))
    (D.atom 4 ⬝ᵥ D.atom 0)
    (D.atom 4 ⬝ᵥ D.atom 1)
    (D.atom 4 ⬝ᵥ D.atom 2)
    (D.atom 4 ⬝ᵥ D.atom 3)
    (D.atom 4 ⬝ᵥ D.atom 5)
    (D.atom 0 ⬝ᵥ D.atom 1)
    (D.atom 0 ⬝ᵥ D.atom 2)
    (D.atom 0 ⬝ᵥ D.atom 3)
    (D.atom 0 ⬝ᵥ D.atom 5)
    (D.atom 1 ⬝ᵥ D.atom 2)
    (D.atom 1 ⬝ᵥ D.atom 3)
    (D.atom 1 ⬝ᵥ D.atom 5)
    (D.atom 2 ⬝ᵥ D.atom 3)
    (D.atom 2 ⬝ᵥ D.atom 5)
    (D.atom 3 ⬝ᵥ D.atom 5)
    hA0 hA1 hA2 hA3 hA4 hA5 hB1 hB2 hB3 hB4 hB5 hC

/-- **THE SHARE ISOLATION LAW AT THE ATOM `5`.**  The ten triples of a uniform
`(6,3)` design that contain the atom `5` have their level-three determinants adding to
minus eighteen times that atom's leverage defect. -/
theorem sum_shiftedTripleDet_three_through_five (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    shiftedTripleDet 3 (D.atom 5) (D.atom 0) (D.atom 1)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 0) (D.atom 2)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 0) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 0) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 1) (D.atom 2)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 1) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 1) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 2) (D.atom 3)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 2) (D.atom 4)
      + shiftedTripleDet 3 (D.atom 5) (D.atom 3) (D.atom 4)
      = -18 * (leverageOf (D.atom 5) - 3) := by
  have hA0 : (D.atom 5 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 5 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 5 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 5 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 5 ⬝ᵥ D.atom 4) ^ 2
      = 6 * leverageOf (D.atom 5) - leverageOf (D.atom 5) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 5
    rw [Fin.sum_univ_six] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA1 : (D.atom 5 ⬝ᵥ D.atom 0) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2
      = 6 * leverageOf (D.atom 0) - leverageOf (D.atom 0) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 0
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 0) (D.atom 5)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA2 : (D.atom 5 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2
      = 6 * leverageOf (D.atom 1) - leverageOf (D.atom 1) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 1
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 1) (D.atom 0), dotProduct_comm (D.atom 1) (D.atom 5)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA3 : (D.atom 5 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 2) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2
      = 6 * leverageOf (D.atom 2) - leverageOf (D.atom 2) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 2
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 1), dotProduct_comm (D.atom 2) (D.atom 5)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA4 : (D.atom 5 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 3) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2
      = 6 * leverageOf (D.atom 3) - leverageOf (D.atom 3) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 3
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 3) (D.atom 2), dotProduct_comm (D.atom 3) (D.atom 5)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hA5 : (D.atom 5 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 1 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 2 ⬝ᵥ D.atom 4) ^ 2 + (D.atom 3 ⬝ᵥ D.atom 4) ^ 2
      = 6 * leverageOf (D.atom 4) - leverageOf (D.atom 4) ^ 2 := by
    have hrow := sum_sq_atomPairing_row_of_uniformWeight D huniform 4
    rw [Fin.sum_univ_six] at hrow
    rw [dotProduct_comm (D.atom 4) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 2), dotProduct_comm (D.atom 4) (D.atom 3), dotProduct_comm (D.atom 4) (D.atom 5)] at hrow
    simp only [← leverageOf_eq_dotProduct] at hrow
    linear_combination hrow
  have hB1 : (D.atom 5 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 1) + (D.atom 5 ⬝ᵥ D.atom 2) * (D.atom 0 ⬝ᵥ D.atom 2) + (D.atom 5 ⬝ᵥ D.atom 3) * (D.atom 0 ⬝ᵥ D.atom 3) + (D.atom 5 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 4)
      = (D.atom 5 ⬝ᵥ D.atom 0) * (6 - leverageOf (D.atom 5) - leverageOf (D.atom 0)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 5 0
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 1) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 3) (D.atom 0), dotProduct_comm (D.atom 4) (D.atom 0)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB2 : (D.atom 5 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 1) + (D.atom 5 ⬝ᵥ D.atom 2) * (D.atom 1 ⬝ᵥ D.atom 2) + (D.atom 5 ⬝ᵥ D.atom 3) * (D.atom 1 ⬝ᵥ D.atom 3) + (D.atom 5 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 4)
      = (D.atom 5 ⬝ᵥ D.atom 1) * (6 - leverageOf (D.atom 5) - leverageOf (D.atom 1)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 5 1
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 2) (D.atom 1), dotProduct_comm (D.atom 3) (D.atom 1), dotProduct_comm (D.atom 4) (D.atom 1)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB3 : (D.atom 5 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 2) + (D.atom 5 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 2) + (D.atom 5 ⬝ᵥ D.atom 3) * (D.atom 2 ⬝ᵥ D.atom 3) + (D.atom 5 ⬝ᵥ D.atom 4) * (D.atom 2 ⬝ᵥ D.atom 4)
      = (D.atom 5 ⬝ᵥ D.atom 2) * (6 - leverageOf (D.atom 5) - leverageOf (D.atom 2)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 5 2
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 3) (D.atom 2), dotProduct_comm (D.atom 4) (D.atom 2)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB4 : (D.atom 5 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 3) + (D.atom 5 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 3) + (D.atom 5 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 3) + (D.atom 5 ⬝ᵥ D.atom 4) * (D.atom 3 ⬝ᵥ D.atom 4)
      = (D.atom 5 ⬝ᵥ D.atom 3) * (6 - leverageOf (D.atom 5) - leverageOf (D.atom 3)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 5 3
    rw [Fin.sum_univ_six] at hmix
    rw [dotProduct_comm (D.atom 4) (D.atom 3)] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hB5 : (D.atom 5 ⬝ᵥ D.atom 0) * (D.atom 0 ⬝ᵥ D.atom 4) + (D.atom 5 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 4) + (D.atom 5 ⬝ᵥ D.atom 2) * (D.atom 2 ⬝ᵥ D.atom 4) + (D.atom 5 ⬝ᵥ D.atom 3) * (D.atom 3 ⬝ᵥ D.atom 4)
      = (D.atom 5 ⬝ᵥ D.atom 4) * (6 - leverageOf (D.atom 5) - leverageOf (D.atom 4)) := by
    have hmix := sum_atomPairing_mul_atomPairing_of_uniformWeight D huniform 5 4
    rw [Fin.sum_univ_six] at hmix
    simp only [← leverageOf_eq_dotProduct] at hmix
    linear_combination hmix
  have hC : leverageOf (D.atom 5) + leverageOf (D.atom 0) + leverageOf (D.atom 1) + leverageOf (D.atom 2) + leverageOf (D.atom 3) + leverageOf (D.atom 4) = 18 := by
    have htotal := sum_leverage_eq_eighteen_of_uniformWeight D huniform
    rw [Fin.sum_univ_six] at htotal
    linarith [htotal]
  simp only [shiftedTripleDet]
  exact sum_shiftedTripleDet_three_base (leverageOf (D.atom 5))
    (leverageOf (D.atom 0))
    (leverageOf (D.atom 1))
    (leverageOf (D.atom 2))
    (leverageOf (D.atom 3))
    (leverageOf (D.atom 4))
    (D.atom 5 ⬝ᵥ D.atom 0)
    (D.atom 5 ⬝ᵥ D.atom 1)
    (D.atom 5 ⬝ᵥ D.atom 2)
    (D.atom 5 ⬝ᵥ D.atom 3)
    (D.atom 5 ⬝ᵥ D.atom 4)
    (D.atom 0 ⬝ᵥ D.atom 1)
    (D.atom 0 ⬝ᵥ D.atom 2)
    (D.atom 0 ⬝ᵥ D.atom 3)
    (D.atom 0 ⬝ᵥ D.atom 4)
    (D.atom 1 ⬝ᵥ D.atom 2)
    (D.atom 1 ⬝ᵥ D.atom 3)
    (D.atom 1 ⬝ᵥ D.atom 4)
    (D.atom 2 ⬝ᵥ D.atom 3)
    (D.atom 2 ⬝ᵥ D.atom 4)
    (D.atom 3 ⬝ᵥ D.atom 4)
    hA0 hA1 hA2 hA3 hA4 hA5 hB1 hB2 hB3 hB4 hB5 hC



/-- **THE MIRROR RELATION AT ONE TRIPLE.**  At the uniform weight of a `(6,3)` design a
triple that agrees with its complement satisfies one linear relation between its leverage sum
and its level-three determinant. -/
theorem triple_mirror_relation (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hmir : (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det
      = (subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ - 1).det) :
    8 * (leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) - 9)
      + 2 * shiftedTripleDet 3 (D.atom x) (D.atom y) (D.atom z) = 0 := by
  have hdiff := det_subsetSum_sub_one_sub_compl D huniform ({x, y, z} : Finset (Fin 6))
  have htrace : Matrix.trace (subsetSum D ({x, y, z} : Finset (Fin 6)))
      = leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) := by
    rw [trace_subsetSum, sum_triple_eq hxy hxz hyz fun c => leverageOf (D.atom c)]
    ring
  have hthree := det_subsetSum_triple_sub_smul_one D hxy hxz hyz 3
  rw [hmir, sub_self, htrace, hthree] at hdiff
  linarith [hdiff]

/-- **THE SHARE AT THE ATOM `0`.**  A self-mirror uniform `(6,3)` design has
leverage three at the atom `0`, that is share one half. -/
theorem leverageOf_eq_three_of_selfMirror_zero (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det) :
    leverageOf (D.atom 0) = 3 := by
  have hrel0 := triple_mirror_relation D huniform (x := 0) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel1 := triple_mirror_relation D huniform (x := 0) (y := 1) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel2 := triple_mirror_relation D huniform (x := 0) (y := 1) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel3 := triple_mirror_relation D huniform (x := 0) (y := 1) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel4 := triple_mirror_relation D huniform (x := 0) (y := 2) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel5 := triple_mirror_relation D huniform (x := 0) (y := 2) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel6 := triple_mirror_relation D huniform (x := 0) (y := 2) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel7 := triple_mirror_relation D huniform (x := 0) (y := 3) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel8 := triple_mirror_relation D huniform (x := 0) (y := 3) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel9 := triple_mirror_relation D huniform (x := 0) (y := 4) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hsum := sum_shiftedTripleDet_three_through_zero D huniform
  have htot : ∑ atomIndex, leverageOf (D.atom atomIndex) = 18 :=
    sum_leverage_eq_eighteen_of_uniformWeight D huniform
  rw [Fin.sum_univ_six] at htot
  linarith [hrel0, hrel1, hrel2, hrel3, hrel4, hrel5, hrel6, hrel7, hrel8, hrel9, hsum, htot]

/-- **THE SHARE AT THE ATOM `1`.**  A self-mirror uniform `(6,3)` design has
leverage three at the atom `1`, that is share one half. -/
theorem leverageOf_eq_three_of_selfMirror_one (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det) :
    leverageOf (D.atom 1) = 3 := by
  have hrel0 := triple_mirror_relation D huniform (x := 1) (y := 0) (z := 2)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel1 := triple_mirror_relation D huniform (x := 1) (y := 0) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel2 := triple_mirror_relation D huniform (x := 1) (y := 0) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel3 := triple_mirror_relation D huniform (x := 1) (y := 0) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel4 := triple_mirror_relation D huniform (x := 1) (y := 2) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel5 := triple_mirror_relation D huniform (x := 1) (y := 2) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel6 := triple_mirror_relation D huniform (x := 1) (y := 2) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel7 := triple_mirror_relation D huniform (x := 1) (y := 3) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel8 := triple_mirror_relation D huniform (x := 1) (y := 3) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel9 := triple_mirror_relation D huniform (x := 1) (y := 4) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hsum := sum_shiftedTripleDet_three_through_one D huniform
  have htot : ∑ atomIndex, leverageOf (D.atom atomIndex) = 18 :=
    sum_leverage_eq_eighteen_of_uniformWeight D huniform
  rw [Fin.sum_univ_six] at htot
  linarith [hrel0, hrel1, hrel2, hrel3, hrel4, hrel5, hrel6, hrel7, hrel8, hrel9, hsum, htot]

/-- **THE SHARE AT THE ATOM `2`.**  A self-mirror uniform `(6,3)` design has
leverage three at the atom `2`, that is share one half. -/
theorem leverageOf_eq_three_of_selfMirror_two (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det) :
    leverageOf (D.atom 2) = 3 := by
  have hrel0 := triple_mirror_relation D huniform (x := 2) (y := 0) (z := 1)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel1 := triple_mirror_relation D huniform (x := 2) (y := 0) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel2 := triple_mirror_relation D huniform (x := 2) (y := 0) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel3 := triple_mirror_relation D huniform (x := 2) (y := 0) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel4 := triple_mirror_relation D huniform (x := 2) (y := 1) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel5 := triple_mirror_relation D huniform (x := 2) (y := 1) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel6 := triple_mirror_relation D huniform (x := 2) (y := 1) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel7 := triple_mirror_relation D huniform (x := 2) (y := 3) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel8 := triple_mirror_relation D huniform (x := 2) (y := 3) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel9 := triple_mirror_relation D huniform (x := 2) (y := 4) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hsum := sum_shiftedTripleDet_three_through_two D huniform
  have htot : ∑ atomIndex, leverageOf (D.atom atomIndex) = 18 :=
    sum_leverage_eq_eighteen_of_uniformWeight D huniform
  rw [Fin.sum_univ_six] at htot
  linarith [hrel0, hrel1, hrel2, hrel3, hrel4, hrel5, hrel6, hrel7, hrel8, hrel9, hsum, htot]

/-- **THE SHARE AT THE ATOM `3`.**  A self-mirror uniform `(6,3)` design has
leverage three at the atom `3`, that is share one half. -/
theorem leverageOf_eq_three_of_selfMirror_three (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det) :
    leverageOf (D.atom 3) = 3 := by
  have hrel0 := triple_mirror_relation D huniform (x := 3) (y := 0) (z := 1)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel1 := triple_mirror_relation D huniform (x := 3) (y := 0) (z := 2)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel2 := triple_mirror_relation D huniform (x := 3) (y := 0) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel3 := triple_mirror_relation D huniform (x := 3) (y := 0) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel4 := triple_mirror_relation D huniform (x := 3) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel5 := triple_mirror_relation D huniform (x := 3) (y := 1) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel6 := triple_mirror_relation D huniform (x := 3) (y := 1) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel7 := triple_mirror_relation D huniform (x := 3) (y := 2) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel8 := triple_mirror_relation D huniform (x := 3) (y := 2) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel9 := triple_mirror_relation D huniform (x := 3) (y := 4) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hsum := sum_shiftedTripleDet_three_through_three D huniform
  have htot : ∑ atomIndex, leverageOf (D.atom atomIndex) = 18 :=
    sum_leverage_eq_eighteen_of_uniformWeight D huniform
  rw [Fin.sum_univ_six] at htot
  linarith [hrel0, hrel1, hrel2, hrel3, hrel4, hrel5, hrel6, hrel7, hrel8, hrel9, hsum, htot]

/-- **THE SHARE AT THE ATOM `4`.**  A self-mirror uniform `(6,3)` design has
leverage three at the atom `4`, that is share one half. -/
theorem leverageOf_eq_three_of_selfMirror_four (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det) :
    leverageOf (D.atom 4) = 3 := by
  have hrel0 := triple_mirror_relation D huniform (x := 4) (y := 0) (z := 1)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel1 := triple_mirror_relation D huniform (x := 4) (y := 0) (z := 2)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel2 := triple_mirror_relation D huniform (x := 4) (y := 0) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel3 := triple_mirror_relation D huniform (x := 4) (y := 0) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel4 := triple_mirror_relation D huniform (x := 4) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel5 := triple_mirror_relation D huniform (x := 4) (y := 1) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel6 := triple_mirror_relation D huniform (x := 4) (y := 1) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel7 := triple_mirror_relation D huniform (x := 4) (y := 2) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel8 := triple_mirror_relation D huniform (x := 4) (y := 2) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel9 := triple_mirror_relation D huniform (x := 4) (y := 3) (z := 5)
    (by decide) (by decide) (by decide) (hmirror _)
  have hsum := sum_shiftedTripleDet_three_through_four D huniform
  have htot : ∑ atomIndex, leverageOf (D.atom atomIndex) = 18 :=
    sum_leverage_eq_eighteen_of_uniformWeight D huniform
  rw [Fin.sum_univ_six] at htot
  linarith [hrel0, hrel1, hrel2, hrel3, hrel4, hrel5, hrel6, hrel7, hrel8, hrel9, hsum, htot]

/-- **THE SHARE AT THE ATOM `5`.**  A self-mirror uniform `(6,3)` design has
leverage three at the atom `5`, that is share one half. -/
theorem leverageOf_eq_three_of_selfMirror_five (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det) :
    leverageOf (D.atom 5) = 3 := by
  have hrel0 := triple_mirror_relation D huniform (x := 5) (y := 0) (z := 1)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel1 := triple_mirror_relation D huniform (x := 5) (y := 0) (z := 2)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel2 := triple_mirror_relation D huniform (x := 5) (y := 0) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel3 := triple_mirror_relation D huniform (x := 5) (y := 0) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel4 := triple_mirror_relation D huniform (x := 5) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel5 := triple_mirror_relation D huniform (x := 5) (y := 1) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel6 := triple_mirror_relation D huniform (x := 5) (y := 1) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel7 := triple_mirror_relation D huniform (x := 5) (y := 2) (z := 3)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel8 := triple_mirror_relation D huniform (x := 5) (y := 2) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hrel9 := triple_mirror_relation D huniform (x := 5) (y := 3) (z := 4)
    (by decide) (by decide) (by decide) (hmirror _)
  have hsum := sum_shiftedTripleDet_three_through_five D huniform
  have htot : ∑ atomIndex, leverageOf (D.atom atomIndex) = 18 :=
    sum_leverage_eq_eighteen_of_uniformWeight D huniform
  rw [Fin.sum_univ_six] at htot
  linarith [hrel0, hrel1, hrel2, hrel3, hrel4, hrel5, hrel6, hrel7, hrel8, hrel9, hsum, htot]

/-- **THE SELF-MIRROR COROLLARY.**  A uniform `(6,3)` design whose every subset has the same
gap determinant as its complement has EVERY SHARE ONE HALF, so it lies on the equal-share
stratum.  Together with §3 this gives the full statement: a self-mirror design has every
triangle product zero, and then §4 classifies it. -/
theorem isEqualShare_of_selfMirror (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det) :
    IsEqualShare D where
  weight_eq := by
    intro atomIndex
    rw [huniform atomIndex]
    norm_num
  leverage_eq := by
    intro atomIndex
    have hthree : leverageOf (D.atom atomIndex) = 3 := by
      fin_cases atomIndex
      · exact leverageOf_eq_three_of_selfMirror_zero D huniform hmirror
      · exact leverageOf_eq_three_of_selfMirror_one D huniform hmirror
      · exact leverageOf_eq_three_of_selfMirror_two D huniform hmirror
      · exact leverageOf_eq_three_of_selfMirror_three D huniform hmirror
      · exact leverageOf_eq_three_of_selfMirror_four D huniform hmirror
      · exact leverageOf_eq_three_of_selfMirror_five D huniform hmirror
    rw [hthree]
    norm_num

/-- **THE SELF-MIRROR DESIGN IS TRIANGLE-PRODUCT-FREE.**  Combining the corollary with the
equal-share reading of §3: a self-mirror uniform `(6,3)` design has every triangle product
zero, which is the hypothesis the Ramsey theorem of §4 consumes. -/
theorem triangleProduct_eq_zero_of_selfMirror (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det)
    (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    atomTriangleProduct D x y z = 0 := by
  have hequal := isEqualShare_of_selfMirror D huniform hmirror
  exact (det_eq_compl_iff_triangleProduct_eq_zero D hequal hxy hxz hyz).mp
    (hmirror ({x, y, z} : Finset (Fin 6)))

/-- **THE SELF-MIRROR CLASSIFICATION.**  A self-mirror uniform `(6,3)` design carries a
triple and a complementary triple that both dominate with Loewner margin two, and every gap
determinant of the design is at most `8`.  No equal-share hypothesis and no triangle-product
hypothesis: both come from the mirror. -/
theorem exists_complementary_dominators_of_selfMirror (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    (hmirror : ∀ C : Finset (Fin 6),
      (subsetSum D C - 1).det = (subsetSum D Cᶜ - 1).det) :
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      subsetSum D ({x, y, z} : Finset (Fin 6)) = (3 : ℝ) • 1 ∧
      subsetSum D ({x, y, z} : Finset (Fin 6))ᶜ = (3 : ℝ) • 1 ∧
      Dominates D ({x, y, z} : Finset (Fin 6)) ∧
      Dominates D ({x, y, z} : Finset (Fin 6))ᶜ :=
  exists_complementary_dominators_of_isEqualShare_of_triangleProduct_eq_zero D
    (isEqualShare_of_selfMirror D huniform hmirror)
    (fun x y z hxy hxz hyz => triangleProduct_eq_zero_of_selfMirror D huniform hmirror
      x y z hxy hxz hyz)


end Gtz
