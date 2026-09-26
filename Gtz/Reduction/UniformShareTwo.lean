/-
# The four-block law, the heavy pair law, and the two named residuals of U

Fork si3 of Stage I.  Every statement below is about a weighted `(m, k)` design through its
projection form `P = V Vᵀ`, `V` the scaled frame with rows `√t_c · a_c`, or about a UNIFORM
`(6,3)` design through its atom sums `S_C = Σ_{c ∈ C} a_c a_cᵀ`.

## 1. The block laws, at every size and every rank

A principal block `P[S]` of a rank-`k` projector carries the eigenvalue `0` at least
`|S| - k` times and the eigenvalue `1` at least `k - |Sᶜ|` times.  The first holds because
`|S| > k` rows of `V` are dependent.  The second holds because fewer than `k` rows outside `S`
leave a nonzero `n` orthogonal to all of them, and then `w = V n` is supported on `S` with
`P w = V (Vᵀ V) n = V n = w`.  The statements carry an extra orthogonality to an arbitrary vector
`x` when the count leaves room for two, which is the multiplicity two of the five-block.

At `(6,3)` a four-block has `0` and `1` once each, and a five-block has each of them TWICE.  The
brief of this fork wrote "`1` twice and `0` once" for the five-block: the zero is also double,
because five rows of `V` in `ℝ³` carry a two-dimensional relation space.

## 2. The uniform bridge

At the uniform weight `1/6`, `216 · D_C = det(S_C - 1)` for every triple `C`, where
`D_C = det(P[C] - 1/6)` is `Gtz.uniformTripleDet`.  The proof is the positive-diagonal congruence
of `Gtz.det_projectionBlock_sub_weightDiagonal` and the square flip `det(M Mᵀ - 1) = det(Mᵀ M - 1)`.
So the chart determinant and the atom determinant are the same number up to `216`.

## 3. The two-low plane lemma and the heavy pair law

A two-low triple has `det(S_C - 1) > 0` and `S_C ⋡ 1`.  The landed inertia lemma
`Gtz.posSemidef_of_det_pos_of_nonneg_on_plane` then gives, for EVERY vector `x`, a probe `z ⊥ x`
with `zᵀ (S_C - 1) z < 0`.  Take `x = a_d` for an atom `d` outside `C`.  The uniform mirror
`S_C + S_{Cᶜ} = 6 · 1` turns the probe into

  `(a_e · z)² + (a_f · z)² > 5 |z|²`,   `{d, e, f} = Cᶜ`.

So EVERY pair inside the complement of a two-low triple is HEAVY: its two-atom frame operator has
an eigenvalue above `5`, its leverages add to more than `5`, and its shares add to more than
`5/6`.  One two-low triple suffices.  In the four-block reading of section 1 this is
`μ_2 < 1/6` for the block `P[C ∪ {d}]` with spectrum `(0, μ_2, μ_3, 1)`, with no interlacing.

## 4. Two two-low triples: the common probe and the outside law

Two negative planes in `ℝ³` meet, so two two-low triples `C`, `T` share a nonzero probe `z`.  The
uniform Parseval law `Σ_c (a_c · z)² = 6 |z|²` then gives the OUTSIDE LAW

  `Σ_{x ∉ C ∪ T} (a_x · z)² > 4 |z|² + Σ_{x ∈ C ∩ T} (a_x · z)²`.

Two disjoint two-low triples leave no outside atom, which recovers the landed fact that they never
occur.  When the two triples share exactly one atom, the one outside atom `f` has share above
`2/3`.  In the five-block reading this is the free eigenvalue `μ = 1 - s_f` of the spectrum
`(0, 0, μ, 1, 1)` below `1/3`.  The bound is SHARP: an adversary reaches `0.6666669`, and the
extremal of the share-one case of U sits on it.

## 5. The two family laws, and U from them

The measurements of this fork settle which triples beat a two-low leader.

SHARE TWO, `{a, b, c}` and `{a, b, d}` two-low, `{e, f}` the last pair (logs `si3_fourblock.log`,
`si3_sharetwo.log`, `si3_sharetwo_b.log`, `si3_witness.log`):
* the four triples through the heavy pair `{e, f}` ALONE do not suffice.  An adversary drives their
  best determinant `0.0371` below the leader with all four NEGATIVE, and a 256-bit witness has the
  pair heavy (top eigenvalue `0.9916`) while none of the four dominates;
* the four triples inside `{c, d, e, f}` alone fail by the same `0.0371`;
* the SIX triples `{a,e,f}, {b,e,f}, {c,e,f}, {d,e,f}, {c,d,e}, {c,d,f}` always win, with least
  excess `0.00231`, the U-gap infimum of the whole problem.  All six tie at its extremal.

SHARE ONE, `{a, b, c}` and `{a, d, e}` two-low, `f` outside (logs `si3_shareone.log`,
`si3_shareone_b.log`): the four cross triples `{x, y, f}`, `x ∈ {b, c}`, `y ∈ {d, e}`, always win,
with least excess `0.02289`, ten times the share-two floor.

`Gtz.UniformShareTwoSixFamily` and `Gtz.UniformShareOneCrossFamily` state the two laws.
`Gtz.uniformTopOneUniqueTwoNegative_of_familyLaws` proves U from them.  Each law is a finite
comparison of four or six determinants against one, with a named extremal and a measured margin.
-/
import Mathlib
import Gtz.Reduction.UniformWallSigns
import Gtz.Wave.BalancedCutSelection
import Gtz.Quantitative.MirrorLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. The block laws of a rank-`k` projector -/

/-- The row map of the scaled frame restricted to a subset: `y ↦ Σ_{c ∈ S} y_c V_c`. -/
private noncomputable def subsetRowMap (D : WeightedDesign m k) (S : Finset (Fin m)) :
    (↥S → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun y := ∑ c : ↥S, y c • scaledAtomRows D (c : Fin m)
  map_add' y y' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private theorem extendByZero_of_not_mem (S : Finset (Fin m)) (y : ↥S → ℝ) {c : Fin m}
    (hc : c ∉ S) : extendByZero S y c = 0 := by
  show (if hmem : c ∈ S then y ⟨c, hmem⟩ else 0) = 0
  simp [hc]

private theorem extendByZero_of_mem (S : Finset (Fin m)) (y : ↥S → ℝ) (c : ↥S) :
    extendByZero S y (c : Fin m) = y c := by
  show (if hmem : (c : Fin m) ∈ S then y ⟨c, hmem⟩ else 0) = y c
  simp [c.2]

private theorem extendByZero_ne_zero (S : Finset (Fin m)) {y : ↥S → ℝ} (hy : y ≠ 0) :
    extendByZero S y ≠ 0 := by
  intro hzero
  apply hy
  apply extendByZero_injective S
  rw [hzero, map_zero]

/-- The dot product against a fixed vector, as a linear functional. -/
private noncomputable def dotFunctional (x : Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun v := x ⬝ᵥ v
  map_add' v v' := dotProduct_add x v v'
  map_smul' r v := by simp [dotProduct_smul]

/-- The transpose of the scaled frame against an extension by zero is the restricted row map. -/
private theorem transpose_mulVec_extendByZero (D : WeightedDesign m k) (S : Finset (Fin m))
    (y : ↥S → ℝ) :
    (scaledAtomRows D)ᵀ *ᵥ extendByZero S y = subsetRowMap D S y := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, subsetRowMap,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun c _ hc => by
    rw [extendByZero_of_not_mem S y hc, mul_zero])]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [extendByZero_of_mem, mul_comm]

/-- **THE NULL LAW.**  A subset with more than `k` atoms carries a nonzero vector supported on it
that the scaled frame annihilates, `Vᵀ z = 0`.  So `P z = 0` and the block `P[S]` has the
eigenvalue zero. -/
theorem exists_null_supported_of_rank_lt_card (D : WeightedDesign m k) (S : Finset (Fin m))
    (hS : k < S.card) :
    ∃ z : Fin m → ℝ, z ≠ 0 ∧ (∀ c, c ∉ S → z c = 0) ∧ (scaledAtomRows D)ᵀ *ᵥ z = 0 := by
  have hdim : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (↥S → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe]
    exact hS
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := subsetRowMap D S) hdim
  obtain ⟨y, hyker, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨extendByZero S y, extendByZero_ne_zero S hyne,
    fun c hc => extendByZero_of_not_mem S y hc, ?_⟩
  rw [transpose_mulVec_extendByZero]
  exact hyker

/-- **THE NULL LAW WITH MULTIPLICITY.**  With more than `k + 1` atoms the null vector can be
taken orthogonal to any prescribed vector, so the null space of the block is at least
two-dimensional. -/
theorem exists_null_supported_orth_of_rank_succ_lt_card (D : WeightedDesign m k)
    (S : Finset (Fin m)) (hS : k + 1 < S.card) (x : Fin m → ℝ) :
    ∃ z : Fin m → ℝ, z ≠ 0 ∧ (∀ c, c ∉ S → z c = 0) ∧ x ⬝ᵥ z = 0
      ∧ (scaledAtomRows D)ᵀ *ᵥ z = 0 := by
  let dual : (↥S → ℝ) →ₗ[ℝ] ℝ := dotFunctional x ∘ₗ extendByZero S
  let joint := (subsetRowMap D S).prod dual
  have hdim : Module.finrank ℝ ((Fin k → ℝ) × ℝ) < Module.finrank ℝ (↥S → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe,
      Module.finrank_self]
    exact hS
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := joint) hdim
  obtain ⟨y, hyker, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hyker
  refine ⟨extendByZero S y, extendByZero_ne_zero S hyne,
    fun c hc => extendByZero_of_not_mem S y hc, hyker.2, ?_⟩
  rw [transpose_mulVec_extendByZero]
  exact hyker.1

/-- The evaluation map of the rows outside a subset: `n ↦ (V_c · n)_{c ∉ S}`. -/
private noncomputable def complementEvalMap (D : WeightedDesign m k) (S : Finset (Fin m)) :
    (Fin k → ℝ) →ₗ[ℝ] (↥Sᶜ → ℝ) where
  toFun n := fun c => (scaledAtomRows D *ᵥ n) (c : Fin m)
  map_add' n n' := by
    funext c
    simp [Matrix.mulVec_add]
  map_smul' r n := by
    funext c
    simp [Matrix.mulVec_smul]

/-- A column-space vector `V n` is zero only when `n` is zero, because `Vᵀ V = 1`. -/
theorem scaledAtomRows_mulVec_ne_zero (D : WeightedDesign m k) {n : Fin k → ℝ}
    (hn : n ≠ 0) : scaledAtomRows D *ᵥ n ≠ 0 := by
  intro hzero
  apply hn
  have := congrArg (fun v => (scaledAtomRows D)ᵀ *ᵥ v) hzero
  simp only [Matrix.mulVec_mulVec, transpose_mul_scaledAtomRows, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact this

/-- **THE FIXED LAW.**  When fewer than `k` atoms lie outside a subset, the projection fixes a
nonzero vector supported on the subset.  So the block `P[S]` has the eigenvalue one. -/
theorem exists_fixed_supported_of_card_compl_lt_rank (D : WeightedDesign m k)
    (S : Finset (Fin m)) (hS : Sᶜ.card < k) :
    ∃ w : Fin m → ℝ, w ≠ 0 ∧ (∀ c, c ∉ S → w c = 0) ∧ projectionOfDesign D *ᵥ w = w := by
  have hdim : Module.finrank ℝ (↥Sᶜ → ℝ) < Module.finrank ℝ (Fin k → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe]
    exact hS
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := complementEvalMap D S) hdim
  obtain ⟨n, hnker, hnne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨scaledAtomRows D *ᵥ n, scaledAtomRows_mulVec_ne_zero D hnne, fun c hc => ?_,
    projectionOfDesign_mulVec_scaledAtomRows_mulVec D n⟩
  have := congrFun (LinearMap.mem_ker.mp hnker) ⟨c, Finset.mem_compl.mpr hc⟩
  simpa [complementEvalMap] using this

/-- **THE FIXED LAW WITH MULTIPLICITY.**  When the complement has at most `k - 2` atoms the fixed
vector can be taken orthogonal to any prescribed vector, so the fixed space of the block is at
least two-dimensional. -/
theorem exists_fixed_supported_orth_of_card_compl_succ_lt_rank (D : WeightedDesign m k)
    (S : Finset (Fin m)) (hS : Sᶜ.card + 1 < k) (x : Fin m → ℝ) :
    ∃ w : Fin m → ℝ, w ≠ 0 ∧ (∀ c, c ∉ S → w c = 0) ∧ x ⬝ᵥ w = 0
      ∧ projectionOfDesign D *ᵥ w = w := by
  let dual : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    dotFunctional x ∘ₗ Matrix.mulVecLin (scaledAtomRows D)
  let joint := (complementEvalMap D S).prod dual
  have hdim : Module.finrank ℝ ((↥Sᶜ → ℝ) × ℝ) < Module.finrank ℝ (Fin k → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe,
      Module.finrank_self]
    exact hS
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := joint) hdim
  obtain ⟨n, hnker, hnne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hnker
  refine ⟨scaledAtomRows D *ᵥ n, scaledAtomRows_mulVec_ne_zero D hnne, fun c hc => ?_,
    hnker.2, projectionOfDesign_mulVec_scaledAtomRows_mulVec D n⟩
  have := congrFun hnker.1 ⟨c, Finset.mem_compl.mpr hc⟩
  simpa [complementEvalMap] using this

/-- A null vector of the scaled frame is a null vector of the projection. -/
theorem projectionOfDesign_mulVec_eq_zero_of_transpose (D : WeightedDesign m k)
    {z : Fin m → ℝ} (hz : (scaledAtomRows D)ᵀ *ᵥ z = 0) :
    projectionOfDesign D *ᵥ z = 0 := by
  rw [projectionOfDesign, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

/-- **The principal-block reading.**  For a vector supported on `S`, the action of the
projection at an atom of `S` only reads the block `P[S]`. -/
theorem projectionOfDesign_mulVec_apply_of_supported (D : WeightedDesign m k)
    (S : Finset (Fin m)) {w : Fin m → ℝ} (hw : ∀ c, c ∉ S → w c = 0) (c : Fin m) :
    (projectionOfDesign D *ᵥ w) c = ∑ d ∈ S, projectionOfDesign D c d * w d := by
  rw [Matrix.mulVec, dotProduct]
  exact (Finset.sum_subset (Finset.subset_univ S) fun d _ hd => by rw [hw d hd, mul_zero]).symm

/-! ### The `(6,3)` blocks -/

/-- **THE FOUR-BLOCK LAW.**  Every four-block of a `(6,3)` projection form has the eigenvalues
zero and one: a nonzero null vector and a nonzero fixed vector, both supported on the block. -/
theorem fourBlock_null_and_fixed (D : WeightedDesign 6 3) (S : Finset (Fin 6))
    (hS : S.card = 4) :
    (∃ z : Fin 6 → ℝ, z ≠ 0 ∧ (∀ c, c ∉ S → z c = 0) ∧ projectionOfDesign D *ᵥ z = 0)
      ∧ (∃ w : Fin 6 → ℝ, w ≠ 0 ∧ (∀ c, c ∉ S → w c = 0)
          ∧ projectionOfDesign D *ᵥ w = w) := by
  constructor
  · obtain ⟨z, hz, hsupp, hnull⟩ := exists_null_supported_of_rank_lt_card D S (by omega)
    exact ⟨z, hz, hsupp, projectionOfDesign_mulVec_eq_zero_of_transpose D hnull⟩
  · have hcompl : Sᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hS]
    exact exists_fixed_supported_of_card_compl_lt_rank D S (by omega)

/-- **THE FIVE-BLOCK LAW.**  Every five-block of a `(6,3)` projection form has the eigenvalues
zero and one TWICE each: both the null space and the fixed space meet every hyperplane. -/
theorem fiveBlock_null_and_fixed_twice (D : WeightedDesign 6 3) (S : Finset (Fin 6))
    (hS : S.card = 5) (x : Fin 6 → ℝ) :
    (∃ z : Fin 6 → ℝ, z ≠ 0 ∧ (∀ c, c ∉ S → z c = 0) ∧ x ⬝ᵥ z = 0
        ∧ projectionOfDesign D *ᵥ z = 0)
      ∧ (∃ w : Fin 6 → ℝ, w ≠ 0 ∧ (∀ c, c ∉ S → w c = 0) ∧ x ⬝ᵥ w = 0
          ∧ projectionOfDesign D *ᵥ w = w) := by
  constructor
  · obtain ⟨z, hz, hsupp, horth, hnull⟩ :=
      exists_null_supported_orth_of_rank_succ_lt_card D S (by omega) x
    exact ⟨z, hz, hsupp, horth, projectionOfDesign_mulVec_eq_zero_of_transpose D hnull⟩
  · have hcompl : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hS]
    exact exists_fixed_supported_orth_of_card_compl_succ_lt_rank D S (by omega) x

/-! ## 2. The uniform bridge -/

/-- **THE UNIFORM BRIDGE.**  At the uniform weight the chart determinant of a triple is the atom
determinant over `216`: `216 · det(P[C] - 1/6) = det(S_C - 1)`.  The positive-diagonal congruence
carries the factor `(1/6)³`, and the square flip `det(M Mᵀ - 1) = det(Mᵀ M - 1)` turns the Gram of
the three atoms into their atom sum. -/
theorem uniformTripleDet_mul_216_eq_det_subsetSum_sub_one (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3) :
    216 * uniformTripleDet D C = (subsetSum D C - 1).det := by
  have hinj : Function.Injective (C.orderEmbOfFin hC) := (C.orderEmbOfFin hC).injective
  rw [uniformTripleDet_eq_det_gapBlock D hC, gapBlock_eq_projectionBlock_sub D hinj,
    ← weightDiagonal_eq_sixth D huniform, det_projectionBlock_sub_weightDiagonal]
  have hflip := det_mul_sub_scalar_comm_fin_three (selectedAtomRows D (C.orderEmbOfFin hC))
    (selectedAtomRows D (C.orderEmbOfFin hC))ᵀ 1
  rw [one_smul] at hflip
  rw [hflip, transpose_mul_selectedAtomRows D _ hinj, image_orderEmbOfFin_eq hC]
  simp only [huniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The gap of an atom sum is symmetric. -/
theorem subsetSum_sub_one_isHermitian (D : WeightedDesign m k) (C : Finset (Fin m)) :
    (subsetSum D C - 1).IsHermitian :=
  isHermitian_of_transpose_eq (by
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one])

/-! ## 3. The two-low plane lemma -/

/-- **THE TWO-LOW PLANE LEMMA.**  A two-low triple of a uniform `(6,3)` design has a negative
probe of its atom gap `S_C - 1` inside EVERY plane: for each vector `x` some `z ⊥ x` has
`zᵀ (S_C - 1) z < 0`.  This is the two-dimensional negative space of a two-low block, stated with
no eigenvalue.  The proof is the landed inertia lemma against the positive determinant. -/
theorem exists_neg_probe_orth_of_isTwoLow (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hlow : IsTwoLow D C) (x : Fin 3 → ℝ) :
    ∃ z : Fin 3 → ℝ, z ⬝ᵥ x = 0 ∧ z ⬝ᵥ ((subsetSum D C - 1) *ᵥ z) < 0 := by
  by_contra hnone
  push Not at hnone
  have hdet : 0 < (subsetSum D C - 1).det := by
    rw [← uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform hC]
    have := hlow.det_pos
    positivity
  exact hlow.not_dominates
    (posSemidef_of_det_pos_of_nonneg_on_plane (subsetSum_sub_one_isHermitian D C) hdet x hnone)

/-! ## 3b. The heavy pair law -/

/-- The quadratic form of one atom matrix is the squared reading. -/
private theorem quad_atomMatrix (g z : Fin k → ℝ) :
    z ⬝ᵥ (atomMatrix g *ᵥ z) = (g ⬝ᵥ z) ^ 2 := by
  have hrow : atomMatrix g *ᵥ z = (g ⬝ᵥ z) • g := by
    funext i
    simp only [atomMatrix, Matrix.mulVec, Matrix.vecMulVec, dotProduct, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrow, dotProduct_smul, smul_eq_mul, dotProduct_comm z g]
  ring

/-- The quadratic form of an atom sum is the sum of the squared readings it selects. -/
private theorem quad_subsetSum (D : WeightedDesign m k) (C : Finset (Fin m)) (z : Fin k → ℝ) :
    z ⬝ᵥ (subsetSum D C *ᵥ z) = ∑ c ∈ C, (D.atom c ⬝ᵥ z) ^ 2 := by
  rw [subsetSum, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun c _ => quad_atomMatrix (D.atom c) z

/-- The uniform mirror in quadratic form: `zᵀ S_C z + zᵀ S_{Cᶜ} z = 6 |z|²`. -/
theorem quad_subsetSum_add_compl_of_uniform (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (C : Finset (Fin 6)) (z : Fin 3 → ℝ) :
    z ⬝ᵥ (subsetSum D C *ᵥ z) + z ⬝ᵥ (subsetSum D Cᶜ *ᵥ z) = 6 * (z ⬝ᵥ z) := by
  have hmirror := subsetSum_add_subsetSum_compl_of_uniformWeight D huniform C
  have hq := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => z ⬝ᵥ (M *ᵥ z)) hmirror
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hq
  rw [hq]
  norm_num

/-- **THE HEAVY PAIR LAW.**  Let `C` be a two-low triple of a uniform `(6,3)` design and let
`Cᶜ = {d, e, f}`.  Then the pair `{e, f}` is heavy: some probe `z` has
`(a_e · z)² + (a_f · z)² > 5 |z|²`.  The probe is the two-low probe orthogonal to `a_d`, and the
uniform mirror `S_C + S_{Cᶜ} = 6 · 1` moves its deficit onto the pair.  One two-low triple
suffices, and every pair inside the complement is heavy by relabelling. -/
theorem heavy_pair_of_isTwoLow (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {C : Finset (Fin 6)} (hC : C.card = 3) (hlow : IsTwoLow D C) {d e f : Fin 6}
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) (hcompl : Cᶜ = {d, e, f}) :
    ∃ z : Fin 3 → ℝ, 5 * (z ⬝ᵥ z) < (D.atom e ⬝ᵥ z) ^ 2 + (D.atom f ⬝ᵥ z) ^ 2 := by
  obtain ⟨z, hzd, hneg⟩ := exists_neg_probe_orth_of_isTwoLow D huniform hC hlow (D.atom d)
  refine ⟨z, ?_⟩
  have hmirror := quad_subsetSum_add_compl_of_uniform D huniform C z
  rw [hcompl, quad_subsetSum D {d, e, f} z, Finset.sum_insert (by simp [hde, hdf]),
    Finset.sum_insert (by simp [hef]), Finset.sum_singleton] at hmirror
  have hdzero : D.atom d ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hzd
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hneg
  rw [hdzero] at hmirror
  nlinarith [hneg, hmirror]

/-- **THE LEVERAGE FORM.**  The two atoms of a heavy pair carry leverages that add to more than
five, by Cauchy-Schwarz against the heavy probe. -/
theorem leverage_add_gt_five_of_isTwoLow (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hlow : IsTwoLow D C) {d e f : Fin 6} (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hcompl : Cᶜ = {d, e, f}) :
    5 < leverageOf (D.atom e) + leverageOf (D.atom f) := by
  obtain ⟨z, hz⟩ := heavy_pair_of_isTwoLow D huniform hC hlow hde hdf hef hcompl
  have hcs : ∀ g : Fin 3 → ℝ, (g ⬝ᵥ z) ^ 2 ≤ leverageOf g * (z ⬝ᵥ z) := by
    intro g
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g z
    simpa [dotProduct, leverageOf, pow_two] using this
  have hzz : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
  have he := hcs (D.atom e)
  have hf := hcs (D.atom f)
  have hpos : 0 < z ⬝ᵥ z := by
    rcases hzz.lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq] at he hf hz
      nlinarith [sq_nonneg (D.atom e ⬝ᵥ z), sq_nonneg (D.atom f ⬝ᵥ z)]
  by_contra hle
  push Not at hle
  nlinarith [mul_le_mul_of_nonneg_right hle hpos.le]

/-- **THE SHARE FORM.**  At the uniform weight the two shares of a heavy pair add to more than
`5/6`.  This is the heavy complementary pair of the Stage H record, from ONE two-low triple. -/
theorem share_add_gt_five_sixths_of_isTwoLow (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hlow : IsTwoLow D C) {d e f : Fin 6} (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hcompl : Cᶜ = {d, e, f}) :
    5 / 6 < projectionOfDesign D e e + projectionOfDesign D f f := by
  rw [projectionOfDesign_diagonal, projectionOfDesign_diagonal, huniform e, huniform f]
  have := leverage_add_gt_five_of_isTwoLow D huniform hC hlow hde hdf hef hcompl
  linarith

/-- **THE LOEWNER FORM.**  The frame operator of a heavy pair is not bounded by `5`. -/
theorem not_posSemidef_five_sub_pair_of_isTwoLow (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hlow : IsTwoLow D C) {d e f : Fin 6} (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hcompl : Cᶜ = {d, e, f}) :
    ¬ ((5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (atomMatrix (D.atom e) + atomMatrix (D.atom f))).PosSemidef := by
  intro hpsd
  obtain ⟨z, hz⟩ := heavy_pair_of_isTwoLow D huniform hC hlow hde hdf hef hcompl
  have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 z
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, quad_atomMatrix,
    quad_atomMatrix] at hnonneg
  linarith

/-! ## 4. Two two-low triples: the common probe and the outside law -/

/-- **THE NEGATIVE PLANE, AS A PAIR.**  A symmetric `3 x 3` form with a positive determinant that
is not positive semidefinite is negative on every nonzero combination of two fixed vectors. -/
theorem exists_negative_plane_of_det_pos_of_not_posSemidef {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) (hdet : 0 < form.det) (hnot : ¬ form.PosSemidef) :
    ∃ u v : Fin 3 → ℝ, ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      α • u + β • v ≠ 0 ∧ (α • u + β • v) ⬝ᵥ (form *ᵥ (α • u + β • v)) < 0 := by
  obtain ⟨i, j, l, hij, _hil, _hjl, hi, hj, _hl⟩ :=
    (det_pos_and_not_posSemidef_iff hherm).mp ⟨hdet, hnot⟩
  refine ⟨⇑(hherm.eigenvectorBasis i), ⇑(hherm.eigenvectorBasis j), fun α β hcoeff => ?_⟩
  refine ⟨eigen_combination_ne_zero hherm hij hcoeff, ?_⟩
  rw [dotProduct_mulVec_eigen_combination hherm hij]
  rcases hcoeff with hα | hβ
  · have : 0 < α ^ 2 := by positivity
    nlinarith [sq_nonneg β, mul_nonpos_of_nonpos_of_nonneg hj.le (sq_nonneg β)]
  · have : 0 < β ^ 2 := by positivity
    nlinarith [sq_nonneg α, mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg α)]

/-- **THE COMMON PROBE.**  Two negative planes in `ℝ³` meet: two forms, each negative on a plane,
share a nonzero probe on which both are negative. -/
theorem exists_common_negative_probe {form form' : Matrix (Fin 3) (Fin 3) ℝ}
    {u v u' v' : Fin 3 → ℝ}
    (hplane : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      α • u + β • v ≠ 0 ∧ (α • u + β • v) ⬝ᵥ (form *ᵥ (α • u + β • v)) < 0)
    (hplane' : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      α • u' + β • v' ≠ 0 ∧ (α • u' + β • v') ⬝ᵥ (form' *ᵥ (α • u' + β • v')) < 0) :
    ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ z ⬝ᵥ (form *ᵥ z) < 0 ∧ z ⬝ᵥ (form' *ᵥ z) < 0 := by
  have hdep : ¬ LinearIndependent ℝ ![u, v, u', v'] := by
    intro hind
    have := hind.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, idx, hidx⟩ := Fintype.not_linearIndependent_iff.mp hdep
  simp only [Fin.sum_univ_four] at hg0
  have hg : g 0 • u + g 1 • v + g 2 • u' + g 3 • v' = 0 := hg0
  have hfirst : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hsecond : g 2 ≠ 0 ∨ g 3 ≠ 0 := by
      by_contra hz2
      push Not at hz2
      fin_cases idx <;> simp_all
    have hcomb : g 2 • u' + g 3 • v' = 0 := by
      rw [hzero.1, hzero.2, zero_smul, zero_smul, zero_add, zero_add] at hg
      exact hg
    exact (hplane' (g 2) (g 3) hsecond).1 hcomb
  have hsecond : (-g 2) ≠ 0 ∨ (-g 3) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have h2 : g 2 = 0 := by linarith [hzero.1]
    have h3 : g 3 = 0 := by linarith [hzero.2]
    have hcomb : g 0 • u + g 1 • v = 0 := by
      rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hg
      exact hg
    exact (hplane (g 0) (g 1) hfirst).1 hcomb
  have hsame : g 0 • u + g 1 • v = (-g 2) • u' + (-g 3) • v' := by
    rw [neg_smul, neg_smul]
    linear_combination (norm := module) hg
  refine ⟨g 0 • u + g 1 • v, (hplane (g 0) (g 1) hfirst).1, (hplane (g 0) (g 1) hfirst).2, ?_⟩
  rw [hsame]
  exact (hplane' (-g 2) (-g 3) hsecond).2

/-- **TWO TWO-LOW TRIPLES SHARE A NEGATIVE PROBE.**  Any two two-low triples of a uniform
`(6,3)` design carry one nonzero probe on which both atom gaps are negative. -/
theorem exists_common_probe_of_isTwoLow (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C T : Finset (Fin 6)} (hC : C.card = 3)
    (hT : T.card = 3) (hlowC : IsTwoLow D C) (hlowT : IsTwoLow D T) :
    ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ z ⬝ᵥ ((subsetSum D C - 1) *ᵥ z) < 0
      ∧ z ⬝ᵥ ((subsetSum D T - 1) *ᵥ z) < 0 := by
  have hdetC : 0 < (subsetSum D C - 1).det := by
    rw [← uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform hC]
    have := hlowC.det_pos
    positivity
  have hdetT : 0 < (subsetSum D T - 1).det := by
    rw [← uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform hT]
    have := hlowT.det_pos
    positivity
  obtain ⟨u, v, hplane⟩ := exists_negative_plane_of_det_pos_of_not_posSemidef
    (subsetSum_sub_one_isHermitian D C) hdetC hlowC.not_dominates
  obtain ⟨u', v', hplane'⟩ := exists_negative_plane_of_det_pos_of_not_posSemidef
    (subsetSum_sub_one_isHermitian D T) hdetT hlowT.not_dominates
  exact exists_common_negative_probe hplane hplane'

/-- The uniform Parseval law in quadratic form: `Σ_c (a_c · z)² = 6 |z|²`. -/
theorem sum_sq_reading_eq_six_of_uniform (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (z : Fin 3 → ℝ) :
    ∑ c, (D.atom c ⬝ᵥ z) ^ 2 = 6 * (z ⬝ᵥ z) := by
  have h := quad_subsetSum_add_compl_of_uniform D huniform Finset.univ z
  rw [quad_subsetSum, quad_subsetSum, Finset.compl_univ, Finset.sum_empty, add_zero] at h
  exact h

/-- **THE OUTSIDE LAW.**  Let `C` and `T` be two two-low triples of a uniform `(6,3)` design.  On
their common negative probe `z`,

  `Σ_{x ∉ C ∪ T} (a_x · z)² > 4 |z|² + Σ_{x ∈ C ∩ T} (a_x · z)²`.

The atoms outside both triples carry more than four units of the probe's mass, plus all of the
shared atoms' mass.  Two disjoint triples leave nothing outside, and the law recovers the landed
fact that two two-low triples are never disjoint. -/
theorem outside_law_of_isTwoLow (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {C T : Finset (Fin 6)} (hC : C.card = 3) (hT : T.card = 3) (hlowC : IsTwoLow D C)
    (hlowT : IsTwoLow D T) :
    ∃ z : Fin 3 → ℝ, z ≠ 0 ∧
      4 * (z ⬝ᵥ z) + ∑ x ∈ C ∩ T, (D.atom x ⬝ᵥ z) ^ 2 < ∑ x ∈ (C ∪ T)ᶜ, (D.atom x ⬝ᵥ z) ^ 2 := by
  obtain ⟨z, hz, hnegC, hnegT⟩ := exists_common_probe_of_isTwoLow D huniform hC hT hlowC hlowT
  refine ⟨z, hz, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, quad_subsetSum] at hnegC hnegT
  have hunion := Finset.sum_union_inter (s₁ := C) (s₂ := T) (f := fun x => (D.atom x ⬝ᵥ z) ^ 2)
  have hsplit : ∑ x ∈ C ∪ T, (D.atom x ⬝ᵥ z) ^ 2 + ∑ x ∈ (C ∪ T)ᶜ, (D.atom x ⬝ᵥ z) ^ 2
      = 6 * (z ⬝ᵥ z) := by
    rw [Finset.sum_add_sum_compl]
    exact sum_sq_reading_eq_six_of_uniform D huniform z
  linarith

/-- **THE SHARE-ONE LAW.**  When two two-low triples share exactly the atom `a` and miss the
atom `f`, the probe mass of `f` exceeds four units plus the mass of `a`. -/
theorem shareOne_outside_law (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6)
    {C T : Finset (Fin 6)} (hC : C.card = 3) (hT : T.card = 3) (hlowC : IsTwoLow D C)
    (hlowT : IsTwoLow D T) {a f : Fin 6} (hinter : C ∩ T = {a}) (hout : (C ∪ T)ᶜ = {f}) :
    ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ 4 * (z ⬝ᵥ z) + (D.atom a ⬝ᵥ z) ^ 2 < (D.atom f ⬝ᵥ z) ^ 2 := by
  obtain ⟨z, hz, hlaw⟩ := outside_law_of_isTwoLow D huniform hC hT hlowC hlowT
  rw [hinter, hout, Finset.sum_singleton, Finset.sum_singleton] at hlaw
  exact ⟨z, hz, hlaw⟩

/-- Cauchy-Schwarz for one reading: `(g · z)² ≤ |g|² |z|²`. -/
private theorem sq_reading_le_leverage_mul (g z : Fin 3 → ℝ) :
    (g ⬝ᵥ z) ^ 2 ≤ leverageOf g * (z ⬝ᵥ z) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g z
  simpa [dotProduct, leverageOf, pow_two] using this

private theorem dotProduct_self_pos_of_ne_zero {z : Fin 3 → ℝ} (hz : z ≠ 0) : 0 < z ⬝ᵥ z := by
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ z i * z i := fun i _ => mul_self_nonneg (z i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  simp only [dotProduct]
  exact Finset.sum_pos' hnonneg ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- **THE SHARE-ONE SHARE LAW.**  When two two-low triples of a uniform `(6,3)` design share
exactly one atom, the atom outside both has share above `2/3`.  The measured extremal of the
share-one case of U sits at this boundary, with share `0.6673` and both two-low determinants at
zero (log `si3_shareone.log`). -/
theorem share_gt_two_thirds_of_shareOne (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {C T : Finset (Fin 6)} (hC : C.card = 3)
    (hT : T.card = 3) (hlowC : IsTwoLow D C) (hlowT : IsTwoLow D T) {a f : Fin 6}
    (hinter : C ∩ T = {a}) (hout : (C ∪ T)ᶜ = {f}) :
    2 / 3 < projectionOfDesign D f f := by
  obtain ⟨z, hz, hlaw⟩ := shareOne_outside_law D huniform hC hT hlowC hlowT hinter hout
  have hpos := dotProduct_self_pos_of_ne_zero hz
  have hcs := sq_reading_le_leverage_mul (D.atom f) z
  have hlev : 4 < leverageOf (D.atom f) := by
    by_contra hle
    push Not at hle
    nlinarith [sq_nonneg (D.atom a ⬝ᵥ z), mul_le_mul_of_nonneg_right hle hpos.le]
  rw [projectionOfDesign_diagonal, huniform f]
  linarith

/-! ## 5. The two family laws, and U from them -/

/-- The six beating candidates of a share-two configuration `{a, b, c}`, `{a, b, d}` with last
pair `{e, f}`: the four triples through `{e, f}` and the two triples `{c, d, e}`, `{c, d, f}`. -/
def shareTwoSixFamily (a b c d e f : Fin 6) : Finset (Finset (Fin 6)) :=
  {{a, e, f}, {b, e, f}, {c, e, f}, {d, e, f}, {c, d, e}, {c, d, f}}

/-- The four cross candidates of a share-one configuration `{a, b, c}`, `{a, d, e}` with outside
atom `f`: the triples `{x, y, f}` with `x ∈ {b, c}` and `y ∈ {d, e}`. -/
def shareOneCrossFamily (b c d e f : Fin 6) : Finset (Finset (Fin 6)) :=
  {{b, d, f}, {b, e, f}, {c, d, f}, {c, e, f}}

/-- **THE SIX-FAMILY LAW, the share-two case of U.**  When `{a, b, c}` and `{a, b, d}` are two-low
and the first has the larger determinant, one of the six candidates has a larger determinant
still.

MEASURED, NOT PROVED (log `si3_sharetwo.log`, 96 starts over real frames).  Least excess
`0.00231`, which is the U-gap infimum of the whole uniform problem: all six candidates tie at the
top of its extremal.  The KKT point of the excess on the boundary `D_{abd} = 0` is solved at 800
bits with all six multipliers positive (log `si3_ugap_kkt.log`), and its value is
`0.0023053164283110681001261213…`, the least root of the IRREDUCIBLE quartic
`324113819904 g⁴ - 31131122688 g³ + 1094219604 g² - 14734620 g + 28525`.  The family is minimal among the tested ones: the four
triples through `{e, f}` alone fail by `0.0371`, the four triples inside `{c, d, e, f}` alone fail
by `0.0371`, the family without `{c, e, f}` fails by `0.106`, the family without `{d, e, f}` fails
by `0.095`, and the four `{c,d,e}, {c,d,f}, {a,e,f}, {b,e,f}` fail by `0.134`
(log `si3_sharetwo_b.log`). -/
def UniformShareTwoSixFamily : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup →
      IsTwoLow D {a, b, c} → IsTwoLow D {a, b, d} →
        uniformTripleDet D {a, b, d} ≤ uniformTripleDet D {a, b, c} →
          ∃ T ∈ shareTwoSixFamily a b c d e f,
            uniformTripleDet D {a, b, c} < uniformTripleDet D T

/-- **THE CROSS-FAMILY LAW, the share-one case of U.**  When `{a, b, c}` and `{a, d, e}` are
two-low and the first has the larger determinant, one of the four cross candidates through the
outside atom `f` has a larger determinant still.

MEASURED, NOT PROVED (logs `si3_shareone.log`, `si3_shareone_b.log`).  Least excess `0.02289`,
TEN times the share-two floor, at a limit where both two-low determinants vanish and the outside
share is `0.6673`, which is the boundary `2/3` of the landed share law
`Gtz.share_gt_two_thirds_of_shareOne`.  The two complements `{b, c, f}`, `{d, e, f}` alone fail by
`0.139`. -/
def UniformShareOneCrossFamily : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup →
      IsTwoLow D {a, b, c} → IsTwoLow D {a, d, e} →
        uniformTripleDet D {a, d, e} ≤ uniformTripleDet D {a, b, c} →
          ∃ T ∈ shareOneCrossFamily b c d e f,
            uniformTripleDet D {a, b, c} < uniformTripleDet D T

private theorem card_three_of_ne {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset (Fin 6)).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩

/-- Every member of the six family is a triple. -/
theorem card_of_mem_shareTwoSixFamily {a b c d e f : Fin 6} (hnodup : [a, b, c, d, e, f].Nodup)
    {T : Finset (Fin 6)} (hT : T ∈ shareTwoSixFamily a b c d e f) : T.card = 3 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hnodup
  obtain ⟨⟨hab, hac, had, hae, haf, -⟩, ⟨hbc, hbd, hbe, hbf, -⟩, ⟨hcd, hce, hcf, -⟩,
    ⟨hde, hdf, -⟩, ⟨hef, -⟩, -, -⟩ := hnodup
  simp only [shareTwoSixFamily, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact card_three_of_ne hae haf hef
  · exact card_three_of_ne hbe hbf hef
  · exact card_three_of_ne hce hcf hef
  · exact card_three_of_ne hde hdf hef
  · exact card_three_of_ne hcd hce hde
  · exact card_three_of_ne hcd hcf hdf

/-- Every member of the cross family is a triple. -/
theorem card_of_mem_shareOneCrossFamily {a b c d e f : Fin 6}
    (hnodup : [a, b, c, d, e, f].Nodup) {T : Finset (Fin 6)}
    (hT : T ∈ shareOneCrossFamily b c d e f) : T.card = 3 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hnodup
  obtain ⟨-, ⟨hbc, hbd, hbe, hbf, -⟩, ⟨hcd, hce, hcf, -⟩, ⟨hde, hdf, -⟩, ⟨hef, -⟩, -, -⟩ :=
    hnodup
  simp only [shareOneCrossFamily, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact card_three_of_ne hbd hbf hdf
  · exact card_three_of_ne hbe hbf hef
  · exact card_three_of_ne hcd hcf hdf
  · exact card_three_of_ne hce hcf hef

/-- Six pairwise distinct labels form a list without repetition. -/
private theorem nodup_six {a b c d e f : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    [a, b, c, d, e, f].Nodup := by
  simp [List.nodup_cons, hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]

/-- The last two labels: a four-set of six labels leaves exactly two, both new. -/
private theorem exists_last_pair {a b c d : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e f : Fin 6, [a, b, c, d, e, f].Nodup := by
  have hcard : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have hcompl : ({a, b, c, d} : Finset (Fin 6))ᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  obtain ⟨e, f, hef, heq⟩ := Finset.card_eq_two.mp hcompl
  have he : e ∉ ({a, b, c, d} : Finset (Fin 6)) := by
    rw [← Finset.mem_compl, heq]; simp
  have hf : f ∉ ({a, b, c, d} : Finset (Fin 6)) := by
    rw [← Finset.mem_compl, heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he hf
  exact ⟨e, f, nodup_six hab hac had (fun h => he.1 h.symm) (fun h => hf.1 h.symm) hbc hbd
    (fun h => he.2.1 h.symm) (fun h => hf.2.1 h.symm) hcd (fun h => he.2.2.1 h.symm)
    (fun h => hf.2.2.1 h.symm) (fun h => he.2.2.2 h.symm) (fun h => hf.2.2.2 h.symm) hef⟩

/-- **THE SHARE-ONE LABELS.**  Two triples of six labels that meet in exactly one atom are
`{a, b, c}` and `{a, d, e}` with a sixth label `f`, all six distinct. -/
theorem exists_labels_of_inter_card_one {S T : Finset (Fin 6)} (hS : S.card = 3)
    (hT : T.card = 3) (hinter : (S ∩ T).card = 1) :
    ∃ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup ∧ S = {a, b, c} ∧ T = {a, d, e} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hinter
  have haS : a ∈ S := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).1
  have haT : a ∈ T := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).2
  have hSe : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem haS, hS]
  have hTe : (T.erase a).card = 2 := by rw [Finset.card_erase_of_mem haT, hT]
  obtain ⟨b, c, hbc, hbcS⟩ := Finset.card_eq_two.mp hSe
  obtain ⟨d, e, hde, hdeT⟩ := Finset.card_eq_two.mp hTe
  have hbmem : b ∈ S.erase a := by rw [hbcS]; simp
  have hcmem : c ∈ S.erase a := by rw [hbcS]; simp
  have hdmem : d ∈ T.erase a := by rw [hdeT]; simp
  have hemem : e ∈ T.erase a := by rw [hdeT]; simp
  have hnotT : ∀ x, x ∈ S.erase a → x ∉ T := by
    intro x hx hxT
    have hxinter : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2, hxT⟩
    rw [ha, Finset.mem_singleton] at hxinter
    exact (Finset.mem_erase.mp hx).1 hxinter
  have hSeq : S = {a, b, c} := by
    rw [← Finset.insert_erase haS, hbcS]
  have hTeq : T = {a, d, e} := by
    rw [← Finset.insert_erase haT, hdeT]
  have hab : a ≠ b := fun h => (Finset.mem_erase.mp hbmem).1 h.symm
  have hac : a ≠ c := fun h => (Finset.mem_erase.mp hcmem).1 h.symm
  have had : a ≠ d := fun h => (Finset.mem_erase.mp hdmem).1 h.symm
  have hae : a ≠ e := fun h => (Finset.mem_erase.mp hemem).1 h.symm
  have hbT := hnotT b hbmem
  have hcT := hnotT c hcmem
  have hdT : d ∈ T := (Finset.mem_erase.mp hdmem).2
  have heT : e ∈ T := (Finset.mem_erase.mp hemem).2
  have hbd : b ≠ d := fun h => hbT (h ▸ hdT)
  have hbe : b ≠ e := fun h => hbT (h ▸ heT)
  have hcd : c ≠ d := fun h => hcT (h ▸ hdT)
  have hce : c ≠ e := fun h => hcT (h ▸ heT)
  have hcard5 : ({a, b, c, d, e} : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  have hcompl : ({a, b, c, d, e} : Finset (Fin 6))ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard5]
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hcompl
  have hfnot : f ∉ ({a, b, c, d, e} : Finset (Fin 6)) := by
    rw [← Finset.mem_compl, hf]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfnot
  exact ⟨a, b, c, d, e, f, nodup_six hab hac had hae (fun h => hfnot.1 h.symm) hbc hbd hbe
    (fun h => hfnot.2.1 h.symm) hcd hce (fun h => hfnot.2.2.1 h.symm) hde
    (fun h => hfnot.2.2.2.1 h.symm) (fun h => hfnot.2.2.2.2 h.symm), hSeq, hTeq⟩

/-- **U IS THE CONJUNCTION OF THE TWO FAMILY LAWS.**  At a TOP1 failure a second two-low triple
meets the two-low argmax in one or two atoms (`Gtz.inter_card_mem_of_isTwoLow_of_isTwoLow`), and
each family law then supplies a triple whose determinant beats the argmax.  So
`Gtz.UniformTopOneUniqueTwoNegative` follows. -/
theorem uniformTopOneUniqueTwoNegative_of_familyLaws (hsix : UniformShareTwoSixFamily)
    (hcross : UniformShareOneCrossFamily) : UniformTopOneUniqueTwoNegative := by
  intro D huniform C1 hC1mem hmax hnot T hTmem hne hpos
  by_contra hTnd
  have hC1 := mem_uniformTriples.mp hC1mem
  have hT := mem_uniformTriples.mp hTmem
  have hTlow : IsTwoLow D T := ⟨hpos, hTnd⟩
  have hC1low : IsTwoLow D C1 := ⟨lt_of_lt_of_le hpos (hmax T hTmem), hnot⟩
  have hTle : uniformTripleDet D T ≤ uniformTripleDet D C1 := hmax T hTmem
  have hbeat : ∀ T' : Finset (Fin 6), T'.card = 3 →
      uniformTripleDet D C1 < uniformTripleDet D T' → False :=
    fun T' hT' hlt => absurd (hmax T' (mem_uniformTriples.mpr hT')) (not_le.mpr hlt)
  rcases inter_card_mem_of_isTwoLow_of_isTwoLow D huniform hC1 hT (Ne.symm hne) hC1low hTlow
    with h1 | h2
  · obtain ⟨a, b, c, d, e, f, hnodup, hSeq, hTeq⟩ := exists_labels_of_inter_card_one hC1 hT h1
    subst hSeq hTeq
    obtain ⟨T', hT'mem, hlt⟩ := hcross D huniform a b c d e f hnodup hC1low hTlow hTle
    exact hbeat T' (card_of_mem_shareOneCrossFamily hnodup hT'mem) hlt
  · obtain ⟨a, b, c, x, hab, hac, hbc, hax, hbx, hSeq, hTeq⟩ :=
      exists_labels_of_inter_card_two hC1 hT h2
    have hcx : c ≠ x := by
      intro hcx
      apply hne
      rw [hTeq, hSeq, hcx]
    obtain ⟨e, f, hnodup⟩ := exists_last_pair hab hac hax hbc hbx hcx
    subst hSeq hTeq
    obtain ⟨T', hT'mem, hlt⟩ := hsix D huniform a b c x e f hnodup hC1low hTlow hTle
    exact hbeat T' (card_of_mem_shareTwoSixFamily hnodup hT'mem) hlt

end Gtz
