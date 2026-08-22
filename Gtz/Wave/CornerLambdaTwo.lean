/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerDeterminantKill
import Gtz.Wave.CornerReducedSystem
import Gtz.Design.KFourChartClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

/-!
# The corner gap scale against the value two

The corner endgame asks for `2 < lam` at every corner of a primitive `(6,3)` tie.
This module supplies the WITNESS that decides which proofs of that inequality can
exist.

## The witness

Six explicit vectors and six explicit nonnegative weights.  Two of the weights are
zero, and every other clause of the corner package holds:

* the weights are nonnegative and sum to one, and the weighted atoms resolve the
  identity, so Parseval holds
* the triple `{0, 1, 2}` has a rank-one gap with a unit axis and gap scale `5/3`
* `5/3 < 2`
* no triple dominates strictly, so all twenty refusals hold
* no two atoms are parallel
* every atom has leverage above one, so the atoms are all heavy
* every atom carries a weighted share of one or less
* the background `S_all - 2` is positive definite
* every five-set gap has a positive determinant, so every five-set clause is
  strict
* the background law holds, with equality.

The single clause that fails is `0 < weight c` at the two labels 1 and 2.

## What the witness decides

A proof of `2 < lam` whose ingredients are the clauses in the list above proves
`2 < 5/3` at the witness.  A proof of `2 < lam` must therefore consume strict
weight positivity at the two vanishing labels, and it cannot consume it through
any consequence that survives the limit.

The complement gap of the witness is singular.  The strict branch of the corner
dichotomy, `det (S_{Cᶜ} - 1) < 0`, is NOT refuted by this witness.  The
conditional statement "a corner tie with `lam ≤ 2` has a singular complement gap"
survives it.

## The construction behind the witness

The witness is a rigid `(4,3)` tie padded by two weightless atoms.  Four atoms
with weights `(1/2, 1/6, 1/6, 1/6)` carry the whole Parseval identity, and their
four triples are exactly singular.  The two weightless atoms split the rank-two
form `1 + lam * u uᵀ - g₀ g₀ᵀ`.  The gap scale of such a corner is free above
`leverageOf g₀ - 1`, and `leverageOf g₀ = 5/3` here.

## Field control

The recorded complex corner tie has gap scale `6.69`, which is above two.  The
inequality `2 < lam` is not refuted over the complex numbers.  This module claims
no realness ingredient.  The witness lives over the real numbers, so it
constrains real proofs and complex proofs alike.
-/

namespace Gtz

open Matrix Finset

/-! ## Part 1 — the three square roots the witness uses -/

/-- The square root of three, named for the witness coordinates. -/
noncomputable def rootThree : ℝ := Real.sqrt 3

/-- The square root of ten, named for the witness coordinates. -/
noncomputable def rootTen : ℝ := Real.sqrt 10

/-- The square root of fifteen, named for the witness coordinates. -/
noncomputable def rootFifteen : ℝ := Real.sqrt 15

theorem rootThree_mul_self : rootThree * rootThree = 3 :=
  Real.mul_self_sqrt (by norm_num)

theorem rootTen_mul_self : rootTen * rootTen = 10 :=
  Real.mul_self_sqrt (by norm_num)

theorem rootFifteen_mul_self : rootFifteen * rootFifteen = 15 :=
  Real.mul_self_sqrt (by norm_num)

theorem rootThree_sq_eq : rootThree ^ 2 = 3 := by
  rw [pow_two]; exact rootThree_mul_self

theorem rootTen_sq_eq : rootTen ^ 2 = 10 := by
  rw [pow_two]; exact rootTen_mul_self

theorem rootFifteen_sq_eq : rootFifteen ^ 2 = 15 := by
  rw [pow_two]; exact rootFifteen_mul_self

theorem rootThree_pos : 0 < rootThree := Real.sqrt_pos.mpr (by norm_num)

theorem rootTen_pos : 0 < rootTen := Real.sqrt_pos.mpr (by norm_num)

theorem rootFifteen_pos : 0 < rootFifteen := Real.sqrt_pos.mpr (by norm_num)

/-- The root of three is under two.  The five-set determinants need this bound. -/
theorem rootThree_lt_two : rootThree < 2 := by
  nlinarith [rootThree_sq_eq, rootThree_pos, sq_nonneg (rootThree - 2)]

/-- Twice the root of three is not three.  Two primitivity certificates need it. -/
theorem two_mul_rootThree_ne_three : 2 * rootThree ≠ 3 := by
  intro h
  have h2 : (2 * rootThree) * (2 * rootThree) = 3 * 3 := by rw [h]
  rw [show (2 * rootThree) * (2 * rootThree) = 4 * (rootThree * rootThree) by ring,
    rootThree_mul_self] at h2
  norm_num at h2

/-! ## Part 2 — the witness -/

/-- The six atoms of the weight-boundary witness. -/
noncomputable def cornerFloorAtom : Fin 6 → (Fin 3 → ℝ) :=
  ![![0, 0, rootFifteen / 3],
    ![6 * rootTen / 25, 4 / 5, 3 * rootTen / 25],
    ![-(8 * rootTen) / 25, 3 / 5, -(4 * rootTen) / 25],
    ![2, 0, -rootThree / 3],
    ![-1, rootThree, -rootThree / 3],
    ![-1, -rootThree, -rootThree / 3]]

/-- The six weights of the weight-boundary witness.  Labels 1 and 2 carry zero. -/
noncomputable def cornerFloorWeight : Fin 6 → ℝ :=
  ![1 / 2, 0, 0, 1 / 6, 1 / 6, 1 / 6]

/-- The corner axis of the witness, a unit vector. -/
noncomputable def cornerFloorAxis : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]

/-- The gap scale of the witness corner. -/
noncomputable def cornerFloorScale : ℝ := 5 / 3

/-- The unweighted atom sum of a label set, for the witness. -/
noncomputable def cornerFloorSum (T : Finset (Fin 6)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ c ∈ T, atomMatrix (cornerFloorAtom c)

/-- The gap of a label set, for the witness. -/
noncomputable def cornerFloorGap (T : Finset (Fin 6)) : Matrix (Fin 3) (Fin 3) ℝ :=
  cornerFloorSum T - 1

/-! ## Part 3 — the six atom matrices -/

private theorem atom_matrix_ext {v : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j, v i * v j = M i j) : atomMatrix v = M := by
  ext i j
  rw [atomMatrix, Matrix.vecMulVec_apply]
  exact h i j

theorem cornerFloorAtom_matrix_zero :
    atomMatrix (cornerFloorAtom 0) = !![0, 0, 0; 0, 0, 0; 0, 0, 5 / 3] := by
  refine atom_matrix_ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cornerFloorAtom] <;> nlinarith [rootFifteen_sq_eq]

theorem cornerFloorAtom_matrix_one :
    atomMatrix (cornerFloorAtom 1)
      = !![72 / 125, 24 * rootTen / 125, 36 / 125;
           24 * rootTen / 125, 16 / 25, 12 * rootTen / 125;
           36 / 125, 12 * rootTen / 125, 18 / 125] := by
  refine atom_matrix_ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cornerFloorAtom] <;> nlinarith [rootTen_sq_eq]

theorem cornerFloorAtom_matrix_two :
    atomMatrix (cornerFloorAtom 2)
      = !![128 / 125, -(24 * rootTen) / 125, 64 / 125;
           -(24 * rootTen) / 125, 9 / 25, -(12 * rootTen) / 125;
           64 / 125, -(12 * rootTen) / 125, 32 / 125] := by
  refine atom_matrix_ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cornerFloorAtom] <;> nlinarith [rootTen_sq_eq]

theorem cornerFloorAtom_matrix_three :
    atomMatrix (cornerFloorAtom 3)
      = !![4, 0, -(2 * rootThree) / 3; 0, 0, 0; -(2 * rootThree) / 3, 0, 1 / 3] := by
  refine atom_matrix_ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cornerFloorAtom] <;> nlinarith [rootThree_sq_eq]

theorem cornerFloorAtom_matrix_four :
    atomMatrix (cornerFloorAtom 4)
      = !![1, -rootThree, rootThree / 3;
           -rootThree, 3, -1;
           rootThree / 3, -1, 1 / 3] := by
  refine atom_matrix_ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cornerFloorAtom] <;> nlinarith [rootThree_sq_eq]

theorem cornerFloorAtom_matrix_five :
    atomMatrix (cornerFloorAtom 5)
      = !![1, rootThree, rootThree / 3;
           rootThree, 3, 1;
           rootThree / 3, 1, 1 / 3] := by
  refine atom_matrix_ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cornerFloorAtom] <;> nlinarith [rootThree_sq_eq]

theorem cornerFloorAxis_matrix :
    atomMatrix cornerFloorAxis
      = !![9 / 25, 0, 12 / 25; 0, 0, 0; 12 / 25, 0, 16 / 25] := by
  refine atom_matrix_ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [cornerFloorAxis] <;> norm_num

/-! ## Part 4 — atom sums over explicit triples -/

theorem cornerFloorSum_triple (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cornerFloorSum {a, b, c}
      = atomMatrix (cornerFloorAtom a) + atomMatrix (cornerFloorAtom b)
        + atomMatrix (cornerFloorAtom c) := by
  classical
  rw [cornerFloorSum, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  abel

theorem cornerFloorGap_triple (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cornerFloorGap {a, b, c}
      = atomMatrix (cornerFloorAtom a) + atomMatrix (cornerFloorAtom b)
        + atomMatrix (cornerFloorAtom c) - 1 := by
  rw [cornerFloorGap, cornerFloorSum_triple a b c hab hac hbc]

/-! ## Part 5 — Parseval, the weights, and the corner equation -/

theorem cornerFloorWeight_nonneg (c : Fin 6) : 0 ≤ cornerFloorWeight c := by
  fin_cases c <;> simp [cornerFloorWeight] <;> norm_num

theorem cornerFloorWeight_one : cornerFloorWeight 1 = 0 := by
  simp [cornerFloorWeight]

theorem cornerFloorWeight_two : cornerFloorWeight 2 = 0 := by
  simp [cornerFloorWeight]

theorem cornerFloorWeight_sum_one : ∑ c, cornerFloorWeight c = 1 := by
  rw [Fin.sum_univ_six]
  simp [cornerFloorWeight]
  norm_num

/-- **PARSEVAL AT THE WITNESS.**  The weighted atoms resolve the identity. -/
theorem cornerFloor_isParseval :
    ∑ c, cornerFloorWeight c • atomMatrix (cornerFloorAtom c)
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Fin.sum_univ_six, cornerFloorAtom_matrix_zero, cornerFloorAtom_matrix_one,
    cornerFloorAtom_matrix_two, cornerFloorAtom_matrix_three, cornerFloorAtom_matrix_four,
    cornerFloorAtom_matrix_five]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerFloorWeight, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply] <;> ring

/-- The corner axis of the witness is a unit vector. -/
theorem cornerFloorAxis_unit : cornerFloorAxis ⬝ᵥ cornerFloorAxis = 1 := by
  simp [cornerFloorAxis, dotProduct, Fin.sum_univ_three]
  norm_num

/-- **THE CORNER EQUATION AT THE WITNESS.**  The triple `{0, 1, 2}` has a rank-one
gap along the unit axis, with gap scale `5/3`. -/
theorem cornerFloor_corner :
    cornerFloorGap {0, 1, 2} = cornerFloorScale • atomMatrix cornerFloorAxis := by
  rw [cornerFloorGap_triple 0 1 2 (by decide) (by decide) (by decide),
    cornerFloorAtom_matrix_zero, cornerFloorAtom_matrix_one, cornerFloorAtom_matrix_two,
    cornerFloorAxis_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerFloorScale, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply] <;> ring

/-- The gap scale of the witness is under two. -/
theorem cornerFloorScale_lt_two : cornerFloorScale < 2 := by
  rw [cornerFloorScale]; norm_num

theorem cornerFloorScale_pos : 0 < cornerFloorScale := by
  rw [cornerFloorScale]; norm_num

/-! ## Part 6 — leverages, all-heavy, and the weighted shares -/

theorem cornerFloor_leverage (c : Fin 6) :
    leverageOf (cornerFloorAtom c)
      = ![5 / 3, 34 / 25, 41 / 25, 13 / 3, 13 / 3, 13 / 3] c := by
  fin_cases c <;>
    simp [leverageOf, cornerFloorAtom, Fin.sum_univ_three] <;>
    nlinarith [rootThree_sq_eq, rootTen_sq_eq, rootFifteen_sq_eq]

/-- **THE WITNESS IS ALL HEAVY.**  Every atom has leverage above one. -/
theorem cornerFloor_allHeavy (c : Fin 6) : 1 < leverageOf (cornerFloorAtom c) := by
  rw [cornerFloor_leverage c]
  fin_cases c <;> norm_num

theorem cornerFloor_atom_ne_zero (c : Fin 6) : cornerFloorAtom c ≠ 0 := by
  intro hzero
  have hlev : leverageOf (cornerFloorAtom c) = 0 := by
    simp [leverageOf, hzero]
  have := cornerFloor_allHeavy c
  rw [hlev] at this
  linarith

/-- **THE SHARE CAP HOLDS AT THE WITNESS.**  Every weighted share is one or less. -/
theorem cornerFloor_share_le_one (c : Fin 6) :
    cornerFloorWeight c * leverageOf (cornerFloorAtom c) ≤ 1 := by
  rw [cornerFloor_leverage c]
  fin_cases c <;> simp [cornerFloorWeight] <;> norm_num

/-! ## Part 7 — no two atoms are parallel -/

private theorem not_parallel_of_minor {v w : Fin 3 → ℝ} (i j : Fin 3)
    (h : v i * w j - v j * w i ≠ 0) (s : ℝ) : w ≠ s • v := by
  intro hw
  refine h ?_
  rw [hw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem not_parallel_symm {v w : Fin 3 → ℝ} (hv : v ≠ 0)
    (h : ∀ s : ℝ, w ≠ s • v) (s : ℝ) : v ≠ s • w := by
  intro hvs
  rcases eq_or_ne s 0 with rfl | hs
  · exact hv (by simpa using hvs)
  · refine h s⁻¹ ?_
    rw [hvs, smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem three_sub_two_rootThree_ne_zero : (3 : ℝ) - 2 * rootThree ≠ 0 := by
  intro h
  exact two_mul_rootThree_ne_three (by linarith)

private theorem two_rootThree_sub_three_ne_zero : 2 * rootThree - (3 : ℝ) ≠ 0 := by
  intro h
  exact two_mul_rootThree_ne_three (by linarith)

private theorem cornerFloor_minor_ne (a b : Fin 6) (i j : Fin 3) (val : ℝ)
    (heq : cornerFloorAtom a i * cornerFloorAtom b j
      - cornerFloorAtom a j * cornerFloorAtom b i = val)
    (hval : val ≠ 0) (r : ℝ) : cornerFloorAtom b ≠ r • cornerFloorAtom a :=
  not_parallel_of_minor i j (by rw [heq]; exact hval) r

private theorem cornerFloor_pair_01 (r : ℝ) :
    cornerFloorAtom 1 ≠ r • cornerFloorAtom 0 :=
  cornerFloor_minor_ne 0 1 1 2 (-(4 / 15 * rootFifteen))
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootFifteen_pos]) r

private theorem cornerFloor_pair_02 (r : ℝ) :
    cornerFloorAtom 2 ≠ r • cornerFloorAtom 0 :=
  cornerFloor_minor_ne 0 2 1 2 (-(1 / 5 * rootFifteen))
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootFifteen_pos]) r

private theorem cornerFloor_pair_03 (r : ℝ) :
    cornerFloorAtom 3 ≠ r • cornerFloorAtom 0 :=
  cornerFloor_minor_ne 0 3 0 2 (-(2 / 3 * rootFifteen))
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootFifteen_pos]) r

private theorem cornerFloor_pair_04 (r : ℝ) :
    cornerFloorAtom 4 ≠ r • cornerFloorAtom 0 :=
  cornerFloor_minor_ne 0 4 0 2 (1 / 3 * rootFifteen)
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootFifteen_pos]) r

private theorem cornerFloor_pair_05 (r : ℝ) :
    cornerFloorAtom 5 ≠ r • cornerFloorAtom 0 :=
  cornerFloor_minor_ne 0 5 0 2 (1 / 3 * rootFifteen)
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootFifteen_pos]) r

private theorem cornerFloor_pair_12 (r : ℝ) :
    cornerFloorAtom 2 ≠ r • cornerFloorAtom 1 :=
  cornerFloor_minor_ne 1 2 0 1 (2 / 5 * rootTen)
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootTen_pos]) r

private theorem cornerFloor_pair_13 (r : ℝ) :
    cornerFloorAtom 3 ≠ r • cornerFloorAtom 1 :=
  cornerFloor_minor_ne 1 3 0 1 (-(8 / 5))
    (by simp [cornerFloorAtom] <;> ring) (by norm_num) r

private theorem cornerFloor_pair_14 (r : ℝ) :
    cornerFloorAtom 4 ≠ r • cornerFloorAtom 1 :=
  cornerFloor_minor_ne 1 4 0 2 (rootTen * (3 - 2 * rootThree) / 25)
    (by simp [cornerFloorAtom] <;> ring)
    (div_ne_zero (mul_ne_zero (ne_of_gt rootTen_pos) three_sub_two_rootThree_ne_zero)
      (by norm_num)) r

private theorem cornerFloor_pair_15 (r : ℝ) :
    cornerFloorAtom 5 ≠ r • cornerFloorAtom 1 :=
  cornerFloor_minor_ne 1 5 0 2 (rootTen * (3 - 2 * rootThree) / 25)
    (by simp [cornerFloorAtom] <;> ring)
    (div_ne_zero (mul_ne_zero (ne_of_gt rootTen_pos) three_sub_two_rootThree_ne_zero)
      (by norm_num)) r

private theorem cornerFloor_pair_23 (r : ℝ) :
    cornerFloorAtom 3 ≠ r • cornerFloorAtom 2 :=
  cornerFloor_minor_ne 2 3 0 1 (-(6 / 5))
    (by simp [cornerFloorAtom] <;> ring) (by norm_num) r

private theorem cornerFloor_pair_24 (r : ℝ) :
    cornerFloorAtom 4 ≠ r • cornerFloorAtom 2 :=
  cornerFloor_minor_ne 2 4 0 2 (4 * rootTen * (2 * rootThree - 3) / 75)
    (by simp [cornerFloorAtom] <;> ring)
    (div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt rootTen_pos))
        two_rootThree_sub_three_ne_zero)
      (by norm_num)) r

private theorem cornerFloor_pair_25 (r : ℝ) :
    cornerFloorAtom 5 ≠ r • cornerFloorAtom 2 :=
  cornerFloor_minor_ne 2 5 0 2 (4 * rootTen * (2 * rootThree - 3) / 75)
    (by simp [cornerFloorAtom] <;> ring)
    (div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt rootTen_pos))
        two_rootThree_sub_three_ne_zero)
      (by norm_num)) r

private theorem cornerFloor_pair_34 (r : ℝ) :
    cornerFloorAtom 4 ≠ r • cornerFloorAtom 3 :=
  cornerFloor_minor_ne 3 4 0 1 (2 * rootThree)
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootThree_pos]) r

private theorem cornerFloor_pair_35 (r : ℝ) :
    cornerFloorAtom 5 ≠ r • cornerFloorAtom 3 :=
  cornerFloor_minor_ne 3 5 0 1 (-(2 * rootThree))
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootThree_pos]) r

private theorem cornerFloor_pair_45 (r : ℝ) :
    cornerFloorAtom 5 ≠ r • cornerFloorAtom 4 :=
  cornerFloor_minor_ne 4 5 0 1 (2 * rootThree)
    (by simp [cornerFloorAtom] <;> ring) (by intro h; linarith [rootThree_pos]) r

/-- **NO TWO ATOMS OF THE WITNESS ARE PARALLEL.**  Every ordered pair of distinct
labels fails proportionality. -/
theorem cornerFloor_not_parallel (c d : Fin 6) (hcd : c ≠ d) (s : ℝ) :
    cornerFloorAtom d ≠ s • cornerFloorAtom c := by
  have key : ∀ a b : Fin 6, a < b → ∀ r : ℝ,
      cornerFloorAtom b ≠ r • cornerFloorAtom a := by
    intro a b hab r
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd hab (by decide)
        | exact cornerFloor_pair_01 r
        | exact cornerFloor_pair_02 r
        | exact cornerFloor_pair_03 r
        | exact cornerFloor_pair_04 r
        | exact cornerFloor_pair_05 r
        | exact cornerFloor_pair_12 r
        | exact cornerFloor_pair_13 r
        | exact cornerFloor_pair_14 r
        | exact cornerFloor_pair_15 r
        | exact cornerFloor_pair_23 r
        | exact cornerFloor_pair_24 r
        | exact cornerFloor_pair_25 r
        | exact cornerFloor_pair_34 r
        | exact cornerFloor_pair_35 r
        | exact cornerFloor_pair_45 r
  rcases lt_or_gt_of_ne hcd with h | h
  · exact key c d h s
  · exact not_parallel_symm (cornerFloor_atom_ne_zero d) (key d c h) s

/-! ## Part 8 — the twenty refusals -/

private theorem not_posDef_of_det_nonpos {M : Matrix (Fin 3) (Fin 3) ℝ} (h : M.det ≤ 0) :
    ¬ M.PosDef := fun hpd => absurd hpd.det_pos (not_lt.mpr h)

private theorem not_posDef_of_apply_two_two_nonpos {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h : M 2 2 ≤ 0) : ¬ M.PosDef := by
  refine not_posDef_of_nonpos_reading (z := ![0, 0, 1]) ?_ ?_
  · intro hz
    have h2 := congrFun hz 2
    simp at h2
  · have hval : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ ![0, 0, 1]) = M 2 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [hval]
    exact h

private theorem cornerFloorGap_two_two (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    cornerFloorGap {a, b, c} 2 2
      = cornerFloorAtom a 2 * cornerFloorAtom a 2
        + cornerFloorAtom b 2 * cornerFloorAtom b 2
        + cornerFloorAtom c 2 * cornerFloorAtom c 2 - 1 := by
  rw [cornerFloorGap_triple a b c hab hac hbc]
  simp [atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply]

/-- The gap scale times the axis atom, less an inside atom and plus an outside atom,
is a signed sum of three rank-one forms, so its determinant is nonpositive. -/
private theorem det_corner_swap_nonpos (dropped added : Fin 3 → ℝ) :
    (cornerFloorScale • atomMatrix cornerFloorAxis + (-1 : ℝ) • atomMatrix dropped
      + (1 : ℝ) • atomMatrix added).det ≤ 0 := by
  rw [det_smul_atomMatrix_three]
  have hcoeff : cornerFloorScale * (-1 : ℝ) * 1 = -(5 / 3 : ℝ) := by
    rw [cornerFloorScale]; ring
  rw [hcoeff]
  nlinarith [sq_nonneg (tripleBracket cornerFloorAxis dropped added)]

/-- The swap shape of a triple that keeps two atoms of the corner. -/
private theorem cornerFloor_swap_shape (a b : Fin 6) (dropped added : Fin 6)
    (hab : a ≠ b) (had : a ≠ added) (hbd : b ≠ added)
    (hkeep : cornerFloorGap {a, b, added}
      = atomMatrix (cornerFloorAtom a) + atomMatrix (cornerFloorAtom b)
        + atomMatrix (cornerFloorAtom added) - 1)
    (hcorner : atomMatrix (cornerFloorAtom a) + atomMatrix (cornerFloorAtom b)
        + atomMatrix (cornerFloorAtom dropped) - 1
      = cornerFloorScale • atomMatrix cornerFloorAxis) :
    ¬ (cornerFloorGap {a, b, added}).PosDef := by
  have hshape : cornerFloorGap {a, b, added}
      = cornerFloorScale • atomMatrix cornerFloorAxis
        + (-1 : ℝ) • atomMatrix (cornerFloorAtom dropped)
        + (1 : ℝ) • atomMatrix (cornerFloorAtom added) := by
    rw [hkeep, ← hcorner]
    simp only [neg_one_smul, one_smul]
    abel
  rw [hshape]
  exact not_posDef_of_det_nonpos (det_corner_swap_nonpos _ _)

theorem cornerFloor_not_posDef_012 : ¬ (cornerFloorGap {0, 1, 2}).PosDef := by
  rw [cornerFloor_corner]
  exact not_posDef_of_det_nonpos (le_of_eq (det_atomSingle_eq_zero _ _))

private theorem cornerFloor_corner_shape :
    atomMatrix (cornerFloorAtom 0) + atomMatrix (cornerFloorAtom 1)
        + atomMatrix (cornerFloorAtom 2) - 1
      = cornerFloorScale • atomMatrix cornerFloorAxis := by
  rw [← cornerFloorGap_triple 0 1 2 (by decide) (by decide) (by decide)]
  exact cornerFloor_corner

theorem cornerFloor_not_posDef_013 : ¬ (cornerFloorGap {0, 1, 3}).PosDef :=
  cornerFloor_swap_shape 0 1 2 3 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 0 1 3 (by decide) (by decide) (by decide)) cornerFloor_corner_shape

theorem cornerFloor_not_posDef_014 : ¬ (cornerFloorGap {0, 1, 4}).PosDef :=
  cornerFloor_swap_shape 0 1 2 4 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 0 1 4 (by decide) (by decide) (by decide)) cornerFloor_corner_shape

theorem cornerFloor_not_posDef_015 : ¬ (cornerFloorGap {0, 1, 5}).PosDef :=
  cornerFloor_swap_shape 0 1 2 5 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 0 1 5 (by decide) (by decide) (by decide)) cornerFloor_corner_shape

private theorem cornerFloor_corner_shape_two :
    atomMatrix (cornerFloorAtom 0) + atomMatrix (cornerFloorAtom 2)
        + atomMatrix (cornerFloorAtom 1) - 1
      = cornerFloorScale • atomMatrix cornerFloorAxis := by
  rw [← cornerFloor_corner_shape]; abel

theorem cornerFloor_not_posDef_023 : ¬ (cornerFloorGap {0, 2, 3}).PosDef :=
  cornerFloor_swap_shape 0 2 1 3 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 0 2 3 (by decide) (by decide) (by decide)) cornerFloor_corner_shape_two

theorem cornerFloor_not_posDef_024 : ¬ (cornerFloorGap {0, 2, 4}).PosDef :=
  cornerFloor_swap_shape 0 2 1 4 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 0 2 4 (by decide) (by decide) (by decide)) cornerFloor_corner_shape_two

theorem cornerFloor_not_posDef_025 : ¬ (cornerFloorGap {0, 2, 5}).PosDef :=
  cornerFloor_swap_shape 0 2 1 5 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 0 2 5 (by decide) (by decide) (by decide)) cornerFloor_corner_shape_two

private theorem cornerFloor_corner_shape_zero :
    atomMatrix (cornerFloorAtom 1) + atomMatrix (cornerFloorAtom 2)
        + atomMatrix (cornerFloorAtom 0) - 1
      = cornerFloorScale • atomMatrix cornerFloorAxis := by
  rw [← cornerFloor_corner_shape]; abel

theorem cornerFloor_not_posDef_123 : ¬ (cornerFloorGap {1, 2, 3}).PosDef :=
  cornerFloor_swap_shape 1 2 0 3 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 1 2 3 (by decide) (by decide) (by decide)) cornerFloor_corner_shape_zero

theorem cornerFloor_not_posDef_124 : ¬ (cornerFloorGap {1, 2, 4}).PosDef :=
  cornerFloor_swap_shape 1 2 0 4 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 1 2 4 (by decide) (by decide) (by decide)) cornerFloor_corner_shape_zero

theorem cornerFloor_not_posDef_125 : ¬ (cornerFloorGap {1, 2, 5}).PosDef :=
  cornerFloor_swap_shape 1 2 0 5 (by decide) (by decide) (by decide)
    (cornerFloorGap_triple 1 2 5 (by decide) (by decide) (by decide)) cornerFloor_corner_shape_zero

/-- The six mixed triples that carry one weightless atom refuse at the third axis. -/
private theorem cornerFloor_mixed_refusal (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c)
    (h : cornerFloorAtom a 2 * cornerFloorAtom a 2
        + cornerFloorAtom b 2 * cornerFloorAtom b 2
        + cornerFloorAtom c 2 * cornerFloorAtom c 2 - 1 ≤ 0) :
    ¬ (cornerFloorGap {a, b, c}).PosDef := by
  refine not_posDef_of_apply_two_two_nonpos ?_
  rw [cornerFloorGap_two_two a b c hab hac hbc]
  exact h

theorem cornerFloor_not_posDef_134 : ¬ (cornerFloorGap {1, 3, 4}).PosDef :=
  cornerFloor_mixed_refusal 1 3 4 (by decide) (by decide) (by decide)
    (by simp [cornerFloorAtom]; nlinarith [rootThree_sq_eq, rootTen_sq_eq])

theorem cornerFloor_not_posDef_135 : ¬ (cornerFloorGap {1, 3, 5}).PosDef :=
  cornerFloor_mixed_refusal 1 3 5 (by decide) (by decide) (by decide)
    (by simp [cornerFloorAtom]; nlinarith [rootThree_sq_eq, rootTen_sq_eq])

theorem cornerFloor_not_posDef_145 : ¬ (cornerFloorGap {1, 4, 5}).PosDef :=
  cornerFloor_mixed_refusal 1 4 5 (by decide) (by decide) (by decide)
    (by simp [cornerFloorAtom]; nlinarith [rootThree_sq_eq, rootTen_sq_eq])

theorem cornerFloor_not_posDef_234 : ¬ (cornerFloorGap {2, 3, 4}).PosDef :=
  cornerFloor_mixed_refusal 2 3 4 (by decide) (by decide) (by decide)
    (by simp [cornerFloorAtom]; nlinarith [rootThree_sq_eq, rootTen_sq_eq])

theorem cornerFloor_not_posDef_235 : ¬ (cornerFloorGap {2, 3, 5}).PosDef :=
  cornerFloor_mixed_refusal 2 3 5 (by decide) (by decide) (by decide)
    (by simp [cornerFloorAtom]; nlinarith [rootThree_sq_eq, rootTen_sq_eq])

theorem cornerFloor_not_posDef_245 : ¬ (cornerFloorGap {2, 4, 5}).PosDef :=
  cornerFloor_mixed_refusal 2 4 5 (by decide) (by decide) (by decide)
    (by simp [cornerFloorAtom]; nlinarith [rootThree_sq_eq, rootTen_sq_eq])

theorem cornerFloor_not_posDef_345 : ¬ (cornerFloorGap {3, 4, 5}).PosDef :=
  cornerFloor_mixed_refusal 3 4 5 (by decide) (by decide) (by decide)
    (by simp [cornerFloorAtom]; nlinarith [rootThree_sq_eq])

/-! ### The three triples that keep the anchor and two outside atoms -/

theorem cornerFloorGap_034 :
    cornerFloorGap {0, 3, 4}
      = !![4, -rootThree, -rootThree / 3;
           -rootThree, 2, -1;
           -rootThree / 3, -1, 4 / 3] := by
  rw [cornerFloorGap_triple 0 3 4 (by decide) (by decide) (by decide),
    cornerFloorAtom_matrix_zero, cornerFloorAtom_matrix_three, cornerFloorAtom_matrix_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply] <;> ring

theorem cornerFloorGap_035 :
    cornerFloorGap {0, 3, 5}
      = !![4, rootThree, -rootThree / 3;
           rootThree, 2, 1;
           -rootThree / 3, 1, 4 / 3] := by
  rw [cornerFloorGap_triple 0 3 5 (by decide) (by decide) (by decide),
    cornerFloorAtom_matrix_zero, cornerFloorAtom_matrix_three, cornerFloorAtom_matrix_five]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply] <;> ring

theorem cornerFloorGap_045 :
    cornerFloorGap {0, 4, 5}
      = !![1, 0, 2 * rootThree / 3;
           0, 5, 0;
           2 * rootThree / 3, 0, 4 / 3] := by
  rw [cornerFloorGap_triple 0 4 5 (by decide) (by decide) (by decide),
    cornerFloorAtom_matrix_zero, cornerFloorAtom_matrix_four, cornerFloorAtom_matrix_five]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply] <;> ring

theorem cornerFloor_not_posDef_034 : ¬ (cornerFloorGap {0, 3, 4}).PosDef := by
  rw [cornerFloorGap_034]
  refine not_posDef_of_nonpos_reading (z := ![1, rootThree, rootThree]) ?_ ?_
  · intro hz
    have h0 := congrFun hz 0
    simp at h0
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    nlinarith [rootThree_sq_eq]

theorem cornerFloor_not_posDef_035 : ¬ (cornerFloorGap {0, 3, 5}).PosDef := by
  rw [cornerFloorGap_035]
  refine not_posDef_of_nonpos_reading (z := ![1, -rootThree, rootThree]) ?_ ?_
  · intro hz
    have h0 := congrFun hz 0
    simp at h0
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    nlinarith [rootThree_sq_eq]

theorem cornerFloor_not_posDef_045 : ¬ (cornerFloorGap {0, 4, 5}).PosDef := by
  rw [cornerFloorGap_045]
  refine not_posDef_of_nonpos_reading (z := ![2, 0, -rootThree]) ?_ ?_
  · intro hz
    have h0 := congrFun hz 0
    simp at h0
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    nlinarith [rootThree_sq_eq]

/-- **THE TWENTY REFUSALS.**  No triple of the witness dominates strictly. -/
theorem cornerFloor_not_posDef (T : Finset (Fin 6)) (hcard : T.card = 3) :
    ¬ (cornerFloorGap T).PosDef := by
  classical
  have hmem : T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hcard⟩
  fin_cases hmem <;>
    first
      | exact cornerFloor_not_posDef_012
      | exact cornerFloor_not_posDef_013
      | exact cornerFloor_not_posDef_014
      | exact cornerFloor_not_posDef_015
      | exact cornerFloor_not_posDef_023
      | exact cornerFloor_not_posDef_024
      | exact cornerFloor_not_posDef_025
      | exact cornerFloor_not_posDef_034
      | exact cornerFloor_not_posDef_035
      | exact cornerFloor_not_posDef_045
      | exact cornerFloor_not_posDef_123
      | exact cornerFloor_not_posDef_124
      | exact cornerFloor_not_posDef_125
      | exact cornerFloor_not_posDef_134
      | exact cornerFloor_not_posDef_135
      | exact cornerFloor_not_posDef_145
      | exact cornerFloor_not_posDef_234
      | exact cornerFloor_not_posDef_235
      | exact cornerFloor_not_posDef_245
      | exact cornerFloor_not_posDef_345

/-! ## Part 9 — the background, the five-set clauses, and the background law -/

theorem cornerFloorSum_univ :
    cornerFloorSum Finset.univ = !![38 / 5, 0, 4 / 5; 0, 7, 0; 4 / 5, 0, 46 / 15] := by
  rw [cornerFloorSum, Fin.sum_univ_six, cornerFloorAtom_matrix_zero,
    cornerFloorAtom_matrix_one, cornerFloorAtom_matrix_two, cornerFloorAtom_matrix_three,
    cornerFloorAtom_matrix_four, cornerFloorAtom_matrix_five]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply] <;> ring

/-- **THE BACKGROUND OF THE WITNESS.** -/
theorem cornerFloorBackground_eq :
    cornerFloorSum Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = !![28 / 5, 0, 4 / 5; 0, 5, 0; 4 / 5, 0, 16 / 15] := by
  rw [cornerFloorSum_univ, two_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply] <;> norm_num

/-- **THE BACKGROUND OF THE WITNESS IS POSITIVE DEFINITE.** -/
theorem cornerFloor_background_posDef :
    (cornerFloorSum Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  rw [cornerFloorBackground_eq]
  exact posDef_of_leadingMinors_fin_three (28 / 5) 0 (4 / 5) 5 0 (16 / 15)
    (by norm_num) (by norm_num) (by norm_num)

theorem cornerFloorBackground_det :
    (cornerFloorSum Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 80 / 3 := by
  rw [cornerFloorBackground_eq]
  simp [Matrix.det_fin_three]
  norm_num

theorem cornerFloorBackground_adjugate :
    (cornerFloorSum Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).adjugate
      = !![16 / 3, 0, -4; 0, 16 / 3, 0; -4, 0, 28] := by
  rw [cornerFloorBackground_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> norm_num

theorem cornerFloorBackground_axisAdjugateReading :
    cornerFloorAxis
        ⬝ᵥ ((cornerFloorSum Finset.univ
            - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).adjugate *ᵥ cornerFloorAxis) = 16 := by
  rw [cornerFloorBackground_adjugate]
  simp [cornerFloorAxis, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  norm_num

/-- **THE BACKGROUND LAW HOLDS AT THE WITNESS, WITH EQUALITY.**  The adjugate form
of the landed background law reads as an identity here. -/
theorem cornerFloor_backgroundLaw :
    (cornerFloorSum Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = cornerFloorScale
        * (cornerFloorAxis
            ⬝ᵥ ((cornerFloorSum Finset.univ
              - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).adjugate *ᵥ cornerFloorAxis)) := by
  rw [cornerFloorBackground_det, cornerFloorBackground_axisAdjugateReading, cornerFloorScale]
  norm_num

/-- **THE COMPLEMENT GAP OF THE WITNESS.** -/
theorem cornerFloorGap_345 :
    cornerFloorGap {3, 4, 5} = !![5, 0, 0; 0, 5, 0; 0, 0, 0] := by
  rw [cornerFloorGap_triple 3 4 5 (by decide) (by decide) (by decide),
    cornerFloorAtom_matrix_three, cornerFloorAtom_matrix_four, cornerFloorAtom_matrix_five]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply] <;> ring

/-- **THE COMPLEMENT GAP OF THE WITNESS IS SINGULAR.**  The strict branch of the
corner dichotomy is therefore NOT refuted by this witness. -/
theorem cornerFloor_det_compl_eq_zero : (cornerFloorGap {3, 4, 5}).det = 0 := by
  rw [cornerFloorGap_345]
  simp [Matrix.det_fin_three]

theorem cornerFloorGap_erase (c : Fin 6) :
    cornerFloorGap (Finset.univ.erase c)
      = !![38 / 5, 0, 4 / 5; 0, 7, 0; 4 / 5, 0, 46 / 15]
        - atomMatrix (cornerFloorAtom c) - 1 := by
  rw [cornerFloorGap, cornerFloorSum,
    Finset.sum_erase_eq_sub (Finset.mem_univ c), ← cornerFloorSum, cornerFloorSum_univ]

private theorem cornerFloor_fiveSet_det_pos_zero :
    0 < (cornerFloorGap (Finset.univ.erase 0)).det := by
  rw [cornerFloorGap_erase 0, cornerFloorAtom_matrix_zero]
  simp [Matrix.det_fin_three]
  norm_num

private theorem cornerFloor_fiveSet_det_pos_one :
    0 < (cornerFloorGap (Finset.univ.erase 1)).det := by
  rw [cornerFloorGap_erase 1, cornerFloorAtom_matrix_one]
  simp [Matrix.det_fin_three]
  nlinarith [rootTen_sq_eq, rootTen_pos]

private theorem cornerFloor_fiveSet_det_pos_two :
    0 < (cornerFloorGap (Finset.univ.erase 2)).det := by
  rw [cornerFloorGap_erase 2, cornerFloorAtom_matrix_two]
  simp [Matrix.det_fin_three]
  nlinarith [rootTen_sq_eq, rootTen_pos]

private theorem cornerFloor_fiveSet_det_pos_three :
    0 < (cornerFloorGap (Finset.univ.erase 3)).det := by
  rw [cornerFloorGap_erase 3, cornerFloorAtom_matrix_three]
  simp [Matrix.det_fin_three]
  nlinarith [rootThree_sq_eq, rootThree_pos, rootThree_lt_two]

private theorem cornerFloor_fiveSet_det_pos_four :
    0 < (cornerFloorGap (Finset.univ.erase 4)).det := by
  rw [cornerFloorGap_erase 4, cornerFloorAtom_matrix_four]
  simp [Matrix.det_fin_three]
  nlinarith [rootThree_sq_eq, rootThree_pos, rootThree_lt_two]

private theorem cornerFloor_fiveSet_det_pos_five :
    0 < (cornerFloorGap (Finset.univ.erase 5)).det := by
  rw [cornerFloorGap_erase 5, cornerFloorAtom_matrix_five]
  simp [Matrix.det_fin_three]
  nlinarith [rootThree_sq_eq, rootThree_pos, rootThree_lt_two]

/-- **EVERY FIVE-SET GAP OF THE WITNESS HAS A POSITIVE DETERMINANT.**  Each five-set
clause of the corner package is therefore strict at the witness. -/
theorem cornerFloor_fiveSet_det_pos (c : Fin 6) :
    0 < (cornerFloorGap (Finset.univ.erase c)).det := by
  fin_cases c <;>
    first
      | exact cornerFloor_fiveSet_det_pos_zero
      | exact cornerFloor_fiveSet_det_pos_one
      | exact cornerFloor_fiveSet_det_pos_two
      | exact cornerFloor_fiveSet_det_pos_three
      | exact cornerFloor_fiveSet_det_pos_four
      | exact cornerFloor_fiveSet_det_pos_five

/-! ## Part 10 — the corner normal form

Everything in this part holds at EVERY corner of EVERY design: no tie, no
primitivity, no size, no weight.  The input is the corner equation with a unit
axis, and the landed dual-orthonormality of a triple against its own atom sum.

The three atoms of a corner have the Gram

  `(1 + lam) * <g_a, g_b> = (1 + lam) * [a = b] + lam * <g_a, u> * <g_b, u>` ,

which pins the whole inside triple by the gap scale and the three axis readings.
Six laws follow, and one of them is a producer for the wall value two: an inside
atom of leverage above three forces `2 < lam`. -/

variable {m : ℕ}

/-- Cauchy-Schwarz at rank three, from the Lagrange identity. -/
private theorem dotProduct_sq_le (v w : Fin 3 → ℝ) :
    (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0), sq_nonneg (v 0 * w 2 - v 2 * w 0),
    sq_nonneg (v 1 * w 2 - v 2 * w 1)]

private theorem one_add_smul_atomMatrix_eq (lam : ℝ) (u : Fin 3 → ℝ) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) + lam • atomMatrix u
      = !![1 + lam * (u 0 * u 0), lam * (u 0 * u 1), lam * (u 0 * u 2);
           lam * (u 1 * u 0), 1 + lam * (u 1 * u 1), lam * (u 1 * u 2);
           lam * (u 2 * u 0), lam * (u 2 * u 1), 1 + lam * (u 2 * u 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, atomMatrix,
      Matrix.vecMulVec_apply]

/-- The determinant of a unit rank-one update is one plus the scale. -/
theorem det_one_add_smul_atomMatrix (lam : ℝ) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + lam • atomMatrix u).det = 1 + lam := by
  simp only [dotProduct, Fin.sum_univ_three] at hu
  rw [one_add_smul_atomMatrix_eq, Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.of_apply, Matrix.head_fin_const,
    Matrix.cons_val']
  linear_combination lam * hu

/-- **THE ADJUGATE READING OF A UNIT RANK-ONE UPDATE.**  Two probes read the
adjugate of `1 + lam * u uᵀ` through their own pairing and their axis readings. -/
theorem reading_adjugate_one_add_smul_atomMatrix (lam : ℝ) {u : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (x y : Fin 3 → ℝ) :
    x ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℝ) + lam • atomMatrix u).adjugate *ᵥ y)
      = (1 + lam) * (x ⬝ᵥ y) - lam * ((x ⬝ᵥ u) * (y ⬝ᵥ u)) := by
  have hu3 : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hu
    linarith
  rw [one_add_smul_atomMatrix_eq, Matrix.adjugate_fin_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_fin_const, Matrix.cons_val']
  linear_combination (lam * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) * hu3

/-- **A TRIPLE IS ORTHONORMAL AGAINST THE ADJUGATE OF ITS OWN ATOM SUM.**  The
landed complement law, read at the triple itself. -/
theorem inside_leverage_adj (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {a b : Fin m} (ha : a ∈ C) (hb : b ∈ C) :
    D.atom a ⬝ᵥ ((subsetSum D C).adjugate *ᵥ D.atom b)
      = (subsetSum D C).det * (if a = b then 1 else 0) := by
  classical
  have h := outside_leverage_adj D Cᶜ (by rw [compl_compl]; exact hcard)
    (by simpa using ha) (by simpa using hb)
  rwa [compl_compl] at h

/-- **THE CORNER NORMAL FORM.**  At every corner with a unit axis the inside Gram
is pinned by the gap scale and the three axis readings.  No tie, no primitivity,
no weight. -/
theorem corner_inside_gram (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a b : Fin m} (ha : a ∈ C)
    (hb : b ∈ C) :
    (1 + lam) * (D.atom a ⬝ᵥ D.atom b)
      = (1 + lam) * (if a = b then 1 else 0)
        + lam * ((D.atom a ⬝ᵥ u) * (D.atom b ⬝ᵥ u)) := by
  have hsum : subsetSum D C = 1 + lam • atomMatrix u := by rw [← hgap]; abel
  have h := inside_leverage_adj D C hcard ha hb
  rw [hsum, det_one_add_smul_atomMatrix lam hu,
    reading_adjugate_one_add_smul_atomMatrix lam hu] at h
  linear_combination h

/-- **THE LEVERAGE LAW OF A CORNER.**  The excess of an inside atom is the gap
scale times its squared axis reading, over one plus the gap scale. -/
theorem corner_leverage_eq (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a : Fin m} (ha : a ∈ C) :
    (1 + lam) * (leverageOf (D.atom a) - 1) = lam * (D.atom a ⬝ᵥ u) ^ 2 := by
  have h := corner_inside_gram D C hcard hu hgap ha ha
  have hlev : D.atom a ⬝ᵥ D.atom a = leverageOf (D.atom a) := by
    simp [leverageOf, dotProduct, sq]
  rw [hlev] at h
  norm_num at h
  linear_combination h

/-- **EVERY ATOM OF A CORNER IS HEAVY.**  Unconditionally: a corner needs no
all-heavy hypothesis on its own atoms. -/
theorem corner_one_le_leverage (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a : Fin m} (ha : a ∈ C) :
    1 ≤ leverageOf (D.atom a) := by
  have h := corner_leverage_eq D C hcard hu hgap ha
  nlinarith [sq_nonneg (D.atom a ⬝ᵥ u), h]

/-- **THE LEVERAGE CEILING OF A CORNER.**  Every inside leverage is at most one
plus the gap scale.  Cauchy-Schwarz against the unit axis is the whole proof. -/
theorem corner_leverage_le (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a : Fin m} (ha : a ∈ C) :
    leverageOf (D.atom a) ≤ 1 + lam := by
  have h := corner_leverage_eq D C hcard hu hgap ha
  have hcs : (D.atom a ⬝ᵥ u) ^ 2 ≤ leverageOf (D.atom a) := by
    have hexp := dotProduct_sq_le (D.atom a) u
    rw [hu, mul_one] at hexp
    simpa [leverageOf, dotProduct, sq] using hexp
  nlinarith [h, hcs]

/-- **THE PRODUCER FOR THE WALL VALUE TWO.**  An inside atom of leverage above
three forces the gap scale above two.  No tie, no primitivity, no weight. -/
theorem two_lt_gapScale_of_three_lt_leverage (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a : Fin m} (ha : a ∈ C)
    (hheavy : 3 < leverageOf (D.atom a)) :
    2 < lam := by
  have h := corner_leverage_le D C hcard hlam hu hgap ha
  linarith

/-- **THE PAIR IDENTITY OF A CORNER.**  Two distinct inside atoms pair to the
geometric mean of their excesses.  This is the vanishing of the pair gap minor,
with the value of the pairing resolved. -/
theorem corner_pair_sq (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a b : Fin m} (ha : a ∈ C)
    (hb : b ∈ C) (hab : a ≠ b) :
    (D.atom a ⬝ᵥ D.atom b) ^ 2
      = (leverageOf (D.atom a) - 1) * (leverageOf (D.atom b) - 1) := by
  have hoff := corner_inside_gram D C hcard hu hgap ha hb
  rw [if_neg hab, mul_zero, zero_add] at hoff
  have hA := corner_leverage_eq D C hcard hu hgap ha
  have hB := corner_leverage_eq D C hcard hu hgap hb
  have hpos : (0 : ℝ) < 1 + lam := by linarith
  have hsq : ((1 + lam) * (D.atom a ⬝ᵥ D.atom b)) ^ 2
      = ((1 + lam) * (leverageOf (D.atom a) - 1))
        * ((1 + lam) * (leverageOf (D.atom b) - 1)) := by
    rw [hoff, hA, hB]; ring
  have hkey : (1 + lam) ^ 2 * ((D.atom a ⬝ᵥ D.atom b) ^ 2
      - (leverageOf (D.atom a) - 1) * (leverageOf (D.atom b) - 1)) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hkey with hz | hz
  · exact absurd hz (by positivity)
  · linarith

/-- **THE TRACE LAW OF A CORNER.**  The gap scale is the total inside excess. -/
theorem corner_sum_leverage (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∑ a ∈ C, leverageOf (D.atom a) = 3 + lam := by
  have htr : Matrix.trace (subsetSum D C - 1) = Matrix.trace (lam • atomMatrix u) := by
    rw [hgap]
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_atomMatrix, Matrix.trace_one] at htr
  have hleft : Matrix.trace (subsetSum D C) = ∑ a ∈ C, leverageOf (D.atom a) := by
    rw [subsetSum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun a _ => trace_atomMatrix (D.atom a)
  have hunit : leverageOf u = 1 := by
    simpa [leverageOf, dotProduct, sq] using hu
  rw [hleft, hunit, smul_eq_mul, mul_one] at htr
  simp only [Fintype.card_fin] at htr
  push_cast at htr
  linarith

/-- **THE WALL VALUE TWO AS A LEVERAGE TOTAL.**  The gap scale clears two exactly
when the corner triple carries total leverage above five. -/
theorem two_lt_gapScale_iff_five_lt_sum_leverage (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    2 < lam ↔ 5 < ∑ a ∈ C, leverageOf (D.atom a) := by
  rw [corner_sum_leverage D C hcard hu hgap]
  constructor <;> intro h <;> linarith

/-- **THE AXIS RESOLUTION OF A CORNER.**  The three squared axis readings of the
inside atoms total one plus the gap scale. -/
theorem corner_sum_axisReading_sq (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∑ a ∈ C, (D.atom a ⬝ᵥ u) ^ 2 = 1 + lam := by
  have hsum : subsetSum D C = 1 + lam • atomMatrix u := by rw [← hgap]; abel
  have hleft : u ⬝ᵥ (subsetSum D C *ᵥ u) = ∑ a ∈ C, (D.atom a ⬝ᵥ u) ^ 2 := by
    rw [subsetSum, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [atomMatrix_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm u (D.atom a)]
    ring
  rw [hsum, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, atomMatrix_mulVec, dotProduct_smul, smul_eq_mul, hu] at hleft
  rw [← hleft]
  ring

/-! ### The corner laws at a primitive `(6,3)` tie

The gap scale of a corner of a primitive tie is nonnegative for free, so the
producer and the window need no side hypothesis there. -/

private theorem cornerFloor_sixThree_lam_nonneg (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) : 0 ≤ lam := by
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  exact corner_gapScale_nonneg_of_isTie D htie C hcompl
    (posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie) hgap

/-- **THE PRODUCER AT A PRIMITIVE `(6,3)` TIE.**  One inside atom of leverage
above three clears the wall value two. -/
theorem two_lt_gapScale_of_three_lt_leverage_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a : Fin 6}
    (ha : a ∈ C) (hheavy : 3 < leverageOf (D.atom a)) :
    2 < lam :=
  two_lt_gapScale_of_three_lt_leverage D C hcard
    (cornerFloor_sixThree_lam_nonneg D hprimitive htie C hcard hgap) hu hgap ha hheavy

/-- **THE LEVERAGE WINDOW OF A CORNER AT A PRIMITIVE `(6,3)` TIE.**  Below the
wall value two every inside leverage sits between one and three, and the three of
them total at most five. -/
theorem corner_leverage_window_of_gapScale_le_two (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (hsmall : lam ≤ 2) :
    (∀ a ∈ C, 1 ≤ leverageOf (D.atom a) ∧ leverageOf (D.atom a) ≤ 3)
      ∧ ∑ a ∈ C, leverageOf (D.atom a) ≤ 5 := by
  have hlam := cornerFloor_sixThree_lam_nonneg D hprimitive htie C hcard hgap
  refine ⟨fun a ha => ⟨corner_one_le_leverage D C hcard hlam hu hgap ha, ?_⟩, ?_⟩
  · have := corner_leverage_le D C hcard hlam hu hgap ha
    linarith
  · rw [corner_sum_leverage D C hcard hu hgap]
    linarith

/-! ## Part 11 — the obstruction package

The witness satisfies every clause of the corner package except strict weight
positivity at the two labels 1 and 2, and its gap scale is under two.  A proof of
`2 < lam` must therefore spend `0 < weight c` at those labels, and it cannot
spend it through a consequence that survives the limit. -/

/-- **THE WEIGHT-BOUNDARY OBSTRUCTION TO THE WALL VALUE TWO.**  A single object
carries: nonnegative weights that sum to one, Parseval, a rank-one corner gap
with a unit axis and gap scale under two, twenty refusals, no parallel pair,
all-heavy leverages, the share cap, a positive definite background, the six
strict five-set clauses, and the background law.  Two weights are zero, and the
complement gap is singular. -/
theorem cornerFloor_obstruction :
    (∀ c : Fin 6, 0 ≤ cornerFloorWeight c)
      ∧ (∑ c, cornerFloorWeight c = 1)
      ∧ (∑ c, cornerFloorWeight c • atomMatrix (cornerFloorAtom c)
          = (1 : Matrix (Fin 3) (Fin 3) ℝ))
      ∧ cornerFloorAxis ⬝ᵥ cornerFloorAxis = 1
      ∧ cornerFloorGap {0, 1, 2} = cornerFloorScale • atomMatrix cornerFloorAxis
      ∧ cornerFloorScale < 2
      ∧ (∀ T : Finset (Fin 6), T.card = 3 → ¬ (cornerFloorGap T).PosDef)
      ∧ (∀ c d : Fin 6, c ≠ d → ∀ s : ℝ, cornerFloorAtom d ≠ s • cornerFloorAtom c)
      ∧ (∀ c : Fin 6, 1 < leverageOf (cornerFloorAtom c))
      ∧ (∀ c : Fin 6, cornerFloorWeight c * leverageOf (cornerFloorAtom c) ≤ 1)
      ∧ (cornerFloorSum Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef
      ∧ (∀ c : Fin 6, 0 < (cornerFloorGap (Finset.univ.erase c)).det)
      ∧ (cornerFloorSum Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
          = cornerFloorScale
            * (cornerFloorAxis
              ⬝ᵥ ((cornerFloorSum Finset.univ
                - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).adjugate *ᵥ cornerFloorAxis))
      ∧ cornerFloorWeight 1 = 0 ∧ cornerFloorWeight 2 = 0
      ∧ (cornerFloorGap {3, 4, 5}).det = 0 :=
  ⟨cornerFloorWeight_nonneg, cornerFloorWeight_sum_one, cornerFloor_isParseval,
    cornerFloorAxis_unit, cornerFloor_corner, cornerFloorScale_lt_two,
    cornerFloor_not_posDef, cornerFloor_not_parallel, cornerFloor_allHeavy,
    cornerFloor_share_le_one, cornerFloor_background_posDef, cornerFloor_fiveSet_det_pos,
    cornerFloor_backgroundLaw, cornerFloorWeight_one, cornerFloorWeight_two,
    cornerFloor_det_compl_eq_zero⟩

end Gtz
