/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The first-order law at the corner boundary witness

`Gtz.cornerFloorPackage` is the landed inhabitant of the closed anchored system.
Its live weights are zero, and its four positive-weight atoms are a rigid `(4,3)`
tie.  The four triples of that tie dominate weakly, each with a gap of corank one.
This module computes what a motion off that boundary does to those four gaps.

## The master identity

`Gtz.cornerBoundary_master_identity` is EXACT at every configuration with
Parseval and weight sum one.  No tie, no primitivity, no positivity.  The
alpha-weighted sum of the four boundary null readings equals

  `2514/125 * s_1 + 2136/125 * s_2 + E1 + E2 + E3` .

The weights of the identity are `1, 1, 1, 9` on the triples `{0,3,4}`, `{0,3,5}`,
`{0,4,5}`, `{3,4,5}`.  The three correction terms are explicit:

* `E1` is a sum of four curvature readings, one for each support label.  Each
  curvature form is positive semidefinite (`Gtz.cornerCurvature3_nonneg` and its
  three siblings), and each kills the corner atom of its own label.  So `E1` is
  NONNEGATIVE and quadratic in the atom drift.
* `E2` pairs the weight drift of each support label with its multiplier-reading
  drift.  A product of two small factors.
* `E3` pairs each live weight with the multiplier-reading drift of its own atom.
  A product of two small factors again.

At the boundary point all three corrections vanish.  So the two rational numbers
`2514/125` and `2136/125` are THE exact first-order coefficients of the live
weights at `Gtz.cornerFloorAtom`, and the sign of each is positive by inspection.

The engine is one trace: Parseval paired against the multiplier form
`W = diag(6, 6, 18)`.  The four support atoms read `W` at exactly `30 = tr W`,
the two live atoms read it at `1236/125` and `1614/125`, and the coefficients are
the two deficits.  The splitting lemmas `Gtz.cornerSplit_zero` thru
`Gtz.cornerSplit_five` decompose the null readings label by label, with the
curvature forms as the exact quadratic remainders.

## The neighborhood theorem

`Gtz.exists_posDef_triple_near_cornerFloor`: a Parseval configuration within `d`
of the corner data, with `d <= 1/90` and live mass `s_1 + s_2 >= 11500 d^2`,
carries a triple that dominates STRICTLY.  The floor
`Gtz.cornerBoundary_reading_floor` pushes one null reading to at least
`16301 d^2`, and `Gtz.posDef_of_null_reading_floor` converts that reading into
positive definiteness of the perturbed gap.  Every constant is explicit.

`Gtz.closedAnchoredPackage_liveMass_lt_near_cornerFloor` is the consequence for
the campaign residual: EVERY closed anchored package within `d` of
`Gtz.cornerFloorPackage` has live mass BELOW `11500 d^2`.  The measured escape
family sits at live mass zero, and this theorem pins every nearby package into a
quadratically thin sliver around it.

## Where the field enters, honestly

Nowhere.  Every step here is Parseval read at fixed real vectors, and the same
algebra runs over the complex numbers at this real boundary point.  That is
consistent with the complex fence: `Gtz.complexHingeSix_kOne_feasible_point`
carries strictly positive live weights at distance of order one from the corner
data, where a quadratic pinch in `d` says nothing.  The realness must enter
between the neighborhood statement and the global one, not inside the
neighborhood statement.  The docstring of `Gtz.Wave.AnchoredPositivstellensatz`
names the global mechanism that is real-only.

## Measured

[MEASURED 2026-08-27.  ALL arithmetic in Julia `BigFloat` at 256 bits, about 77
decimal digits, from the first operation to the last.  No `Float64` at any step.
Eigenvalues of the three-by-three gaps come from the exact characteristic cubic.

THE CHART (`scratchpad/cornerperturb/verify.jl` and `balanced.jl`; the exact
cofactor ledger of every root identity is `scratchpad/cornerperturb/cofactors.py`).
Atoms move freely, weights follow through `t = H^{-1} l` with `H` the
Gram of the six rank-one forms and `l` the leverage vector, and one global atom
scale restores the weight sum.  Parseval holds by construction; its residual over
all samples is at most `6.3e-76`, and `sum_c t_c * leverage_c = 3` holds to
`7.0e-77` at every sampled design.

THE IDENTITY.  Over 400 random legal configurations at radius `1e-3` with both
live weights positive, the master identity holds with residual at most `2.3e-73`,
which is the working precision at this conditioning.

THE COEFFICIENTS.  The ratio of the alpha-weighted reading sum to
`2514/125 s_1 + 2136/125 s_2` differs from one by at most `5.4e-2`, `5.2e-3`,
`5.2e-4`, `5.2e-5` at radii `1e-2` thru `1e-5`.  The convergence is linear in the
radius, as the quadratic corrections predict.

THE MEASURED BAND.  At radius `1e-3`, `F = max_T lambda_min(S_T - 1)` is
POSITIVE at all 400 legal approaches with both live weights on.  The ratio
`F / min(s_1, s_2)` runs from `1.99` to `5.0e3` over unconstrained directions,
and from `1.44` to `38.3` over 200 approaches with comparable live weights.  The
recorded band `3.6` to `10.9` sits inside both.  The spread is now explained by
the identity: the ratio depends on the split of the live mass and on which of the
four triples carries the reading, and only the alpha-weighted SUM is pinned.

THE STRUCTURE IS A LAW OF THE WHOLE BOUNDARY FAMILY
(`scratchpad/cornerperturb/family.jl`).  Newton projection of twelve independent
random kicks at radius `1e-2` onto the rigid `(4,3)`-tie manifold converges at
every kick, with residual at most `3.9e-61`.  At EVERY one of the twelve family
members: the twelve multiplier equations in ten unknowns are CONSISTENT, the
support readings of the solved multiplier form all equal its trace to `7.0e-62`,
the four alpha weights are strictly positive, all four curvature remainders are
positive semidefinite by their principal minors, and the two live coefficients
stay positive with ratios `c_1 / tr W` in `[0.668, 0.676]` and `c_2 / tr W` in
`[0.543, 0.575]` against the corner values `0.6704` and `0.5696`.  So the
multiplier structure of this module exists at every member of the escape family,
and a parametric mechanization along the family is the named follow-on.  A
sample of twelve members is evidence, not a proof.]
-/
import Gtz.Wave.AnchoredPositivstellensatz
import Gtz.Reduction.RealVolumeFloor
import Gtz.LinAlg.PsdKit
import Gtz.LinAlg.SchurRankOne
import Gtz.Design.StressFreeClosureFailure
import Gtz.Wave.SharedPrivateKernelFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-! ## Part 1 — the four boundary null directions -/

/-- The null direction of the boundary gap of the triple `{0, 3, 4}`. -/
noncomputable def cornerNull034 : Fin 3 → ℝ := ![1, rootThree, rootThree]

/-- The null direction of the boundary gap of the triple `{0, 3, 5}`. -/
noncomputable def cornerNull035 : Fin 3 → ℝ := ![1, -rootThree, rootThree]

/-- The null direction of the boundary gap of the triple `{0, 4, 5}`. -/
noncomputable def cornerNull045 : Fin 3 → ℝ := ![2, 0, -rootThree]

/-- The null direction of the boundary gap of the triple `{3, 4, 5}`. -/
def cornerNull345 : Fin 3 → ℝ := ![0, 0, 1]

theorem cornerNull034_normSq : cornerNull034 ⬝ᵥ cornerNull034 = 7 := by
  simp [cornerNull034, dotProduct, Fin.sum_univ_three]
  nlinarith [rootThree_mul_self, rootThree_sq_eq]

theorem cornerNull035_normSq : cornerNull035 ⬝ᵥ cornerNull035 = 7 := by
  simp [cornerNull035, dotProduct, Fin.sum_univ_three]
  nlinarith [rootThree_mul_self, rootThree_sq_eq]

theorem cornerNull045_normSq : cornerNull045 ⬝ᵥ cornerNull045 = 7 := by
  simp [cornerNull045, dotProduct, Fin.sum_univ_three]
  nlinarith [rootThree_mul_self, rootThree_sq_eq]

theorem cornerNull345_normSq : cornerNull345 ⬝ᵥ cornerNull345 = 1 := by
  simp [cornerNull345, dotProduct, Fin.sum_univ_three]

/-- The gap of `{0, 3, 4}` at the corner data kills its null direction. -/
theorem cornerFloorGap_034_null : cornerFloorGap {0, 3, 4} *ᵥ cornerNull034 = 0 := by
  rw [cornerFloorGap_034]
  funext i
  fin_cases i <;>
    simp [cornerNull034, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [rootThree_mul_self, rootThree_sq_eq]

/-- The gap of `{0, 3, 5}` at the corner data kills its null direction. -/
theorem cornerFloorGap_035_null : cornerFloorGap {0, 3, 5} *ᵥ cornerNull035 = 0 := by
  rw [cornerFloorGap_035]
  funext i
  fin_cases i <;>
    simp [cornerNull035, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [rootThree_mul_self, rootThree_sq_eq]

/-- The gap of `{0, 4, 5}` at the corner data kills its null direction. -/
theorem cornerFloorGap_045_null : cornerFloorGap {0, 4, 5} *ᵥ cornerNull045 = 0 := by
  rw [cornerFloorGap_045]
  funext i
  fin_cases i <;>
    simp [cornerNull045, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [rootThree_mul_self, rootThree_sq_eq]

/-- The gap of `{3, 4, 5}` at the corner data kills its null direction. -/
theorem cornerFloorGap_345_null : cornerFloorGap {3, 4, 5} *ᵥ cornerNull345 = 0 := by
  rw [cornerFloorGap_345]
  funext i
  fin_cases i <;>
    simp [cornerNull345, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## Part 2 — the multiplier form and the curvature forms -/

/-- **THE MULTIPLIER FORM.**  The one symmetric matrix that prices every legal
motion off the corner boundary.  Its trace is `30`. -/
def cornerMultiplierForm : Matrix (Fin 3) (Fin 3) ℝ := !![6, 0, 0; 0, 6, 0; 0, 0, 18]

/-- The multiplier reading of a vector. -/
def multReading (x : Fin 3 → ℝ) : ℝ := x ⬝ᵥ (cornerMultiplierForm *ᵥ x)

theorem multReading_expand (x : Fin 3 → ℝ) :
    multReading x = 6 * x 0 ^ 2 + 6 * x 1 ^ 2 + 18 * x 2 ^ 2 := by
  simp [multReading, cornerMultiplierForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The curvature form of the support label `0`. -/
def cornerCurvature0 : Matrix (Fin 3) (Fin 3) ℝ := !![3, 0, 0; 0, 3, 0; 0, 0, 0]

/-- The curvature form of the support label `3`. -/
noncomputable def cornerCurvature3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 2 * rootThree; 0, 5, 0; 2 * rootThree, 0, 12]

/-- The curvature form of the support label `4`. -/
noncomputable def cornerCurvature4 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, rootThree, -rootThree; rootThree, 2, 3; -rootThree, 3, 12]

/-- The curvature form of the support label `5`. -/
noncomputable def cornerCurvature5 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, -rootThree, -rootThree; -rootThree, 2, -3; -rootThree, -3, 12]

/-- The curvature form of label `0` kills its own corner atom.  So the
curvature term of the master identity is quadratic in the atom DRIFT. -/
theorem cornerCurvature0_kernel : cornerCurvature0 *ᵥ cornerFloorAtom 0 = 0 := by
  funext i
  fin_cases i <;>
    simp [cornerCurvature0, cornerFloorAtom, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The curvature form of label `3` kills its own corner atom. -/
theorem cornerCurvature3_kernel : cornerCurvature3 *ᵥ cornerFloorAtom 3 = 0 := by
  funext i
  fin_cases i <;>
    simp [cornerCurvature3, cornerFloorAtom, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    nlinarith [rootThree_mul_self, rootThree_sq_eq]

/-- The curvature form of label `4` kills its own corner atom. -/
theorem cornerCurvature4_kernel : cornerCurvature4 *ᵥ cornerFloorAtom 4 = 0 := by
  funext i
  fin_cases i <;>
    simp [cornerCurvature4, cornerFloorAtom, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    nlinarith [rootThree_mul_self, rootThree_sq_eq]

/-- The curvature form of label `5` kills its own corner atom. -/
theorem cornerCurvature5_kernel : cornerCurvature5 *ᵥ cornerFloorAtom 5 = 0 := by
  funext i
  fin_cases i <;>
    simp [cornerCurvature5, cornerFloorAtom, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    nlinarith [rootThree_mul_self, rootThree_sq_eq]

/-- The curvature form of label `0` is positive semidefinite. -/
theorem cornerCurvature0_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ (cornerCurvature0 *ᵥ x) := by
  simp [cornerCurvature0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The curvature form of label `3` is positive semidefinite.  The certificate is
the two squares `(x_0 + 2 sqrt3 x_2)^2 + 5 x_1^2`. -/
theorem cornerCurvature3_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ (cornerCurvature3 *ᵥ x) := by
  simp [cornerCurvature3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 + 2 * rootThree * x 2), sq_nonneg (x 1), sq_nonneg (x 2),
    rootThree_sq_eq]

/-- The curvature form of label `4` is positive semidefinite.  The certificate is
`16` times the form as the two squares `(4x_0 + sqrt3(x_1 - x_2))^2 + 20(x_1 + 3x_2)^2`. -/
theorem cornerCurvature4_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ (cornerCurvature4 *ᵥ x) := by
  simp [cornerCurvature4, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (4 * x 0 + rootThree * (x 1 - x 2)), sq_nonneg (x 1 + 3 * x 2),
    sq_nonneg (x 1 - x 2), rootThree_sq_eq]

/-- The curvature form of label `5` is positive semidefinite. -/
theorem cornerCurvature5_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ (cornerCurvature5 *ᵥ x) := by
  simp [cornerCurvature5, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (4 * x 0 - rootThree * (x 1 + x 2)), sq_nonneg (x 1 - 3 * x 2),
    sq_nonneg (x 1 + x 2), rootThree_sq_eq]

/-! ## Part 3 — the multiplier readings of the six corner atoms -/

theorem multReading_cornerFloorAtom_zero : multReading (cornerFloorAtom 0) = 30 := by
  rw [multReading_expand]
  simp [cornerFloorAtom]
  nlinarith [rootFifteen_sq_eq]

theorem multReading_cornerFloorAtom_one : multReading (cornerFloorAtom 1) = 1236 / 125 := by
  rw [multReading_expand]
  simp [cornerFloorAtom]
  nlinarith [rootTen_sq_eq]

theorem multReading_cornerFloorAtom_two : multReading (cornerFloorAtom 2) = 1614 / 125 := by
  rw [multReading_expand]
  simp [cornerFloorAtom]
  nlinarith [rootTen_sq_eq]

theorem multReading_cornerFloorAtom_three : multReading (cornerFloorAtom 3) = 30 := by
  rw [multReading_expand]
  simp [cornerFloorAtom]
  nlinarith [rootThree_sq_eq]

theorem multReading_cornerFloorAtom_four : multReading (cornerFloorAtom 4) = 30 := by
  rw [multReading_expand]
  simp [cornerFloorAtom]
  nlinarith [rootThree_sq_eq]

theorem multReading_cornerFloorAtom_five : multReading (cornerFloorAtom 5) = 30 := by
  rw [multReading_expand]
  simp [cornerFloorAtom]
  nlinarith [rootThree_sq_eq]

/-! ## Part 4 — the label splittings

Each lemma decomposes the alpha-weighted squared null readings of one support
label into the boundary weight times the multiplier reading, plus the curvature
reading of the drift from the corner atom.  Exact quadratic identities. -/

/-- **THE SPLITTING AT LABEL 0.** -/
theorem cornerSplit_zero (x : Fin 3 → ℝ) :
    (x ⬝ᵥ cornerNull034) ^ 2 + (x ⬝ᵥ cornerNull035) ^ 2 + (x ⬝ᵥ cornerNull045) ^ 2
      = 1 / 2 * multReading x
        + (x - cornerFloorAtom 0) ⬝ᵥ (cornerCurvature0 *ᵥ (x - cornerFloorAtom 0)) := by
  rw [multReading_expand]
  simp [cornerNull034, cornerNull035, cornerNull045, cornerCurvature0, cornerFloorAtom,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.sub_apply]
  linear_combination (2 * x 1 ^ 2 + 3 * x 2 ^ 2) * rootThree_sq_eq

/-- **THE SPLITTING AT LABEL 3.** -/
theorem cornerSplit_three (x : Fin 3 → ℝ) :
    (x ⬝ᵥ cornerNull034) ^ 2 + (x ⬝ᵥ cornerNull035) ^ 2 + 9 * (x ⬝ᵥ cornerNull345) ^ 2
      = 1 / 6 * multReading x
        + (x - cornerFloorAtom 3) ⬝ᵥ (cornerCurvature3 *ᵥ (x - cornerFloorAtom 3)) := by
  rw [multReading_expand]
  simp [cornerNull034, cornerNull035, cornerNull345, cornerCurvature3, cornerFloorAtom,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.sub_apply]
  linear_combination (-(4 * x 0) / 3 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 4 / 3) * rootThree_sq_eq

/-- **THE SPLITTING AT LABEL 4.** -/
theorem cornerSplit_four (x : Fin 3 → ℝ) :
    (x ⬝ᵥ cornerNull034) ^ 2 + (x ⬝ᵥ cornerNull045) ^ 2 + 9 * (x ⬝ᵥ cornerNull345) ^ 2
      = 1 / 6 * multReading x
        + (x - cornerFloorAtom 4) ⬝ᵥ (cornerCurvature4 *ᵥ (x - cornerFloorAtom 4)) := by
  rw [multReading_expand]
  simp [cornerNull034, cornerNull045, cornerNull345, cornerCurvature4, cornerFloorAtom,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.sub_apply]
  linear_combination (8 * x 0 / 3 + x 1 ^ 2 + 2 * x 1 * x 2 + 2 * x 2 ^ 2 + 4 / 3)
    * rootThree_sq_eq

/-- **THE SPLITTING AT LABEL 5.** -/
theorem cornerSplit_five (x : Fin 3 → ℝ) :
    (x ⬝ᵥ cornerNull035) ^ 2 + (x ⬝ᵥ cornerNull045) ^ 2 + 9 * (x ⬝ᵥ cornerNull345) ^ 2
      = 1 / 6 * multReading x
        + (x - cornerFloorAtom 5) ⬝ᵥ (cornerCurvature5 *ᵥ (x - cornerFloorAtom 5)) := by
  rw [multReading_expand]
  simp [cornerNull035, cornerNull045, cornerNull345, cornerCurvature5, cornerFloorAtom,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.sub_apply]
  linear_combination (8 * x 0 / 3 + x 1 ^ 2 - 2 * x 1 * x 2 + 2 * x 2 ^ 2 + 4 / 3)
    * rootThree_sq_eq

/-! ## Part 5 — the reading of a triple, and Parseval against the multiplier -/

/-- The reading of a triple's gap at a probe, for an arbitrary atom family. -/
noncomputable def nullReading (h : Fin 6 → (Fin 3 → ℝ)) (T : Finset (Fin 6))
    (z : Fin 3 → ℝ) : ℝ :=
  z ⬝ᵥ (((∑ c ∈ T, atomMatrix (h c)) - 1) *ᵥ z)

private theorem sum_fin6_triple {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ l ∈ ({a, b, c} : Finset (Fin 6)), f l = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  exact (add_assoc (f a) (f b) (f c)).symm

theorem nullReading_triple (h : Fin 6 → (Fin 3 → ℝ)) (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Fin 3 → ℝ) :
    nullReading h {a, b, c} z
      = (h a ⬝ᵥ z) ^ 2 + (h b ⬝ᵥ z) ^ 2 + (h c ⬝ᵥ z) ^ 2 - z ⬝ᵥ z := by
  rw [nullReading, sum_fin6_triple (fun l => atomMatrix (h l)) a b c hab hac hbc,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, dotProduct_add, dotProduct_add, dotProduct_atomMatrix_mulVec,
    dotProduct_atomMatrix_mulVec, dotProduct_atomMatrix_mulVec]

/-- **PARSEVAL AGAINST THE MULTIPLIER.**  The weighted multiplier readings of any
Parseval family total the trace of the multiplier form. -/
theorem sum_weight_mul_multReading (h : Fin 6 → (Fin 3 → ℝ)) (s : Fin 6 → ℝ)
    (hparseval : ∑ c, s c • atomMatrix (h c) = (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∑ c, s c * multReading (h c) = 30 := by
  have hentry : ∀ i j : Fin 3,
      ∑ c, s c * (h c i * h c j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    have hread := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hparseval
    simpa [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
      smul_eq_mul] using hread
  have h00 := hentry 0 0
  have h11 := hentry 1 1
  have h22 := hentry 2 2
  rw [Matrix.one_apply_eq] at h00 h11 h22
  calc ∑ c, s c * multReading (h c)
      = ∑ c, (6 * (s c * (h c 0 * h c 0)) + 6 * (s c * (h c 1 * h c 1))
          + 18 * (s c * (h c 2 * h c 2))) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [multReading_expand]
        ring
    _ = 6 * (∑ c, s c * (h c 0 * h c 0)) + 6 * (∑ c, s c * (h c 1 * h c 1))
          + 18 * (∑ c, s c * (h c 2 * h c 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 30 := by rw [h00, h11, h22]; norm_num

/-! ## Part 6 — THE MASTER IDENTITY -/

/-- **THE MASTER IDENTITY OF THE CORNER BOUNDARY.**  At EVERY configuration with
Parseval and weight sum one, the alpha-weighted sum of the four boundary null
readings splits exactly:

* the two live weights enter linearly, with the coefficients `2514/125` and
  `2136/125`
* the atom drifts of the four support labels enter through their nonnegative
  curvature readings
* everything else is a product of one weight drift with one reading drift.

At the corner boundary point every correction term is zero.  So the two rational
coefficients are the exact first-order prices of the live weights at
`Gtz.cornerFloorAtom`, and each is strictly positive. -/
theorem cornerBoundary_master_identity
    (h : Fin 6 → (Fin 3 → ℝ)) (s : Fin 6 → ℝ)
    (hparseval : ∑ c, s c • atomMatrix (h c) = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hsum : ∑ c, s c = 1) :
    nullReading h {0, 3, 4} cornerNull034 + nullReading h {0, 3, 5} cornerNull035
        + nullReading h {0, 4, 5} cornerNull045 + 9 * nullReading h {3, 4, 5} cornerNull345
      = 2514 / 125 * s 1 + 2136 / 125 * s 2
        + ((h 0 - cornerFloorAtom 0) ⬝ᵥ (cornerCurvature0 *ᵥ (h 0 - cornerFloorAtom 0))
            + (h 3 - cornerFloorAtom 3) ⬝ᵥ (cornerCurvature3 *ᵥ (h 3 - cornerFloorAtom 3))
            + (h 4 - cornerFloorAtom 4) ⬝ᵥ (cornerCurvature4 *ᵥ (h 4 - cornerFloorAtom 4))
            + (h 5 - cornerFloorAtom 5) ⬝ᵥ (cornerCurvature5 *ᵥ (h 5 - cornerFloorAtom 5)))
        + ((1 / 2 - s 0) * (multReading (h 0) - 30)
            + (1 / 6 - s 3) * (multReading (h 3) - 30)
            + (1 / 6 - s 4) * (multReading (h 4) - 30)
            + (1 / 6 - s 5) * (multReading (h 5) - 30))
        - s 1 * (multReading (h 1) - 1236 / 125)
        - s 2 * (multReading (h 2) - 1614 / 125) := by
  have e034 := nullReading_triple h 0 3 4 (by decide) (by decide) (by decide) cornerNull034
  have e035 := nullReading_triple h 0 3 5 (by decide) (by decide) (by decide) cornerNull035
  have e045 := nullReading_triple h 0 4 5 (by decide) (by decide) (by decide) cornerNull045
  have e345 := nullReading_triple h 3 4 5 (by decide) (by decide) (by decide) cornerNull345
  have hsp0 := cornerSplit_zero (h 0)
  have hsp3 := cornerSplit_three (h 3)
  have hsp4 := cornerSplit_four (h 4)
  have hsp5 := cornerSplit_five (h 5)
  have hW := sum_weight_mul_multReading h s hparseval
  rw [Fin.sum_univ_six] at hW hsum
  rw [e034, e035, e045, e345, cornerNull034_normSq, cornerNull035_normSq,
    cornerNull045_normSq, cornerNull345_normSq]
  linarith [hsp0, hsp3, hsp4, hsp5, hW, hsum]

/-! ## Part 7 — deviation bounds -/

private theorem abs_prod_sub_le {x1 x2 y1 y2 d : ℝ} (h1 : |x1 - y1| ≤ d) (h2 : |x2 - y2| ≤ d)
    (hy1 : y1 ^ 2 ≤ 4) (hy2 : y2 ^ 2 ≤ 4) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |x1 * x2 - y1 * y2| ≤ 5 * d := by
  obtain ⟨h1l, h1r⟩ := abs_le.mp h1
  obtain ⟨h2l, h2r⟩ := abs_le.mp h2
  have hy1le : y1 ≤ 2 := by nlinarith
  have hy1ge : -2 ≤ y1 := by nlinarith
  have hy2le : y2 ≤ 2 := by nlinarith
  have hy2ge : -2 ≤ y2 := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - (x1 - y1)) (by linarith : (0:ℝ) ≤ d - (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y1) (by linarith : (0:ℝ) ≤ d - (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y2) (by linarith : (0:ℝ) ≤ d - (x1 - y1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 + y1) (by linarith : (0:ℝ) ≤ d + (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 + y2) (by linarith : (0:ℝ) ≤ d + (x1 - y1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d + (x1 - y1)) (by linarith : (0:ℝ) ≤ d + (x2 - y2))]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - (x1 - y1)) (by linarith : (0:ℝ) ≤ d + (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y1) (by linarith : (0:ℝ) ≤ d + (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 + y2) (by linarith : (0:ℝ) ≤ d - (x1 - y1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 + y1) (by linarith : (0:ℝ) ≤ d - (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y2) (by linarith : (0:ℝ) ≤ d + (x1 - y1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d + (x1 - y1)) (by linarith : (0:ℝ) ≤ d - (x2 - y2))]

/-- Every coordinate of every corner atom has square at most four. -/
theorem cornerFloorAtom_sq_le_four (c : Fin 6) (i : Fin 3) : (cornerFloorAtom c i) ^ 2 ≤ 4 := by
  fin_cases c <;> fin_cases i <;>
    simp [cornerFloorAtom] <;>
    nlinarith [rootThree_sq_eq, rootTen_sq_eq, rootFifteen_sq_eq, rootThree_pos, rootTen_pos,
      rootFifteen_pos]

private theorem multReading_close {x y : Fin 3 → ℝ} {d : ℝ}
    (hclose : ∀ i, |x i - y i| ≤ d) (hy : ∀ i, (y i) ^ 2 ≤ 4)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |multReading x - multReading y| ≤ 150 * d := by
  have h0 := abs_prod_sub_le (hclose 0) (hclose 0) (hy 0) (hy 0) hd0 hd1
  have h1 := abs_prod_sub_le (hclose 1) (hclose 1) (hy 1) (hy 1) hd0 hd1
  have h2 := abs_prod_sub_le (hclose 2) (hclose 2) (hy 2) (hy 2) hd0 hd1
  obtain ⟨h0l, h0r⟩ := abs_le.mp h0
  obtain ⟨h1l, h1r⟩ := abs_le.mp h1
  obtain ⟨h2l, h2r⟩ := abs_le.mp h2
  rw [multReading_expand, multReading_expand, abs_le]
  constructor <;> nlinarith [h0l, h0r, h1l, h1r, h2l, h2r]

/-! ## Part 8 — the reading floor near the boundary -/

/-- **THE READING FLOOR.**  Near the corner boundary the alpha-weighted reading
sum is at least the live mass at slope `2136/125`, minus one explicit quadratic
correction.  The live weights buy readings at a LINEAR rate. -/
theorem cornerBoundary_reading_floor
    (h : Fin 6 → (Fin 3 → ℝ)) (s : Fin 6 → ℝ)
    (hparseval : ∑ c, s c • atomMatrix (h c) = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hsum : ∑ c, s c = 1)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hclose : ∀ c i, |h c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |s c - cornerFloorWeight c| ≤ d)
    (hs1 : 0 ≤ s 1) (hs2 : 0 ≤ s 2) :
    2136 / 125 * (s 1 + s 2) - 900 * d ^ 2
      ≤ nullReading h {0, 3, 4} cornerNull034 + nullReading h {0, 3, 5} cornerNull035
          + nullReading h {0, 4, 5} cornerNull045
          + 9 * nullReading h {3, 4, 5} cornerNull345 := by
  rw [cornerBoundary_master_identity h s hparseval hsum]
  have hc0 := cornerCurvature0_nonneg (h 0 - cornerFloorAtom 0)
  have hc3 := cornerCurvature3_nonneg (h 3 - cornerFloorAtom 3)
  have hc4 := cornerCurvature4_nonneg (h 4 - cornerFloorAtom 4)
  have hc5 := cornerCurvature5_nonneg (h 5 - cornerFloorAtom 5)
  have hm : ∀ c : Fin 6,
      |multReading (h c) - multReading (cornerFloorAtom c)| ≤ 150 * d := fun c =>
    multReading_close (fun i => hclose c i) (fun i => cornerFloorAtom_sq_le_four c i)
      hd0.le hd1
  have hm0 := hm 0
  have hm1 := hm 1
  have hm2 := hm 2
  have hm3 := hm 3
  have hm4 := hm 4
  have hm5 := hm 5
  rw [multReading_cornerFloorAtom_zero] at hm0
  rw [multReading_cornerFloorAtom_one] at hm1
  rw [multReading_cornerFloorAtom_two] at hm2
  rw [multReading_cornerFloorAtom_three] at hm3
  rw [multReading_cornerFloorAtom_four] at hm4
  rw [multReading_cornerFloorAtom_five] at hm5
  have hw0 : |s 0 - 1 / 2| ≤ d := by simpa [cornerFloorWeight] using hwclose 0
  have hw1 : |s 1| ≤ d := by simpa [cornerFloorWeight] using hwclose 1
  have hw2 : |s 2| ≤ d := by simpa [cornerFloorWeight] using hwclose 2
  have hw3 : |s 3 - 1 / 6| ≤ d := by simpa [cornerFloorWeight] using hwclose 3
  have hw4 : |s 4 - 1 / 6| ≤ d := by simpa [cornerFloorWeight] using hwclose 4
  have hw5 : |s 5 - 1 / 6| ≤ d := by simpa [cornerFloorWeight] using hwclose 5
  obtain ⟨hm0l, hm0r⟩ := abs_le.mp hm0
  obtain ⟨hm1l, hm1r⟩ := abs_le.mp hm1
  obtain ⟨hm2l, hm2r⟩ := abs_le.mp hm2
  obtain ⟨hm3l, hm3r⟩ := abs_le.mp hm3
  obtain ⟨hm4l, hm4r⟩ := abs_le.mp hm4
  obtain ⟨hm5l, hm5r⟩ := abs_le.mp hm5
  obtain ⟨hw0l, hw0r⟩ := abs_le.mp hw0
  obtain ⟨hw1l, hw1r⟩ := abs_le.mp hw1
  obtain ⟨hw2l, hw2r⟩ := abs_le.mp hw2
  obtain ⟨hw3l, hw3r⟩ := abs_le.mp hw3
  obtain ⟨hw4l, hw4r⟩ := abs_le.mp hw4
  obtain ⟨hw5l, hw5r⟩ := abs_le.mp hw5
  have hE2_0 : -(150 * d ^ 2) ≤ (1 / 2 - s 0) * (multReading (h 0) - 30) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - (s 0 - 1/2))
        (by linarith : (0:ℝ) ≤ 150 * d - (multReading (h 0) - 30)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d + (s 0 - 1/2))
        (by linarith : (0:ℝ) ≤ 150 * d + (multReading (h 0) - 30))]
  have hE2_3 : -(150 * d ^ 2) ≤ (1 / 6 - s 3) * (multReading (h 3) - 30) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - (s 3 - 1/6))
        (by linarith : (0:ℝ) ≤ 150 * d - (multReading (h 3) - 30)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d + (s 3 - 1/6))
        (by linarith : (0:ℝ) ≤ 150 * d + (multReading (h 3) - 30))]
  have hE2_4 : -(150 * d ^ 2) ≤ (1 / 6 - s 4) * (multReading (h 4) - 30) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - (s 4 - 1/6))
        (by linarith : (0:ℝ) ≤ 150 * d - (multReading (h 4) - 30)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d + (s 4 - 1/6))
        (by linarith : (0:ℝ) ≤ 150 * d + (multReading (h 4) - 30))]
  have hE2_5 : -(150 * d ^ 2) ≤ (1 / 6 - s 5) * (multReading (h 5) - 30) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - (s 5 - 1/6))
        (by linarith : (0:ℝ) ≤ 150 * d - (multReading (h 5) - 30)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d + (s 5 - 1/6))
        (by linarith : (0:ℝ) ≤ 150 * d + (multReading (h 5) - 30))]
  have hE3_1 : s 1 * (multReading (h 1) - 1236 / 125) ≤ 150 * d ^ 2 := by
    nlinarith [mul_nonneg hs1 (by linarith : (0:ℝ) ≤ 150 * d - (multReading (h 1) - 1236/125)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d - s 1)
        (by linarith : (0:ℝ) ≤ 150 * d + (multReading (h 1) - 1236/125))]
  have hE3_2 : s 2 * (multReading (h 2) - 1614 / 125) ≤ 150 * d ^ 2 := by
    nlinarith [mul_nonneg hs2 (by linarith : (0:ℝ) ≤ 150 * d - (multReading (h 2) - 1614/125)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d - s 2)
        (by linarith : (0:ℝ) ≤ 150 * d + (multReading (h 2) - 1614/125))]
  linarith [hE2_0, hE2_3, hE2_4, hE2_5, hE3_1, hE3_2, hc0, hc3, hc4, hc5]

/-! ## Part 9 — the definiteness certificate -/

/-- **THE DEFINITENESS CERTIFICATE.**  A gap that is a perturbation of a corank-one
positive semidefinite matrix is positive DEFINITE as soon as its null reading
beats the perturbation quadratically.  Every hypothesis is an explicit
inequality, so every application carries explicit constants. -/
theorem posDef_of_null_reading_floor
    {G0 E : Matrix (Fin 3) (Fin 3) ℝ} {z : Fin 3 → ℝ} {mz delta ebound rho : ℝ}
    (hG0t : G0ᵀ = G0) (hEt : Eᵀ = E)
    (hnull : G0 *ᵥ z = 0)
    (hmz : z ⬝ᵥ z = mz) (hmzpos : 0 < mz)
    (hquad : ∀ w : Fin 3 → ℝ, z ⬝ᵥ w = 0 → delta * (w ⬝ᵥ w) ≤ w ⬝ᵥ (G0 *ᵥ w))
    (hEquad : ∀ w : Fin 3 → ℝ, -(ebound * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (E *ᵥ w))
    (hEz : ∀ w : Fin 3 → ℝ, ((E *ᵥ z) ⬝ᵥ w) ^ 2 ≤ rho * (w ⬝ᵥ w))
    (hapos : 0 < z ⬝ᵥ ((G0 + E) *ᵥ z))
    (hmargin : ebound * (z ⬝ᵥ ((G0 + E) *ᵥ z)) + 2 * rho
        < delta * (z ⬝ᵥ ((G0 + E) *ᵥ z))) :
    (G0 + E).PosDef := by
  have hGt : (G0 + E)ᵀ = G0 + E := by rw [Matrix.transpose_add, hG0t, hEt]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_transpose_eq hGt, ?_⟩
  intro v hv
  rw [star_trivial]
  have hzu : z ⬝ᵥ (v - ((z ⬝ᵥ v) / mz) • z) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hmz]
    field_simp
    ring
  have hvdec : ((z ⬝ᵥ v) / mz) • z + (v - ((z ⬝ᵥ v) / mz) • z) = v := by module
  set xi := (z ⬝ᵥ v) / mz with hxi
  set u : Fin 3 → ℝ := v - xi • z with hu
  have hGz : (G0 + E) *ᵥ z = E *ᵥ z := by rw [Matrix.add_mulVec, hnull, zero_add]
  have hcrossz : z ⬝ᵥ ((G0 + E) *ᵥ u) = (E *ᵥ z) ⬝ᵥ u := by
    rw [dotProduct_mulVec_symm hGt z u, hGz]
  have hcrossu : u ⬝ᵥ ((G0 + E) *ᵥ z) = (E *ᵥ z) ⬝ᵥ u := by
    rw [hGz, dotProduct_comm]
  have huGu : u ⬝ᵥ ((G0 + E) *ᵥ u) = u ⬝ᵥ (G0 *ᵥ u) + u ⬝ᵥ (E *ᵥ u) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  have hexp : v ⬝ᵥ ((G0 + E) *ᵥ v)
      = xi ^ 2 * (z ⬝ᵥ ((G0 + E) *ᵥ z)) + 2 * xi * ((E *ᵥ z) ⬝ᵥ u)
        + (u ⬝ᵥ (G0 *ᵥ u) + u ⬝ᵥ (E *ᵥ u)) := by
    conv_lhs => rw [← hvdec]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      hcrossz, hcrossu, huGu]
    simp only [smul_eq_mul]
    ring
  rw [hexp]
  have hEzu := hEz u
  have hEuu := hEquad u
  have hquadu := hquad u hzu
  rcases eq_or_ne (u ⬝ᵥ u) 0 with hU | hU
  · have hu0 : u = 0 := eq_zero_of_dotProduct_self_eq_zero hU
    have hY0 : (E *ᵥ z) ⬝ᵥ u = 0 := by rw [hu0, dotProduct_zero]
    have hG0u : u ⬝ᵥ (G0 *ᵥ u) = 0 := by rw [hu0]; simp
    have hEu0 : u ⬝ᵥ (E *ᵥ u) = 0 := by rw [hu0]; simp
    have hxine : xi ≠ 0 := by
      intro h0
      apply hv
      rw [← hvdec, hu0, h0, zero_smul, add_zero]
    have hxisq : 0 < xi ^ 2 :=
      lt_of_le_of_ne (sq_nonneg xi) (Ne.symm (pow_ne_zero 2 hxine))
    rw [hY0, hG0u, hEu0]
    nlinarith [mul_pos hxisq hapos]
  · have hUpos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dotProduct_self_nonneg u) (Ne.symm hU)
    have haX : 0 < (z ⬝ᵥ ((G0 + E) *ᵥ z))
        * (xi ^ 2 * (z ⬝ᵥ ((G0 + E) *ᵥ z)) + 2 * xi * ((E *ᵥ z) ⬝ᵥ u)
          + (u ⬝ᵥ (G0 *ᵥ u) + u ⬝ᵥ (E *ᵥ u))) := by
      nlinarith [mul_nonneg hapos.le (by linarith [hquadu] :
          (0:ℝ) ≤ u ⬝ᵥ (G0 *ᵥ u) - delta * (u ⬝ᵥ u)),
        mul_nonneg hapos.le (by linarith [hEuu] :
          (0:ℝ) ≤ u ⬝ᵥ (E *ᵥ u) + ebound * (u ⬝ᵥ u)),
        mul_pos (by linarith [hmargin] :
          (0:ℝ) < delta * (z ⬝ᵥ ((G0 + E) *ᵥ z)) - ebound * (z ⬝ᵥ ((G0 + E) *ᵥ z)) - 2 * rho)
          hUpos,
        sq_nonneg ((z ⬝ᵥ ((G0 + E) *ᵥ z)) * xi + 2 * ((E *ᵥ z) ⬝ᵥ u)),
        sq_nonneg ((z ⬝ᵥ ((G0 + E) *ᵥ z)) * xi), hEzu]
    by_contra hX
    push Not at hX
    nlinarith [haX, mul_nonneg hapos.le (neg_nonneg.mpr hX)]

/-! ## Part 10 — the spectral identities of the four boundary gaps -/

/-- The exact spectral identity of the `{0, 3, 4}` boundary gap. -/
theorem cornerGapQuad034 (v : Fin 3 → ℝ) :
    v ⬝ᵥ (cornerFloorGap {0, 3, 4} *ᵥ v)
      = 7 / 3 * (v ⬝ᵥ v) - 1 / 3 * (cornerNull034 ⬝ᵥ v) ^ 2
        + 2 / 3 * (rootThree * v 0 - v 1) ^ 2 := by
  rw [cornerFloorGap_034]
  simp [cornerNull034, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  linear_combination (-(2 * v 0 ^ 2) / 3 + v 1 ^ 2 / 3 + 2 * v 1 * v 2 / 3 + v 2 ^ 2 / 3)
    * rootThree_sq_eq

/-- The exact spectral identity of the `{0, 3, 5}` boundary gap. -/
theorem cornerGapQuad035 (v : Fin 3 → ℝ) :
    v ⬝ᵥ (cornerFloorGap {0, 3, 5} *ᵥ v)
      = 7 / 3 * (v ⬝ᵥ v) - 1 / 3 * (cornerNull035 ⬝ᵥ v) ^ 2
        + 2 / 3 * (rootThree * v 0 + v 1) ^ 2 := by
  rw [cornerFloorGap_035]
  simp [cornerNull035, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  linear_combination (-(2 * v 0 ^ 2) / 3 + v 1 ^ 2 / 3 - 2 * v 1 * v 2 / 3 + v 2 ^ 2 / 3)
    * rootThree_sq_eq

/-- The exact spectral identity of the `{0, 4, 5}` boundary gap. -/
theorem cornerGapQuad045 (v : Fin 3 → ℝ) :
    v ⬝ᵥ (cornerFloorGap {0, 4, 5} *ᵥ v)
      = 7 / 3 * (v ⬝ᵥ v) - 1 / 3 * (cornerNull045 ⬝ᵥ v) ^ 2 + 8 / 3 * (v 1) ^ 2 := by
  rw [cornerFloorGap_045]
  simp [cornerNull045, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  linear_combination (v 2 ^ 2 / 3) * rootThree_sq_eq

/-- On the orthogonal complement of its null direction, the `{0, 3, 4}` boundary
gap is at least `7/3`. -/
theorem cornerGapQuadFloor034 (w : Fin 3 → ℝ) (hw : cornerNull034 ⬝ᵥ w = 0) :
    7 / 3 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cornerFloorGap {0, 3, 4} *ᵥ w) := by
  have hid := cornerGapQuad034 w
  rw [hw] at hid
  nlinarith [sq_nonneg (rootThree * w 0 - w 1), hid]

/-- On the orthogonal complement of its null direction, the `{0, 3, 5}` boundary
gap is at least `7/3`. -/
theorem cornerGapQuadFloor035 (w : Fin 3 → ℝ) (hw : cornerNull035 ⬝ᵥ w = 0) :
    7 / 3 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cornerFloorGap {0, 3, 5} *ᵥ w) := by
  have hid := cornerGapQuad035 w
  rw [hw] at hid
  nlinarith [sq_nonneg (rootThree * w 0 + w 1), hid]

/-- On the orthogonal complement of its null direction, the `{0, 4, 5}` boundary
gap is at least `7/3`. -/
theorem cornerGapQuadFloor045 (w : Fin 3 → ℝ) (hw : cornerNull045 ⬝ᵥ w = 0) :
    7 / 3 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cornerFloorGap {0, 4, 5} *ᵥ w) := by
  have hid := cornerGapQuad045 w
  rw [hw] at hid
  nlinarith [sq_nonneg (w 1), hid]

/-- On the orthogonal complement of its null direction, the `{3, 4, 5}` boundary
gap is at least `7/3`. -/
theorem cornerGapQuadFloor345 (w : Fin 3 → ℝ) (hw : cornerNull345 ⬝ᵥ w = 0) :
    7 / 3 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cornerFloorGap {3, 4, 5} *ᵥ w) := by
  have hw2 : w 2 = 0 := by
    simpa [cornerNull345, dotProduct, Fin.sum_univ_three] using hw
  rw [cornerFloorGap_345]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hw2]
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-! ## Part 11 — the drift of a triple's atom sum -/

private theorem transpose_sumAtom (f : Fin 6 → (Fin 3 → ℝ)) (T : Finset (Fin 6)) :
    (∑ c ∈ T, atomMatrix (f c))ᵀ = ∑ c ∈ T, atomMatrix (f c) := by
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [atomMatrix, Matrix.transpose_vecMulVec]

private theorem transpose_gap (f : Fin 6 → (Fin 3 → ℝ)) (T : Finset (Fin 6)) :
    ((∑ c ∈ T, atomMatrix (f c)) - 1)ᵀ = (∑ c ∈ T, atomMatrix (f c)) - 1 := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_sumAtom]

/-- The entry bound of the atom-sum drift of a triple. -/
private theorem entry_drift_bound (h : Fin 6 → (Fin 3 → ℝ)) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hclose : ∀ c i, |h c i - cornerFloorAtom c i| ≤ d)
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i j : Fin 3) :
    |((∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l))
        - cornerFloorSum {a, b, c}) i j| ≤ 15 * d := by
  have hexp : ((∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l))
        - cornerFloorSum {a, b, c}) i j
      = (h a i * h a j - cornerFloorAtom a i * cornerFloorAtom a j)
        + (h b i * h b j - cornerFloorAtom b i * cornerFloorAtom b j)
        + (h c i * h c j - cornerFloorAtom c i * cornerFloorAtom c j) := by
    rw [cornerFloorSum, sum_fin6_triple (fun l => atomMatrix (h l)) a b c hab hac hbc,
      sum_fin6_triple (fun l => atomMatrix (cornerFloorAtom l)) a b c hab hac hbc]
    simp [Matrix.sub_apply, Matrix.add_apply, atomMatrix, Matrix.vecMulVec_apply]
    ring
  rw [hexp]
  have ba := abs_prod_sub_le (hclose a i) (hclose a j) (cornerFloorAtom_sq_le_four a i)
    (cornerFloorAtom_sq_le_four a j) hd0.le hd1
  have bb := abs_prod_sub_le (hclose b i) (hclose b j) (cornerFloorAtom_sq_le_four b i)
    (cornerFloorAtom_sq_le_four b j) hd0.le hd1
  have bc := abs_prod_sub_le (hclose c i) (hclose c j) (cornerFloorAtom_sq_le_four c i)
    (cornerFloorAtom_sq_le_four c j) hd0.le hd1
  calc |(h a i * h a j - cornerFloorAtom a i * cornerFloorAtom a j)
        + (h b i * h b j - cornerFloorAtom b i * cornerFloorAtom b j)
        + (h c i * h c j - cornerFloorAtom c i * cornerFloorAtom c j)|
      ≤ |h a i * h a j - cornerFloorAtom a i * cornerFloorAtom a j|
        + |h b i * h b j - cornerFloorAtom b i * cornerFloorAtom b j|
        + |h c i * h c j - cornerFloorAtom c i * cornerFloorAtom c j| :=
        abs_add_three _ _ _
    _ ≤ 15 * d := by linarith

/-- The quadratic form of a matrix with small entries is bounded below. -/
private theorem drift_quad_lower {E : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}
    (hE : ∀ i j, |E i j| ≤ b) (w : Fin 3 → ℝ) :
    -(3 * b * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (E *ᵥ w) := by
  obtain ⟨h00l, h00r⟩ := abs_le.mp (hE 0 0)
  obtain ⟨h01l, h01r⟩ := abs_le.mp (hE 0 1)
  obtain ⟨h02l, h02r⟩ := abs_le.mp (hE 0 2)
  obtain ⟨h10l, h10r⟩ := abs_le.mp (hE 1 0)
  obtain ⟨h11l, h11r⟩ := abs_le.mp (hE 1 1)
  obtain ⟨h12l, h12r⟩ := abs_le.mp (hE 1 2)
  obtain ⟨h20l, h20r⟩ := abs_le.mp (hE 2 0)
  obtain ⟨h21l, h21r⟩ := abs_le.mp (hE 2 1)
  obtain ⟨h22l, h22r⟩ := abs_le.mp (hE 2 2)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ b + E 0 0) (sq_nonneg (w 0)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 1 1) (sq_nonneg (w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 2 2) (sq_nonneg (w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 0 1) (sq_nonneg (w 0 + w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 0 1) (sq_nonneg (w 0 - w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 1 0) (sq_nonneg (w 0 + w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 1 0) (sq_nonneg (w 0 - w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 0 2) (sq_nonneg (w 0 + w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 0 2) (sq_nonneg (w 0 - w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 2 0) (sq_nonneg (w 0 + w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 2 0) (sq_nonneg (w 0 - w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 1 2) (sq_nonneg (w 1 + w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 1 2) (sq_nonneg (w 1 - w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 2 1) (sq_nonneg (w 1 + w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 2 1) (sq_nonneg (w 1 - w 2))]

/-- The row reading of a small matrix at a probe of bounded norm, squared. -/
private theorem drift_row_reading_sq {E : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}
    {z : Fin 3 → ℝ} {mzb : ℝ}
    (hE : ∀ i j, |E i j| ≤ b) (hz : z ⬝ᵥ z ≤ mzb) (w : Fin 3 → ℝ) :
    ((E *ᵥ z) ⬝ᵥ w) ^ 2 ≤ 9 * b ^ 2 * mzb * (w ⬝ᵥ w) := by
  have hmzb : 0 ≤ mzb := le_trans (dotProduct_self_nonneg z) hz
  have hrow : ∀ j : Fin 3, ((E *ᵥ z) j) ^ 2 ≤ 3 * b ^ 2 * mzb := by
    intro j
    have hrowvec : (E *ᵥ z) j = (fun i => E j i) ⬝ᵥ z := rfl
    have hcs := sq_dotProduct_le_mul_dotProduct_self (fun i => E j i) z
    have hself : (fun i => E j i) ⬝ᵥ (fun i => E j i) ≤ 3 * b ^ 2 := by
      have e0 := abs_le.mp (hE j 0)
      have e1 := abs_le.mp (hE j 1)
      have e2 := abs_le.mp (hE j 2)
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]
    rw [hrowvec]
    calc ((fun i => E j i) ⬝ᵥ z) ^ 2
        ≤ ((fun i => E j i) ⬝ᵥ (fun i => E j i)) * (z ⬝ᵥ z) := hcs
      _ ≤ 3 * b ^ 2 * mzb := by
          nlinarith [dotProduct_self_nonneg z, dotProduct_self_nonneg (fun i => E j i)]
  have hEzself : (E *ᵥ z) ⬝ᵥ (E *ᵥ z) ≤ 9 * b ^ 2 * mzb := by
    have hexp := dotProduct_self_eq_sum_sq (E *ᵥ z)
    rw [hexp, Fin.sum_univ_three]
    linarith [hrow 0, hrow 1, hrow 2]
  calc ((E *ᵥ z) ⬝ᵥ w) ^ 2
      ≤ ((E *ᵥ z) ⬝ᵥ (E *ᵥ z)) * (w ⬝ᵥ w) := sq_dotProduct_le_mul_dotProduct_self _ _
    _ ≤ 9 * b ^ 2 * mzb * (w ⬝ᵥ w) := by
        nlinarith [dotProduct_self_nonneg w, hEzself]

/-! ## Part 12 — the four perturbed gaps go definite -/

section TripleWrappers

variable (h : Fin 6 → (Fin 3 → ℝ)) {d : ℝ}

private theorem posDef_triple_of_reading_core
    (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |h c i - cornerFloorAtom c i| ≤ d)
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (z : Fin 3 → ℝ) (mz : ℝ)
    (hmz : z ⬝ᵥ z = mz) (hmzpos : 0 < mz) (hmz7 : mz ≤ 7)
    (hnull : cornerFloorGap {a, b, c} *ᵥ z = 0)
    (hquad : ∀ w : Fin 3 → ℝ, z ⬝ᵥ w = 0 →
      7 / 3 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cornerFloorGap {a, b, c} *ᵥ w))
    (hread : 16301 * d ^ 2 ≤ nullReading h {a, b, c} z) :
    ((∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l)) - 1).PosDef := by
  have hd1 : d ≤ 1 := le_trans hd90 (by norm_num)
  set E := (∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l))
    - cornerFloorSum {a, b, c} with hEdef
  have hsplit : (∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l)) - 1
      = cornerFloorGap {a, b, c} + E := by
    rw [hEdef, cornerFloorGap]
    abel
  have hEbound : ∀ i j, |E i j| ≤ 15 * d := fun i j =>
    entry_drift_bound h hd0 hd1 hclose a b c hab hac hbc i j
  have hG0t : (cornerFloorGap {a, b, c})ᵀ = cornerFloorGap {a, b, c} := by
    rw [cornerFloorGap, cornerFloorSum]
    exact transpose_gap cornerFloorAtom _
  have hEt : Eᵀ = E := by
    rw [hEdef, cornerFloorSum, Matrix.transpose_sub, transpose_sumAtom, transpose_sumAtom]
  have haval : z ⬝ᵥ ((cornerFloorGap {a, b, c} + E) *ᵥ z) = nullReading h {a, b, c} z := by
    rw [← hsplit, nullReading]
  have hapos : 0 < z ⬝ᵥ ((cornerFloorGap {a, b, c} + E) *ᵥ z) := by
    rw [haval]
    nlinarith [hread, mul_pos hd0 hd0]
  have hEquad : ∀ w : Fin 3 → ℝ, -(45 * d * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (E *ᵥ w) := by
    intro w
    have := drift_quad_lower hEbound w
    calc -(45 * d * (w ⬝ᵥ w)) = -(3 * (15 * d) * (w ⬝ᵥ w)) := by ring
      _ ≤ w ⬝ᵥ (E *ᵥ w) := this
  have hEz : ∀ w : Fin 3 → ℝ, ((E *ᵥ z) ⬝ᵥ w) ^ 2 ≤ 14175 * d ^ 2 * (w ⬝ᵥ w) := by
    intro w
    have hz7 : z ⬝ᵥ z ≤ 7 := by rw [hmz]; exact hmz7
    have := drift_row_reading_sq hEbound hz7 w
    calc ((E *ᵥ z) ⬝ᵥ w) ^ 2 ≤ 9 * (15 * d) ^ 2 * 7 * (w ⬝ᵥ w) := this
      _ = 14175 * d ^ 2 * (w ⬝ᵥ w) := by ring
  have hmargin : 45 * d * (z ⬝ᵥ ((cornerFloorGap {a, b, c} + E) *ᵥ z)) + 2 * (14175 * d ^ 2)
      < 7 / 3 * (z ⬝ᵥ ((cornerFloorGap {a, b, c} + E) *ᵥ z)) := by
    rw [haval]
    have hread' := hread
    have hdd : 0 < d ^ 2 := by positivity
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - 45 * d)
        (by nlinarith [hread', hdd] : (0:ℝ) ≤ nullReading h {a, b, c} z),
      hread', hdd]
  rw [hsplit]
  exact posDef_of_null_reading_floor hG0t hEt hnull hmz hmzpos hquad hEquad hEz hapos hmargin

end TripleWrappers

/-! ## Part 13 — THE NEIGHBORHOOD THEOREM -/

/-- **THE NEIGHBORHOOD THEOREM.**  A Parseval configuration within `d` of the
corner boundary data, with `d <= 1/90` and live mass at least `11500 d^2`,
carries a triple whose gap is positive DEFINITE.

The live weights force a strict dominator at a linear rate against a quadratic
allowance.  Every constant is explicit, and no clause of the anchored package
beyond Parseval and the weight sum is consumed. -/
theorem exists_posDef_triple_near_cornerFloor
    (h : Fin 6 → (Fin 3 → ℝ)) (s : Fin 6 → ℝ)
    (hparseval : ∑ c, s c • atomMatrix (h c) = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hsum : ∑ c, s c = 1)
    {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |h c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |s c - cornerFloorWeight c| ≤ d)
    (hs1 : 0 ≤ s 1) (hs2 : 0 ≤ s 2)
    (hlive : 11500 * d ^ 2 ≤ s 1 + s 2) :
    ∃ T : Finset (Fin 6), T.card = 3
      ∧ ((∑ c ∈ T, atomMatrix (h c)) - 1).PosDef := by
  have hd1 : d ≤ 1 := le_trans hd90 (by norm_num)
  have hfloor := cornerBoundary_reading_floor h s hparseval hsum hd0 hd1 hclose hwclose hs1 hs2
  have hQ : 195612 * d ^ 2
      ≤ nullReading h {0, 3, 4} cornerNull034 + nullReading h {0, 3, 5} cornerNull035
        + nullReading h {0, 4, 5} cornerNull045
        + 9 * nullReading h {3, 4, 5} cornerNull345 := by
    nlinarith [hfloor, hlive]
  by_cases h034 : 16301 * d ^ 2 ≤ nullReading h {0, 3, 4} cornerNull034
  · exact ⟨{0, 3, 4}, by decide,
      posDef_triple_of_reading_core h hd0 hd90 hclose 0 3 4 (by decide) (by decide) (by decide)
        cornerNull034 7 cornerNull034_normSq (by norm_num) (by norm_num)
        cornerFloorGap_034_null cornerGapQuadFloor034 h034⟩
  by_cases h035 : 16301 * d ^ 2 ≤ nullReading h {0, 3, 5} cornerNull035
  · exact ⟨{0, 3, 5}, by decide,
      posDef_triple_of_reading_core h hd0 hd90 hclose 0 3 5 (by decide) (by decide) (by decide)
        cornerNull035 7 cornerNull035_normSq (by norm_num) (by norm_num)
        cornerFloorGap_035_null cornerGapQuadFloor035 h035⟩
  by_cases h045 : 16301 * d ^ 2 ≤ nullReading h {0, 4, 5} cornerNull045
  · exact ⟨{0, 4, 5}, by decide,
      posDef_triple_of_reading_core h hd0 hd90 hclose 0 4 5 (by decide) (by decide) (by decide)
        cornerNull045 7 cornerNull045_normSq (by norm_num) (by norm_num)
        cornerFloorGap_045_null cornerGapQuadFloor045 h045⟩
  have h345 : 16301 * d ^ 2 ≤ nullReading h {3, 4, 5} cornerNull345 := by
    push Not at h034 h035 h045
    nlinarith [hQ, h034.le, h035.le, h045.le]
  exact ⟨{3, 4, 5}, by decide,
    posDef_triple_of_reading_core h hd0 hd90 hclose 3 4 5 (by decide) (by decide) (by decide)
      cornerNull345 1 cornerNull345_normSq (by norm_num) (by norm_num)
      cornerFloorGap_345_null cornerGapQuadFloor345 h345⟩

/-! ## Part 14 — the quadratic pinch on closed anchored packages -/

/-- **THE QUADRATIC PINCH.**  Every closed anchored package within `d <= 1/90`
of `Gtz.cornerFloorPackage` has live mass strictly below `11500 d^2`.

The package refuses every strict dominator, and the neighborhood theorem makes
one from any larger live mass.  So near the corner boundary witness the whole
closed anchored system is pinned into a quadratically thin sliver around the
zero-live-mass escape family.  The vanish statement that
`Gtz.anchoredPackageEmpty_of_liveWeightVanishes` consumes is the `d -> 0` face
of this pinch. -/
theorem closedAnchoredPackage_liveMass_lt_near_cornerFloor
    (P : ClosedAnchoredPackageSixThree)
    {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |P.atom c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |P.weight c - cornerFloorWeight c| ≤ d) :
    P.weight 1 + P.weight 2 < 11500 * d ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hcard, hpd⟩ := exists_posDef_triple_near_cornerFloor P.atom P.weight
    P.isParseval P.weight_sum_one hd0 hd90 hclose hwclose (P.weight_nonneg 1)
    (P.weight_nonneg 2) hcon
  exact absurd hpd (P.noStrictDominator T hcard)

/-- **NO TIE NEAR THE CORNER BOUNDARY ABOVE THE SLIVER.**  A `(6,3)` design
within `d <= 1/90` of the corner boundary data, with live mass at least
`11500 d^2`, is NOT a tie.  The strict dominator of the neighborhood theorem
refutes the tie clause directly.

This is the perturbation statement in the campaign's own vocabulary: the escape
family at the corner boundary carries NO tie with live mass above one explicit
quadratic sliver. -/
theorem not_isTie_near_cornerFloor_of_liveMass
    (D : WeightedDesign 6 3)
    {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |D.atom c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |D.weight c - cornerFloorWeight c| ≤ d)
    (hlive : 11500 * d ^ 2 ≤ D.weight 1 + D.weight 2) :
    ¬ IsTie D := by
  intro htie
  obtain ⟨T, hcard, hpd⟩ := exists_posDef_triple_near_cornerFloor D.atom D.weight
    D.isParseval D.weight_sum_one hd0 hd90 hclose hwclose (D.weight_pos 1).le
    (D.weight_pos 2).le hlive
  exact htie.2 T hcard (by simpa [subsetSum] using hpd)

end Gtz

