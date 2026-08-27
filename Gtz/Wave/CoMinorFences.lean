/-
# The co-minor family: the corank-one floor, and its two fences

`Gtz.CoMinorNonnegSixThree` (`Gtz/Wave/SupportLawChain.lean`) is one of the two
open inputs of the support-law chain: at a primitive `(6,3)` tie, every
independent triple has a nonnegative gap determinant.  This module measures the
family at its boundary and lands three verdicts.

**The corank-one floor.**  One floor below, the family is FREE and needs no
hypothesis at all: at a `(k+1, k)` tie EVERY `k`-subset dominates
(`Gtz.corankOne_isTie_dominates`, landed), and a positive semidefinite gap has
a nonnegative determinant.  `Gtz.corankOne_isTie_gapDet_nonneg` is the general
statement and `Gtz.coMinorNonneg_fourThree` is the `(4,3)` instance in the
shape of the target.  Independence and primitivity are not consumed.

**The weight fence.**  The family CONSUMES strict weight positivity.
`Gtz.ClosedConeCoMinorNonnegSixThree` is the closed-cone relaxation of the
target: the same conclusion, quantified over nonnegative-weight Parseval
configurations with the weight-free tie pair and no parallel pair.  The
relaxation implies the target
(`Gtz.coMinorNonnegSixThree_of_closedCone`), and it is FALSE
(`Gtz.not_closedConeCoMinorNonnegSixThree`): the landed weight-boundary
configuration `Gtz.cornerFloorAtom` is a primitive weight-free tie, and its
independent triple `{1, 2, 4}` has gap determinant EXACTLY `-3`
(`Gtz.cornerFloorGap_one_two_four_det`), with bracket
`√10 (3 − 2√3) / 15 < 0` (`Gtz.cornerFloor_bracket_one_two_four`).  So every
proof of the target must use the strictly positive Parseval weights, not the
tie and the atoms alone.

**The field fence.**  The family is REAL-ONLY.
`Gtz.ComplexCoMinorNonnegSixThree` is the word-for-word complex transport, and
it is FALSE (`Gtz.not_complexCoMinorNonnegSixThree`): at the landed complex
tie `Gtz.cornerDesign` the outside triple `{3, 4, 5}` has unweighted atom sum
exactly `diag (9/2, 9/2, 3/4)` (`Gtz.cornerOutside_subsetSum`), so its gap
determinant is `−49/16` (`Gtz.cornerOutside_gap_det`), while its bracket is
`9√3/4 ≠ 0` (`Gtz.cornerOutside_bracket`).  The refutation stands at a design
with STRICTLY positive weights, so the field fence is not the weight fence in
disguise.  Measured at 256 bits beside it: at `Gtz.cornerDesign` all fifteen
complex pair minors are nonnegative, so the pair family survives at the corner
tie and the co-minor family alone carries that kill — the realness of the
support-law chain cannot live entirely in `Gtz.PairMinorNonnegSixThree`.

**The chart-free reading.**  Through the landed bridge
`Gtz.det_totalGap_mul_coTripleMinor` and the positive total gap, the target's
conclusion at the complement of a triple is one co-minor sign:
`Gtz.gapDet_compl_nonneg_iff_coTripleMinor_nonneg`.  The two fences therefore
also bound the whitened block question: a `(3,3)`-signature matrix
`1 − Ω` with the Gale space as its `+1`-eigenspace can realize a negative
principal `3×3` minor against an independent complement, at the closed cone
and over `ℂ` — so no unconditioned inertia argument closes the family.
-/
import Mathlib
import Gtz.Wave.SupportLawChain
import Gtz.Ties.TotalTieCorankOne
import Gtz.Wave.CornerLambdaTwo
import Gtz.Wave.CoTripleAggregate
import Gtz.Complex.ComplexCornerTie

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## 1. The corank-one floor: the family is free at `(k+1, k)` -/

/-- **THE CORANK-ONE FLOOR.**  At a `(k+1, k)` tie every `k`-subset has a
nonnegative gap determinant: the subset dominates by the landed total-tie law,
and a positive semidefinite gap has a nonnegative determinant.  No
independence hypothesis and no primitivity hypothesis is consumed. -/
theorem corankOne_isTie_gapDet_nonneg {k : ℕ} (hk : 1 ≤ k)
    (D : WeightedDesign (k + 1) k) (htie : IsTie D)
    {C : Finset (Fin (k + 1))} (hcard : C.card = k) :
    0 ≤ (subsetSum D C - 1).det :=
  Matrix.PosSemidef.det_nonneg (corankOne_isTie_dominates hk D htie hcard)

/-- **THE `(4,3)` INSTANCE**, in the exact shape of the `(6,3)` target: the
base case of the co-minor family, with the independence hypothesis dropped
because the corank-one law does not use it. -/
theorem coMinorNonneg_fourThree (D : WeightedDesign 4 3) (htie : IsTie D)
    (x y z : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 4)) - 1).det := by
  have hcard : ({x, y, z} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  exact corankOne_isTie_gapDet_nonneg (by norm_num) D htie hcard

/-! ## 2. The chart-free reading of the target -/

/-- **ONE CO-MINOR SIGN.**  At any `(6,3)` design, the gap determinant of the
complement of a triple is nonnegative exactly when the triple's co-minor is:
the landed bridge carries the positive factor `det (totalGap D)`.  This is the
whitened-block reading of the target with no chart and no inverse. -/
theorem gapDet_compl_nonneg_iff_coTripleMinor_nonneg (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 ≤ (subsetSum D (({a, b, c} : Finset (Fin 6))ᶜ) - 1).det
      ↔ 0 ≤ coTripleMinor D a b c := by
  rw [← det_totalGap_mul_coTripleMinor D hab hac hbc,
    mul_nonneg_iff_of_pos_left (posDef_totalGap D (by norm_num)).det_pos]

/-! ## 3. The weight fence: the closed-cone relaxation, and its refutation

The relaxation quantifies over raw Parseval configurations with NONNEGATIVE
weights.  The tie pair is stated weight-free, exactly as `Gtz.IsTie` unfolds,
and the no-parallel-pair clause is `Gtz.IsPrimitiveDesign` with the binders
reordered. -/

/-- **THE CLOSED-CONE RELAXATION** of `Gtz.CoMinorNonnegSixThree`: the same
conclusion over nonnegative-weight Parseval configurations.  FALSE — refer to
`Gtz.not_closedConeCoMinorNonnegSixThree`. -/
def ClosedConeCoMinorNonnegSixThree : Prop :=
  ∀ (atom : Fin 6 → Fin 3 → ℝ) (weight : Fin 6 → ℝ),
    (∀ c, 0 ≤ weight c) → (∑ c, weight c = 1) →
    (∑ c, weight c • atomMatrix (atom c) = 1) →
    (∃ T : Finset (Fin 6), T.card = 3
      ∧ ((∑ c ∈ T, atomMatrix (atom c)) - 1).PosSemidef) →
    (∀ T : Finset (Fin 6), T.card = 3
      → ¬ ((∑ c ∈ T, atomMatrix (atom c)) - 1).PosDef) →
    (∀ c d : Fin 6, c ≠ d → ∀ s : ℝ, atom d ≠ s • atom c) →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (atom x) (atom y) (atom z) ≠ 0 →
      0 ≤ ((∑ c ∈ ({x, y, z} : Finset (Fin 6)), atomMatrix (atom c)) - 1).det

/-- The relaxation implies the target: a `Gtz.WeightedDesign` at a primitive
tie supplies every clause with strict weights weakened to nonnegative. -/
theorem coMinorNonnegSixThree_of_closedCone
    (hclosed : ClosedConeCoMinorNonnegSixThree) : CoMinorNonnegSixThree := by
  intro D htie hprimitive x y z hxy hxz hyz hbr
  exact hclosed D.atom D.weight (fun c => (D.weight_pos c).le) D.weight_sum_one
    D.isParseval htie.1 htie.2 (fun c d hcd s => hprimitive c d s hcd)
    x y z hxy hxz hyz hbr

/-- **THE CORNER DOMINATOR IS WEAK.**  The gap of the fence's corner triple is
a nonnegative multiple of a rank-one atom, so it is positive semidefinite: the
weight-free tie pair of the fence is complete. -/
theorem cornerFloorGap_corner_posSemidef :
    (cornerFloorGap ({0, 1, 2} : Finset (Fin 6))).PosSemidef := by
  rw [cornerFloor_corner]
  exact (posSemidef_atomMatrix cornerFloorAxis).smul cornerFloorScale_pos.le

/-- **THE FENCE BRACKET, in closed form.**  The `√10`-parts of the two
weightless atoms are parallel, so the bracket collapses to one surd product:
`√10 (3 − 2√3) / 15`. -/
theorem cornerFloor_bracket_one_two_four :
    tripleBracket (cornerFloorAtom 1) (cornerFloorAtom 2) (cornerFloorAtom 4)
      = rootTen * (3 - 2 * rootThree) / 15 := by
  rw [tripleBracket_eq]
  simp only [cornerFloorAtom, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_four, Matrix.cons_val_fin_one, Matrix.cons_val']
  ring

/-- The fence bracket is strictly negative: `√10 > 0` and `2√3 > 3`. -/
theorem cornerFloor_bracket_one_two_four_neg :
    tripleBracket (cornerFloorAtom 1) (cornerFloorAtom 2) (cornerFloorAtom 4) < 0 := by
  rw [cornerFloor_bracket_one_two_four]
  have hsurd : 3 - 2 * rootThree < 0 := by
    nlinarith [rootThree_sq_eq, rootThree_pos]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg rootTen_pos hsurd) (by norm_num)

/-- **THE FENCE DETERMINANT IS EXACTLY `−3`.**  The `√10`-parts cancel between
the two weightless atom matrices, and the remaining `√3`-polynomial evaluates
on `rootThree² = 3`. -/
theorem cornerFloorGap_one_two_four_det :
    (cornerFloorGap ({1, 2, 4} : Finset (Fin 6))).det = -3 := by
  rw [cornerFloorGap_triple 1 2 4 (by decide) (by decide) (by decide),
    cornerFloorAtom_matrix_one, cornerFloorAtom_matrix_two, cornerFloorAtom_matrix_four,
    Matrix.det_fin_three]
  simp [Matrix.sub_apply]
  linear_combination (3 / 5 : ℝ) * rootThree_sq_eq

/-- **THE WEIGHT FENCE.**  The closed-cone relaxation is FALSE: the landed
weight-boundary configuration is a primitive weight-free tie whose independent
triple `{1, 2, 4}` has gap determinant `−3`.  Every proof of
`Gtz.CoMinorNonnegSixThree` must therefore consume the strict positivity of
the Parseval weights. -/
theorem not_closedConeCoMinorNonnegSixThree : ¬ ClosedConeCoMinorNonnegSixThree := by
  intro hlaw
  have hdet := hlaw cornerFloorAtom cornerFloorWeight cornerFloorWeight_nonneg
    cornerFloorWeight_sum_one cornerFloor_isParseval
    ⟨({0, 1, 2} : Finset (Fin 6)), by decide, cornerFloorGap_corner_posSemidef⟩
    (fun T hcard => cornerFloor_not_posDef T hcard)
    (fun c d hcd s => cornerFloor_not_parallel c d hcd s)
    1 2 4 (by decide) (by decide) (by decide)
    (ne_of_lt cornerFloor_bracket_one_two_four_neg)
  have hval : ((∑ c ∈ ({1, 2, 4} : Finset (Fin 6)), atomMatrix (cornerFloorAtom c))
      - 1).det = -3 := cornerFloorGap_one_two_four_det
  rw [hval] at hdet
  norm_num at hdet

/-! ## 4. The field fence: the complex transport, and its refutation

The scalar kit mirrors the local reduction macros of
`Gtz/Complex/ComplexCornerTie.lean`: eliminate `omegaRoot` by its closed form,
then reduce the surd squares and the powers of `I`. -/

local macro "fence_reduce" : tactic =>
  `(tactic| (try simp only [rootTwoAmp_pow_two, rootThreeAmp_pow_two,
      rootTwoAmp_pow_three, rootTwoAmp_pow_four, rootTwoAmp_pow_five,
      rootTwoAmp_pow_six, rootThreeAmp_pow_three, rootThreeAmp_pow_four,
      rootThreeAmp_pow_five, rootThreeAmp_pow_six, Complex.I_sq,
      complexI_pow_three, complexI_pow_four, complexI_pow_five, complexI_pow_six,
      Matrix.head_fin_const]))


/-- **THE OUTSIDE SUM IS DIAGONAL.**  The unweighted atom sum of the outside
triple of `Gtz.cornerDesign` is exactly `diag (9/2, 9/2, 3/4)`: the
`omegaRoot`-phases average to zero off the diagonal. -/
theorem cornerOutside_subsetSum :
    (∑ c ∈ ({3, 4, 5} : Finset (Fin 6)), complexAtom (cornerAtom c))
      = !![(9 : ℂ) / 2, 0, 0; 0, 9 / 2, 0; 0, 0, 3 / 4] := by
  rw [show ({3, 4, 5} : Finset (Fin 6)) = insert 3 (insert 4 {5}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cornerAtom_three, cornerAtom_four, cornerAtom_five, complexAtom,
      Matrix.vecMulVec_apply, Matrix.add_apply, Pi.star_apply, RCLike.star_def,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply, Matrix.empty_val',
      Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, Complex.conj_I,
      omegaRoot_conj_eq, omegaRoot_sq_conj, rootTwoAmp_conj, rootThreeAmp_conj]
  all_goals (try simp only [omegaRoot_eq])
  all_goals ring_nf
  all_goals fence_reduce
  all_goals (try ring_nf)

/-- **THE COMPLEX GAP DETERMINANT IS `−49/16`.**  Read off the diagonal form:
`(7/2)(7/2)(−1/4)`. -/
theorem cornerOutside_gap_det :
    (((∑ c ∈ ({3, 4, 5} : Finset (Fin 6)), complexAtom (cornerAtom c))
      - 1).det).re = -(49 / 16) := by
  have hdet : ((∑ c ∈ ({3, 4, 5} : Finset (Fin 6)), complexAtom (cornerAtom c))
      - 1).det = ((-(49 / 16) : ℝ) : ℂ) := by
    rw [cornerOutside_subsetSum, Matrix.det_fin_three]
    push_cast
    simp [Matrix.sub_apply, Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  rw [hdet, Complex.ofReal_re]

/-- **THE OUTSIDE BRACKET, in closed form**: `9√3/4`. -/
theorem cornerOutside_bracket :
    (Matrix.of ![cornerAtom 3, cornerAtom 4, cornerAtom 5]).det
      = 9 * rootThreeAmp / 4 := by
  rw [Matrix.det_fin_three]
  simp only [cornerAtom_three, cornerAtom_four, cornerAtom_five, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const, Fin.isValue]
  simp only [omegaRoot_eq]
  ring_nf
  fence_reduce
  ring_nf

/-- The outside triple of the complex corner tie is independent. -/
theorem cornerOutside_bracket_ne_zero :
    (Matrix.of ![cornerAtom 3, cornerAtom 4, cornerAtom 5]).det ≠ 0 := by
  rw [cornerOutside_bracket]
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro hzero
  rw [div_eq_zero_iff] at hzero
  rcases hzero with hzero | hzero
  · rw [mul_eq_zero] at hzero
    rcases hzero with hzero | hzero
    · norm_num at hzero
    · rw [rootThreeAmp, Complex.ofReal_eq_zero] at hzero
      linarith
  · norm_num at hzero

/-- **THE COMPLEX TRANSPORT** of `Gtz.CoMinorNonnegSixThree`: at a primitive
complex tie, an independent triple has a nonnegative gap determinant (the
determinant of a Hermitian gap is real, so its real part carries the sign).
FALSE — refer to `Gtz.not_complexCoMinorNonnegSixThree`. -/
def ComplexCoMinorNonnegSixThree : Prop :=
  ∀ D : ComplexWeightedDesign 6 3, ComplexIsTie D → ¬ ComplexHasParallelPair D →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      (Matrix.of ![D.atom x, D.atom y, D.atom z]).det ≠ 0 →
      0 ≤ (((∑ c ∈ ({x, y, z} : Finset (Fin 6)), complexAtom (D.atom c)) - 1).det).re

/-- **THE FIELD FENCE.**  The complex transport is FALSE at the landed
primitive complex tie `Gtz.cornerDesign`: the outside triple is independent
with gap determinant `−49/16`.  The weights of `Gtz.cornerDesign` are strictly
positive, so this fence is disjoint from the weight fence: the co-minor family
is REAL-ONLY on its own, independently of the pair family. -/
theorem not_complexCoMinorNonnegSixThree : ¬ ComplexCoMinorNonnegSixThree := by
  intro hlaw
  have hdet := hlaw cornerDesign complexCornerTie_isTie
    not_complexCornerTie_hasParallelPair 3 4 5 (by decide) (by decide) (by decide)
    (by rw [cornerDesign_atom]; exact cornerOutside_bracket_ne_zero)
  rw [cornerDesign_atom, cornerOutside_gap_det] at hdet
  norm_num at hdet

end Gtz
