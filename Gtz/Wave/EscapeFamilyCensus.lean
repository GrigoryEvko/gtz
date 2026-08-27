/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Ties.TotalTieCorankOne
import Gtz.Reduction.Reductions
import Gtz.Design.PivotGramIdempotent
import Gtz.Design.LeverageBound
import Gtz.Wave.AnchoredPositivstellensatz

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The census of zero weights in a closed anchored package

`Gtz.ClosedAnchoredPackageSixThree` is the anchored package with the weights
relaxed to nonnegative.  The system is inhabited, and the measured escape is a
`(4,3)` tie with two weightless atoms.  This module gives the EXACT census of
the zero weights.

## The corank-one pair laws

At every `(k+1, k)` design, the Parseval rows are dependencies of the atoms.
The dependency space has dimension one.  Two rows are therefore proportional,
and one cross product gives the pair law

  `t_c t_d <g_c, g_d>^2 = (1 - t_c l_c)(1 - t_d l_d)` .

At a tie, the landed criterion `Gtz.isTie_iff_leverage_identity` turns the pair
law into the pair Gram law

  `(l_c - 1)(l_d - 1) = (k - 1)^2 <g_c, g_d>^2` .

At `k = 3` the factor is FOUR.  A corner triple obeys the same shape with
factor ONE (`Gtz.corner_pair_sq`).  The two laws meet only at `<g_c, g_d> = 0`,
and a zero pair reading is also refused, because each leverage is above one.
So NO pair of atoms of a corank-one tie carries a unit vector `w` with
`(M_c + M_d) w = w`.  That is `Gtz.corankOne_isTie_no_pair_anchor`.

## The census

Three theorems pin the zero set of every closed anchored package:

* `Gtz.closedAnchoredPackageSixThree_not_three_zeros` — at most TWO weights are
  zero.  Three zero weights put the positive support inside one triple, and
  Parseval then makes that triple dominate strictly.
* `Gtz.closedAnchoredPackageSixThree_zero_pair_meets_live` — if two weights are
  zero, one zero label is a LIVE label.  The four positive atoms are a `(4,3)`
  design.  The refusals and `Gtz.gtzWeighted_corank_one` make it a tie.  If the
  two live labels sat in the support, the pair Gram law would refuse the anchor.
* `Gtz.closedAnchoredPackageSixThree_liveWeight_eq_zero_of_two_zeros` — the
  consequence in the shape that
  `Gtz.anchoredPackageEmpty_of_liveWeightVanishes` consumes, on the two-zero
  stratum.

## What the census does NOT close

The census does not decide the one-zero stratum, and it does not decide the
stratum with all weights positive.  The stratum with all weights positive IS
the target `Gtz.AnchoredPackageEmptySixThree`.  [MEASURED 2026-08-27, 256-bit
BigFloat: the three two-zero patterns that the census permits are ALL
inhabited.  The zero pair can be the live pair, or a live label with the blind
label, or a live label with an outside label.  So the census is sharp on the
two-zero stratum.]  On the one-zero stratum the five positive atoms are a
`(5,3)` design, and `Gtz.gtzWeighted_corank_two` gives it a dominating triple.
When the zero sits at the blind label or at a live label, that triple lies in
the support, so the support must be an exact `(5,3)` tie.  The census of the
one-zero stratum therefore reduces to the anchored `(5,3)` tie question, which
this module does not decide.
-/

namespace Gtz

open Matrix Finset

/-! ## Part 0 — the anchor forces the factor-one pair law -/

/-- **THE LIVE-PAIR GRAM LAW.**  A unit vector `w` with `(M_y + M_z) w = w`
forces `(l_y - 1)(l_z - 1) = <y, z>^2`.  This is the corner pair shape with
factor one, and it holds with NO other hypothesis: no design, no weights, no
non-parallel clause.  The proof reads the resolved axis at `w`, at `y` and at
`z`. -/
theorem pair_anchor_gram_law {k : ℕ} {y z w : Fin k → ℝ} (hw : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix y + atomMatrix z) *ᵥ w = w) :
    (leverageOf y - 1) * (leverageOf z - 1) = (y ⬝ᵥ z) ^ 2 := by
  have hsum : (y ⬝ᵥ w) • y + (z ⬝ᵥ w) • z = w := by
    have h : (atomMatrix y + atomMatrix z) *ᵥ w = (y ⬝ᵥ w) • y + (z ⬝ᵥ w) • z := by
      rw [Matrix.add_mulVec, atomMatrix_mulVec, atomMatrix_mulVec]
    rw [← h]
    exact hanchor
  have h1 : (y ⬝ᵥ w) * (y ⬝ᵥ w) + (z ⬝ᵥ w) * (z ⬝ᵥ w) = 1 := by
    have h := congrArg (fun v => v ⬝ᵥ w) hsum
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    rw [hw] at h
    exact h
  have h2 : (y ⬝ᵥ w) * (leverageOf y - 1) = -((z ⬝ᵥ w) * (y ⬝ᵥ z)) := by
    have h := congrArg (fun v => v ⬝ᵥ y) hsum
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    rw [dotProduct_comm w y] at h
    rw [leverageOf_eq_dotProduct, dotProduct_comm z y] at *
    linear_combination h
  have h3 : (z ⬝ᵥ w) * (leverageOf z - 1) = -((y ⬝ᵥ w) * (y ⬝ᵥ z)) := by
    have h := congrArg (fun v => v ⬝ᵥ z) hsum
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    rw [dotProduct_comm w z] at h
    rw [leverageOf_eq_dotProduct] at *
    linear_combination h
  by_cases hy : y ⬝ᵥ w = 0
  · have hzw : (z ⬝ᵥ w) * (z ⬝ᵥ w) = 1 := by rw [hy] at h1; linarith
    have hγ : (y ⬝ᵥ z) = 0 := by
      rcases mul_eq_zero.mp (by rw [hy] at h2; linarith [h2] :
          (z ⬝ᵥ w) * (y ⬝ᵥ z) = 0) with h | h
      · exact absurd (by rw [h] at hzw; linarith : (0:ℝ) = 1) (by norm_num)
      · exact h
    have hlz : leverageOf z - 1 = 0 := by
      rcases mul_eq_zero.mp (by rw [hy, hγ] at h3; linarith [h3] :
          (z ⬝ᵥ w) * (leverageOf z - 1) = 0) with h | h
      · exact absurd (by rw [h] at hzw; linarith : (0:ℝ) = 1) (by norm_num)
      · exact h
    rw [hγ, hlz]
    ring
  by_cases hz : z ⬝ᵥ w = 0
  · have hyw : (y ⬝ᵥ w) * (y ⬝ᵥ w) = 1 := by rw [hz] at h1; linarith
    have hγ : (y ⬝ᵥ z) = 0 := by
      rcases mul_eq_zero.mp (by rw [hz] at h3; linarith [h3] :
          (y ⬝ᵥ w) * (y ⬝ᵥ z) = 0) with h | h
      · exact absurd (by rw [h] at hyw; linarith : (0:ℝ) = 1) (by norm_num)
      · exact h
    have hly : leverageOf y - 1 = 0 := by
      rcases mul_eq_zero.mp (by rw [hz, hγ] at h2; linarith [h2] :
          (y ⬝ᵥ w) * (leverageOf y - 1) = 0) with h | h
      · exact absurd (by rw [h] at hyw; linarith : (0:ℝ) = 1) (by norm_num)
      · exact h
    rw [hγ, hly]
    ring
  · have hmul := congrArg₂ (fun p q : ℝ => p * q) h2 h3
    refine mul_left_cancel₀ (a := (y ⬝ᵥ w) * (z ⬝ᵥ w)) (mul_ne_zero hy hz) ?_
    linear_combination hmul

/-- **THE LIVE PAIR OF EVERY CLOSED ANCHORED PACKAGE OBEYS THE FACTOR-ONE LAW.**
The anchor clause alone forces it.  Against the factor-four law of a `(4,3)`
tie, this is the exact clash that drives the census below. -/
theorem closedAnchoredPackage_livePair_gram (P : ClosedAnchoredPackageSixThree) :
    (leverageOf (P.atom P.liveFirst) - 1) * (leverageOf (P.atom P.liveSecond) - 1)
      = (P.atom P.liveFirst ⬝ᵥ P.atom P.liveSecond) ^ 2 :=
  pair_anchor_gram_law P.axis_unit P.anchor

/-- **THE LIVE ATOMS OF A CLOSED ANCHORED PACKAGE ARE NEVER ORTHOGONAL.**
All-heaviness makes the two leverage excesses positive, and the factor-one law
then makes the pair reading nonzero. -/
theorem closedAnchoredPackage_livePair_reading_ne_zero
    (P : ClosedAnchoredPackageSixThree) :
    P.atom P.liveFirst ⬝ᵥ P.atom P.liveSecond ≠ 0 := by
  intro hzero
  have h := closedAnchoredPackage_livePair_gram P
  rw [hzero] at h
  norm_num at h
  have hy := P.allHeavy P.liveFirst
  have hz := P.allHeavy P.liveSecond
  rcases h with h | h <;> linarith

/-! ## Part 1 — the corank-one pair laws -/

/-- **THE PAIR LAW OF A CORANK-ONE DESIGN.**  Two Parseval rows are proportional,
because the dependency space of `k+1` atoms in rank `k` has dimension one.  The
cross product of the two rows at the index pair `(c, d)` is this law.  No tie is
necessary. -/
theorem corankOne_pair_defect_product {k : ℕ} (D : WeightedDesign (k + 1) k)
    {c d : Fin (k + 1)} (hcd : c ≠ d) :
    D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
      = (1 - D.weight c * leverageOf (D.atom c))
        * (1 - D.weight d * leverageOf (D.atom d)) := by
  have hcross := dependency_cross D (parsevalRow_isDependency D c)
    (parsevalRow_isDependency D d) c d
  have hcc := parsevalRow_diag D c
  have hdd := parsevalRow_diag D d
  have hcd' : parsevalRow D c d = D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) := by
    rw [parsevalRow, if_neg hcd, mul_zero, sub_zero]
  have hdc' : parsevalRow D d c = D.weight d * D.weight c * (D.atom c ⬝ᵥ D.atom d) := by
    rw [parsevalRow, if_neg (Ne.symm hcd), mul_zero, sub_zero,
      dotProduct_comm (D.atom d) (D.atom c)]
  rw [hcc, hdd, hcd', hdc'] at hcross
  have hpos : (0 : ℝ) < D.weight c * D.weight d :=
    mul_pos (D.weight_pos c) (D.weight_pos d)
  refine mul_left_cancel₀ (ne_of_gt hpos) ?_
  linear_combination -hcross

/-- **THE PAIR GRAM LAW OF A CORANK-ONE TIE.**  The tie criterion resolves the
pair law into leverages alone: the product of the two leverage excesses is
`(k - 1)^2` times the squared pair reading.  A corner triple has the same shape
with factor one, so the two laws are incompatible away from a zero reading. -/
theorem corankOne_isTie_pair_gram {k : ℕ} (hk : 1 ≤ k) (D : WeightedDesign (k + 1) k)
    (htie : IsTie D) {c d : Fin (k + 1)} (hcd : c ≠ d) :
    (leverageOf (D.atom c) - 1) * (leverageOf (D.atom d) - 1)
      = ((k : ℝ) - 1) ^ 2 * (D.atom c ⬝ᵥ D.atom d) ^ 2 := by
  have hlawc := (isTie_iff_leverage_identity hk D).mp htie c
  have hlawd := (isTie_iff_leverage_identity hk D).mp htie d
  have hprod := corankOne_pair_defect_product D hcd
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcpos := D.weight_pos c
  have hdpos := D.weight_pos d
  have hexc_c : (k : ℝ) * (D.weight c * (leverageOf (D.atom c) - 1))
      = ((k : ℝ) - 1) * (1 - D.weight c) := by linear_combination hlawc
  have hexc_d : (k : ℝ) * (D.weight d * (leverageOf (D.atom d) - 1))
      = ((k : ℝ) - 1) * (1 - D.weight d) := by linear_combination hlawd
  have hdef_c : (k : ℝ) * (1 - D.weight c * leverageOf (D.atom c)) = 1 - D.weight c := by
    linear_combination -hlawc
  have hdef_d : (k : ℝ) * (1 - D.weight d * leverageOf (D.atom d)) = 1 - D.weight d := by
    linear_combination -hlawd
  have h1 : ((k : ℝ) * (D.weight c * (leverageOf (D.atom c) - 1)))
      * ((k : ℝ) * (D.weight d * (leverageOf (D.atom d) - 1)))
      = ((k : ℝ) - 1) ^ 2 * ((1 - D.weight c) * (1 - D.weight d)) := by
    rw [hexc_c, hexc_d]; ring
  have h2 : (1 - D.weight c) * (1 - D.weight d)
      = (k : ℝ) ^ 2 * (D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2) := by
    rw [← hdef_c, ← hdef_d, hprod]; ring
  refine mul_left_cancel₀
    (a := (k : ℝ) ^ 2 * (D.weight c * D.weight d))
    (ne_of_gt (mul_pos (pow_pos hkpos 2) (mul_pos hcpos hdpos))) ?_
  linear_combination h1 + ((k : ℝ) - 1) ^ 2 * h2

/-- **THE PAIR GRAM LAW AT `(4,3)`.**  The factor is four. -/
theorem fourThree_isTie_pair_gram (D : WeightedDesign 4 3) (htie : IsTie D)
    {c d : Fin 4} (hcd : c ≠ d) :
    (leverageOf (D.atom c) - 1) * (leverageOf (D.atom d) - 1)
      = 4 * (D.atom c ⬝ᵥ D.atom d) ^ 2 := by
  have h := corankOne_isTie_pair_gram (k := 3) (by norm_num) D htie hcd
  norm_num at h
  exact h

/-- **EVERY ATOM OF A CORANK-ONE TIE IS STRICTLY HEAVY.**  The tie criterion and
`t_c < 1` give the strict excess for `k ≥ 2`. -/
theorem corankOne_isTie_one_lt_leverage {k : ℕ} (hk : 2 ≤ k) (D : WeightedDesign (k + 1) k)
    (htie : IsTie D) (c : Fin (k + 1)) : 1 < leverageOf (D.atom c) := by
  have hlaw := (isTie_iff_leverage_identity (by omega) D).mp htie c
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hw := D.weight_pos c
  have hwlt : D.weight c < 1 := weight_lt_one D (by omega) c
  have hexc : (k : ℝ) * (D.weight c * (leverageOf (D.atom c) - 1))
      = ((k : ℝ) - 1) * (1 - D.weight c) := by linear_combination hlaw
  nlinarith [hexc, mul_pos (show (0 : ℝ) < (k : ℝ) by linarith) hw,
    mul_pos (show (0 : ℝ) < (k : ℝ) - 1 by linarith)
      (show (0 : ℝ) < 1 - D.weight c by linarith)]

/-- **NO PAIR OF A CORANK-ONE TIE ANCHORS A UNIT AXIS.**  For `k ≥ 3`, no two
distinct atoms `c, d` of a `(k+1, k)` tie admit a unit `w` with
`(M_c + M_d) w = w`.  Such a `w` would force the pair Gram law with factor one,
against the tie factor `(k - 1)^2`.  The zero-reading escape dies on the strict
leverage excesses. -/
theorem corankOne_isTie_no_pair_anchor {k : ℕ} (hk : 3 ≤ k) (D : WeightedDesign (k + 1) k)
    (htie : IsTie D) {c d : Fin (k + 1)} (hcd : c ≠ d) {w : Fin k → ℝ}
    (hw : w ⬝ᵥ w = 1) :
    (atomMatrix (D.atom c) + atomMatrix (D.atom d)) *ᵥ w ≠ w := by
  intro hanchor
  have hsum : (D.atom c ⬝ᵥ w) • D.atom c + (D.atom d ⬝ᵥ w) • D.atom d = w := by
    have h : (atomMatrix (D.atom c) + atomMatrix (D.atom d)) *ᵥ w
        = (D.atom c ⬝ᵥ w) • D.atom c + (D.atom d ⬝ᵥ w) • D.atom d := by
      rw [Matrix.add_mulVec, atomMatrix_mulVec, atomMatrix_mulVec]
    rw [← h]
    exact hanchor
  -- the three readings of the resolved axis
  have h1 : (D.atom c ⬝ᵥ w) * (D.atom c ⬝ᵥ w)
      + (D.atom d ⬝ᵥ w) * (D.atom d ⬝ᵥ w) = 1 := by
    have h := congrArg (fun v => v ⬝ᵥ w) hsum
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    rw [hw] at h
    exact h
  have h2 : (D.atom c ⬝ᵥ w) * leverageOf (D.atom c)
      + (D.atom d ⬝ᵥ w) * (D.atom c ⬝ᵥ D.atom d) = D.atom c ⬝ᵥ w := by
    have h := congrArg (fun v => v ⬝ᵥ D.atom c) hsum
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    rw [dotProduct_comm w (D.atom c)] at h
    rw [leverageOf_eq_dotProduct, dotProduct_comm (D.atom d) (D.atom c)] at *
    exact h
  have h3 : (D.atom c ⬝ᵥ w) * (D.atom c ⬝ᵥ D.atom d)
      + (D.atom d ⬝ᵥ w) * leverageOf (D.atom d) = D.atom d ⬝ᵥ w := by
    have h := congrArg (fun v => v ⬝ᵥ D.atom d) hsum
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    rw [dotProduct_comm w (D.atom d)] at h
    rw [leverageOf_eq_dotProduct] at *
    exact h
  have hgram := corankOne_isTie_pair_gram (by omega) D htie hcd
  have hlc := corankOne_isTie_one_lt_leverage (by omega) D htie c
  have hld := corankOne_isTie_one_lt_leverage (by omega) D htie d
  have hA : (D.atom c ⬝ᵥ w) * (leverageOf (D.atom c) - 1)
      = -((D.atom d ⬝ᵥ w) * (D.atom c ⬝ᵥ D.atom d)) := by linear_combination h2
  have hB : (D.atom d ⬝ᵥ w) * (leverageOf (D.atom d) - 1)
      = -((D.atom c ⬝ᵥ w) * (D.atom c ⬝ᵥ D.atom d)) := by linear_combination h3
  -- a zero reading at one atom collapses the other, against `h1`
  have hkill : ∀ x y : ℝ, x = 0 →
      y * (leverageOf (D.atom d) - 1) = -(x * (D.atom c ⬝ᵥ D.atom d)) →
      x * x + y * y = 1 → leverageOf (D.atom d) - 1 > 0 → False := by
    intro x y hx hBy hxy hpos
    rw [hx] at hBy hxy
    have hy : y = 0 := by
      rcases mul_eq_zero.mp (by linarith [hBy] :
          y * (leverageOf (D.atom d) - 1) = 0) with h | h
      · exact h
      · exact absurd h (ne_of_gt hpos)
    rw [hy] at hxy
    norm_num at hxy
  by_cases hazero : D.atom c ⬝ᵥ w = 0
  · exact hkill _ _ hazero hB h1 (by linarith)
  by_cases hbzero : D.atom d ⬝ᵥ w = 0
  · have hγ0 : D.atom c ⬝ᵥ D.atom d = 0 := by
      have h0 : (D.atom c ⬝ᵥ w) * (D.atom c ⬝ᵥ D.atom d) = 0 := by
        rw [hbzero, zero_mul] at hB
        linarith [hB]
      exact (mul_eq_zero.mp h0).resolve_left hazero
    rw [hγ0, mul_zero, neg_zero] at hA
    rcases mul_eq_zero.mp hA with h | h
    · exact hazero h
    · exact absurd h (by intro h'; linarith)
  -- both readings are nonzero: the factor-one pair Gram law appears
  have hmul := congrArg₂ (fun x y : ℝ => x * y) hA hB
  have hprodAB : (leverageOf (D.atom c) - 1) * (leverageOf (D.atom d) - 1)
      = (D.atom c ⬝ᵥ D.atom d) ^ 2 := by
    refine mul_left_cancel₀
      (a := (D.atom c ⬝ᵥ w) * (D.atom d ⬝ᵥ w))
      (mul_ne_zero hazero hbzero) ?_
    linear_combination hmul
  have h0 : (((k : ℝ) - 1) ^ 2 - 1) * (D.atom c ⬝ᵥ D.atom d) ^ 2 = 0 := by
    linear_combination hgram.symm.trans hprodAB
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfac : ((k : ℝ) - 1) ^ 2 - 1 ≠ 0 := by nlinarith
  have hγ : D.atom c ⬝ᵥ D.atom d = 0 :=
    (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
      ((mul_eq_zero.mp h0).resolve_left hfac)
  rw [hγ] at hA
  rcases mul_eq_zero.mp (by linarith [hA] :
      (D.atom c ⬝ᵥ w) * (leverageOf (D.atom c) - 1) = 0) with h | h
  · exact hazero h
  · exact absurd h (by intro h'; linarith)

/-! ## Part 2 — a closed anchored package on its positive support -/

/-- Parseval of a closed package, read as a quadratic form. -/
private theorem package_parseval_reading (P : ClosedAnchoredPackageSixThree)
    (x : Fin 3 → ℝ) :
    ∑ c, P.weight c * (P.atom c ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => x ⬝ᵥ (M *ᵥ x)) P.isParseval
  simp only [Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun c _ => by
    rw [dotProduct_atomMatrix_mulVec]

/-- Parseval of a closed package, read as a resolution of the probe. -/
private theorem package_reproduces (P : ClosedAnchoredPackageSixThree)
    (x : Fin 3 → ℝ) :
    ∑ c, (P.weight c * (P.atom c ⬝ᵥ x)) • P.atom c = x := by
  have h : (∑ c, P.weight c • atomMatrix (P.atom c)) *ᵥ x = x := by
    rw [P.isParseval, Matrix.one_mulVec]
  rw [Matrix.sum_mulVec] at h
  calc ∑ c, (P.weight c * (P.atom c ⬝ᵥ x)) • P.atom c
      = ∑ c, (P.weight c • atomMatrix (P.atom c)) *ᵥ x := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.smul_mulVec, atomMatrix_mulVec, smul_smul]
    _ = x := h

/-- **THE SHARE CAP IS FREE AT A CLOSED PACKAGE.**  Parseval, read at the atom
itself, caps every weighted share at one.  No clause beyond Parseval and the
leverage sign enters. -/
theorem closedAnchoredPackage_weight_mul_leverage_le_one
    (P : ClosedAnchoredPackageSixThree) (c : Fin 6) :
    P.weight c * leverageOf (P.atom c) ≤ 1 := by
  have hread := package_parseval_reading P (P.atom c)
  have hlev : P.atom c ⬝ᵥ P.atom c = leverageOf (P.atom c) :=
    (leverageOf_eq_dotProduct _).symm
  have hterm : P.weight c * (P.atom c ⬝ᵥ P.atom c) ^ 2
      ≤ ∑ e, P.weight e * (P.atom e ⬝ᵥ P.atom c) ^ 2 :=
    Finset.single_le_sum (f := fun e => P.weight e * (P.atom e ⬝ᵥ P.atom c) ^ 2)
      (fun e _ => mul_nonneg (P.weight_nonneg e) (sq_nonneg _)) (Finset.mem_univ c)
  rw [hread, hlev] at hterm
  have hpos : 0 < leverageOf (P.atom c) := lt_trans one_pos (P.allHeavy c)
  have hscaled : (P.weight c * leverageOf (P.atom c)) * leverageOf (P.atom c)
      ≤ 1 * leverageOf (P.atom c) := by
    nlinarith [hterm]
  exact le_of_mul_le_mul_right hscaled hpos

/-- Every weight of a closed package is under one. -/
theorem closedAnchoredPackage_weight_lt_one
    (P : ClosedAnchoredPackageSixThree) (c : Fin 6) : P.weight c < 1 := by
  have hcap := closedAnchoredPackage_weight_mul_leverage_le_one P c
  have hheavy := P.allHeavy c
  have hnn := P.weight_nonneg c
  nlinarith [mul_nonneg hnn (le_of_lt (lt_trans one_pos hheavy))]

/-- **A TRIPLE CANNOT HOLD THE WHOLE POSITIVE SUPPORT.**  If every weight off a
triple `T` is zero, Parseval reads only on `T`, and the gap form of `T` becomes
the sum of the co-weighted squared readings.  All-heaviness makes the co-weights
positive, so `T` dominates strictly, against the refusal clause. -/
theorem closedAnchoredPackage_support_not_subset_triple
    (P : ClosedAnchoredPackageSixThree) {T : Finset (Fin 6)} (hT : T.card = 3)
    (hzero : ∀ c ∉ T, P.weight c = 0) : False := by
  refine P.noStrictDominator T hT (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩)
  · exact ((Matrix.posSemidef_sum T fun c _ =>
      posSemidef_atomMatrix (P.atom c)).1).sub Matrix.isHermitian_one
  intro x hx
  have hTform : x ⬝ᵥ ((∑ c ∈ T, atomMatrix (P.atom c)) *ᵥ x)
      = ∑ c ∈ T, (P.atom c ⬝ᵥ x) ^ 2 := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun c _ => dotProduct_atomMatrix_mulVec _ _
  have hParse : ∑ c ∈ T, P.weight c * (P.atom c ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
    rw [← package_parseval_reading P x]
    exact Finset.sum_subset (Finset.subset_univ T)
      (fun c _ hc => by rw [hzero c hc, zero_mul])
  have hform : x ⬝ᵥ (((∑ c ∈ T, atomMatrix (P.atom c)) - 1) *ᵥ x)
      = ∑ c ∈ T, (1 - P.weight c) * (P.atom c ⬝ᵥ x) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hTform, ← hParse,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [star_trivial, hform]
  by_cases hall : ∀ c ∈ T, P.atom c ⬝ᵥ x = 0
  · exfalso
    refine hx ?_
    rw [← package_reproduces P x]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ∈ T
    · rw [hall c hc, mul_zero, zero_smul]
    · rw [hzero c hc, zero_mul, zero_smul]
  · push Not at hall
    obtain ⟨c0, hc0T, hc0⟩ := hall
    refine Finset.sum_pos' (fun c _ => mul_nonneg
      (by linarith [closedAnchoredPackage_weight_lt_one P c]) (sq_nonneg _))
      ⟨c0, hc0T, mul_pos (by linarith [closedAnchoredPackage_weight_lt_one P c0]) ?_⟩
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc0))

/-- **AT MOST TWO WEIGHTS OF A CLOSED PACKAGE ARE ZERO.**  Three zero weights put
the positive support inside the complement triple, and that triple then
dominates strictly. -/
theorem closedAnchoredPackageSixThree_not_three_zeros
    (P : ClosedAnchoredPackageSixThree) {e f g : Fin 6}
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (he : P.weight e = 0) (hf : P.weight f = 0) (hg : P.weight g = 0) : False := by
  have hcard : ({e, f, g} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨e, f, g, hef, heg, hfg, rfl⟩
  have hcompl : (({e, f, g} : Finset (Fin 6))ᶜ).card = 3 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  refine closedAnchoredPackage_support_not_subset_triple P hcompl fun c hc => ?_
  rw [Finset.mem_compl, not_not] at hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact he
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact hf
  · rw [Finset.mem_singleton.mp hc]; exact hg

/-! ## Part 3 — the two-zero census -/

/-- The sum over a picked subset equals the sum over the subset. -/
private theorem sum_subsetPick {β : Type*} [AddCommMonoid β] {m k : ℕ}
    (C : Finset (Fin m)) (hcard : C.card = k) (f : Fin m → β) :
    ∑ i : Fin k, f (subsetPick C hcard i) = ∑ c ∈ C, f c := by
  refine Finset.sum_bij (fun i _ => subsetPick C hcard i)
    (fun i _ => subsetPick_mem C hcard i)
    (fun i _ j _ hij => subsetPick_injective C hcard hij)
    (fun c hc => ?_) (fun i _ => rfl)
  obtain ⟨i, hi⟩ := subsetPick_surjOn C hcard hc
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- The `(4,3)` design that a four-label positive support carries. -/
private noncomputable def pickedDesign (P : ClosedAnchoredPackageSixThree)
    (S : Finset (Fin 6)) (hS : S.card = 4)
    (hposS : ∀ c ∈ S, 0 < P.weight c) (hzeroS : ∀ c ∉ S, P.weight c = 0) :
    WeightedDesign 4 3 where
  atom i := P.atom (subsetPick S hS i)
  weight i := P.weight (subsetPick S hS i)
  weight_pos i := hposS _ (subsetPick_mem S hS i)
  weight_sum_one := by
    rw [sum_subsetPick S hS P.weight,
      Finset.sum_subset (Finset.subset_univ S) (fun c _ hc => hzeroS c hc)]
    exact P.weight_sum_one
  isParseval := by
    rw [show (∑ i : Fin 4, P.weight (subsetPick S hS i)
          • atomMatrix (P.atom (subsetPick S hS i)))
        = ∑ c ∈ S, P.weight c • atomMatrix (P.atom c) from
      sum_subsetPick S hS fun c => P.weight c • atomMatrix (P.atom c),
      Finset.sum_subset (Finset.subset_univ S)
        (fun c _ hc => by rw [hzeroS c hc, zero_smul])]
    exact P.isParseval

/-- **A ZERO PAIR MEETS THE LIVE PAIR.**  If exactly the weights at `e` and `f`
are zero, then some live label of the anchored triple sits in `{e, f}`.  The
four positive atoms are a `(4,3)` design.  The refusals and
`Gtz.gtzWeighted_corank_one` make it a tie.  If the two live labels both sat in
the support, the anchor would put a unit axis on a pair of tie atoms, and
`Gtz.corankOne_isTie_no_pair_anchor` refuses that. -/
theorem closedAnchoredPackageSixThree_zero_pair_meets_live
    (P : ClosedAnchoredPackageSixThree) {e f : Fin 6} (hef : e ≠ f)
    (he : P.weight e = 0) (hf : P.weight f = 0) :
    P.liveFirst = e ∨ P.liveFirst = f ∨ P.liveSecond = e ∨ P.liveSecond = f := by
  -- a third zero is refused, so every other weight is positive
  have hpos : ∀ c, c ≠ e → c ≠ f → 0 < P.weight c := by
    intro c hce hcf
    rcases lt_or_eq_of_le (P.weight_nonneg c) with h | h
    · exact h
    · exact (closedAnchoredPackageSixThree_not_three_zeros P hef
        (Ne.symm hce) (Ne.symm hcf) he hf h.symm).elim
  by_contra hno
  push Not at hno
  obtain ⟨hye, hyf, hze, hzf⟩ := hno
  set S := ({e, f} : Finset (Fin 6))ᶜ with hSdef
  have hcardpair : ({e, f} : Finset (Fin 6)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hef), Finset.card_singleton]
  have hS : S.card = 4 := by
    rw [hSdef, Finset.card_compl, hcardpair, Fintype.card_fin]
  have hzeroS : ∀ c ∉ S, P.weight c = 0 := by
    intro c hc
    rw [hSdef, Finset.mem_compl, not_not] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact he
    · rw [Finset.mem_singleton.mp hc]; exact hf
  have hposS : ∀ c ∈ S, 0 < P.weight c := by
    intro c hc
    rw [hSdef, Finset.mem_compl] at hc
    exact hpos c
      (fun h => hc (by rw [h]; exact Finset.mem_insert_self _ _))
      (fun h => hc (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self f)))
  set D4 := pickedDesign P S hS hposS hzeroS with hD4
  have hinj : Function.Injective (subsetPick S hS) := subsetPick_injective S hS
  -- no strict dominator transports from the package
  have hnostrict : ∀ C : Finset (Fin 4), C.card = 3 →
      ¬ (subsetSum D4 C - 1).PosDef := by
    intro C hC hPD
    have himg : (C.image (subsetPick S hS)).card = 3 := by
      rw [Finset.card_image_of_injective C hinj, hC]
    refine P.noStrictDominator _ himg ?_
    have hsum : (∑ c ∈ C.image (subsetPick S hS), atomMatrix (P.atom c))
        = subsetSum D4 C := by
      rw [Finset.sum_image fun i _ j _ h => hinj h, subsetSum]
      rfl
    rw [hsum]
    exact hPD
  have htie4 : IsTie D4 := by
    obtain ⟨C, hC, hdom⟩ := gtzWeighted_corank_one 3 (by norm_num) D4
    exact ⟨⟨C, hC, hdom⟩, hnostrict⟩
  -- the two live labels sit in the support
  have hyS : P.liveFirst ∈ S := by
    rw [hSdef, Finset.mem_compl]
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hye h
    · exact hyf (Finset.mem_singleton.mp h)
  have hzS : P.liveSecond ∈ S := by
    rw [hSdef, Finset.mem_compl]
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hze h
    · exact hzf (Finset.mem_singleton.mp h)
  obtain ⟨i1, hi1⟩ := subsetPick_surjOn S hS hyS
  obtain ⟨i2, hi2⟩ := subsetPick_surjOn S hS hzS
  have hi12 : i1 ≠ i2 := fun h => P.live_ne (by rw [← hi1, ← hi2, h])
  refine corankOne_isTie_no_pair_anchor (k := 3) (by norm_num) D4 htie4 hi12
    P.axis_unit ?_
  have h1 : D4.atom i1 = P.atom P.liveFirst := by
    rw [show D4.atom i1 = P.atom (subsetPick S hS i1) from rfl, hi1]
  have h2 : D4.atom i2 = P.atom P.liveSecond := by
    rw [show D4.atom i2 = P.atom (subsetPick S hS i2) from rfl, hi2]
  rw [h1, h2]
  exact P.anchor

/-- **THE FUNDING IDENTITY.**  At every `(6,3)` design with two marked labels,
the four `(4,3)` tie-law residuals of the other labels sum to the exact weighted
mass of the marked pair.  So a design near the escape family pays for its four
rigidity residuals with the two live weights, and the payment rate at label `c`
is `3 l_c - 1`.  This identity is the algebraic seed of the measured margin law
`F >= c * t_min`. -/
theorem fourThree_residual_funding (D : WeightedDesign 6 3) {y z : Fin 6}
    (hyz : y ≠ z) :
    ∑ c ∈ ({y, z} : Finset (Fin 6))ᶜ,
        (3 * D.weight c * leverageOf (D.atom c) - (2 + D.weight c))
      = -(D.weight y * (3 * leverageOf (D.atom y) - 1)
          + D.weight z * (3 * leverageOf (D.atom z) - 1)) := by
  have hsplit := Finset.sum_add_sum_compl ({y, z} : Finset (Fin 6))
    (fun c => 3 * D.weight c * leverageOf (D.atom c) - (2 + D.weight c))
  have hpair : ∑ c ∈ ({y, z} : Finset (Fin 6)),
      (3 * D.weight c * leverageOf (D.atom c) - (2 + D.weight c))
      = (3 * D.weight y * leverageOf (D.atom y) - (2 + D.weight y))
        + (3 * D.weight z * leverageOf (D.atom z) - (2 + D.weight z)) :=
    Finset.sum_pair hyz
  have hlev : ∑ c, D.weight c * leverageOf (D.atom c) = (3 : ℝ) := by
    have h := sum_weighted_leverage D
    push_cast at h
    exact h
  have huniv : ∑ c : Fin 6,
      (3 * D.weight c * leverageOf (D.atom c) - (2 + D.weight c)) = -4 := by
    have hsum := D.weight_sum_one
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hsum]
    have h3 : ∑ c : Fin 6, 3 * D.weight c * leverageOf (D.atom c)
        = 3 * ∑ c : Fin 6, D.weight c * leverageOf (D.atom c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h3, hlev]
    norm_num
  rw [hpair] at hsplit
  rw [huniv] at hsplit
  linarith [hsplit]

/-- **THE TWO-ZERO STRATUM SATISFIES THE SHARPENED TARGET.**  On the two-zero
stratum, some LIVE weight is zero — the shape that
`Gtz.anchoredPackageEmpty_of_liveWeightVanishes` consumes. -/
theorem closedAnchoredPackageSixThree_liveWeight_eq_zero_of_two_zeros
    (P : ClosedAnchoredPackageSixThree) {e f : Fin 6} (hef : e ≠ f)
    (he : P.weight e = 0) (hf : P.weight f = 0) :
    P.weight P.liveFirst = 0 ∨ P.weight P.liveSecond = 0 := by
  rcases closedAnchoredPackageSixThree_zero_pair_meets_live P hef he hf with
    h | h | h | h
  · exact Or.inl (by rw [h]; exact he)
  · exact Or.inl (by rw [h]; exact hf)
  · exact Or.inr (by rw [h]; exact he)
  · exact Or.inr (by rw [h]; exact hf)

end Gtz
