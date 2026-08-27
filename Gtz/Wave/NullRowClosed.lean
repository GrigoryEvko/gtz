/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The null row closes, and what the closed row is worth

Two landed statements about an anchored pair read the same outside null mass,
and no module combined them.  `Gtz.anchored_outside_null_mass_leverage_floor`
gives the mass a floor in the two live leverages.
`Gtz.kOne_outside_null_mass` gives the mass an exact value in the two live
weights and the two live readings.  The substitution of the value into the
floor removes the outside atoms.  What stays is one inequality in five scalars:
`l_y`, `l_z`, `t_y`, `t_z` and one reading.  `Gtz.anchored_null_row_closed` is
that inequality.

## 1. The reduced form has four scalars

`Gtz.pairAnchor_leverage_sub_one` and its mirror price the two squared readings
by the leverage excesses.  The prices remove the reading from the closed
inequality.  The residue is `Gtz.anchored_null_row_leverage_weight`:

  `l_y l_z (t_y (l_z - 1) + t_z (l_y - 1)) <= l_y (l_y - 1) + l_z (l_z - 1)` .

The slack of this inequality is exact and it is linear in the two live shares:

  `slack = (1 - t_y l_y) l_z (l_z - 1) + (1 - t_z l_z) l_y (l_y - 1)` .

## 2. THE VERDICT: THE CLOSED ROW IS SPENT ON THE SHARE CAPS

`Gtz.nullRow_reduced_of_share_caps` proves the reduced inequality from the two
share caps `t_y l_y <= 1` and `t_z l_z <= 1` alone, with no anchor, no null
direction and no blind atom.  The share caps hold at every design
(`Gtz.atomShare_le_one_ofAnyRank`).  As a result the null row cannot refuse a
configuration that the share caps admit.  The decisive question of the lane —
does the null row alone forbid an anchored package above some live-weight
threshold — has the answer NO, and the answer is kernel, not measured.
`Gtz.nullRow_reduced_ofAnyDesign` states the unconditional design form.

What stays true and quantitative: at a tie the inequality is strict
(`Gtz.anchored_null_row_strict_of_isTie`), and a discharged share floor gives
the slack an explicit floor, linear in the weight floor
(`Gtz.anchored_null_row_slack_shareFloor`).  The share floor holds at `5 tau / 11`
(`Gtz.insideShareFloor_sixThree_linear`) and at `5 tau / 6`
(`Gtz.insideShareFloor_sixThree_fiveSixths`).

## 3. The corner baseline is exact

At `Gtz.cornerFloorAtom` with `Gtz.cornerFloorWeight` the two live weights are
zero, so the left side of the reduced inequality is zero
(`Gtz.cornerFloor_nullRow_baseline`) and the slack is the full right side,
`962 / 625` exactly (`Gtz.cornerFloor_nullRow_slack`).

## 4. The bridge between the two cross-product towers

`Gtz.bracketNormal` and Mathlib's `crossProduct` are the same function, entry by
entry, with the same sign convention.  `Gtz.bracketNormal_eq_crossProduct` is
the bridge.  The corollaries connect the vocabularies:

* `Gtz.crossNormSq_eq_crossProduct_dotProduct` — the squared area of
  `Gtz.Design.KOneCappedMinimiser` in `crossProduct` letters
* `Gtz.pairAnchor_crossNormSq` — the anchored wedge in `crossNormSq` letters
* `Gtz.transverse_parseval_crossNormSq` — the transverse Parseval ledger with
  `crossNormSq` on the right side and NO anchor hypothesis.  The landed
  `Gtz.kOne_transverse_parseval` is this statement plus
  `Gtz.pairAnchor_cross_normSq`.

## 5. Two synonym repairs

`Gtz.wedge_mul_one_sub_atomShare_le_outside_transverse` repeats the conclusion
of `Gtz.anchored_outside_transverse_floor` and adds an unused blind-reading
hypothesis.  `Gtz.wedge_mul_one_sub_atomShare_le_outside_transverse_of_floor`
derives it from the floor in one application.  `Gtz.kOne_pair_weight_cap_of_sharp`
derives the conclusion of `Gtz.kOne_pair_weight_cap` from
`Gtz.kOne_sharp_weight_cap` through `Gtz.pairAnchor_readings_sq_sum`, with the
same hypotheses.

## Measured

[MEASURED 2026-08-27, `scratchpad/nullrow/nr.jl`, Julia `BigFloat` at 256 bits,
about 77 decimal digits, from the first operation to the last.  No `Float64` at
any step.  Feasibility is decided by all seven principal minors of the Parseval
residue, never by a floating determinant alone.  The chart is the anchored
normal form at axis `(0,1,0)`: blind atom `(p1, 0, p3)`, live atoms
`(b u, a)` and `(-a u, b)` with `a^2 + b^2 = 1`, outside atoms the Cholesky
columns of the Parseval residue at equal weights.  Parseval, the weight sum,
the anchor and the blind reading are exact by construction, and every sampled
configuration passes `sum t_c l_c = 3` to `1e-70`.

THE CORNER BASELINE.  On the corner ray `t_y = t_z = eps` the reduced slack
falls from `962/625 = 1.5392` at `eps -> 0` to `1.5369` at `eps = 1e-3` and
`1.4277` at `eps = 0.05`.  The closed slack and the reduced slack agree at
every point, which confirms that the two forms are one inequality.

THE THRESHOLD QUESTION.  On the same ray the Parseval residue loses positive
semidefiniteness at `eps* = 0.25` (400 bisection steps).  The reduced slack
reaches zero only at `eps** = 0.6901`, and the two share caps sit at
`1/l_y = 0.7353` and `1/l_z = 0.6098`.  At `0.999 eps*` the slack is still
`0.9822`.  So feasibility fails far below the level where the null row would
bite, in agreement with the kernel verdict of section 2.

THE SWEEP.  4000 random chart draws give 798 feasible anchored configurations.
The two floors hold at every one.  The invariant residuals stay below
`2.3e-75`, which is the working precision.  The smallest reduced slack is
`3.9e-3`, the smallest RELATIVE slack `slack / (l_y(l_y-1) + l_z(l_z-1))` is
`7.8e-2`, and the largest live share reached is `0.98950`.  The slack floor
`5 t_min / 6` of section 2 holds at all 798.

THE WEIGHT RECOVERY.  At the six landed corner atoms the linear system
`t = H^{-1} l`, with `H_cd = (g_c . g_d)^2`, returns the landed weights
`(1/2, 0, 0, 1/6, 1/6, 1/6)` to `9.3e-76`.  So the corner weights are rigid
given the corner atoms, and a live perturbation must move the atoms, which is
what the chart sweep does.]
-/
import Gtz.Wave.AnchoredStratumAttack
import Gtz.Wave.CornerLambdaTwo

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The closed null row -/

/-- **THE CLOSED NULL ROW.**  The exact outside null mass of
`Gtz.kOne_outside_null_mass`, substituted into the leverage floor of
`Gtz.anchored_outside_null_mass_leverage_floor`, removes the outside atoms.
Five scalars stay: the two live leverages, the two live weights and the two
live readings, and the readings carry one unit of square between them. -/
theorem anchored_null_row_closed (D : WeightedDesign 6 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hheavy : 2 < leverageOf (D.atom y) + leverageOf (D.atom z)) :
    (leverageOf (D.atom y) + leverageOf (D.atom z))
        * ((leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1))
      ≤ leverageOf (D.atom y) * leverageOf (D.atom z)
          * (leverageOf (D.atom y) + leverageOf (D.atom z) - 2)
          * (1 - D.weight y * (D.atom y ⬝ᵥ w) ^ 2
              - D.weight z * (D.atom z ⬝ᵥ w) ^ 2) := by
  have hfloor := anchored_outside_null_mass_leverage_floor D hxy hxz hyz hunit hax
    hanchor hheavy
  have hmass := kOne_outside_null_mass D hxy hxz hyz hunit hax
  rw [hmass] at hfloor
  exact hfloor

/-- **THE REDUCED NULL ROW.**  `Gtz.pairAnchor_leverage_sub_one` and its mirror
price the two squared readings by the leverage excesses, and the prices remove
the readings from the closed row.  Four scalars stay:

  `l_y l_z (t_y (l_z - 1) + t_z (l_y - 1)) <= l_y (l_y - 1) + l_z (l_z - 1)` .

The slack is exact: it equals
`(1 - t_y l_y) l_z (l_z - 1) + (1 - t_z l_z) l_y (l_y - 1)`, linear in the two
live shares. -/
theorem anchored_null_row_leverage_weight (D : WeightedDesign 6 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hheavy : 2 < leverageOf (D.atom y) + leverageOf (D.atom z)) :
    leverageOf (D.atom y) * leverageOf (D.atom z)
        * (D.weight y * (leverageOf (D.atom z) - 1)
          + D.weight z * (leverageOf (D.atom y) - 1))
      ≤ leverageOf (D.atom y) * (leverageOf (D.atom y) - 1)
        + leverageOf (D.atom z) * (leverageOf (D.atom z) - 1) := by
  have hclosed := anchored_null_row_closed D hxy hxz hyz hunit hax hanchor hheavy
  have hmirror : (atomMatrix (D.atom z) + atomMatrix (D.atom y)) *ᵥ w = w := by
    rw [add_comm]; exact hanchor
  have hQ : leverageOf (D.atom y) - 1
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom z ⬝ᵥ w) ^ 2 :=
    pairAnchor_leverage_sub_one hanchor hunit
  have hP : leverageOf (D.atom z) - 1
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom y ⬝ᵥ w) ^ 2 := by
    linarith [pairAnchor_leverage_sub_one hmirror hunit]
  have hsub : leverageOf (D.atom y) * leverageOf (D.atom z)
        * (leverageOf (D.atom y) + leverageOf (D.atom z) - 2)
        * (1 - D.weight y * (D.atom y ⬝ᵥ w) ^ 2
            - D.weight z * (D.atom z ⬝ᵥ w) ^ 2)
      = leverageOf (D.atom y) * (leverageOf (D.atom y) - 1)
        + leverageOf (D.atom z) * (leverageOf (D.atom z) - 1)
        + (leverageOf (D.atom y) + leverageOf (D.atom z))
            * ((leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1))
        - leverageOf (D.atom y) * leverageOf (D.atom z)
            * (D.weight y * (leverageOf (D.atom z) - 1)
              + D.weight z * (leverageOf (D.atom y) - 1)) := by
    linear_combination
      (leverageOf (D.atom y) * leverageOf (D.atom z) * D.weight y) * hP
        + (leverageOf (D.atom y) * leverageOf (D.atom z) * D.weight z) * hQ
  rw [hsub] at hclosed
  linarith [hclosed]

/-! ## 2. The verdict: the closed row is spent on the share caps -/

/-- **THE DOMINATION.**  The reduced null row follows from the two share caps
alone.  No anchor, no null direction, no blind atom, no design.  The cross
pairing is the whole content: the share of one live atom prices the leverage
term of the OTHER. -/
theorem nullRow_reduced_of_share_caps {ly lz ty tz : ℝ}
    (hly : 1 ≤ ly) (hlz : 1 ≤ lz)
    (hsy : ty * ly ≤ 1) (hsz : tz * lz ≤ 1) :
    ly * lz * (ty * (lz - 1) + tz * (ly - 1))
      ≤ ly * (ly - 1) + lz * (lz - 1) := by
  have h1 : ty * ly * (lz * (lz - 1)) ≤ 1 * (lz * (lz - 1)) :=
    mul_le_mul_of_nonneg_right hsy
      (mul_nonneg (by linarith) (by linarith))
  have h2 : tz * lz * (ly * (ly - 1)) ≤ 1 * (ly * (ly - 1)) :=
    mul_le_mul_of_nonneg_right hsz
      (mul_nonneg (by linarith) (by linarith))
  nlinarith [h1, h2]

/-- **THE UNCONDITIONAL DESIGN FORM.**  The reduced null row holds at every pair
of labels of every rank-three design with the two atoms at leverage one or more.
The share caps of `Gtz.atomShare_le_one_ofAnyRank` supply the whole statement.

So the null row cannot refuse a configuration that the share caps admit, and no
live-weight threshold comes out of it.  This is the kernel form of the verdict
that the chart sweep measures. -/
theorem nullRow_reduced_ofAnyDesign (D : WeightedDesign m 3) (y z : Fin m)
    (hly : 1 ≤ leverageOf (D.atom y)) (hlz : 1 ≤ leverageOf (D.atom z)) :
    leverageOf (D.atom y) * leverageOf (D.atom z)
        * (D.weight y * (leverageOf (D.atom z) - 1)
          + D.weight z * (leverageOf (D.atom y) - 1))
      ≤ leverageOf (D.atom y) * (leverageOf (D.atom y) - 1)
        + leverageOf (D.atom z) * (leverageOf (D.atom z) - 1) :=
  nullRow_reduced_of_share_caps hly hlz
    (atomShare_le_one_ofAnyRank D y) (atomShare_le_one_ofAnyRank D z)

/-- **STRICTNESS AT A TIE.**  A tie caps every share strictly below one
(`Gtz.atomShare_lt_one_of_isTie`), so the reduced null row is strict as soon as
one live atom is strictly heavy. -/
theorem anchored_null_row_strict_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    (y z : Fin m) (hly : 1 < leverageOf (D.atom y)) (hlz : 1 ≤ leverageOf (D.atom z)) :
    leverageOf (D.atom y) * leverageOf (D.atom z)
        * (D.weight y * (leverageOf (D.atom z) - 1)
          + D.weight z * (leverageOf (D.atom y) - 1))
      < leverageOf (D.atom y) * (leverageOf (D.atom y) - 1)
        + leverageOf (D.atom z) * (leverageOf (D.atom z) - 1) := by
  have hsz : D.weight z * leverageOf (D.atom z) < 1 := atomShare_lt_one_of_isTie D htie z
  have hsy : D.weight y * leverageOf (D.atom y) ≤ 1 := atomShare_le_one_ofAnyRank D y
  have h1 : D.weight y * leverageOf (D.atom y) * (leverageOf (D.atom z)
        * (leverageOf (D.atom z) - 1))
      ≤ 1 * (leverageOf (D.atom z) * (leverageOf (D.atom z) - 1)) :=
    mul_le_mul_of_nonneg_right hsy
      (mul_nonneg (by linarith) (by linarith))
  have hcoeff : 0 < leverageOf (D.atom y) * (leverageOf (D.atom y) - 1) := by
    nlinarith [hly]
  have h2 : D.weight z * leverageOf (D.atom z) * (leverageOf (D.atom y)
        * (leverageOf (D.atom y) - 1))
      < 1 * (leverageOf (D.atom y) * (leverageOf (D.atom y) - 1)) :=
    mul_lt_mul_of_pos_right hsz hcoeff
  nlinarith [h1, h2]

/-- **THE SLACK FLOOR.**  A discharged share floor prices the slack of the
reduced null row from below, at the rate `bound tau` per unit of leverage
excess energy.  With `Gtz.insideShareFloor_sixThree_fiveSixths` the rate is
`5 tau / 6`.

The anchor does not appear: the floor needs only the tie, the dominating triple
and the membership of the two labels, exactly as
`Gtz.anchored_outside_null_mass_shareFloor` does. -/
theorem anchored_null_row_slack_shareFloor {bound : ℝ → ℝ}
    (hfloorLaw : InsideShareFloorSixThree bound)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    (hly : 1 ≤ leverageOf (D.atom y)) (hlz : 1 ≤ leverageOf (D.atom z))
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) :
    leverageOf (D.atom y) * leverageOf (D.atom z)
        * (D.weight y * (leverageOf (D.atom z) - 1)
          + D.weight z * (leverageOf (D.atom y) - 1))
      + bound tau * (leverageOf (D.atom y) * (leverageOf (D.atom y) - 1)
          + leverageOf (D.atom z) * (leverageOf (D.atom z) - 1))
      ≤ leverageOf (D.atom y) * (leverageOf (D.atom y) - 1)
        + leverageOf (D.atom z) * (leverageOf (D.atom z) - 1) := by
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hmemY : y ∈ ({x, y, z} : Finset (Fin 6)) := by simp
  have hmemZ : z ∈ ({x, y, z} : Finset (Fin 6)) := by simp
  have hrawY := hfloorLaw D htie hprimitive _ hcard hdominates y hmemY tau h0 hfloor
  have hrawZ := hfloorLaw D htie hprimitive _ hcard hdominates z hmemZ tau h0 hfloor
  have hY : D.weight y * leverageOf (D.atom y) ≤ 1 - bound tau := by
    have hshare : atomShare D y = D.weight y * leverageOf (D.atom y) := rfl
    rw [hshare] at hrawY; linarith
  have hZ : D.weight z * leverageOf (D.atom z) ≤ 1 - bound tau := by
    have hshare : atomShare D z = D.weight z * leverageOf (D.atom z) := rfl
    rw [hshare] at hrawZ; linarith
  have hEy : (0 : ℝ) ≤ leverageOf (D.atom y) * (leverageOf (D.atom y) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hEz : (0 : ℝ) ≤ leverageOf (D.atom z) * (leverageOf (D.atom z) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have h1 : D.weight y * leverageOf (D.atom y) * (leverageOf (D.atom z)
        * (leverageOf (D.atom z) - 1))
      ≤ (1 - bound tau) * (leverageOf (D.atom z) * (leverageOf (D.atom z) - 1)) :=
    mul_le_mul_of_nonneg_right hY hEz
  have h2 : D.weight z * leverageOf (D.atom z) * (leverageOf (D.atom y)
        * (leverageOf (D.atom y) - 1))
      ≤ (1 - bound tau) * (leverageOf (D.atom y) * (leverageOf (D.atom y) - 1)) :=
    mul_le_mul_of_nonneg_right hZ hEy
  nlinarith [h1, h2]

/-! ## 3. The corner baseline -/

/-- **THE LEFT SIDE VANISHES AT THE CORNER.**  The two live weights of the
corner witness are zero, so the reduced null row reads `0 <= 962/625` there. -/
theorem cornerFloor_nullRow_baseline :
    leverageOf (cornerFloorAtom 1) * leverageOf (cornerFloorAtom 2)
        * (cornerFloorWeight 1 * (leverageOf (cornerFloorAtom 2) - 1)
          + cornerFloorWeight 2 * (leverageOf (cornerFloorAtom 1) - 1)) = 0 := by
  rw [cornerFloorWeight_one, cornerFloorWeight_two]
  ring

/-- **THE CORNER SLACK IS `962/625`.**  The right side of the reduced null row
at the live leverages `34/25` and `41/25` of the corner witness. -/
theorem cornerFloor_nullRow_slack :
    leverageOf (cornerFloorAtom 1) * (leverageOf (cornerFloorAtom 1) - 1)
      + leverageOf (cornerFloorAtom 2) * (leverageOf (cornerFloorAtom 2) - 1)
      = 962 / 625 := by
  rw [cornerFloor_leverage 1, cornerFloor_leverage 2]
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-! ## 4. The bridge between the two cross-product towers -/

/-- **THE BRIDGE.**  `Gtz.bracketNormal` and Mathlib's `crossProduct` agree
entry by entry, with the same sign convention.  Forty parallel lemmas across
the two vocabularies meet here. -/
theorem bracketNormal_eq_crossProduct (a b : Fin 3 → ℝ) :
    bracketNormal a b = crossProduct a b :=
  (cross_apply a b).symm

/-- **THE SQUARED AREA, IN `crossProduct` LETTERS.**  The
`Gtz.Design.KOneCappedMinimiser` tower reads its transverse energies through
`Gtz.crossNormSq`, and this equation hands them to the `crossProduct` tower. -/
theorem crossNormSq_eq_crossProduct_dotProduct (a b : Fin 3 → ℝ) :
    crossNormSq a b = crossProduct a b ⬝ᵥ crossProduct a b := by
  unfold crossNormSq
  rw [bracketNormal_eq_crossProduct]

/-- **THE ANCHORED WEDGE, IN `crossNormSq` LETTERS.**  The wedge value of
`Gtz.pairAnchor_cross_normSq`, restated for the minimiser tower. -/
theorem pairAnchor_crossNormSq {gy gz w : Fin 3 → ℝ}
    (hanchor : (atomMatrix gy + atomMatrix gz) *ᵥ w = w)
    (hunit : w ⬝ᵥ w = 1) :
    crossNormSq gy gz = leverageOf gy + leverageOf gz - 1 := by
  rw [crossNormSq_eq_crossProduct_dotProduct]
  exact pairAnchor_cross_normSq hanchor hunit

/-- **THE TRANSVERSE PARSEVAL LEDGER, WITH NO ANCHOR.**  Parseval read at the
cross product of ANY pair: the erased bracket and the outside readings total
the squared area `Gtz.crossNormSq` of the pair.

The landed `Gtz.kOne_transverse_parseval` is this identity plus
`Gtz.pairAnchor_cross_normSq`, which converts the area into the wedge.  The
identity itself needs no anchor, no unit direction and no blind atom. -/
theorem transverse_parseval_crossNormSq (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    D.weight x * atomBracket D x y z ^ 2
        + ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
            D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2
      = crossNormSq (D.atom y) (D.atom z) := by
  classical
  rw [crossNormSq_eq_crossProduct_dotProduct]
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  have hpar := parseval_probe_form D nu
  have hsplit := Finset.sum_add_sum_compl ({x, y, z} : Finset (Fin m))
    (fun c => D.weight c * (D.atom c ⬝ᵥ nu) ^ 2)
  rw [hpar, Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_insert (by simp [hyz]), Finset.sum_singleton] at hsplit
  have hyn : D.atom y ⬝ᵥ nu = 0 := cross_dot_left _ _
  have hzn : D.atom z ⬝ᵥ nu = 0 := cross_dot_right _ _
  have hxn : D.atom x ⬝ᵥ nu = atomBracket D x y z := by
    rw [hnu, cross_dot_erased_eq_bracket, atomBracket]
  rw [hyn, hzn, hxn] at hsplit
  linear_combination hsplit

/-! ## 5. Two synonym repairs -/

/-- **THE FLOOR SUBSUMES THE WEDGE FORM.**
`Gtz.wedge_mul_one_sub_atomShare_le_outside_transverse` has the conclusion of
`Gtz.anchored_outside_transverse_floor` and one more hypothesis, the blind
reading, which the floor does not use.  This bridge derives the wedge form
from the floor in one application, with the redundant hypothesis in place. -/
theorem wedge_mul_one_sub_atomShare_le_outside_transverse_of_floor
    (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (_hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x)
      ≤ ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
          D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2 :=
  anchored_outside_transverse_floor D hxy hxz hyz hunit hanchor

/-- **THE SHARP CAP SUBSUMES THE PAIR CAP.**  `Gtz.kOne_sharp_weight_cap` and
`Gtz.pairAnchor_readings_sq_sum` give the conclusion of
`Gtz.kOne_pair_weight_cap` under the same hypotheses: the sharp left side
dominates `min(t_y, t_z)` times the wedge, because the two squared readings
sum to one and the wedge is positive. -/
theorem kOne_pair_weight_cap_of_sharp (D : WeightedDesign m 3)
    {y z : Fin m} (hyz : y ≠ z)
    {w : Fin 3 → ℝ}
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hunit : w ⬝ᵥ w = 1)
    (hT : 0 < leverageOf (D.atom y) - (D.atom y ⬝ᵥ w) ^ 2) :
    min (D.weight y) (D.weight z)
        * (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) ≤ 1 := by
  have hsharp := kOne_sharp_weight_cap D hyz hanchor hunit hT
  have hsum := pairAnchor_readings_sq_sum hanchor hunit
  have henergy := pairAnchor_transverse_energy hanchor hunit
  have hApos : 0 < leverageOf (D.atom y) + leverageOf (D.atom z) - 1 := by
    nlinarith [henergy, hT,
      sq_nonneg (D.atom y ⬝ᵥ D.atom z - (D.atom y ⬝ᵥ w) * (D.atom z ⬝ᵥ w)),
      mul_pos hT hT]
  have hmy : min (D.weight y) (D.weight z) ≤ D.weight y := min_le_left _ _
  have hmz : min (D.weight y) (D.weight z) ≤ D.weight z := min_le_right _ _
  have hread : min (D.weight y) (D.weight z)
      ≤ D.weight y * (D.atom z ⬝ᵥ w) ^ 2 + D.weight z * (D.atom y ⬝ᵥ w) ^ 2 := by
    have hminsum : min (D.weight y) (D.weight z)
          * ((D.atom y ⬝ᵥ w) ^ 2 + (D.atom z ⬝ᵥ w) ^ 2)
        = min (D.weight y) (D.weight z) := by rw [hsum, mul_one]
    have hbz := mul_le_mul_of_nonneg_right hmy (sq_nonneg (D.atom z ⬝ᵥ w))
    have hby := mul_le_mul_of_nonneg_right hmz (sq_nonneg (D.atom y ⬝ᵥ w))
    nlinarith [hminsum, hby, hbz]
  have hlift := mul_le_mul_of_nonneg_left hread hApos.le
  nlinarith [hlift, hsharp]

end Gtz
