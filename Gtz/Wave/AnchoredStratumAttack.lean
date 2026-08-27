/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The anchored stratum: what the share floor buys, and what the ceiling really is

`Gtz.OutsideTransverseCeilingSixThree` is the named residual of the selector
lane, and `Gtz.InsideShareFloorSixThree` is the floor that it must beat.
`Gtz.genericDominatorSelectorSixThree_of_floor_of_ceiling` joins the two, and it
asks the ceiling to stay strictly below the floor.

This module reads an anchored dominator with the share floor at EACH of its three
inside atoms, and it settles what that residual is.

## 1. The share floor at the blind atom is a transverse mass floor

`Gtz.anchored_outside_transverse_identity` prices the outside transverse mass as
the wedge `A = l_y + l_z - 1` times the share defect of the blind atom, plus a
coupling energy.  A share floor bounds that defect from below, so the outside
transverse mass has a FLOOR:

  `A * bound tau <= Sum_{d outside} t_d (g_d . nu)^2` .

`Gtz.anchored_outside_transverse_shareFloor` is that statement, and the floor
enters as an abstract `Gtz.InsideShareFloorSixThree bound`.  Read through the
transverse Parseval ledger it caps the blind bracket with a margin,
`t_x [xyz]^2 <= (1 - bound tau) A`
(`Gtz.anchored_bracket_cap_shareFloor`).  The landed `Gtz.kOne_erased_weight_cap`
is the same statement with the margin dropped.

## 2. THE CEILING IS THE EMPTINESS, AT EVERY FLOOR

The residual asks for `Sum <= A * ceiling tau` with `ceiling tau < bound tau`.
Part 1 gives a floor at exactly `bound tau`.  The wedge is above one at an
all-heavy design, so it may be divided out, and the two cannot hold together.

`Gtz.outsideTransverseCeiling_iff_anchoredPackageEmpty` is the consequence: for
EVERY discharged floor and EVERY ceiling below it, the residual is EQUIVALENT to
`Gtz.AnchoredPackageEmptySixThree`.  So a search for a ceiling below the floor is
a search for the emptiness, in different letters.

A SHARPER FLOOR DOES NOT HELP.  The floor appears on both sides: it raises the
lower bound on the transverse mass by exactly what it adds to the allowance of the
ceiling.  The equivalence is stated with the floor as a parameter for that reason,
so it holds for the landed slope `5/11`, for the sharp slope `5/6`, and for any
slope a later wave discharges.

`Gtz.genericDominatorSelectorSixThree_of_anchoredPackageEmpty` reaches the
selector from the emptiness with no ceiling in the path, and
`Gtz.gtzWeighted_six_three_of_anchoredPackageEmpty` reaches the cell.  That is the
shorter route, and it is the same content.

## 3. The share floor at the live atoms is a null mass floor, and this one is free

The second reading does not depend on any floor.  `Gtz.pairAnchor_leverage_sub_one`
prices each live leverage by the opposite squared reading.  Multiplied out, the
two prices give an IDENTITY of every anchored pair:

  `l_y l_z = l_z (g_y . w)^2 + l_y (g_z . w)^2 + ((l_y + l_z - 1)^2 - 1)(g_y . w)^2 (g_z . w)^2` .

`Gtz.pairAnchor_leverage_mul` is that identity.  The share CAP `t_c l_c <= 1`,
which every design carries, then gives an UNCONDITIONAL floor on the outside null
mass,

  `((l_y + l_z - 1)^2 - 1)(g_y . w)^2 (g_z . w)^2 <= l_y l_z Sum_{d outside} t_d (g_d . w)^2` ,

with no weight floor, no primitivity and no all-heavy hypothesis
(`Gtz.anchored_outside_null_mass_floor`).  At the symmetric anchored pair, where
both live leverages are `l`, the two squared readings are one half each and the
floor reads `1 - 1/l`.  So the outside atoms must read the null direction, and
they must read it harder as the live pair grows heavier.
`Gtz.anchored_outside_null_mass_shareFloor` adds the floor term on top.

## Where the field enters

Part 1 is the only field-sensitive part, and the sensitivity is in the share
floor.  Its ingredient is `Gtz.gtz_rank_two`, whose covering constant is one over
`R`.  Over `C` that constant is larger, the deflation no longer contracts, and
`Gtz.complexHingeSixDesign` carries a blind atom of share exactly one.  Every
dominator of that witness is anchored and its blind atom is the spike in each one,
so the outside transverse mass there is ZERO and the floor of Part 1 is false.
Parts 2 and 3 are field-blind: the identity holds over `C`, and the equivalence
holds there with a vacuous left side.

## Measured

[MEASURED 2026-08-26.  ALL arithmetic in Julia `BigFloat` at 256 bits, about 77
decimal digits, from the first operation to the last.  The chart is an EXACT
normal form of every anchored dominator configuration at `(6,3)`:  Parseval holds
by construction, the weights are positive and sum to one, and the triple `{0,1,2}`
weakly dominates with the plane block of its gap positive semidefinite.

THE CHART HAS TWELVE FREE PARAMETERS.  The ambient space has 27 coordinates: 18
for the atoms, 6 for the weights and 3 for the axis.  The twelve defining
equations are Parseval (6), the weight sum (1), the unit axis (1), the blind
reading (1) and the anchor (3), and their Jacobian has exact-rational rank
twelve at an all-heavy dominating anchored point.  The solution manifold has
dimension 15, and the `O(3)` gauge removes three.  Twelve remain.  Two agents
derived the count independently, and `Gtz.Wave.AnchoredPositivstellensatz`
records the derivation.

`scratchpad/k1anchor/check.jl`, 1517 random configurations.  The identity of Part
3 holds to `1.3e-74`, which is the working precision.  The three floors hold at
every configuration, with least slack `1.3e-2` for Part 3 and `4.9e-2` for Part 1.
`scratchpad/k1anchor/law5.jl`, 1891 anchored pairs: the leverage-coordinate floor
holds at every one, with least slack `4.1e-3`.

`scratchpad/k1anchor/rho.jl`, 1626 random PRIMITIVE ALL-HEAVY configurations.  The
ceiling quantity `Sum / (tau A)` ranges from `2.33` to `96.4`, and NOT ONE of the
1626 falls below `5/6`.  The share defect ratio `(1 - s_x) / tau` is a DIFFERENT
and strictly smaller quantity, and its minimum over the same corpus is `0.393`.
The two differ by the coupling energy of the identity, so a measurement of the
defect ratio does not calibrate the ceiling.

`scratchpad/k1anchor/k1d.jl`, a search for a boundary system in the stratum.  The
objective is the anchored margin of `Gtz.kOneMargin`, the largest gap eigenvalue
over the sixteen triples that miss the live pair.  A boundary system needs that
number at zero or less.  Under a weight floor `tau`, 384 multistarts with a
deterministic polish give a smallest value of

  `tau = 1/10`     `1.86e-2`      `tau = 1/1000`   `3.30e-4`
  `tau = 1/100`    `3.44e-3`      `tau = 1/10000`  `1.46e-5`

Five to eight of the sixteen gates are active together at each best point, so the
point is an interior minimax and not an escape to a boundary.  NO CONFIGURATION
WITH A NONPOSITIVE MARGIN WAS FOUND AT ANY WEIGHT FLOOR.  A minimization gives an
UPPER bound on a minimum, so this is evidence of emptiness and not a proof of it.
With no weight floor the smallest value found falls to zero, and it does so only
by sending five of the six weights below `1e-27` and one leverage above `1e38`.
That is the erasure trap that `Gtz.KOneCappedMinimiser` documents, and not a
boundary system.]
-/
import Gtz.Wave.DegeneracyForcesSpike
import Gtz.Wave.InsideShareFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The leverage product identity of an anchored pair -/

/-- **THE SCALAR IDENTITY.**  Two leverages and two squared readings that obey the
live leverage price and the unit reading sum obey one product identity.

Only the price of ONE leverage is needed: the price of the other follows from it
and from the unit reading sum. -/
theorem anchored_leverage_product_scalar {leftLev rightLev leftRead rightRead : ℝ}
    (hprice : rightLev - 1 = (leftLev + rightLev - 2) * leftRead)
    (hsum : leftRead + rightRead = 1) :
    leftLev * rightLev
      = rightLev * leftRead + leftLev * rightRead
        + ((leftLev + rightLev - 1) ^ 2 - 1) * (leftRead * rightRead) := by
  have hright : rightRead = 1 - leftRead := by linarith
  subst hright
  linear_combination (leftLev - (leftLev + rightLev) * leftRead) * hprice

/-- **THE LEVERAGE PRODUCT IDENTITY OF AN ANCHORED PAIR.**  The product of the two
live leverages splits into the two crossed reading terms and one wedge term:

  `l_y l_z = l_z (g_y . w)^2 + l_y (g_z . w)^2 + ((l_y + l_z - 1)^2 - 1)(g_y . w)^2 (g_z . w)^2` .

Unconditional on every anchored pair, at every rank-three size.  It is the
multiplicative companion of `Gtz.pairAnchor_leverage_sub_one`. -/
theorem pairAnchor_leverage_mul {gy gz w : Fin 3 → ℝ}
    (hanchor : (atomMatrix gy + atomMatrix gz) *ᵥ w = w) (hunit : w ⬝ᵥ w = 1) :
    leverageOf gy * leverageOf gz
      = leverageOf gz * (gy ⬝ᵥ w) ^ 2 + leverageOf gy * (gz ⬝ᵥ w) ^ 2
        + ((leverageOf gy + leverageOf gz - 1) ^ 2 - 1)
            * ((gy ⬝ᵥ w) ^ 2 * (gz ⬝ᵥ w) ^ 2) := by
  have hmirror : (atomMatrix gz + atomMatrix gy) *ᵥ w = w := by rw [add_comm]; exact hanchor
  have hprice : leverageOf gz - 1
      = (leverageOf gy + leverageOf gz - 2) * (gy ⬝ᵥ w) ^ 2 := by
    have hraw := pairAnchor_leverage_sub_one hmirror hunit
    linarith [hraw]
  have hsum := pairAnchor_readings_sq_sum hanchor hunit
  exact anchored_leverage_product_scalar hprice hsum

/-- **THE CROSSED READING SUM NEVER PASSES THE LEVERAGE PRODUCT.**  A corollary of
the identity, once the wedge is above one. -/
theorem pairAnchor_crossed_reading_le (gy gz : Fin 3 → ℝ) {w : Fin 3 → ℝ}
    (hanchor : (atomMatrix gy + atomMatrix gz) *ᵥ w = w) (hunit : w ⬝ᵥ w = 1)
    (hheavy : 2 < leverageOf gy + leverageOf gz) :
    leverageOf gz * (gy ⬝ᵥ w) ^ 2 + leverageOf gy * (gz ⬝ᵥ w) ^ 2
      ≤ leverageOf gy * leverageOf gz := by
  have hid := pairAnchor_leverage_mul hanchor hunit
  have hwedge : (0 : ℝ) ≤ (leverageOf gy + leverageOf gz - 1) ^ 2 - 1 := by nlinarith [hheavy]
  nlinarith [hid, hwedge, sq_nonneg (gy ⬝ᵥ w), sq_nonneg (gz ⬝ᵥ w),
    mul_nonneg (sq_nonneg (gy ⬝ᵥ w)) (sq_nonneg (gz ⬝ᵥ w))]

/-! ## 2. The outside null mass floor -/

/-- **THE OUTSIDE NULL MASS FLOOR, UNCONDITIONAL.**  At an anchored pair with a
blind third atom, the outside atoms read the null direction with weighted mass at
least the wedge term of the product identity, divided by the leverage product.

No weight floor, no primitivity, no all-heavy.  The only ingredient is the share
cap `t_c l_c <= 1` of `Gtz.atomShare_le_one_ofAnyRank`, applied at the two live
atoms.

At the symmetric anchored pair, where both live leverages are `l`, the two
squared readings are one half each and the floor reads `1 - 1/l`. -/
theorem anchored_outside_null_mass_floor (D : WeightedDesign 6 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    ((leverageOf (D.atom y) + leverageOf (D.atom z) - 1) ^ 2 - 1)
        * ((D.atom y ⬝ᵥ w) ^ 2 * (D.atom z ⬝ᵥ w) ^ 2)
      ≤ leverageOf (D.atom y) * leverageOf (D.atom z)
          * ∑ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), D.weight d * (D.atom d ⬝ᵥ w) ^ 2 := by
  classical
  have hmass := kOne_outside_null_mass D hxy hxz hyz hunit hax
  have hid := pairAnchor_leverage_mul hanchor hunit
  have hshareY : D.weight y * leverageOf (D.atom y) ≤ 1 := atomShare_le_one_ofAnyRank D y
  have hshareZ : D.weight z * leverageOf (D.atom z) ≤ 1 := atomShare_le_one_ofAnyRank D z
  have hlevY : 0 ≤ leverageOf (D.atom y) := leverageOf_nonneg (D.atom y)
  have hlevZ : 0 ≤ leverageOf (D.atom z) := leverageOf_nonneg (D.atom z)
  rw [hmass]
  nlinarith [hid, hshareY, hshareZ, hlevY, hlevZ, sq_nonneg (D.atom y ⬝ᵥ w),
    sq_nonneg (D.atom z ⬝ᵥ w),
    mul_nonneg hlevZ (sq_nonneg (D.atom y ⬝ᵥ w)),
    mul_nonneg hlevY (sq_nonneg (D.atom z ⬝ᵥ w)),
    mul_nonneg (mul_nonneg hlevY hlevZ) (sq_nonneg (D.atom y ⬝ᵥ w)),
    mul_nonneg (mul_nonneg hlevY hlevZ) (sq_nonneg (D.atom z ⬝ᵥ w))]
/-- **THE OUTSIDE NULL MASS FLOOR, IN LEVERAGE COORDINATES.**  The two readings can
be eliminated.  At an anchored pair with wedge above one,

  `(l_y + l_z)(l_y - 1)(l_z - 1) <= l_y l_z (l_y + l_z - 2) Sum_{d outside} t_d (g_d . w)^2` .

Nothing but the two leverages and the outside null mass appears.  The floor is
strict as soon as both live atoms are heavy, and it grows with the live leverages:
at the symmetric pair with both leverages `l` it reads `1 - 1/l`.

`Gtz.pairAnchor_leverage_sub_one` and its mirror price the two squared readings by
the leverage excesses, and one multiplication by the wedge excess clears the
denominators. -/
theorem anchored_outside_null_mass_leverage_floor (D : WeightedDesign 6 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hheavy : 2 < leverageOf (D.atom y) + leverageOf (D.atom z)) :
    (leverageOf (D.atom y) + leverageOf (D.atom z))
        * ((leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1))
      ≤ leverageOf (D.atom y) * leverageOf (D.atom z)
          * (leverageOf (D.atom y) + leverageOf (D.atom z) - 2)
          * ∑ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), D.weight d * (D.atom d ⬝ᵥ w) ^ 2 := by
  classical
  have hmirror : (atomMatrix (D.atom z) + atomMatrix (D.atom y)) *ᵥ w = w := by
    rw [add_comm]; exact hanchor
  have hQ := pairAnchor_leverage_sub_one hanchor hunit
  have hP : leverageOf (D.atom z) - 1
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom y ⬝ᵥ w) ^ 2 := by
    linarith [pairAnchor_leverage_sub_one hmirror hunit]
  have hbase := anchored_outside_null_mass_floor D hxy hxz hyz hunit hax hanchor
  have hexcess : (0 : ℝ) < leverageOf (D.atom y) + leverageOf (D.atom z) - 2 := by linarith
  have hkey : (leverageOf (D.atom y) + leverageOf (D.atom z))
        * ((leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1))
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2)
        * (((leverageOf (D.atom y) + leverageOf (D.atom z) - 1) ^ 2 - 1)
            * ((D.atom y ⬝ᵥ w) ^ 2 * (D.atom z ⬝ᵥ w) ^ 2)) := by
    linear_combination ((leverageOf (D.atom y) + leverageOf (D.atom z))
        * (leverageOf (D.atom y) - 1)) * hP
      + ((leverageOf (D.atom y) + leverageOf (D.atom z))
        * (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom y ⬝ᵥ w) ^ 2) * hQ
  have hscaled := mul_le_mul_of_nonneg_left hbase hexcess.le
  rw [hkey]
  nlinarith [hscaled]

/-- **THE OUTSIDE NULL MASS FLOOR, WITH A SHARE FLOOR.**  Any discharged share
floor `Gtz.InsideShareFloorSixThree` replaces the share cap of the previous
theorem and adds a second floor term.  A sharper floor slope enters as a sharper
`bound`, so the statement does not rot. -/
theorem anchored_outside_null_mass_shareFloor {bound : ℝ → ℝ}
    (hfloorLaw : InsideShareFloorSixThree bound)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) :
    bound tau * (leverageOf (D.atom y) * leverageOf (D.atom z))
        + (1 - bound tau)
            * (((leverageOf (D.atom y) + leverageOf (D.atom z) - 1) ^ 2 - 1)
                * ((D.atom y ⬝ᵥ w) ^ 2 * (D.atom z ⬝ᵥ w) ^ 2))
      ≤ leverageOf (D.atom y) * leverageOf (D.atom z)
          * ∑ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), D.weight d * (D.atom d ⬝ᵥ w) ^ 2 := by
  classical
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hmemY : y ∈ ({x, y, z} : Finset (Fin 6)) := by simp
  have hmemZ : z ∈ ({x, y, z} : Finset (Fin 6)) := by simp
  have hmass := kOne_outside_null_mass D hxy hxz hyz hunit hax
  have hid := pairAnchor_leverage_mul hanchor hunit
  have hrawY := hfloorLaw D htie hprimitive _ hcard hdominates y hmemY tau h0 hfloor
  have hrawZ := hfloorLaw D htie hprimitive _ hcard hdominates z hmemZ tau h0 hfloor
  have hshareY : atomShare D y = D.weight y * leverageOf (D.atom y) := rfl
  have hshareZ : atomShare D z = D.weight z * leverageOf (D.atom z) := rfl
  have hY : D.weight y * leverageOf (D.atom y) ≤ 1 - bound tau := by
    rw [hshareY] at hrawY; linarith
  have hZ : D.weight z * leverageOf (D.atom z) ≤ 1 - bound tau := by
    rw [hshareZ] at hrawZ; linarith
  have hboundLe : bound tau ≤ 1 := by
    have := atomShare_nonneg_ofAnyRank D y
    rw [hshareY] at this; linarith
  have hlevY : 0 ≤ leverageOf (D.atom y) := leverageOf_nonneg (D.atom y)
  have hlevZ : 0 ≤ leverageOf (D.atom z) := leverageOf_nonneg (D.atom z)
  rw [hmass]
  nlinarith [hid, hY, hZ, hboundLe, hlevY, hlevZ, sq_nonneg (D.atom y ⬝ᵥ w),
    sq_nonneg (D.atom z ⬝ᵥ w),
    mul_nonneg hlevZ (sq_nonneg (D.atom y ⬝ᵥ w)),
    mul_nonneg hlevY (sq_nonneg (D.atom z ⬝ᵥ w)),
    mul_nonneg (mul_nonneg hlevY hlevZ) (sq_nonneg (D.atom y ⬝ᵥ w)),
    mul_nonneg (mul_nonneg hlevY hlevZ) (sq_nonneg (D.atom z ⬝ᵥ w))]

/-! ## 3. The outside transverse mass floor -/
/-- **THE OUTSIDE TRANSVERSE MASS FLOOR.**  The share floor at the BLIND atom,
carried through `Gtz.wedge_mul_one_sub_atomShare_le_outside_transverse`.

This is the object that `Gtz.OutsideTransverseCeilingSixThree` caps from the
other side, and the two bounds are the same function.  The floor enters as an
abstract `Gtz.InsideShareFloorSixThree`. -/
theorem anchored_outside_transverse_shareFloor {bound : ℝ → ℝ}
    (hfloorLaw : InsideShareFloorSixThree bound)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hwedge : 0 ≤ leverageOf (D.atom y) + leverageOf (D.atom z) - 1)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) :
    (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * bound tau
      ≤ ∑ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
          D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2 := by
  classical
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hmem : x ∈ ({x, y, z} : Finset (Fin 6)) := by simp
  have hdefect := hfloorLaw D htie hprimitive _ hcard hdominates x hmem tau h0 hfloor
  have hstep := wedge_mul_one_sub_atomShare_le_outside_transverse D hxy hxz hyz hunit hax hanchor
  nlinarith [hdefect, hstep, hwedge]

/-- **THE BLIND BRACKET CAP GAINS A MARGIN.**  The transverse Parseval ledger turns
the mass floor into a cap on the weighted squared bracket of the blind atom:

  `t_x [xyz]^2 <= (1 - bound tau)(l_y + l_z - 1)` .

`Gtz.kOne_erased_weight_cap` is the same statement with the margin dropped. -/
theorem anchored_bracket_cap_shareFloor {bound : ℝ → ℝ}
    (hfloorLaw : InsideShareFloorSixThree bound)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hwedge : 0 ≤ leverageOf (D.atom y) + leverageOf (D.atom z) - 1)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) :
    D.weight x * atomBracket D x y z ^ 2
      ≤ (1 - bound tau) * (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) := by
  have hledger := kOne_transverse_parseval D hxy hxz hyz hunit hanchor
  have hfloorMass := anchored_outside_transverse_shareFloor hfloorLaw D htie hprimitive
    hxy hxz hyz hdominates hunit hax hanchor hwedge h0 hfloor
  nlinarith [hledger, hfloorMass]

/-! ## 4. The ceiling is the emptiness of the anchored package -/

/-- **THE ANCHORED PACKAGE, AS AN EMPTINESS STATEMENT.**  No primitive all-heavy
`(6,3)` boundary system carries a dominating triple with an anchored pair and a
blind third atom.

The clauses are exactly the hypotheses of `Gtz.OutsideTransverseCeilingSixThree`,
and exactly the output of `Gtz.noGenericDominator_anchorPackage`. -/
def AnchoredPackageEmptySixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ∀ (x y z : Fin 6) (w : Fin 3 → ℝ), x ≠ y → x ≠ z → y ≠ z →
      Dominates D ({x, y, z} : Finset (Fin 6)) →
      w ⬝ᵥ w = 1 → D.atom x ⬝ᵥ w = 0 →
      (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w → False

/-- **A CEILING BELOW THE SHARE FLOOR KILLS EVERY ANCHORED PACKAGE.**  The floor of
Part 3 and any ceiling that stays strictly below the SAME share floor cannot both
hold at one anchored dominator.  The wedge is above one because the design is
all-heavy, so it may be divided out.

The ceiling shape is arbitrary and the floor is abstract.  The one number the
argument uses is the value of each at the weight floor that the design itself
supplies. -/
theorem false_of_outsideTransverseCeiling_of_anchoredPackage {bound ceiling : ℝ → ℝ}
    (hfloorLaw : InsideShareFloorSixThree bound)
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < bound tau)
    (hceiling : OutsideTransverseCeilingSixThree ceiling)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hheavy : AllHeavy D)
    {x y z : Fin 6} {w : Fin 3 → ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) : False := by
  obtain ⟨tau, h0, hfloor⟩ := exists_pos_weight_floor_sixThree D
  have hwedge : 1 < leverageOf (D.atom y) + leverageOf (D.atom z) - 1 := by
    linarith [hheavy y, hheavy z]
  have hpos : (0 : ℝ) < leverageOf (D.atom y) + leverageOf (D.atom z) - 1 := by linarith
  have hlow := anchored_outside_transverse_shareFloor hfloorLaw D htie hprimitive
    hxy hxz hyz hdominates hunit hax hanchor (by linarith) h0 hfloor
  have hhigh := hceiling D htie hprimitive hheavy x y z w hxy hxz hyz hdominates hunit hax
    hanchor tau h0 hfloor
  have hsandwich : (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * bound tau
      ≤ (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * ceiling tau :=
    le_trans hlow hhigh
  have hgapPos : (0 : ℝ) < (leverageOf (D.atom y) + leverageOf (D.atom z) - 1)
      * (bound tau - ceiling tau) :=
    mul_pos hpos (by linarith [hstrict tau h0])
  nlinarith [hsandwich, hgapPos]

/-- **EMPTINESS GIVES EVERY CEILING.**  With no anchored package the ceiling has
no instance, so it holds for every bound. -/
theorem outsideTransverseCeiling_of_anchoredPackageEmpty (ceiling : ℝ → ℝ)
    (hempty : AnchoredPackageEmptySixThree) :
    OutsideTransverseCeilingSixThree ceiling := by
  intro D htie hprimitive hheavy x y z w hxy hxz hyz hdominates hunit hax hanchor tau _ _
  exact absurd (hempty D htie hprimitive hheavy x y z w hxy hxz hyz hdominates hunit hax
    hanchor) not_false

/-- **THE CEILING IS THE EMPTINESS.**  Every ceiling that stays strictly below a
DISCHARGED share floor is EQUIVALENT to the emptiness of the anchored package.
This covers every ceiling that
`Gtz.genericDominatorSelectorSixThree_of_floor_of_ceiling` can consume against
that floor.

So the residual ceiling is not an independent quantity to estimate.  Every proof
of it is a proof of the emptiness, and every anchored package refutes it.  A
sharper share floor widens the class of ceilings that this covers.  It does not
produce a ceiling that is easier to prove. -/
theorem outsideTransverseCeiling_iff_anchoredPackageEmpty {bound ceiling : ℝ → ℝ}
    (hfloorLaw : InsideShareFloorSixThree bound)
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < bound tau) :
    OutsideTransverseCeilingSixThree ceiling ↔ AnchoredPackageEmptySixThree := by
  constructor
  · intro hceiling D htie hprimitive hheavy x y z w hxy hxz hyz hdominates hunit hax hanchor
    exact false_of_outsideTransverseCeiling_of_anchoredPackage hfloorLaw hstrict hceiling D
      htie hprimitive hheavy hxy hxz hyz hdominates hunit hax hanchor
  · exact outsideTransverseCeiling_of_anchoredPackageEmpty _

/-- **THE LINEAR COROLLARY AT THE LANDED FLOOR.**  With
`Gtz.insideShareFloor_sixThree_linear` the equivalence covers every ceiling of the
shape `rate * tau` with `rate < 5/11`.  The same application at a sharper
discharged floor covers a wider class of ceilings, with no change of proof. -/
theorem outsideTransverseCeiling_linear_iff_anchoredPackageEmpty {rate : ℝ}
    (hrate : rate < 5 / 11) :
    OutsideTransverseCeilingSixThree (fun tau => rate * tau)
      ↔ AnchoredPackageEmptySixThree :=
  outsideTransverseCeiling_iff_anchoredPackageEmpty insideShareFloor_sixThree_linear
    (fun tau htau => by
      have hmul : rate * tau < 5 / 11 * tau := mul_lt_mul_of_pos_right hrate htau
      linarith)

/-! ## 5. The emptiness reaches the cell with no ceiling in the path -/

/-- **THE EMPTINESS IS THE SELECTOR.**  A primitive all-heavy `(6,3)` boundary
system with no generic dominator supplies an anchored package
(`Gtz.noGenericDominator_anchorPackage`), and the emptiness refuses it. -/
theorem genericDominatorSelectorSixThree_of_anchoredPackageEmpty
    (hempty : AnchoredPackageEmptySixThree) : GenericDominatorSelectorSixThree := by
  intro D htie hprimitive hheavy
  by_contra hno
  obtain ⟨x, y, z, w, hxy, hxz, hyz, hdominates, _hminor, hunit, hax, hanchor, _hA⟩ :=
    noGenericDominator_anchorPackage D htie hheavy hno
  exact hempty D htie hprimitive hheavy x y z w hxy hxz hyz hdominates hunit hax hanchor

/-- **THE CELL FROM THE EMPTINESS AND THE GENERIC STRATUM.**  The shortest path the
tree carries from the anchored lane to `Gtz.GtzWeighted 6 3`. -/
theorem gtzWeighted_six_three_of_anchoredPackageEmpty
    (hempty : AnchoredPackageEmptySixThree)
    (hgeneric : GenericStratumClosedSixThree) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_generic_of_selector
    (genericDominatorSelectorSixThree_of_anchoredPackageEmpty hempty) hgeneric

/-- **THE ANCHORED STRATUM ENTRY FOLLOWS FROM THE EMPTINESS.**  The entry that
`Gtz.hingeHoldsAtSize_six_three_of_strata` consumes asks for a parallel pair, and
the emptiness gives a contradiction instead, which is stronger. -/
theorem anchoredStratumClosedSixThree_of_anchoredPackageEmpty
    (hempty : AnchoredPackageEmptySixThree) : AnchoredStratumClosedSixThree := by
  intro D htie hprimitive hheavy x y z hxy hxz hyz hdominates hXY hXZ hYZ
  obtain ⟨w, hunit, hline, hax, _, _⟩ :=
    exists_gapNullLine_of_kOne D htie hxz.symm hyz.symm hxy
      (by
        have hset : ({z, x, y} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
          ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hset]; exact hdominates)
      hXY (by rwa [pairGapMinor_comm]) (by rwa [pairGapMinor_comm])
  exact absurd (hempty D htie hprimitive hheavy z x y w hxz.symm hyz.symm hxy
    (by
      have hset : ({z, x, y} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
        ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]; exact hdominates)
    hunit hax
    (kOne_pairAnchor D hxz.symm hyz.symm hxy
      (by
        have hset : ({z, x, y} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
          ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hset]; exact hdominates)
      hline.2.1 hax)) not_false

end Gtz
