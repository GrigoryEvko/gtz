/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Design.KOneCappedMinimiser
import Gtz.Wave.ShareFloorSharp
import Gtz.Wave.AnchoredPositivstellensatz

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The live-pair weight floor: the sharpened anchored floors and the floored class

`Gtz.Wave.AnchoredPositivstellensatz` reads the anchored residual as a closed
semialgebraic system and finds that the whole emptiness sits on the TWO LIVE
WEIGHTS: at the landed inhabitant of the closed system the live pair is exactly
the pair of zero weights, and `Gtz.stengleWeightSupport_meets_live` says a
surviving certificate must spend a live weight.  Every floor previously landed
in the anchored tower spends its weight floor at all six labels.  This module
does the audit that finding demands, landing the floors that sharpen and the
class refinement that the capped-minimiser route needs.

## 1. THE AUDIT TABLE

Which labels each anchored floor actually needs floored:

* `Gtz.anchored_outside_transverse_shareFloor` — landed with the floor at all
  six labels through `Gtz.InsideShareFloorSixThree`.  The proof prices the
  share defect of the BLIND label, and the sharp defect floor
  (`Gtz.weightFloor_le_one_sub_atomShare_sixThree_sharp`) needs the floor only
  at the FIVE labels other than the blind one.  It cannot shrink to the live
  pair: the spike construction behind the defect floor covers the deflated
  plane at the blind atom by a pair that `Gtz.gtz_rank_two` chooses, and that
  pair can sit anywhere among the five.  Sharpened here as
  `Gtz.anchored_outside_transverse_offBlindFloor`: floor off the blind label
  only, slope `5/6` in place of the landed `5/11`, no primitivity, no
  domination hypothesis, and only the refusal half of the tie.
* `Gtz.anchored_bracket_cap_shareFloor` — same audit, same verdict.  Sharpened
  as `Gtz.anchored_bracket_cap_offBlindFloor`.
* `Gtz.anchored_outside_null_mass_shareFloor` — applies the share floor at both
  LIVE labels, and each application needs the other five floored, so the union
  is all six.  No sharpening is landed here, and none should be:
  `Gtz.nullRow_reduced_of_share_caps` (`Gtz.Wave.NullRowClosed`) derives the
  reduced null row from the two share caps alone, so the whole family is a
  share-cap consequence and carries no independent live-weight content.
* `Gtz.kOne_pair_weight_cap`, `Gtz.kOne_sharp_weight_cap` — no weight floor
  appears in either; the only weights in the statements are the LIVE ones.
  Already live-only, nothing to sharpen.
* `Gtz.kOneClass` (`Gtz.Design.KOneCappedMinimiser`) — floors NO weight at
  all; its `pairFloor` clauses floor pair gap minors.  The live-pair weight
  floor is the missing clause, and Part 3 lands it.

## 2. The sharpened transverse floors

`Gtz.anchored_outside_transverse_offBlindFloor` and
`Gtz.anchored_bracket_cap_offBlindFloor`.  Against the landed forms these drop
the blind label from the floor, drop primitivity, drop the dominating triple,
keep only the refusal half of the tie, and carry the sharp slope `5/6`.  The
wedge positivity they need is free: at an anchored pair the wedge is the
squared norm of the transverse direction.

## 3. The live-pair floored class

`Gtz.livePairFloorSet` is the closed clause `liveTau <= t_y` and
`liveTau <= t_z`.  Its intersection with the capped heavy anchored class keeps
a minimiser (`Gtz.exists_isMinOn_kOneCappedSet_heavy_livePairFloor`), every
primitive `(6,3)` boundary system supplies its own admissible constants
including the live floor (`Gtz.exists_admissible_constants_six_livePairFloor`),
and positivity of the margin on every live-floored class empties the stratum
(`Gtz.not_hasKOneDominator_sixThree_of_forall_livePairFloorClass_pos`).  This
strengthens `Gtz.not_hasKOneDominator_sixThree_of_forall_heavyClass_pos`: the
hypothesis asks positivity on FEWER configurations, and the measured escape of
the anchored lane — the two live weights at zero against a rigid `(4,3)` tie —
is outside every live-floored class
(`Gtz.not_mem_livePairFloorSet_of_liveWeight_eq_zero`).

## 4. The conjecture, and the wiring

`Gtz.KOneLivePairMarginLinearSixThree` is the CONJECTURE-shaped Prop the
measurement supports: on every live-floored class the margin is at least
`rate leverageCap * liveTau`.  The rate is a function of the cap, because the
cap is ACTIVE at measured minimisers, so no cap-uniform rate is supported.
`Gtz.not_hasKOneDominator_sixThree_of_kOneLivePairMarginLinear` wires any
positive rate to the K1 half of the cell.

`Gtz.ClosedPackageLiveFloorRefutedSixThree` is the same conjecture in the
closed-package vocabulary of the certificate lane, and
`Gtz.anchoredPackageEmpty_of_closedPackageLiveFloorRefuted` takes it to the
anchored emptiness through `Gtz.anchoredPackageEmpty_of_liveWeightVanishes`:
if no closed package carries a live floor, every closed package has a live
weight at zero, which is the sharpened reformulation.

The two vocabularies meet at the package: a closed anchored package IS a
configuration of the capped class.  `Gtz.closedPackage_live_pairGapMinor_zero`
gives it the equality clause of `Gtz.kOneClass`,
`Gtz.closedPackage_kOneMargin_nonpos` gives it a nonpositive margin, and
`Gtz.closedPackage_mem_livePairFloor_class` assembles the membership when the
two blind minors are positive.  The consequence is the assembly
`Gtz.anchoredPackageEmpty_of_marginLinear_of_cornerType`: the margin conjecture
kills every K1-type closed package with a live floor, so the anchored
emptiness reduces to the CORNER-TYPE packages — the ones with a vanishing
blind minor — which is the corner lane's own stratum.  At every closed
anchored package the live minor vanishes (`Gtz.pairAnchor_wedge_eq`; the same
content in Gram letters is `Gtz.closedAnchoredPackage_livePair_gram` of
`Gtz.Wave.EscapeFamilyCensus`), so K1-type and corner-type exhaust the
packages.  The census of that module is complementary: it pins the ZERO
PATTERN of the weights (at most two zeros, and a zero pair meets the live
pair), while the dichotomy of Part 5 pins the MINOR PATTERN (the two blind
minors are nonnegative and vanish together).

## 5. The realness audit of the capped-minimiser route

The complex fence `Gtz.complexHingeSix_kOne_feasible_point` satisfies EVERY
clause of the live-floored class in its transported form: leverages
`2, 2, 2, 2, 5/2, 25` under any cap of `25` or more, no parallel pair, the
live minor at zero, the two blind minors at `24` and `36`, weak domination,
all-heaviness, and POSITIVE live weights, with margin exactly zero because it
is a tie.  So `Gtz.KOneLivePairMarginLinearSixThree` is FALSE in its complex
transport, and no field-blind argument proves it.  The live floor is NOT the
real-only step.

The real-only instrument is the straddle.  At the complex witness the erased
atom is the spike and the live plane holds five atoms, so ALL THREE outside
atoms read the pair `(nu, w)` with product exactly zero — the whole outside
sits on the line pair.  Over `R`, `Gtz.kOne_straddle` forces two outside atoms
OFF the line pair with opposite signs, and
`Gtz.kOne_card_onPlane_outside_le_one` caps the on-pair count at ONE; the
ingredient is `Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`, which is
`dim Sym_3(R) = 6` against `dim Herm_3(C) = 9`.

**THE MISSING FINITE STEP OF THE ROUTE, NAMED.**  Prove that a minimiser of
`Gtz.kOneMargin` on a live-floored heavy capped class with nonpositive margin
must place at least TWO of its three outside atoms on the line pair
`nu w' + w nu'` of its anchored dominator — the collapse the complex witness
exhibits and the measured real escape approaches — and close against
`Gtz.kOne_card_onPlane_outside_le_one`.  Stationarity of the minimax over the
sixteen gates is the tool that is available and unspent: the gates through ONE
live atom read the outside atoms exactly through the two blind directions.
Nothing in this module lands that step; the module makes it stateable in one
vocabulary.

## Measured

[MEASURED 2026-08-27, `scratchpad/k1live/k1live.jl`, Julia `BigFloat` at 256
bits, about 77 decimal digits, from the first operation to the last; search
directions are drawn in `Float64` and converted exactly, and every reported
quantity is recomputed from the `BigFloat` state.  The chart is the anchored
normal form INSIDE the vocabulary of `Gtz.Design.KOneCappedMinimiser`: axis
`e3`, live atoms `(0, -b a_z, a_y)` and `(0, b a_y, a_z)` with
`a_y^2 + a_z^2 = 1`, blind atom `(p_1, p_2, 0)`, outside atoms the Cholesky
columns of the Parseval residue against a rotation, weights with the live
floor added by construction.  Parseval, the weight sum, the anchor, the blind
reading and the equality clause `pairGapMinor(g_y, g_z) = 0` of
`Gtz.kOneClass` hold exactly by construction; `sum t_c l_c = 3` verified to
`4e-77` at every reported point; the reported margin is certified two-sided by
leading principal minors, never by an eigenvalue routine alone.

THE OBJECTIVE is `Gtz.kOneMargin`: the largest `lambda_min(S_T) - 1` over the
sixteen triples of `Gtz.avoidingGates`, minimised over the class under a
leverage cap of `50`, the heavy clause, the two blind minors positive, and the
weight floor `tau` ON THE LIVE PAIR ONLY, every other weight free down to
zero.  96 random restarts of 8000 steps, a warm start from the best point of
the next larger floor, a wave with the live weights pinned AT the floor, and
two focused waves, per floor value.

  tau = 1e-1    minimum found  6.6698e-3   live weights ABOVE the floor
  tau = 1e-2    minimum found  4.5910e-3   live weights above the floor
  tau = 1e-3    minimum found  9.6340e-4   live weights AT the floor
  tau = 1e-4    minimum found  9.7879e-5   live weights at the floor
  tau = 1e-10   minimum found  1.0006e-10  the control: the collapse, live
                                           weights at `1e-10`, every other
                                           weight above `0.064`, every
                                           leverage inside `[1.0, 10.6]`

A minimisation gives an UPPER bound on a minimum.  The control REPRODUCES the
collapse of the unfloored class to the floor scale in this chart, through the
escape shape of the certificate lane, and the live-pair floor holds the
margin at the order of `tau` at every measured level: the ratio
`margin / tau` stays inside `[0.067, 1.0]` across four decades.  This
reproduces the finding of `Gtz.Wave.AnchoredPositivstellensatz` (whose chart
gave `9.9e-3, 2.4e-3, 1.3e-3, 1.4e-4` at the same four floors) in the
minimiser tower's own vocabulary, with two corrections.  FIRST, at
`tau = 1e-1` and `tau = 1e-2` the minimum found here is LOWER than the prior
record (`6.7e-3` against `9.9e-3` at `1e-1`) and the minimiser does NOT sit
at the live floor: it presses TWO OUTSIDE leverages against the cap
(`49.6, 32.1` and `47.5, 50.0`), so the prior record "every leverage between
1.3 and 9.3" does not describe the minimisers of this class at large `tau`,
and no cap-uniform rate is supported: the conjecture below takes its rate as
a function of the cap.  SECOND, at `tau = 1e-2` the prior chart's `2.4e-3`
beats this chart's `4.6e-3`, so the basin structure of the minimax is plural
and every number here is an upper bound, not a located minimum; the two
records combine to `min(1e-2) <= 2.4e-3` and a measured rate floor of
`margin / tau >= 0.067` at cap `50` over everything either chart found.  At
`tau <= 1e-3` the minimisers sit with the live weights AT the floor, blind
and outside weights above `1.7e-2`, which is the escape family with the live
pair held back by the floor.

THE CAP SENSITIVITY, measured directly.  The same sweep at a leverage cap of
`200`: the minimum found at `tau = 1e-1` falls from `6.7e-3` to `9.4e-4` with
outside leverages at `152` and `174`, and at `tau = 1e-2` from `2.4e-3` to
`5.6e-4` with outside leverages at `114` and `82`.  So at a fixed live floor
the class minimum FALLS as the cap rises, roughly like the reciprocal of the
cap, and the outside atoms carry the whole degeneration — consistent with
`Gtz.kOne_liveFloor_leverage_cap`, which pins the LIVE leverages below
`1 + 1/tau` independently of the cap.  A cap-free margin law is therefore
unsupported, and `Gtz.KOneLivePairMarginLinearSixThree` carries its rate as a
function of the cap.]
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the sharpened transverse floors -/

/-- The wedge of an anchored pair is nonnegative: it is the squared norm of the
transverse direction.  The positivity hypothesis every wedge multiplication
needs, supplied by the anchor itself. -/
theorem pairAnchor_wedge_nonneg {gy gz w : Fin 3 → ℝ}
    (hanchor : (atomMatrix gy + atomMatrix gz) *ᵥ w = w) (hunit : w ⬝ᵥ w = 1) :
    0 ≤ leverageOf gy + leverageOf gz - 1 := by
  rw [← pairAnchor_cross_normSq hanchor hunit, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- **THE TRANSVERSE MASS FLOOR, OFF-BLIND AND SHARP.**  The outside transverse
mass of an anchored dominator is at least the wedge times `5 tau / 6`, from a
weight floor on the FIVE labels other than the blind one.

Against `Gtz.anchored_outside_transverse_shareFloor` this drops the blind
label from the floor, drops primitivity, drops the dominating triple, keeps
only the refusal half of the tie, and sharpens the slope from `5/11` to `5/6`.
The floor cannot shrink further: the spike construction behind
`Gtz.weightFloor_le_one_sub_atomShare_sixThree_sharp` covers the deflated
plane at the blind atom by a pair that `Gtz.gtz_rank_two` chooses among the
five other labels, so every one of the five must be floored. -/
theorem anchored_outside_transverse_offBlindFloor (D : WeightedDesign 6 3)
    (hno : ∀ C : Finset (Fin 6), C.card = 3 → ¬ (subsetSum D C - 1).PosDef)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ d : Fin 6, d ≠ x → tau ≤ D.weight d) :
    (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (5 * tau / 6)
      ≤ ∑ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
          D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2 := by
  have hdefect := weightFloor_le_one_sub_atomShare_sixThree_sharp D hno x h0 hfloor
  have hstep := anchored_outside_transverse_floor D hxy hxz hyz hunit hanchor
  have hwedge := pairAnchor_wedge_nonneg hanchor hunit
  calc (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (5 * tau / 6)
      ≤ (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x) :=
        mul_le_mul_of_nonneg_left hdefect hwedge
    _ ≤ _ := hstep

/-- **THE BLIND BRACKET CAP, OFF-BLIND AND SHARP.**  The weighted squared
bracket of the blind atom is at most `(1 - 5 tau / 6)` times the wedge, from
the same reduced floor.  `Gtz.anchored_bracket_cap_shareFloor` is the same
statement with the floor at all six labels, an abstract slope, primitivity and
the dominating triple; `Gtz.kOne_erased_weight_cap` is the margin-free form. -/
theorem anchored_bracket_cap_offBlindFloor (D : WeightedDesign 6 3)
    (hno : ∀ C : Finset (Fin 6), C.card = 3 → ¬ (subsetSum D C - 1).PosDef)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ d : Fin 6, d ≠ x → tau ≤ D.weight d) :
    D.weight x * atomBracket D x y z ^ 2
      ≤ (1 - 5 * tau / 6) * (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) := by
  have hledger := kOne_transverse_parseval D hxy hxz hyz hunit hanchor
  have hmass := anchored_outside_transverse_offBlindFloor D hno hxy hxz hyz hunit
    hanchor h0 hfloor
  nlinarith [hledger, hmass]

/-! ## Part 1b — the uncrossed live cap: the live weights are capped from above -/

/-- **THE UNCROSSED LIVE CAP.**  At an anchored pair of a design, with one live
atom strictly heavy,

  `(l_y + l_z - 1) * (t_y (l_y - 1) + t_z (l_z - 1)) <= l_y + l_z - 2` .

Each live weight multiplies ITS OWN leverage excess.  The crossed companion —
`t_y (l_z - 1) + t_z (l_y - 1)` against the null row — is a share-cap
consequence (`Gtz.nullRow_reduced_of_share_caps`) and refuses nothing.  The
uncrossed form is STRICTLY beyond the share caps: at `t_y = 1/l_y`,
`t_z = 1/l_z` and equal leverages `l` the share caps are tight while this cap
reads `2(2l-1)(l-1)/l <= 2(l-1)`, which is false for `l > 1`.  So the anchored
pair cannot saturate both live share caps at once.

The proof reads `Gtz.kOne_sharp_weight_cap` through the two reading prices of
`Gtz.pairAnchor_leverage_sub_one`: the sharp cap's reading split
`t_y beta_z^2 + t_z beta_y^2` IS `(t_y (l_y - 1) + t_z (l_z - 1)) / (A - 1)`,
because each squared reading prices the OPPOSITE atom's excess and the
denominators agree. -/
theorem kOne_live_excessShare_cap (D : WeightedDesign m 3)
    {y z : Fin m} (hyz : y ≠ z) {w : Fin 3 → ℝ}
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hunit : w ⬝ᵥ w = 1) (hly : 1 < leverageOf (D.atom y)) :
    (leverageOf (D.atom y) + leverageOf (D.atom z) - 1)
        * (D.weight y * (leverageOf (D.atom y) - 1)
          + D.weight z * (leverageOf (D.atom z) - 1))
      ≤ leverageOf (D.atom y) + leverageOf (D.atom z) - 2 := by
  have hsum := pairAnchor_readings_sq_sum hanchor hunit
  have hT : 0 < leverageOf (D.atom y) - (D.atom y ⬝ᵥ w) ^ 2 := by
    nlinarith [sq_nonneg (D.atom z ⬝ᵥ w)]
  have hsharp := kOne_sharp_weight_cap D hyz hanchor hunit hT
  have hmirror : (atomMatrix (D.atom z) + atomMatrix (D.atom y)) *ᵥ w = w := by
    rw [add_comm]; exact hanchor
  have hQ : leverageOf (D.atom y) - 1
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom z ⬝ᵥ w) ^ 2 :=
    pairAnchor_leverage_sub_one hanchor hunit
  have hP : leverageOf (D.atom z) - 1
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom y ⬝ᵥ w) ^ 2 := by
    linarith [pairAnchor_leverage_sub_one hmirror hunit]
  have hApos : 0 < leverageOf (D.atom y) + leverageOf (D.atom z) - 2 := by
    nlinarith [hQ, sq_nonneg (D.atom z ⬝ᵥ w), hly]
  have hrw : D.weight y * (leverageOf (D.atom y) - 1)
        + D.weight z * (leverageOf (D.atom z) - 1)
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2)
        * (D.weight y * (D.atom z ⬝ᵥ w) ^ 2 + D.weight z * (D.atom y ⬝ᵥ w) ^ 2) := by
    linear_combination D.weight y * hQ + D.weight z * hP
  rw [hrw]
  nlinarith [mul_le_mul_of_nonneg_left hsharp hApos.le]

/-- **THE LIVE EXCESS SHARES TOTAL BELOW ONE.**  The uncrossed cap divided by
the wedge: `t_y (l_y - 1) + t_z (l_z - 1) <= (A - 1) / A < 1`. -/
theorem kOne_live_excessShare_lt_one (D : WeightedDesign m 3)
    {y z : Fin m} (hyz : y ≠ z) {w : Fin 3 → ℝ}
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hunit : w ⬝ᵥ w = 1) (hly : 1 < leverageOf (D.atom y)) :
    D.weight y * (leverageOf (D.atom y) - 1)
        + D.weight z * (leverageOf (D.atom z) - 1) < 1 := by
  have hcap := kOne_live_excessShare_cap D hyz hanchor hunit hly
  have hQ : leverageOf (D.atom y) - 1
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom z ⬝ᵥ w) ^ 2 :=
    pairAnchor_leverage_sub_one hanchor hunit
  have hApos : 0 < leverageOf (D.atom y) + leverageOf (D.atom z) - 2 := by
    nlinarith [hQ, sq_nonneg (D.atom z ⬝ᵥ w), hly]
  nlinarith [hcap, hApos]

/-- **THE LIVE FLOOR CAPS THE LIVE LEVERAGE, WITH NO PARSEVAL FLOOR.**  At an
anchored pair whose live weight carries a floor, the live leverage is capped:

  `l_y < 1 + 1 / liveTau` .

The general leverage cap of the campaign
(`Gtz.leverage_le_inv_floor_of_parseval`) needs a floor on EVERY weight.  Here
the floor on the ONE live weight suffices, because the uncrossed cap prices
that atom's own excess share.  Consequence for the capped-minimiser route: on
a live-floored class the leverage cap constrains only the blind and outside
atoms — the live pair caps itself. -/
theorem kOne_liveFloor_leverage_cap (D : WeightedDesign m 3)
    {y z : Fin m} (hyz : y ≠ z) {w : Fin 3 → ℝ}
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hunit : w ⬝ᵥ w = 1) (hly : 1 < leverageOf (D.atom y))
    {liveTau : ℝ} (h0 : 0 < liveTau) (hfloor : liveTau ≤ D.weight y) :
    leverageOf (D.atom y) < 1 + 1 / liveTau := by
  have hlt := kOne_live_excessShare_lt_one D hyz hanchor hunit hly
  have hmirror : (atomMatrix (D.atom z) + atomMatrix (D.atom y)) *ᵥ w = w := by
    rw [add_comm]; exact hanchor
  have hQ : leverageOf (D.atom y) - 1
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom z ⬝ᵥ w) ^ 2 :=
    pairAnchor_leverage_sub_one hanchor hunit
  have hApos : 0 < leverageOf (D.atom y) + leverageOf (D.atom z) - 2 := by
    nlinarith [hQ, sq_nonneg (D.atom z ⬝ᵥ w), hly]
  have hP : leverageOf (D.atom z) - 1
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 2) * (D.atom y ⬝ᵥ w) ^ 2 := by
    linarith [pairAnchor_leverage_sub_one hmirror hunit]
  have hzExcess : 0 ≤ leverageOf (D.atom z) - 1 := by
    nlinarith [hP, sq_nonneg (D.atom y ⬝ᵥ w), hApos]
  have hzTerm : 0 ≤ D.weight z * (leverageOf (D.atom z) - 1) :=
    mul_nonneg (D.weight_pos z).le hzExcess
  have hyTerm : liveTau * (leverageOf (D.atom y) - 1)
      ≤ D.weight y * (leverageOf (D.atom y) - 1) :=
    mul_le_mul_of_nonneg_right hfloor (by linarith)
  have hkey : liveTau * (leverageOf (D.atom y) - 1) < 1 := by linarith
  have hfinal : leverageOf (D.atom y) - 1 < 1 / liveTau := by
    rw [lt_div_iff₀ h0]
    nlinarith [hkey]
  linarith

/-! ## Part 2 — the live-pair floored class -/

/-- **THE LIVE-PAIR WEIGHT FLOOR, AS A CLOSED CLAUSE.**  The two live weights
of the anchored-pair lane are at least `liveTau`.  Every other weight stays
free down to zero.  This is the clause the certificate lane's finding demands:
the whole anchored emptiness rides on these two weights, and a floor anywhere
else buys nothing. -/
def livePairFloorSet (m : ℕ) (liveTau : ℝ) (liveLeft liveRight : Fin m) :
    Set ((Fin m → Fin 3 → ℝ) × (Fin m → ℝ)) :=
  { config | liveTau ≤ config.2 liveLeft ∧ liveTau ≤ config.2 liveRight }

theorem isClosed_livePairFloorSet (m : ℕ) (liveTau : ℝ) (liveLeft liveRight : Fin m) :
    IsClosed (livePairFloorSet m liveTau liveLeft liveRight) := by
  have hleft : Continuous fun config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
      config.2 liveLeft := (continuous_apply liveLeft).comp continuous_snd
  have hright : Continuous fun config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) =>
      config.2 liveRight := (continuous_apply liveRight).comp continuous_snd
  exact (isClosed_le continuous_const hleft).inter (isClosed_le continuous_const hright)

/-- A design lies in the live-pair floor class at the smaller of its two live
weights, and that floor is positive.  So the live floor, like the separation
and the pair floor of `Gtz.kOneClass`, is a constant the design supplies. -/
theorem design_mem_livePairFloorSet (D : WeightedDesign m 3) (liveLeft liveRight : Fin m) :
    0 < min (D.weight liveLeft) (D.weight liveRight)
      ∧ (D.atom, D.weight) ∈ livePairFloorSet m
          (min (D.weight liveLeft) (D.weight liveRight)) liveLeft liveRight :=
  ⟨lt_min (D.weight_pos liveLeft) (D.weight_pos liveRight),
    min_le_left _ _, min_le_right _ _⟩

/-- **THE MEASURED ESCAPE IS OUTSIDE EVERY LIVE-FLOORED CLASS.**  The closed
escape of the anchored lane puts a live weight at zero, and a configuration
with a live weight at zero is in no `Gtz.livePairFloorSet` of positive floor.
`Gtz.cornerFloorPackage` is the landed instance of that escape. -/
theorem not_mem_livePairFloorSet_of_liveWeight_eq_zero {liveTau : ℝ} (h0 : 0 < liveTau)
    {liveLeft liveRight : Fin m} {config : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ)}
    (hzero : config.2 liveLeft = 0 ∨ config.2 liveRight = 0) :
    config ∉ livePairFloorSet m liveTau liveLeft liveRight := by
  rintro ⟨hleft, hright⟩
  rcases hzero with h | h
  · rw [h] at hleft; linarith
  · rw [h] at hright; linarith

/-- **THE MINIMISER OF THE LIVE-FLOORED HEAVY CLASS.**  The live floor is a
closed clause, so the attainment of `Gtz.exists_isMinOn_kOneCappedSet_heavy`
survives it. -/
theorem exists_isMinOn_kOneCappedSet_heavy_livePairFloor
    {leverageCap separation pairFloor liveTau : ℝ} {erased liveLeft liveRight : Fin m}
    (hNe : (avoidingGates m liveLeft liveRight).Nonempty)
    (hnonempty : (cappedSet m 3 leverageCap
      ∩ (kOneClass m separation pairFloor erased liveLeft liveRight
        ∩ (heavyClass m ∩ livePairFloorSet m liveTau liveLeft liveRight))).Nonempty) :
    ∃ minimiser ∈ cappedSet m 3 leverageCap
        ∩ (kOneClass m separation pairFloor erased liveLeft liveRight
          ∩ (heavyClass m ∩ livePairFloorSet m liveTau liveLeft liveRight)),
      ∀ other ∈ cappedSet m 3 leverageCap
          ∩ (kOneClass m separation pairFloor erased liveLeft liveRight
            ∩ (heavyClass m ∩ livePairFloorSet m liveTau liveLeft liveRight)),
        kOneMargin liveLeft liveRight hNe minimiser
          ≤ kOneMargin liveLeft liveRight hNe other :=
  exists_isMinOn_cappedSet_inter
    ((isClosed_kOneClass m separation pairFloor erased liveLeft liveRight).inter
      ((isClosed_heavyClass m).inter
        (isClosed_livePairFloorSet m liveTau liveLeft liveRight)))
    hnonempty (continuous_kOneMargin liveLeft liveRight hNe)

/-- **THE CONSTANTS OF A PRIMITIVE `(6,3)` BOUNDARY SYSTEM, LIVE FLOOR
INCLUDED.**  The live floor joins the cap, the separation and the pair floor
as a constant the design itself supplies.  No heaviness hypothesis: the tie
gives it. -/
theorem exists_admissible_constants_six_livePairFloor (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {erased liveLeft liveRight : Fin 6}
    (hdom : Dominates D ({erased, liveLeft, liveRight} : Finset (Fin 6)))
    (hzero : pairGapMinor (D.atom liveLeft) (D.atom liveRight) = 0)
    (hposLeft : 0 < pairGapMinor (D.atom erased) (D.atom liveLeft))
    (hposRight : 0 < pairGapMinor (D.atom erased) (D.atom liveRight)) :
    ∃ leverageCap separation pairFloor liveTau : ℝ,
      0 < separation ∧ 0 < pairFloor ∧ 0 < liveTau
        ∧ (D.atom, D.weight) ∈ cappedSet 6 3 leverageCap
            ∩ (kOneClass 6 separation pairFloor erased liveLeft liveRight
              ∩ (heavyClass 6 ∩ livePairFloorSet 6 liveTau liveLeft liveRight)) := by
  obtain ⟨leverageCap, separation, pairFloor, hsepPos, hfloorPos, hmember⟩ :=
    exists_admissible_constants_six D htie hprimitive hdom hzero hposLeft hposRight
  obtain ⟨hlivePos, hliveMem⟩ := design_mem_livePairFloorSet D liveLeft liveRight
  exact ⟨leverageCap, separation, pairFloor,
    min (D.weight liveLeft) (D.weight liveRight), hsepPos, hfloorPos, hlivePos,
    hmember.1, hmember.2.1, hmember.2.2, hliveMem⟩

/-- **THE HEADLINE, STRENGTHENED BY THE LIVE FLOOR.**  If the anchored-pair
margin is positive on every admissible live-floored heavy class, then no
primitive `(6,3)` boundary system has an anchored-pair dominator.

The hypothesis is strictly weaker than that of
`Gtz.not_hasKOneDominator_sixThree_of_forall_heavyClass_pos`: positivity is
asked on FEWER configurations, and the configurations it exempts are exactly
the ones through which the measured escape of the certificate lane runs. -/
theorem not_hasKOneDominator_sixThree_of_forall_livePairFloorClass_pos
    (hclass : ∀ (leverageCap separation pairFloor liveTau : ℝ)
        (erased liveLeft liveRight : Fin 6),
      0 < separation → 0 < pairFloor → 0 < liveTau →
      ∀ config ∈ cappedSet 6 3 leverageCap
          ∩ (kOneClass 6 separation pairFloor erased liveLeft liveRight
            ∩ (heavyClass 6 ∩ livePairFloorSet 6 liveTau liveLeft liveRight)),
        0 < kOneMargin liveLeft liveRight
          (avoidingGates_nonempty (by norm_num) liveLeft liveRight) config)
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ¬ HasKOneDominator D := by
  rintro ⟨erased, liveLeft, liveRight, hel, her, hlr, hdom, hzero, hposLeft, hposRight⟩
  obtain ⟨leverageCap, separation, pairFloor, liveTau, hsepPos, hfloorPos, hlivePos,
    hmember⟩ := exists_admissible_constants_six_livePairFloor D htie hprimitive hdom
      hzero hposLeft hposRight
  have hgap := hclass leverageCap separation pairFloor liveTau erased liveLeft liveRight
    hsepPos hfloorPos hlivePos _ hmember
  exact absurd (kOneMargin_nonpos_of_isTie D htie hel her hlr hdom hzero hposLeft
    hposRight (avoidingGates_nonempty (by norm_num) liveLeft liveRight))
    (not_le.mpr hgap)

/-! ## Part 3 — the conjecture, in the module's own vocabulary -/

/-- **THE LIVE-PAIR MARGIN LAW, CONJECTURE-SHAPED.**  On every admissible
live-floored heavy class the anchored-pair margin is at least
`rate leverageCap * liveTau`.

This is a NAMED PROP, not a theorem.  The measurement of this module supports
it with `rate 50` near `1/15` across `liveTau` from `1e-1` down to `1e-4`, and
refuses any cap-free version: the cap is active at measured minimisers, so the
rate must be allowed to fall with the cap.  It is REAL-ONLY: the transported
complex witness `Gtz.complexHingeSix_kOne_feasible_point` satisfies every
clause at positive live weights with margin zero, so a proof must consume a
real ingredient, and `Gtz.kOne_straddle` is the named candidate. -/
def KOneLivePairMarginLinearSixThree (rate : ℝ → ℝ) : Prop :=
  ∀ (leverageCap separation pairFloor liveTau : ℝ)
      (erased liveLeft liveRight : Fin 6),
    0 < separation → 0 < pairFloor → 0 < liveTau →
    ∀ config ∈ cappedSet 6 3 leverageCap
        ∩ (kOneClass 6 separation pairFloor erased liveLeft liveRight
          ∩ (heavyClass 6 ∩ livePairFloorSet 6 liveTau liveLeft liveRight)),
      rate leverageCap * liveTau
        ≤ kOneMargin liveLeft liveRight
            (avoidingGates_nonempty (by norm_num) liveLeft liveRight) config

/-- **THE WIRING.**  Any everywhere-positive rate takes the conjectured margin
law to the K1 half of the cell: no primitive `(6,3)` boundary system has an
anchored-pair dominator. -/
theorem not_hasKOneDominator_sixThree_of_kOneLivePairMarginLinear {rate : ℝ → ℝ}
    (hrate : ∀ leverageCap : ℝ, 0 < rate leverageCap)
    (hconj : KOneLivePairMarginLinearSixThree rate)
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ¬ HasKOneDominator D := by
  refine not_hasKOneDominator_sixThree_of_forall_livePairFloorClass_pos
    (fun leverageCap separation pairFloor liveTau erased liveLeft liveRight
      hsep hpf hlive config hmem => ?_) D hprimitive htie
  have hlow := hconj leverageCap separation pairFloor liveTau erased liveLeft liveRight
    hsep hpf hlive config hmem
  have hpos : 0 < rate leverageCap * liveTau := mul_pos (hrate leverageCap) hlive
  linarith

/-! ## Part 4 — the closed-package vocabulary, and the wiring to the emptiness -/

/-- **THE LIVE-FLOOR REFUTATION, IN THE CLOSED-PACKAGE VOCABULARY.**  No closed
anchored package carries both live weights at or above a positive floor.  This
is the contrapositive shape the perturbation lane consumes: it quantifies over
the CLOSED system of `Gtz.ClosedAnchoredPackageSixThree`, where the measured
escape lives, and it is exactly what the live-only measurement probes.

A CONJECTURE-shaped Prop.  Its design-side content is
`Gtz.AnchoredPackageEmptySixThree` (weights positive), and its boundary content
refuses the padded rigid ties with zero weights AWAY from the live pair. -/
def ClosedPackageLiveFloorRefutedSixThree : Prop :=
  ∀ tau : ℝ, 0 < tau → ∀ P : ClosedAnchoredPackageSixThree,
    tau ≤ P.weight P.liveFirst → tau ≤ P.weight P.liveSecond → False

/-- **THE REFUTATION GIVES THE EMPTINESS.**  If no closed package carries a
live floor, then at every closed package one of the two live weights is zero
— the two weights are nonnegative, and their minimum would otherwise be a
positive floor — and `Gtz.anchoredPackageEmpty_of_liveWeightVanishes` closes.

So the perturbation lane's target implies the anchored residual in one step,
and the constant of the implication is one. -/
theorem anchoredPackageEmpty_of_closedPackageLiveFloorRefuted
    (hrefuted : ClosedPackageLiveFloorRefutedSixThree) :
    AnchoredPackageEmptySixThree := by
  refine anchoredPackageEmpty_of_liveWeightVanishes fun P => ?_
  by_contra hno
  push Not at hno
  obtain ⟨hfirst, hsecond⟩ := hno
  have hfirstPos : 0 < P.weight P.liveFirst :=
    lt_of_le_of_ne (P.weight_nonneg P.liveFirst) (Ne.symm hfirst)
  have hsecondPos : 0 < P.weight P.liveSecond :=
    lt_of_le_of_ne (P.weight_nonneg P.liveSecond) (Ne.symm hsecond)
  exact hrefuted (min (P.weight P.liveFirst) (P.weight P.liveSecond))
    (lt_min hfirstPos hsecondPos) P (min_le_left _ _) (min_le_right _ _)

/-! ## Part 5 — the two vocabularies meet at the package -/

/-- **THE LIVE MINOR OF EVERY CLOSED PACKAGE VANISHES.**  The anchor puts the
live pair on the discriminant, by `Gtz.pairAnchor_wedge_eq`.  So every closed
anchored package satisfies the equality clause of `Gtz.kOneClass`, and the
packages stratify by the two BLIND minors alone: both positive is the K1 type,
a vanishing one is the corner type. -/
theorem closedPackage_live_pairGapMinor_zero (P : ClosedAnchoredPackageSixThree) :
    pairGapMinor (P.atom P.liveFirst) (P.atom P.liveSecond) = 0 := by
  have h := pairAnchor_wedge_eq P.anchor P.axis_unit
  rw [pairGapMinor]
  linarith [h]

/-- **BOTH READINGS OF A HEAVY ANCHORED PAIR ARE NONZERO.**  A vanishing
reading at one live atom hands the whole unit direction to the other, whose
leverage the reading relations then pin at ONE.  A strictly heavy pair refuses
that.  General vectors: no design, no tie, no package. -/
theorem pairAnchor_readings_ne_zero_of_heavy {gy gz w : Fin 3 → ℝ}
    (hanchor : (atomMatrix gy + atomMatrix gz) *ᵥ w = w) (hunit : w ⬝ᵥ w = 1)
    (hly : 1 < leverageOf gy) (hlz : 1 < leverageOf gz) :
    gy ⬝ᵥ w ≠ 0 ∧ gz ⬝ᵥ w ≠ 0 := by
  have h1 := pairAnchor_relation_left hanchor
  have h2 := pairAnchor_relation_right hanchor
  have h3 := pairAnchor_readings_sq_sum hanchor hunit
  constructor
  · intro hzero
    rw [hzero] at h2
    have hpin : (leverageOf gz - 1) * (gz ⬝ᵥ w) = 0 := by linarith
    have hread : gz ⬝ᵥ w = 0 := by
      rcases mul_eq_zero.mp hpin with h | h
      · exfalso; nlinarith [hlz]
      · exact h
    rw [hzero, hread] at h3
    norm_num at h3
  · intro hzero
    rw [hzero] at h1
    have hpin : (leverageOf gy - 1) * (gy ⬝ᵥ w) = 0 := by linarith
    have hread : gy ⬝ᵥ w = 0 := by
      rcases mul_eq_zero.mp hpin with h | h
      · exfalso; nlinarith [hly]
      · exact h
    rw [hread, hzero] at h3
    norm_num at h3

/-- Both live readings of a closed anchored package are nonzero: the package is
K1-shaped in its readings, before any minor is inspected. -/
theorem closedPackage_liveReadings_ne_zero (P : ClosedAnchoredPackageSixThree) :
    P.atom P.liveFirst ⬝ᵥ P.axis ≠ 0 ∧ P.atom P.liveSecond ⬝ᵥ P.axis ≠ 0 :=
  pairAnchor_readings_ne_zero_of_heavy P.anchor P.axis_unit
    (P.allHeavy P.liveFirst) (P.allHeavy P.liveSecond)

/-- **THE BLIND MINORS OF A PACKAGE ARE THE SECOND INVARIANT TIMES THE OPPOSITE
SQUARED READING.**  The adjugate law of `Gtz.NullProbeAdjugateLaw`, read at the
package's own resolve: the blind reading is zero, so the anchor resolve IS the
null-probe reproduction. -/
theorem closedPackage_blind_minors_adjugate (P : ClosedAnchoredPackageSixThree) :
    pairGapMinor (P.atom P.blind) (P.atom P.liveFirst)
        = pairMinorTotal (P.atom P.blind) (P.atom P.liveFirst) (P.atom P.liveSecond)
          * (P.atom P.liveSecond ⬝ᵥ P.axis) ^ 2
      ∧ pairGapMinor (P.atom P.blind) (P.atom P.liveSecond)
        = pairMinorTotal (P.atom P.blind) (P.atom P.liveFirst) (P.atom P.liveSecond)
          * (P.atom P.liveFirst ⬝ᵥ P.axis) ^ 2 := by
  have hrep : (P.atom P.blind ⬝ᵥ P.axis) • P.atom P.blind
        + (P.atom P.liveFirst ⬝ᵥ P.axis) • P.atom P.liveFirst
        + (P.atom P.liveSecond ⬝ᵥ P.axis) • P.atom P.liveSecond = P.axis := by
    rw [P.blind_reading, zero_smul, zero_add]
    exact pairAnchor_resolve P.anchor
  exact ⟨pairGapMinor_eq_pairMinorTotal_mul_reading_third _ _ _ _ hrep P.axis_unit,
    pairGapMinor_eq_pairMinorTotal_mul_reading_second _ _ _ _ hrep P.axis_unit⟩

/-- **THE SECOND INVARIANT OF THE PACKAGE TRIPLE IS NONNEGATIVE.**  The
anchored triple dominates weakly, the second invariant of a positive
semidefinite gap is nonnegative, and that invariant IS the sum of the three
pair minors. -/
theorem closedPackage_pairMinorTotal_nonneg (P : ClosedAnchoredPackageSixThree) :
    0 ≤ pairMinorTotal (P.atom P.blind) (P.atom P.liveFirst) (P.atom P.liveSecond) := by
  have hsum : (∑ c ∈ ({P.blind, P.liveFirst, P.liveSecond} : Finset (Fin 6)),
        atomMatrix (P.atom c))
      = atomMatrix (P.atom P.liveFirst) + atomMatrix (P.atom P.liveSecond)
        + atomMatrix (P.atom P.blind) := by
    rw [Finset.sum_insert (by simp [P.blind_ne_first, P.blind_ne_second]),
      Finset.sum_insert (by simp [P.live_ne]), Finset.sum_singleton]
    abel
  have hpsd := P.dominates
  rw [hsum] at hpsd
  have he2 := e2_nonneg_of_posSemidef hpsd
  rw [e2_tripleSum_sub_one] at he2
  have hbridge : pairMinorTotal (P.atom P.blind) (P.atom P.liveFirst)
        (P.atom P.liveSecond)
      = (leverageOf (P.atom P.liveFirst) + leverageOf (P.atom P.liveSecond) - 2)
          * (leverageOf (P.atom P.blind) - 1)
        - ((P.atom P.blind ⬝ᵥ P.atom P.liveFirst) ^ 2
          + (P.atom P.blind ⬝ᵥ P.atom P.liveSecond) ^ 2)
        + ((leverageOf (P.atom P.liveFirst) - 1)
            * (leverageOf (P.atom P.liveSecond) - 1)
          - (P.atom P.liveFirst ⬝ᵥ P.atom P.liveSecond) ^ 2) := by
    rw [pairMinorTotal, pairGapMinor, pairGapMinor, pairGapMinor]
    ring
  rw [hbridge]
  exact he2

/-- Both blind minors of a closed anchored package are nonnegative. -/
theorem closedPackage_blind_minors_nonneg (P : ClosedAnchoredPackageSixThree) :
    0 ≤ pairGapMinor (P.atom P.blind) (P.atom P.liveFirst)
      ∧ 0 ≤ pairGapMinor (P.atom P.blind) (P.atom P.liveSecond) := by
  obtain ⟨hfirst, hsecond⟩ := closedPackage_blind_minors_adjugate P
  have htotal := closedPackage_pairMinorTotal_nonneg P
  exact ⟨hfirst ▸ mul_nonneg htotal (sq_nonneg _),
    hsecond ▸ mul_nonneg htotal (sq_nonneg _)⟩

/-- **THE BLIND MINOR DICHOTOMY.**  The two blind minors of a closed anchored
package vanish TOGETHER.  Each is the second invariant times the opposite
squared reading, and both readings are nonzero at a heavy pair, so a vanishing
minor kills the invariant and takes the other minor with it.

Consequence: a closed anchored package never has EXACTLY ONE vanishing blind
minor.  This is the package form of the middle exclusion of
`Gtz.tripleStratum_trichotomy`, derived from the anchor and all-heaviness
alone — no tie, no corank, no design. -/
theorem closedPackage_blind_minor_dichotomy (P : ClosedAnchoredPackageSixThree) :
    pairGapMinor (P.atom P.blind) (P.atom P.liveFirst) = 0
      ↔ pairGapMinor (P.atom P.blind) (P.atom P.liveSecond) = 0 := by
  obtain ⟨hfirst, hsecond⟩ := closedPackage_blind_minors_adjugate P
  obtain ⟨hreadFirst, hreadSecond⟩ := closedPackage_liveReadings_ne_zero P
  constructor
  · intro hzero
    rw [hfirst] at hzero
    rcases mul_eq_zero.mp hzero with htotal | hread
    · rw [hsecond, htotal, zero_mul]
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hread) hreadSecond
  · intro hzero
    rw [hsecond] at hzero
    rcases mul_eq_zero.mp hzero with htotal | hread
    · rw [hfirst, htotal, zero_mul]
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hread) hreadFirst

/-- **THE PACKAGE STRATIFICATION IS EXACTLY TWO STRATA.**  Every closed
anchored package is K1-type — both blind minors strictly positive — or
corner-type — both blind minors zero.  Nothing else: negative minors are
refused by the second invariant of the dominating triple, and a single
vanishing minor is refused by the dichotomy.  The live minor vanishes at every
package (`Gtz.closedPackage_live_pairGapMinor_zero`), so this classifies the
whole anchored residual by its blind minors. -/
theorem closedPackage_kOneType_or_cornerType (P : ClosedAnchoredPackageSixThree) :
    (0 < pairGapMinor (P.atom P.blind) (P.atom P.liveFirst)
      ∧ 0 < pairGapMinor (P.atom P.blind) (P.atom P.liveSecond))
      ∨ (pairGapMinor (P.atom P.blind) (P.atom P.liveFirst) = 0
        ∧ pairGapMinor (P.atom P.blind) (P.atom P.liveSecond) = 0) := by
  obtain ⟨hnnFirst, hnnSecond⟩ := closedPackage_blind_minors_nonneg P
  rcases eq_or_lt_of_le hnnFirst with hzero | hpos
  · exact Or.inr ⟨hzero.symm, (closedPackage_blind_minor_dichotomy P).mp hzero.symm⟩
  · rcases eq_or_lt_of_le hnnSecond with hzero | hposSecond
    · exact Or.inr ⟨(closedPackage_blind_minor_dichotomy P).mpr hzero.symm, hzero.symm⟩
    · exact Or.inl ⟨hpos, hposSecond⟩

/-- **EVERY CLOSED PACKAGE HAS A NONPOSITIVE MARGIN.**  The package refuses
every strict dominator, and `Gtz.kOneMargin` reads exactly the strict
domination of some gate.  So the package is the boundary object the margin
conjecture must refuse. -/
theorem closedPackage_kOneMargin_nonpos (P : ClosedAnchoredPackageSixThree)
    (hNe : (avoidingGates 6 P.liveFirst P.liveSecond).Nonempty) :
    kOneMargin P.liveFirst P.liveSecond hNe (P.atom, P.weight) ≤ 0 := by
  by_contra hcontra
  rw [not_le] at hcontra
  obtain ⟨T, hT, hpd⟩ :=
    (margin_pos_iff_exists_strictDominates (P.atom, P.weight)
      (avoidingGates 6 P.liveFirst P.liveSecond) hNe).mp hcontra
  exact P.noStrictDominator T (mem_avoidingGates.mp hT).1 hpd

/-- The leverage cap a closed package supplies for itself: the largest of its
six leverages. -/
noncomputable def closedPackageCap (P : ClosedAnchoredPackageSixThree) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun c => leverageOf (P.atom c)

theorem leverage_le_closedPackageCap (P : ClosedAnchoredPackageSixThree) (c : Fin 6) :
    leverageOf (P.atom c) ≤ closedPackageCap P :=
  Finset.le_sup' (fun c => leverageOf (P.atom c)) (Finset.mem_univ c)

/-- Every atom of a closed package is nonzero: its leverage is above one. -/
theorem closedPackage_atom_ne_zero (P : ClosedAnchoredPackageSixThree) (c : Fin 6) :
    P.atom c ≠ 0 := by
  intro hzero
  have hlev := P.allHeavy c
  rw [hzero] at hlev
  simp only [leverageOf, Pi.zero_apply] at hlev
  norm_num at hlev

/-- The separation a closed package supplies for itself: a positive lower bound
on the squared pair areas, from primitivity and all-heaviness. -/
theorem closedPackage_exists_separation (P : ClosedAnchoredPackageSixThree) :
    ∃ separation : ℝ, 0 < separation
      ∧ ∀ i j : Fin 6, i ≠ j → separation ≤ crossNormSq (P.atom i) (P.atom j) := by
  classical
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 6 × Fin 6 =>
      if p.1 = p.2 then (1 : ℝ) else crossNormSq (P.atom p.1) (P.atom p.2)), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro p _
    by_cases hp : p.1 = p.2
    · rw [if_pos hp]; norm_num
    · rw [if_neg hp]
      exact crossNormSq_pos_of_not_parallel _ _ (closedPackage_atom_ne_zero P p.1)
        (fun ratio => P.primitive p.1 p.2 ratio hp)
  · intro i j hij
    have hle := Finset.inf'_le (fun p : Fin 6 × Fin 6 =>
        if p.1 = p.2 then (1 : ℝ) else crossNormSq (P.atom p.1) (P.atom p.2))
      (Finset.mem_univ (i, j))
    rwa [if_neg hij] at hle

/-- **A K1-TYPE CLOSED PACKAGE WITH A LIVE FLOOR IS A CLASS CONFIGURATION.**
When the two blind minors are positive and the live weights carry a floor, the
package satisfies every clause of the live-floored heavy capped class at its
own constants.  The wiring theorem below applies the margin conjecture to it. -/
theorem closedPackage_mem_livePairFloor_class (P : ClosedAnchoredPackageSixThree)
    (hposLeft : 0 < pairGapMinor (P.atom P.blind) (P.atom P.liveFirst))
    (hposRight : 0 < pairGapMinor (P.atom P.blind) (P.atom P.liveSecond))
    {liveTau : ℝ} (hleft : liveTau ≤ P.weight P.liveFirst)
    (hright : liveTau ≤ P.weight P.liveSecond) :
    ∃ separation pairFloor : ℝ, 0 < separation ∧ 0 < pairFloor
      ∧ (P.atom, P.weight) ∈ cappedSet 6 3 (closedPackageCap P)
          ∩ (kOneClass 6 separation pairFloor P.blind P.liveFirst P.liveSecond
            ∩ (heavyClass 6
              ∩ livePairFloorSet 6 liveTau P.liveFirst P.liveSecond)) := by
  obtain ⟨separation, hsepPos, hsep⟩ := closedPackage_exists_separation P
  refine ⟨separation,
    min (pairGapMinor (P.atom P.blind) (P.atom P.liveFirst))
      (pairGapMinor (P.atom P.blind) (P.atom P.liveSecond)),
    hsepPos, lt_min hposLeft hposRight,
    ⟨P.isParseval, P.weight_nonneg, P.weight_sum_one, leverage_le_closedPackageCap P⟩,
    ⟨hsep, closedPackage_live_pairGapMinor_zero P, min_le_left _ _, min_le_right _ _, ?_⟩,
    fun c => (P.allHeavy c).le, hleft, hright⟩
  rw [show subsetSumRaw (P.atom, P.weight)
      ({P.blind, P.liveFirst, P.liveSecond} : Finset (Fin 6))
      = ∑ c ∈ ({P.blind, P.liveFirst, P.liveSecond} : Finset (Fin 6)),
          atomMatrix (P.atom c) from rfl]
  exact (one_le_lambdaMinMat_iff_posSemidef _
    (isHermitian_subsetSumRaw (P.atom, P.weight) _)).mpr P.dominates

/-- **THE MARGIN LAW KILLS EVERY K1-TYPE PACKAGE WITH A LIVE FLOOR.**  Under
the conjectured margin law with a positive rate, a closed anchored package
whose two blind minors are positive has a live weight at zero.

The package is a class configuration by
`Gtz.closedPackage_mem_livePairFloor_class`, its margin is nonpositive by
`Gtz.closedPackage_kOneMargin_nonpos`, and the law demands a positive margin.
So the whole anchored emptiness reduces, under the law, to the CORNER-TYPE
packages, whose blind minors vanish. -/
theorem closedPackage_liveWeight_vanishes_of_marginLinear {rate : ℝ → ℝ}
    (hrate : ∀ leverageCap : ℝ, 0 < rate leverageCap)
    (hconj : KOneLivePairMarginLinearSixThree rate)
    (P : ClosedAnchoredPackageSixThree)
    (hposLeft : 0 < pairGapMinor (P.atom P.blind) (P.atom P.liveFirst))
    (hposRight : 0 < pairGapMinor (P.atom P.blind) (P.atom P.liveSecond)) :
    P.weight P.liveFirst = 0 ∨ P.weight P.liveSecond = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨hfirst, hsecond⟩ := hno
  have hfirstPos : 0 < P.weight P.liveFirst :=
    lt_of_le_of_ne (P.weight_nonneg P.liveFirst) (Ne.symm hfirst)
  have hsecondPos : 0 < P.weight P.liveSecond :=
    lt_of_le_of_ne (P.weight_nonneg P.liveSecond) (Ne.symm hsecond)
  set liveTau : ℝ := min (P.weight P.liveFirst) (P.weight P.liveSecond) with hliveTau
  have hlivePos : 0 < liveTau := lt_min hfirstPos hsecondPos
  obtain ⟨separation, pairFloor, hsepPos, hpfPos, hmember⟩ :=
    closedPackage_mem_livePairFloor_class P hposLeft hposRight
      (min_le_left _ _) (min_le_right _ _)
  have hlow := hconj (closedPackageCap P) separation pairFloor liveTau
    P.blind P.liveFirst P.liveSecond hsepPos hpfPos hlivePos _ hmember
  have hhigh := closedPackage_kOneMargin_nonpos P
    (avoidingGates_nonempty (by norm_num) P.liveFirst P.liveSecond)
  have hpos : 0 < rate (closedPackageCap P) * liveTau :=
    mul_pos (hrate (closedPackageCap P)) hlivePos
  linarith

/-- **THE ASSEMBLY.**  The margin law plus the corner-type closure give the
anchored emptiness.  By `Gtz.closedPackage_kOneType_or_cornerType` the closed
packages split into exactly two strata, and the K1 type falls to the margin
law through `Gtz.closedPackage_liveWeight_vanishes_of_marginLinear`.  What
stays is the corner-type hypothesis: every closed package with BOTH blind
minors at zero has a vanishing live weight.  That is the corner lane's own
stratum — the landed inhabitant `Gtz.cornerFloorPackage` is corner-type and
has both live weights at zero — and it is a question about rigid `(4,3)` ties.

So the residual of the anchored lane splits cleanly: the K1 type to the
(conjectured, measured, real-only) margin law, the corner type to the corner
lane, nothing in between. -/
theorem anchoredPackageEmpty_of_marginLinear_of_cornerType {rate : ℝ → ℝ}
    (hrate : ∀ leverageCap : ℝ, 0 < rate leverageCap)
    (hconj : KOneLivePairMarginLinearSixThree rate)
    (hcorner : ∀ P : ClosedAnchoredPackageSixThree,
      pairGapMinor (P.atom P.blind) (P.atom P.liveFirst) = 0 →
      pairGapMinor (P.atom P.blind) (P.atom P.liveSecond) = 0 →
      P.weight P.liveFirst = 0 ∨ P.weight P.liveSecond = 0) :
    AnchoredPackageEmptySixThree := by
  refine anchoredPackageEmpty_of_liveWeightVanishes fun P => ?_
  rcases closedPackage_kOneType_or_cornerType P with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · exact closedPackage_liveWeight_vanishes_of_marginLinear hrate hconj P hleft hright
  · exact hcorner P hleft hright

end Gtz
